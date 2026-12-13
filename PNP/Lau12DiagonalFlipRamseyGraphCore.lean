/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lau12FractionalGraphProtectionCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Diagonal-Flip-Resilient Ramsey Model Graphs via Pure Finite Counting (`Lau12` Claim 1)

Formalizes the probabilistic existence proof of diagonal-flip-resilient Ramsey model graphs
(`Claim 1` and `Eq. (11)`) from Massimo Lauria, *A Rank Lower Bound for Cutting Planes Proofs of
Ramsey's Theorem* (*ACM Trans. Comput. Theory* 8(3):2016, `doi:10.1145/2903266`; *SAT 2013*,
LNCS 7962, pp. 299–309, `doi:10.1007/978-3-642-39071-5_26`; *ECCC TR12-124*, 2012), via pure
finite `Finset.card` counting (`0` measure theory):

1. **Section 1 — Diagonal-Complement Sample Space on `n = 2 * e` Vertices:**
   Models `e = 2 ^ (k / 2 - 1)` paired blocks `{2m, 2m + 1}` and independent coin flips
   `ω : FreeEdge e → Bool` enforcing `h_{a, 2m+1} = !h_{a, 2m}` (`a < 2m`) while leaving diagonal
   edges `{2m, 2m + 1}` free to flip.
2. **Section 2 — Deterministic Non-Monochromaticity & Exact `K₀ / K₁` Counts:**
   Establishes the trichotomy for `k`-subsets of `Fin (2 * e)` into `HasSmallerBeforePair`,
   `K0 e k` (`2 ^ k * Nat.choose e k`), and `K1 e k` (`2 ^ (k - 2) * Nat.choose e (k - 1)`).
3. **Section 3 — Pure `Finset` Toggle-Bijection Counting on `{0, 1}^{FreeEdge e}`:**
   Proves `2 ^ F.card * |{ω | ω|_F = target}| = |Ω|` by a single-bit flip involution, bounding
   `2 ^ choose k 2 * |badSamples e S|` by `2 * |Ω|` (`K0`) and `4 * |Ω|` (`K1`).
4. **Section 4 — Pure-`Nat` Cross-Multiplied Union Bound (`Eq. (11)`) & `Claim 1`:**
   Proves `2 * |K0| + 4 * |K1| < 2 ^ choose k 2` for **all** `k ≥ 4` (even and odd, `[LAU12-E4]`,
   with `K0 = K1 = ∅` for `4 ≤ k ≤ 7`), yielding `lau12_claim1_exists_model`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lau12DiagonalFlipRamseyGraphCore

open PNP.PropositionalRamseyCore
open PNP.Lau12FractionalGraphProtectionCore

/-! ## Section 1: Diagonal-Complement Sample Space on `2 * e` Vertices -/

/-- Pair block index `⌊v / 2⌋ : Fin e` of a vertex `v : Fin (2 * e)`. -/
def pairOf {e : Nat} (v : Fin (2 * e)) : Fin e := ⟨v.val / 2, by omega⟩

/-- Even vertex `2 * m` in pair block `m : Fin e`. -/
def evenVert {e : Nat} (m : Fin e) : Fin (2 * e) := ⟨2 * m.val, by omega⟩

/-- Odd vertex `2 * m + 1` in pair block `m : Fin e`. -/
def oddVert {e : Nat} (m : Fin e) : Fin (2 * e) := ⟨2 * m.val + 1, by omega⟩

/-- Select `evenVert m` (`b = false`) or `oddVert m` (`b = true`) from pair block `m`. -/
def pairVert {e : Nat} (m : Fin e) (b : Bool) : Fin (2 * e) := if b then oddVert m else evenVert m

/-- `pairVert m false = evenVert m`. -/
@[simp] theorem pairVert_false {e : Nat} (m : Fin e) : pairVert m false = evenVert m := rfl

/-- `pairVert m true = oddVert m`. -/
@[simp] theorem pairVert_true {e : Nat} (m : Fin e) : pairVert m true = oddVert m := rfl

/-- `pairOf (evenVert m) = m`. -/
@[simp] theorem pairOf_evenVert {e : Nat} (m : Fin e) : pairOf (evenVert m) = m :=
  Fin.ext (by dsimp [pairOf, evenVert]; omega)

/-- `pairOf (oddVert m) = m`. -/
@[simp] theorem pairOf_oddVert {e : Nat} (m : Fin e) : pairOf (oddVert m) = m :=
  Fin.ext (by dsimp [pairOf, oddVert]; omega)

/-- `pairOf (pairVert m b) = m`. -/
@[simp] theorem pairOf_pairVert {e : Nat} (m : Fin e) (b : Bool) : pairOf (pairVert m b) = m := by
  cases b <;> simp

/-- `pairVert` is injective in `(m, b)`. -/
theorem pairVert_inj {e : Nat} {m₁ m₂ : Fin e} {b₁ b₂ : Bool}
    (h : pairVert m₁ b₁ = pairVert m₂ b₂) : m₁ = m₂ ∧ b₁ = b₂ := by
  have hm : m₁ = m₂ := by simpa only [pairOf_pairVert] using congrArg pairOf h
  subst hm; refine ⟨rfl, ?_⟩
  cases b₁ <;> cases b₂ <;> first | rfl |
    (have hv := congrArg Fin.val h; dsimp [pairVert, evenVert, oddVert] at hv; omega)

/-- Every vertex `v : Fin (2 * e)` equals `pairVert (pairOf v) (v.val % 2 == 1)`. -/
theorem eq_pairVert_pairOf {e : Nat} (v : Fin (2 * e)) :
    v = pairVert (pairOf v) (v.val % 2 == 1) := by
  apply Fin.ext; dsimp only [pairVert, pairOf, evenVert, oddVert]
  split_ifs with h
  · simp only [Fin.val_mk]; have := of_decide_eq_true h; omega
  · simp only [Fin.val_mk]; have : v.val % 2 ≠ 1 := fun hc => h (decide_eq_true hc); omega

/-- Independent random-bit coordinates `(a, m)` with `a < 2 * m` on `2 * e` vertices. -/
abbrev FreeEdge (e : Nat) : Type := { p : Fin (2 * e) × Fin e // p.1.val < 2 * p.2.val }

/-- Map any non-diagonal ordered edge `(u, v)` (`u.val / 2 < v.val / 2`) to `FreeEdge e`. -/
def freeEdgeOf {e : Nat} (u v : Fin (2 * e)) (h : u.val / 2 < v.val / 2) : FreeEdge e :=
  ⟨(u, pairOf v), by dsimp only [pairOf]; omega⟩

/-- Non-diagonal edge color `h_{u, v}` determined by `ω : FreeEdge e → Bool` via `h_{a, 2m+1} = !h_{a, 2m}`. -/
def nonDiagColor {e : Nat} (ω : FreeEdge e → Bool) (u v : Fin (2 * e))
    (h : u.val / 2 < v.val / 2) : Bool :=
  if v.val % 2 = 0 then ω (freeEdgeOf u v h) else !(ω (freeEdgeOf u v h))

/-- Exact diagonal-complement law: `nonDiagColor ω a (oddVert m) = !(nonDiagColor ω a (evenVert m))`. -/
theorem nonDiagColor_complement {e : Nat} (ω : FreeEdge e → Bool) (m : Fin e)
    (a : Fin (2 * e)) (ha : a.val < 2 * m.val) :
    nonDiagColor ω a (oddVert m) (by dsimp [oddVert]; omega) =
      !(nonDiagColor ω a (evenVert m) (by dsimp [evenVert]; omega)) := by
  have h1 : a.val / 2 < (oddVert m).val / 2 := by dsimp [oddVert]; omega
  have h2 : a.val / 2 < (evenVert m).val / 2 := by dsimp [evenVert]; omega
  have heq : freeEdgeOf a (oddVert m) h1 = freeEdgeOf a (evenVert m) h2 :=
    Subtype.ext (Prod.ext rfl (by dsimp only [freeEdgeOf]; rw [pairOf_oddVert, pairOf_evenVert]))
  dsimp only [nonDiagColor]
  simp only [show (oddVert m).val % 2 ≠ 0 by dsimp [oddVert]; omega,
    show (evenVert m).val % 2 = 0 by dsimp [evenVert]; omega, ↓reduceIte, heq]

/-- Full undirected edge coloring on `Fin (2 * e)` determined by `ω` and diagonal colors `d`. -/
def diagCompleteEdge {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool)
    (u v : Fin (2 * e)) : Bool :=
  if u = v then false
  else if hpeq : u.val / 2 = v.val / 2 then d (pairOf u)
  else if h : u.val / 2 < v.val / 2 then nonDiagColor ω u v h
  else nonDiagColor ω v u (by omega)

/-- `diagCompleteEdge` is irreflexive. -/
@[simp] theorem diagCompleteEdge_irrefl {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool)
    (u : Fin (2 * e)) : diagCompleteEdge ω d u u = false := by simp [diagCompleteEdge]

/-- `diagCompleteEdge` is symmetric. -/
theorem diagCompleteEdge_symm {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool)
    (u v : Fin (2 * e)) : diagCompleteEdge ω d u v = diagCompleteEdge ω d v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv; dsimp only [diagCompleteEdge]; simp only [huv, hvu, ↓reduceIte]
    by_cases hpair : u.val / 2 = v.val / 2
    · rw [dite_eq_left_of_eq_true (eq_true hpair), dite_eq_left_of_eq_true (eq_true hpair.symm)]
      exact congrArg d (Fin.ext hpair)
    · rw [dite_eq_right_of_eq_false (eq_false hpair), dite_eq_right_of_eq_false (eq_false (Ne.symm hpair))]
      by_cases hlt : u.val / 2 < v.val / 2
      · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_right_of_eq_false (eq_false (by omega))]
      · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true (by omega))]

/-- On diagonal pair `{evenVert m, oddVert m}`, `diagCompleteEdge ω d` equals `d m`. -/
theorem diagCompleteEdge_diag {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool) (m : Fin e) :
    diagCompleteEdge ω d (evenVert m) (oddVert m) = d m := by
  have hne : evenVert m ≠ oddVert m := fun h => by have := congrArg Fin.val h; dsimp [evenVert, oddVert] at this; omega
  dsimp only [diagCompleteEdge]
  simp only [hne, show (evenVert m).val / 2 = (oddVert m).val / 2 by dsimp [evenVert, oddVert]; omega,
    ↓reduceIte, ↓reduceDIte, pairOf_evenVert]

/-- On non-diagonal pairs `u.val / 2 < v.val / 2`, `diagCompleteEdge ω d` equals `nonDiagColor ω`. -/
theorem diagCompleteEdge_of_lt_pair {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool)
    {u v : Fin (2 * e)} (h : u.val / 2 < v.val / 2) :
    diagCompleteEdge ω d u v = nonDiagColor ω u v h := by
  have hne : u ≠ v := fun heq => by rw [heq] at h; exact Nat.lt_irrefl _ h
  dsimp only [diagCompleteEdge]; simp only [hne, Nat.ne_of_lt h, h, ↓reduceIte, ↓reduceDIte]

/-- `diagCompleteEdge` inherits the diagonal-complement law for every `a < 2 * m`. -/
theorem diagCompleteEdge_complement {e : Nat} (ω : FreeEdge e → Bool) (d : Fin e → Bool)
    (m : Fin e) (a : Fin (2 * e)) (ha : a.val < 2 * m.val) :
    diagCompleteEdge ω d a (oddVert m) = !(diagCompleteEdge ω d a (evenVert m)) := by
  rw [diagCompleteEdge_of_lt_pair ω d (by dsimp [oddVert]; omega),
    diagCompleteEdge_of_lt_pair ω d (by dsimp [evenVert]; omega)]
  exact nonDiagColor_complement ω m a ha

/-! ## Section 2: Deterministic Non-Monochromaticity & Exact `K₀ / K₁` Counts -/

/-- `S ⊆ Fin (2 * e)` contains a diagonal pair `{2m, 2m + 1}` and a smaller vertex `a < 2m`. -/
def HasSmallerBeforePair {e : Nat} (S : Finset (Fin (2 * e))) : Prop :=
  ∃ m : Fin e, evenVert m ∈ S ∧ oddVert m ∈ S ∧ ∃ a ∈ S, a.val < 2 * m.val

/-- Every subset satisfying `HasSmallerBeforePair` deterministically contains both a `true` and a
`false` non-diagonal edge for every sample `ω`. -/
theorem hasSmallerBeforePair_both_colors {e : Nat} {S : Finset (Fin (2 * e))}
    (hS : HasSmallerBeforePair S) (ω : FreeEdge e → Bool) :
    (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = true) ∧
    (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = false) := by
  obtain ⟨m, heven, hodd, a, haS, halt⟩ := hS
  have hlt1 : a.val / 2 < (evenVert m).val / 2 := by dsimp [evenVert]; omega
  have hlt2 : a.val / 2 < (oddVert m).val / 2 := by dsimp [oddVert]; omega
  have hcomp := nonDiagColor_complement ω m a halt
  cases hc : nonDiagColor ω a (evenVert m) hlt1 with
  | true => rw [hc] at hcomp; exact ⟨⟨a, haS, evenVert m, heven, hlt1, hc⟩, ⟨a, haS, oddVert m, hodd, hlt2, hcomp⟩⟩
  | false => rw [hc] at hcomp; exact ⟨⟨a, haS, oddVert m, hodd, hlt2, hcomp⟩, ⟨a, haS, evenVert m, heven, hlt1, hc⟩⟩

/-- Family `K₀` of `k`-vertex subsets of `Fin (2 * e)` containing zero diagonal pairs. -/
def K0 (e k : Nat) : Finset (Finset (Fin (2 * e))) :=
  ((Finset.univ : Finset (Fin (2 * e))).powersetCard k).filter
    (fun S => ∀ m : Fin e, ¬ (evenVert m ∈ S ∧ oddVert m ∈ S))

/-- Family `K₁` of `k`-vertex subsets of `Fin (2 * e)` containing a unique diagonal pair `m₀`
which is also the minimum pair block of `S`. -/
def K1 (e k : Nat) : Finset (Finset (Fin (2 * e))) :=
  ((Finset.univ : Finset (Fin (2 * e))).powersetCard k).filter
    (fun S => ∃ m₀ : Fin e, evenVert m₀ ∈ S ∧ oddVert m₀ ∈ S ∧
      (∀ a ∈ S, 2 * m₀.val ≤ a.val) ∧
      (∀ m : Fin e, m ≠ m₀ → ¬ (evenVert m ∈ S ∧ oddVert m ∈ S)))

/-- **Exhaustive Trichotomy for `k`-Subsets of `Fin (2 * e)`:**
Every `k`-subset `S` lies in `HasSmallerBeforePair`, `K0 e k`, or `K1 e k`. -/
theorem kSubset_trichotomy {e k : Nat} {S : Finset (Fin (2 * e))} (hcard : S.card = k) :
    HasSmallerBeforePair S ∨ S ∈ K0 e k ∨ S ∈ K1 e k := by
  classical
  let D := (Finset.univ : Finset (Fin e)).filter (fun m => evenVert m ∈ S ∧ oddVert m ∈ S)
  have hpow : S ∈ (Finset.univ : Finset (Fin (2 * e))).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩
  by_cases hD : D.Nonempty
  · let m₀ := D.max' hD
    obtain ⟨_, hm₀_even, hm₀_odd⟩ := Finset.mem_filter.mp (Finset.max'_mem D hD)
    by_cases hsmall : ∃ a ∈ S, a.val < 2 * m₀.val
    · exact Or.inl ⟨m₀, hm₀_even, hm₀_odd, hsmall⟩
    · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hpow, m₀, hm₀_even, hm₀_odd,
        fun a ha => by by_contra hlt; exact hsmall ⟨a, ha, by omega⟩, fun m hmne hboth => ?_⟩))
      have hle : m ≤ m₀ := Finset.le_max' D m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hboth⟩)
      have hlt : m.val < m₀.val := Nat.lt_of_le_of_ne hle (fun h => hmne (Fin.ext h))
      exact hsmall ⟨evenVert m, hboth.1, by dsimp [evenVert]; omega⟩
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr
      ⟨hpow, fun m hm => hD ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩⟩))

private theorem pairOf_injOn_of_no_pair {e : Nat} {S : Finset (Fin (2 * e))}
    (hno : ∀ m : Fin e, ¬ (evenVert m ∈ S ∧ oddVert m ∈ S)) :
    Set.InjOn pairOf (S : Set (Fin (2 * e))) := fun u hu v hv heq => by
  have hu' := eq_pairVert_pairOf u; have hv' := eq_pairVert_pairOf v; rw [← heq] at hv'
  cases hbu : (u.val % 2 == 1) <;> cases hbv : (v.val % 2 == 1) <;>
    simp only [hbu, hbv, pairVert_false, pairVert_true] at hu' hv'
  · exact hu'.trans hv'.symm
  · exact absurd ⟨hu' ▸ hu, hv' ▸ hv⟩ (hno (pairOf u))
  · exact absurd ⟨hv' ▸ hv, hu' ▸ hu⟩ (hno (pairOf u))
  · exact hu'.trans hv'.symm

private theorem mem_pairVert_decide_iff {e : Nat} {S : Finset (Fin (2 * e))} {m : Fin e}
    (hm : m ∈ S.image pairOf) (hno : ¬ (evenVert m ∈ S ∧ oddVert m ∈ S)) :
    ∀ v : Fin (2 * e), pairOf v = m → (v = pairVert m (decide (oddVert m ∈ S)) ↔ v ∈ S) := by
  classical
  intro v hvm; have hv' := eq_pairVert_pairOf v; rw [hvm] at hv'
  constructor
  · rintro rfl
    by_cases ho : oddVert m ∈ S
    · simp [ho]
    · simp only [ho, decide_false, pairVert_false]
      obtain ⟨w, hwS, hwm⟩ := Finset.mem_image.mp hm; have hw' := eq_pairVert_pairOf w; rw [hwm] at hw'
      cases hb : (w.val % 2 == 1) <;> simp only [hb, pairVert_false, pairVert_true] at hw' <;>
        [exact hw' ▸ hwS; exact absurd (hw' ▸ hwS) ho]
  · intro hvS
    cases hb : (v.val % 2 == 1) <;> simp only [hb, pairVert_false, pairVert_true] at hv'
    · simp only [show oddVert m ∉ S from fun hc => hno ⟨hv' ▸ hvS, hc⟩, decide_false, pairVert_false]; exact hv'
    · simp only [show oddVert m ∈ S from hv' ▸ hvS, decide_true, pairVert_true]; exact hv'

/-- **Exact Cardinality of `K₀`:** `(K0 e k).card = 2 ^ k * Nat.choose e k`. -/
theorem card_K0_eq (e k : Nat) : (K0 e k).card = 2 ^ k * Nat.choose e k := by
  classical
  let Pset := (Finset.univ : Finset (Fin e)).powersetCard k
  have hmaps : ∀ S ∈ K0 e k, S.image pairOf ∈ Pset := fun S hS => by
    obtain ⟨hpow, hno⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injOn (pairOf_injOn_of_no_pair hno), (Finset.mem_powersetCard.mp hpow).2]⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P ∈ Pset, ((K0 e k).filter (fun S => S.image pairOf = P)).card = 2 ^ k := by
    intro P hP; obtain ⟨_, hPcard⟩ := Finset.mem_powersetCard.mp hP
    have hcard_fun : (Finset.univ : Finset (P → Bool)).card = 2 ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hPcard]
    rw [← hcard_fun]; symm
    refine Finset.card_bij (fun (f : P → Bool) _ => P.attach.image (fun m => pairVert m.1 (f m)))
      ?_ ?_ ?_
    · intro f _
      let S := P.attach.image (fun m => pairVert m.1 (f m))
      have hinj : Set.InjOn (fun m : P => pairVert m.1 (f m)) (P.attach : Set P) :=
        fun _ _ _ _ hEq => Subtype.ext (pairVert_inj hEq).1
      have hSno : ∀ m : Fin e, ¬ (evenVert m ∈ S ∧ oddVert m ∈ S) := fun m ⟨h1, h2⟩ => by
        obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp h1; obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
        rw [← pairVert_false] at hm₁; rw [← pairVert_true] at hm₂
        have h1' := pairVert_inj hm₁; have h2' := pairVert_inj hm₂
        have : m₁ = m₂ := Subtype.ext (h1'.1.trans h2'.1.symm); subst this; rw [h1'.2] at h2'
        exact Bool.false_ne_true h2'.2
      have himg : S.image pairOf = P := by
        ext m; simp only [S, Finset.mem_image, Finset.mem_attach, true_and]
        exact ⟨fun ⟨_, ⟨m', hm'⟩, hmp⟩ => by rw [← hmp, ← hm', pairOf_pairVert]; exact m'.2,
          fun hm => ⟨pairVert m (f ⟨m, hm⟩), ⟨⟨m, hm⟩, rfl⟩, pairOf_pairVert _ _⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hPcard]⟩,
        hSno⟩, himg⟩
    · intro f₁ _ f₂ _ hEq; funext m
      have hmem : pairVert m.1 (f₁ m) ∈ P.attach.image (fun x => pairVert x.1 (f₂ x)) :=
        hEq ▸ Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩
      obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp hmem; obtain ⟨h1, h2⟩ := pairVert_inj hm'
      have : m' = m := Subtype.ext h1; subst this; exact h2.symm
    · intro S hS
      obtain ⟨hSK0, hSimg⟩ := Finset.mem_filter.mp hS; obtain ⟨_, hSno⟩ := Finset.mem_filter.mp hSK0
      refine ⟨fun m => decide (oddVert m.1 ∈ S), Finset.mem_univ _, ?_⟩
      ext v; simp only [Finset.mem_image, Finset.mem_attach, true_and]
      refine ⟨fun ⟨m, hm⟩ => (mem_pairVert_decide_iff (hSimg.symm ▸ m.2) (hSno m.1) v
          (hm ▸ pairOf_pairVert _ _)).mp hm.symm, fun hvS => ?_⟩
      have hmP : pairOf v ∈ P := hSimg ▸ Finset.mem_image_of_mem pairOf hvS
      exact ⟨⟨pairOf v, hmP⟩,
        ((mem_pairVert_decide_iff (hSimg.symm ▸ hmP) (hSno (pairOf v)) v rfl).mpr hvS).symm⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_comm]

/-- **Exact Cardinality of `K₁`:** for `2 ≤ k`, `(K1 e k).card = 2 ^ (k - 2) * Nat.choose e (k - 1)`. -/
theorem card_K1_eq (e k : Nat) (hk : 2 ≤ k) :
    (K1 e k).card = 2 ^ (k - 2) * Nat.choose e (k - 1) := by
  classical
  let Pset := (Finset.univ : Finset (Fin e)).powersetCard (k - 1)
  have hmaps : ∀ S ∈ K1 e k, S.image pairOf ∈ Pset := fun S hS => by
    obtain ⟨hpow, m₀, hm₀e, hm₀o, _, huniq⟩ := Finset.mem_filter.mp hS
    let S' := S.erase (oddVert m₀)
    have himg_eq : S.image pairOf = S'.image pairOf := by
      ext m; simp only [Finset.mem_image, S', Finset.mem_erase]
      refine ⟨fun ⟨v, hvS, hvm⟩ => ?_, fun ⟨v, ⟨_, hvS⟩, hvm⟩ => ⟨v, hvS, hvm⟩⟩
      by_cases hvo : v = oddVert m₀
      · subst hvo; exact ⟨evenVert m₀, ⟨fun h => by
          have := congrArg Fin.val h; dsimp [evenVert, oddVert] at this; omega, hm₀e⟩, by simpa using hvm⟩
      · exact ⟨v, ⟨hvo, hvS⟩, hvm⟩
    have hno' : ∀ m : Fin e, ¬ (evenVert m ∈ S' ∧ oddVert m ∈ S') := fun m ⟨h1, h2⟩ => by
      obtain ⟨_, h1S⟩ := Finset.mem_erase.mp h1; obtain ⟨hne, h2S⟩ := Finset.mem_erase.mp h2
      by_cases hm : m = m₀ <;> [(subst hm; exact hne rfl); exact huniq m hm ⟨h1S, h2S⟩]
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [himg_eq, Finset.card_image_of_injOn (pairOf_injOn_of_no_pair hno'),
      Finset.card_erase_of_mem hm₀o, (Finset.mem_powersetCard.mp hpow).2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P ∈ Pset, ((K1 e k).filter (fun S => S.image pairOf = P)).card = 2 ^ (k - 2) := by
    intro P hP; obtain ⟨_, hPcard⟩ := Finset.mem_powersetCard.mp hP
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ := P.min' hPne; have hm₀P : m₀ ∈ P := Finset.min'_mem P hPne
    let P' := P.erase m₀
    have hP'card : P'.card = k - 2 := by rw [Finset.card_erase_of_mem hm₀P, hPcard]; omega
    have hcard_fun : (Finset.univ : Finset (P' → Bool)).card = 2 ^ (k - 2) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hP'card]
    rw [← hcard_fun]; symm
    let build (f : P' → Bool) : Finset (Fin (2 * e)) :=
      insert (evenVert m₀) (insert (oddVert m₀) (P'.attach.image (fun m => pairVert m.1 (f m))))
    refine Finset.card_bij (fun (f : P' → Bool) _ => build f) ?_ ?_ ?_
    · intro f _
      let rest := P'.attach.image (fun m => pairVert m.1 (f m))
      have hinj : Set.InjOn (fun m : P' => pairVert m.1 (f m)) (P'.attach : Set P') :=
        fun _ _ _ _ hEq => Subtype.ext (pairVert_inj hEq).1
      have hnot_m₀ : ∀ b : Bool, pairVert m₀ b ∉ rest := fun b h => by
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp h
        exact (Finset.mem_erase.mp m.2).1 (pairVert_inj hm).1
      have he_not : evenVert m₀ ∉ rest := hnot_m₀ false; have ho_not : oddVert m₀ ∉ rest := hnot_m₀ true
      have heo_ne : evenVert m₀ ≠ oddVert m₀ := fun h => by
        have := congrArg Fin.val h; dsimp [evenVert, oddVert] at this; omega
      have hcard_b : (build f).card = k := by
        change (insert (evenVert m₀) (insert (oddVert m₀) rest)).card = k
        rw [Finset.card_insert_of_notMem (by simp [heo_ne, he_not]), Finset.card_insert_of_notMem ho_not,
          Finset.card_image_of_injOn hinj, Finset.card_attach, hP'card]; omega
      have himg_b : (build f).image pairOf = P := by
        ext m; simp only [build, Finset.image_insert, pairOf_evenVert, pairOf_oddVert,
          Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
        refine ⟨fun h => ?_, fun hm => ?_⟩
        · rcases h with rfl | rfl | ⟨_, ⟨m', hm'⟩, hmp⟩ <;> try exact hm₀P
          rw [← hmp, ← hm', pairOf_pairVert]; exact (Finset.mem_erase.mp m'.2).2
        · by_cases hmm : m = m₀
          · exact Or.inl hmm
          · exact Or.inr (Or.inr ⟨pairVert m (f ⟨m, Finset.mem_erase.mpr ⟨hmm, hm⟩⟩),
              ⟨⟨m, Finset.mem_erase.mpr ⟨hmm, hm⟩⟩, rfl⟩, pairOf_pairVert _ _⟩)
      have hmin_b : ∀ a ∈ build f, 2 * m₀.val ≤ a.val := fun a ha => by
        have hle : m₀.val ≤ a.val / 2 := Finset.min'_le P _ (himg_b ▸ Finset.mem_image_of_mem pairOf ha); omega
      have huniq_b : ∀ m : Fin e, m ≠ m₀ → ¬ (evenVert m ∈ build f ∧ oddVert m ∈ build f) :=
        fun m hmne ⟨h1, h2⟩ => by
          have hmem_r : ∀ b, pairVert m b ∈ build f → pairVert m b ∈ rest := fun b hb => by
            simp only [build, Finset.mem_insert] at hb
            rcases hb with h | h | h
            · rw [← pairVert_false] at h; exact absurd (pairVert_inj h).1 hmne
            · rw [← pairVert_true] at h; exact absurd (pairVert_inj h).1 hmne
            · exact h
          obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (hmem_r false h1)
          obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (hmem_r true h2)
          have h1' := pairVert_inj hm₁; have h2' := pairVert_inj hm₂
          have : m₁ = m₂ := Subtype.ext (h1'.1.trans h2'.1.symm); subst this; rw [h1'.2] at h2'
          exact Bool.false_ne_true h2'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hcard_b⟩, m₀, by simp [build], by simp [build], hmin_b, huniq_b⟩, himg_b⟩
    · intro f₁ _ f₂ _ hEq; funext m
      have hmne : m.1 ≠ m₀ := (Finset.mem_erase.mp m.2).1
      have hmem : pairVert m.1 (f₁ m) ∈ build f₂ := hEq ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩))
      simp only [build, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and] at hmem
      rcases hmem with h | h | ⟨m', hm'⟩
      · rw [← pairVert_false] at h; exact absurd (pairVert_inj h).1 hmne
      · rw [← pairVert_true] at h; exact absurd (pairVert_inj h).1 hmne
      · obtain ⟨h1, h2⟩ := pairVert_inj hm'; have : m' = m := Subtype.ext h1; subst this; exact h2.symm
    · intro S hS
      obtain ⟨hSK1, hSimg⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, m₁, hm₁e, hm₁o, hm₁min, huniq⟩ := Finset.mem_filter.mp hSK1
      have hm₁_eq : m₁ = m₀ := by
        have hle1 : m₀ ≤ m₁ := Finset.min'_le P m₁
          (hSimg ▸ Finset.mem_image.mpr ⟨evenVert m₁, hm₁e, pairOf_evenVert m₁⟩)
        obtain ⟨a, haS, ham⟩ := Finset.mem_image.mp (hSimg.symm ▸ hm₀P)
        have hle2 := hm₁min a haS
        have : m₁.val ≤ m₀.val := by rw [← ham]; dsimp only [pairOf]; omega
        exact Fin.ext (Nat.le_antisymm this hle1)
      subst hm₁_eq
      refine ⟨fun m => decide (oddVert m.1 ∈ S), Finset.mem_univ _, ?_⟩
      ext v; simp only [build, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro (rfl | rfl | ⟨m, hm⟩)
        · exact hm₁e
        · exact hm₁o
        · exact (mem_pairVert_decide_iff (hSimg.symm ▸ (Finset.mem_erase.mp m.2).2)
            (huniq m.1 (Finset.mem_erase.mp m.2).1) v (hm ▸ pairOf_pairVert _ _)).mp hm.symm
      · intro hvS
        by_cases hvm : pairOf v = m₀
        · have hv' := eq_pairVert_pairOf v; rw [hvm] at hv'
          cases hb : (v.val % 2 == 1) <;> simp only [hb, pairVert_false, pairVert_true] at hv' <;>
            [exact Or.inl hv'; exact Or.inr (Or.inl hv')]
        · have hmP : pairOf v ∈ P' :=
            Finset.mem_erase.mpr ⟨hvm, hSimg ▸ Finset.mem_image_of_mem pairOf hvS⟩
          exact Or.inr (Or.inr ⟨⟨pairOf v, hmP⟩,
            ((mem_pairVert_decide_iff (hSimg.symm ▸ (Finset.mem_erase.mp hmP).2)
              (huniq (pairOf v) hvm) v rfl).mpr hvS).symm⟩)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_comm]

/-! ## Section 3: Pure `Finset` Toggle-Bijection Counting on `{0, 1}^{FreeEdge e}` -/

/-- Pure finite-counting lemma: fixing `F.card` coordinates of `ω : α → Bool` divides the sample
space size by `2 ^ F.card`. -/
theorem card_filter_agree_on_finset {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α) (target : α → Bool) :
    2 ^ F.card * (Finset.univ.filter (fun ω : α → Bool => ∀ x ∈ F, ω x = target x)).card =
      Fintype.card (α → Bool) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
      rw [Finset.card_insert_of_notMem ha, Nat.pow_succ]
      let A := Finset.univ.filter (fun ω : α → Bool => ∀ x ∈ F, ω x = target x)
      let A1 := Finset.univ.filter (fun ω : α → Bool => ∀ x ∈ insert a F, ω x = target x)
      let A0 := Finset.univ.filter (fun ω : α → Bool => (∀ x ∈ F, ω x = target x) ∧ ω a ≠ target a)
      have hdisj : Disjoint A1 A0 := Finset.disjoint_left.mpr fun ω h1 h0 =>
        (Finset.mem_filter.mp h0).2.2 ((Finset.mem_filter.mp h1).2 a (Finset.mem_insert_self a F))
      have hunion : A1 ∪ A0 = A := by
        ext ω; simp only [A, A1, A0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert]
        exact ⟨fun h => h.elim (fun h1 x hx => h1 x (Or.inr hx)) And.left,
          fun hF => if hwa : ω a = target a then Or.inl (fun x hx => hx.elim (· ▸ hwa) (hF x))
            else Or.inr ⟨hF, hwa⟩⟩
      let flip : (α → Bool) → (α → Bool) := fun ω x => if x = a then !(ω x) else ω x
      have hflip_invol : ∀ ω, flip (flip ω) = ω := fun ω => funext fun x => by
        dsimp only [flip]; split_ifs <;> simp
      have hcard_eq : A1.card = A0.card := Finset.card_bij (fun ω _ => flip ω)
        (fun ω hω => by
          have h := (Finset.mem_filter.mp hω).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x hx => by
              simp only [flip, show x ≠ a from fun he => ha (he ▸ hx), ↓reduceIte]
              exact h x (Finset.mem_insert_of_mem hx),
            by simp only [flip, ↓reduceIte, h a (Finset.mem_insert_self a F)]; cases target a <;> decide⟩)
        (fun ω₁ _ ω₂ _ hEq => by have := congrArg flip hEq; rwa [hflip_invol, hflip_invol] at this)
        (fun ω hω => by
          obtain ⟨hF, hne⟩ := (Finset.mem_filter.mp hω).2
          refine ⟨flip ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, hflip_invol ω⟩
          rcases Finset.mem_insert.mp hx with hxa | hxF
          · subst hxa; simp only [flip, ↓reduceIte]; cases h1 : ω x <;> cases h2 : target x <;> simp_all
          · simp only [flip, show x ≠ a from fun he => ha (he ▸ hxF), ↓reduceIte]; exact hF x hxF)
      have h2 : A.card = 2 * A1.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]; omega
      calc 2 ^ F.card * 2 * A1.card = 2 ^ F.card * A.card := by rw [h2]; ring
        _ = Fintype.card (α → Bool) := ih

/-- Predicate that all non-diagonal edges inside `S` receive color `c` under `ω`. -/
def IsNonDiagMono {e : Nat} (ω : FreeEdge e → Bool) (c : Bool) (S : Finset (Fin (2 * e))) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = c

/-- Set of samples `ω` making all non-diagonal edges of `S` monochromatic of color `c`. -/
noncomputable def monoSamples (e : Nat) (c : Bool) (S : Finset (Fin (2 * e))) :
    Finset (FreeEdge e → Bool) := by
  classical
  exact Finset.univ.filter (fun ω => IsNonDiagMono ω c S)

/-- Set of samples `ω` making all non-diagonal edges of `S` monochromatic (either color). -/
noncomputable def badSamples (e : Nat) (S : Finset (Fin (2 * e))) : Finset (FreeEdge e → Bool) := by
  classical
  exact Finset.univ.filter (fun ω => IsNonDiagMono ω true S ∨ IsNonDiagMono ω false S)

private theorem card_monoSamples_of_inj {e m : Nat} {S : Finset (Fin (2 * e))} (c : Bool)
    (ND : Finset (Fin (2 * e) × Fin (2 * e)))
    (hND_sub : ∀ p ∈ ND, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val / 2 < p.2.val / 2)
    (hND_card : ND.card = m)
    (hND_inj : ∀ p₁ ∈ ND, ∀ p₂ ∈ ND, p₁.1 = p₂.1 → pairOf p₁.2 = pairOf p₂.2 → p₁ = p₂) :
    2 ^ m * (monoSamples e c S).card ≤ Fintype.card (FreeEdge e → Bool) := by
  classical
  let toFE : { p // p ∈ ND } → FreeEdge e := fun p => freeEdgeOf p.1.1 p.1.2 (hND_sub p.1 p.2).2.2
  let F : Finset (FreeEdge e) := ND.attach.image toFE
  have hinj : Set.InjOn toFE (ND.attach : Set { p // p ∈ ND }) := fun p₁ _ p₂ _ hEq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hEq)
    exact Subtype.ext (hND_inj p₁.1 p₁.2 p₂.1 p₂.2 h1 h2)
  let target : FreeEdge e → Bool := fun x =>
    if h : ∃ p : { p // p ∈ ND }, toFE p = x then
      if (Classical.choose h).1.2.val % 2 = 0 then c else !c
    else false
  have hsub : monoSamples e c S ⊆
      Finset.univ.filter (fun ω : FreeEdge e → Bool => ∀ x ∈ F, ω x = target x) := fun ω hω => by
    have hmono : IsNonDiagMono ω c S := by
      dsimp only [monoSamples] at hω; exact (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    have hex : ∃ q : { q // q ∈ ND }, toFE q = toFE p := ⟨p, rfl⟩
    have hqp : Classical.choose hex = p :=
      hinj (Finset.mem_attach _ _) (Finset.mem_attach _ _) (Classical.choose_spec hex)
    have hcol := hmono p.1.1 (hND_sub p.1 p.2).1 p.1.2 (hND_sub p.1 p.2).2.1 (hND_sub p.1 p.2).2.2
    dsimp only [target]; simp only [hex, ↓reduceDIte, hqp]; dsimp only [nonDiagColor, toFE] at hcol ⊢
    split_ifs at hcol ⊢
    · exact hcol
    · cases hval : ω (freeEdgeOf p.1.1 p.1.2 (hND_sub p.1 p.2).2.2) <;> cases c <;> simp_all
  have heq := card_filter_agree_on_finset F target
  rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hND_card] at heq
  exact le_trans (Nat.mul_le_mul_left (2 ^ m) (Finset.card_le_card hsub)) (le_of_eq heq)

private theorem card_badSamples_le_sum {e : Nat} (S : Finset (Fin (2 * e))) :
    (badSamples e S).card ≤ (monoSamples e true S).card + (monoSamples e false S).card := by
  classical
  refine le_trans (Finset.card_le_card fun ω hω => ?_) (Finset.card_union_le _ _)
  dsimp only [badSamples, monoSamples] at hω ⊢
  simpa only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] using hω

/-- Exact finite-counting bound on `badSamples e S` for every `S ∈ K0 e k`. -/
theorem card_badSamples_K0 {e k : Nat} {S : Finset (Fin (2 * e))} (hS : S ∈ K0 e k) :
    2 ^ Nat.choose k 2 * (badSamples e S).card ≤ 2 * Fintype.card (FreeEdge e → Bool) := by
  classical
  obtain ⟨hpow, hno⟩ := Finset.mem_filter.mp hS
  let ND := orderedPairsFinset S
  have hND_sub : ∀ p ∈ ND, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val / 2 < p.2.val / 2 := fun p hp => by
    obtain ⟨h1, h2, hlt⟩ := mem_orderedPairsFinset.mp hp
    have hne : p.1.val / 2 ≠ p.2.val / 2 := fun h =>
      Nat.ne_of_lt hlt (congrArg Fin.val (pairOf_injOn_of_no_pair hno h1 h2 (Fin.ext h)))
    exact ⟨h1, h2, by omega⟩
  have hND_inj : ∀ p₁ ∈ ND, ∀ p₂ ∈ ND, p₁.1 = p₂.1 → pairOf p₁.2 = pairOf p₂.2 → p₁ = p₂ :=
    fun p₁ hp₁ p₂ hp₂ h1 h2 => Prod.ext h1 (pairOf_injOn_of_no_pair hno
      (mem_orderedPairsFinset.mp hp₁).2.1 (mem_orderedPairsFinset.mp hp₂).2.1 h2)
  have hcard : ND.card = Nat.choose k 2 := by
    rw [card_orderedPairsFinset, (Finset.mem_powersetCard.mp hpow).2]
  have ht := card_monoSamples_of_inj true ND hND_sub hcard hND_inj
  have hf := card_monoSamples_of_inj false ND hND_sub hcard hND_inj
  calc 2 ^ Nat.choose k 2 * (badSamples e S).card
      ≤ 2 ^ Nat.choose k 2 * ((monoSamples e true S).card + (monoSamples e false S).card) :=
        Nat.mul_le_mul_left _ (card_badSamples_le_sum S)
    _ ≤ 2 * Fintype.card (FreeEdge e → Bool) := by rw [Nat.mul_add]; omega

/-- Exact finite-counting bound on `badSamples e S` for every `S ∈ K1 e k` (`2 ≤ k`). -/
theorem card_badSamples_K1 {e k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * e))} (hS : S ∈ K1 e k) :
    2 ^ Nat.choose k 2 * (badSamples e S).card ≤ 4 * Fintype.card (FreeEdge e → Bool) := by
  classical
  obtain ⟨hpow, m₀, hm₀e, hm₀o, hm₀min, huniq⟩ := Finset.mem_filter.mp hS
  let ND := (orderedPairsFinset S).erase (evenVert m₀, oddVert m₀)
  have hdiag_mem : (evenVert m₀, oddVert m₀) ∈ orderedPairsFinset S :=
    mem_orderedPairsFinset.mpr ⟨hm₀e, hm₀o, by dsimp [evenVert, oddVert]; omega⟩
  have hND_card : ND.card = Nat.choose k 2 - 1 := by
    rw [Finset.card_erase_of_mem hdiag_mem, card_orderedPairsFinset, (Finset.mem_powersetCard.mp hpow).2]
  have hND_sub : ∀ p ∈ ND, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val / 2 < p.2.val / 2 := fun p hp => by
    obtain ⟨hne, hpO⟩ := Finset.mem_erase.mp hp; obtain ⟨h1, h2, hlt⟩ := mem_orderedPairsFinset.mp hpO
    refine ⟨h1, h2, ?_⟩; by_contra hnot
    let m : Fin e := pairOf p.1
    have h1e : p.1 = evenVert m := Fin.ext (by dsimp only [evenVert, m, pairOf]; omega)
    have h2o : p.2 = oddVert m := Fin.ext (by dsimp only [oddVert, m, pairOf]; omega)
    have hm_eq : m = m₀ := by by_contra hmne; exact huniq m hmne ⟨h1e ▸ h1, h2o ▸ h2⟩
    exact hne (Prod.ext (hm_eq ▸ h1e) (hm_eq ▸ h2o))
  have hND_inj : ∀ p₁ ∈ ND, ∀ p₂ ∈ ND, p₁.1 = p₂.1 → pairOf p₁.2 = pairOf p₂.2 → p₁ = p₂ :=
    fun p₁ hp₁ p₂ hp₂ h1 h2 => Prod.ext h1 <| by
      by_contra hvne
      have hp1s := hND_sub p₁ hp₁; have hp2s := hND_sub p₂ hp₂; let m := pairOf p₁.2
      have hpair_both : evenVert m ∈ S ∧ oddVert m ∈ S := by
        have hv1 := eq_pairVert_pairOf p₁.2; have hv2 := eq_pairVert_pairOf p₂.2
        change p₁.2 = pairVert m (p₁.2.val % 2 == 1) at hv1
        rw [← h2] at hv2; change p₂.2 = pairVert m (p₂.2.val % 2 == 1) at hv2
        cases hb1 : (p₁.2.val % 2 == 1) <;> cases hb2 : (p₂.2.val % 2 == 1) <;>
          simp only [hb1, hb2, pairVert_false, pairVert_true] at hv1 hv2
        · exact absurd (hv1.trans hv2.symm) hvne
        · exact ⟨hv1 ▸ hp1s.2.1, hv2 ▸ hp2s.2.1⟩
        · exact ⟨hv2 ▸ hp2s.2.1, hv1 ▸ hp1s.2.1⟩
        · exact absurd (hv1.trans hv2.symm) hvne
      have hm_eq : m = m₀ := by by_contra hmne; exact huniq m hmne hpair_both
      have hge := hm₀min p₁.1 hp1s.1; have hlt_m : p₁.1.val / 2 < m₀.val := hm_eq ▸ hp1s.2.2
      omega
  have ht := card_monoSamples_of_inj true ND hND_sub hND_card hND_inj
  have hf := card_monoSamples_of_inj false ND hND_sub hND_card hND_inj
  have hch_pos : 1 ≤ Nat.choose k 2 := by
    rw [Nat.choose_two_right]; have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega); omega
  have hpow_eq : 2 ^ Nat.choose k 2 = 2 * 2 ^ (Nat.choose k 2 - 1) := by
    conv_lhs => rw [show Nat.choose k 2 = (Nat.choose k 2 - 1) + 1 by omega, Nat.pow_succ]
    ring
  calc 2 ^ Nat.choose k 2 * (badSamples e S).card
      ≤ 2 ^ Nat.choose k 2 * ((monoSamples e true S).card + (monoSamples e false S).card) :=
        Nat.mul_le_mul_left _ (card_badSamples_le_sum S)
    _ ≤ 4 * Fintype.card (FreeEdge e → Bool) := by rw [hpow_eq, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]; omega

/-! ## Section 4: Pure-`Nat` Cross-Multiplied Union Bound (`Eq. (11)`) & `Claim 1` -/

private theorem two_pow_add_two_le_factorial {k : Nat} (hk : 8 ≤ k) :
    2 ^ (k + 2) ≤ Nat.factorial k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ, Nat.factorial_succ]
      calc 2 ^ (m + 2) * 2 ≤ Nat.factorial m * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 * Nat.factorial m := Nat.mul_comm _ _
        _ ≤ (m + 1) * Nat.factorial m := Nat.mul_le_mul_right _ (by omega)

private theorem two_pow_add_one_le_factorial_pred {k : Nat} (hk : 8 ≤ k) :
    2 ^ (k + 1) ≤ Nat.factorial (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by rfl,
        Nat.pow_succ, Nat.factorial_succ]
      calc 2 ^ (m + 1) * 2 ≤ Nat.factorial (m - 1) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 * Nat.factorial (m - 1) := Nat.mul_comm _ _
        _ ≤ ((m - 1) + 1) * Nat.factorial (m - 1) := Nat.mul_le_mul_right _ (by omega)

/-- **Pure-`Nat` Cross-Multiplied Union Bound (`Eq. (11)`, Generalized `[LAU12-E4]`):**
For **every** `k ≥ 4` (even and odd) with `e = 2 ^ (k / 2 - 1)`,
`2 * (2 ^ k * choose e k) + 4 * (2 ^ (k - 2) * choose e (k - 1)) < 2 ^ choose k 2`. -/
theorem lau12_eq11_nat_bound {k : Nat} (hk : 4 ≤ k) :
    let e := 2 ^ (k / 2 - 1)
    2 * (2 ^ k * Nat.choose e k) + 4 * (2 ^ (k - 2) * Nat.choose e (k - 1)) <
      2 ^ Nat.choose k 2 := by
  dsimp only; set e := 2 ^ (k / 2 - 1)
  by_cases hlt8 : k < 8
  · have he_lt : e < k - 1 := by
      have hcases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.choose_eq_zero_of_lt (by omega : e < k), Nat.choose_eq_zero_of_lt he_lt]
    simp [Nat.two_pow_pos]
  · have hk8 : 8 ≤ k := by omega
    have hch_ge : k * (k / 2 - 1) + 1 ≤ Nat.choose k 2 := by
      rw [Nat.choose_two_right]; set q := k / 2; have hq1 : 1 ≤ q := by omega
      have h2q1 : 1 ≤ 2 * q := by omega
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · rw [show k = 2 * q by omega, show 2 * q * (2 * q - 1) / 2 = q * (2 * q - 1) by
          rw [Nat.mul_assoc, Nat.mul_div_right _ (by decide)]]
        have : 2 * q * (q - 1) + 1 + (q - 1) = q * (2 * q - 1) := by zify [hq1, h2q1]; ring
        omega
      · rw [show k = 2 * q + 1 by omega, show (2 * q + 1) * (2 * q + 1 - 1) / 2 = (2 * q + 1) * q by
          rw [show 2 * q + 1 - 1 = 2 * q by omega, show (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) by ring,
            Nat.mul_div_right _ (by decide)]]
        have : (2 * q + 1) * (q - 1) + 1 + 2 * q = (2 * q + 1) * q := by zify [hq1]; ring
        omega
    have hmk : e ^ k ≤ 2 ^ (Nat.choose k 2 - 1) := by
      rw [show e ^ k = 2 ^ ((k / 2 - 1) * k) from (Nat.pow_mul 2 (k / 2 - 1) k).symm, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmk1 : e ^ (k - 1) ≤ 2 ^ (Nat.choose k 2 - 1) :=
      le_trans (Nat.pow_le_pow_right Nat.one_le_two_pow (Nat.sub_le k 1)) hmk
    have hterm1 : 2 * (2 * (2 ^ k * Nat.choose e k)) ≤ 2 ^ (Nat.choose k 2 - 1) := by
      rw [show 2 * (2 * (2 ^ k * Nat.choose e k)) = 2 ^ (k + 2) * Nat.choose e k by
        rw [Nat.pow_succ, Nat.pow_succ]; ring]
      exact le_trans (Nat.mul_le_mul_right _ (two_pow_add_two_le_factorial hk8))
        (le_trans (factorial_mul_choose_le_pow e k) hmk)
    have hterm2 : 2 * (4 * (2 ^ (k - 2) * Nat.choose e (k - 1))) ≤ 2 ^ (Nat.choose k 2 - 1) := by
      rw [show 2 * (4 * (2 ^ (k - 2) * Nat.choose e (k - 1))) = 2 ^ (k + 1) * Nat.choose e (k - 1) by
        rw [show k + 1 = (k - 2) + 3 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring]
      exact le_trans (Nat.mul_le_mul_right _ (two_pow_add_one_le_factorial_pred hk8))
        (le_trans (factorial_mul_choose_le_pow e (k - 1)) hmk1)
    have hhalf_pos : 0 < 2 ^ (Nat.choose k 2 - 1) := Nat.two_pow_pos _
    have hpow2 : 2 ^ Nat.choose k 2 = 2 * 2 ^ (Nat.choose k 2 - 1) := by
      conv_lhs => rw [show Nat.choose k 2 = (Nat.choose k 2 - 1) + 1 by omega, Nat.pow_succ]
      ring
    omega

/-- For `4 ≤ k ≤ 7`, both `K0 e k` and `K1 e k` are empty (`e = 2 ^ (k / 2 - 1) < k - 1`):
every `k`-subset of `Fin (2 * e)` is deterministically non-monochromatic. -/
theorem lau12_small_k_K0_K1_empty {k : Nat} (hk4 : 4 ≤ k) (hk7 : k ≤ 7) :
    let e := 2 ^ (k / 2 - 1)
    K0 e k = ∅ ∧ K1 e k = ∅ := by
  dsimp only; set e := 2 ^ (k / 2 - 1)
  have he_lt : e < k - 1 := by
    have hcases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  exact ⟨Finset.card_eq_zero.mp (by rw [card_K0_eq, Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]),
    Finset.card_eq_zero.mp (by rw [card_K1_eq e k (by omega), Nat.choose_eq_zero_of_lt he_lt, Nat.mul_zero])⟩

/-- **Diagonal-Flip-Resilient Ramsey Model Graph (`Claim 1` Witness):**
A non-diagonal coloring `ω` on `2 * 2 ^ (k / 2 - 1)` vertices where every `k`-subset contains
both a `true`-colored and a `false`-colored non-diagonal edge. -/
structure DiagFlipRamseyModel (k : Nat) where
  ω : FreeEdge (2 ^ (k / 2 - 1)) → Bool
  has_both_nonDiag :
    ∀ S : Finset (Fin (2 * 2 ^ (k / 2 - 1))), S.card = k →
      (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = true) ∧
      (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = false)

private theorem both_colors_of_not_bad {e : Nat} {ω : FreeEdge e → Bool}
    {S : Finset (Fin (2 * e))} (hnot : ω ∉ badSamples e S) :
    (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = true) ∧
    (∃ u ∈ S, ∃ v ∈ S, ∃ h : u.val / 2 < v.val / 2, nonDiagColor ω u v h = false) := by
  classical
  dsimp only [badSamples] at hnot
  have hnm : ¬ (IsNonDiagMono ω true S ∨ IsNonDiagMono ω false S) := fun hc =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  obtain ⟨hnt, hnf⟩ := not_or.mp hnm
  refine ⟨?_, ?_⟩
  · by_contra hnone; apply hnf; intro u hu v hv hlt
    cases hc : nonDiagColor ω u v hlt <;> [rfl; exact False.elim (hnone ⟨u, hu, v, hv, hlt, hc⟩)]
  · by_contra hnone; apply hnt; intro u hu v hv hlt
    cases hc : nonDiagColor ω u v hlt <;> [exact False.elim (hnone ⟨u, hu, v, hv, hlt, hc⟩); rfl]

/-- **Lauria Claim 1 (Existence of Diagonal-Flip-Resilient Ramsey Model Graphs, All `k ≥ 4`):**
For every `k ≥ 4` (even and odd), there exists a `DiagFlipRamseyModel k` on `2 ^ (k / 2)` vertices
proved purely by finite `Finset` counting (`0` measure theory). -/
theorem lau12_claim1_exists_model {k : Nat} (hk : 4 ≤ k) : Nonempty (DiagFlipRamseyModel k) := by
  classical
  set e := 2 ^ (k / 2 - 1)
  let Bad : Finset (FreeEdge e → Bool) :=
    (K0 e k).biUnion (badSamples e) ∪ (K1 e k).biUnion (badSamples e)
  have hbad_le : 2 ^ Nat.choose k 2 * Bad.card ≤
      (2 * (K0 e k).card + 4 * (K1 e k).card) * Fintype.card (FreeEdge e → Bool) := by
    have hsum0 : 2 ^ Nat.choose k 2 * ∑ S ∈ K0 e k, (badSamples e S).card ≤
        (K0 e k).card * (2 * Fintype.card (FreeEdge e → Bool)) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun S hS => card_badSamples_K0 hS) (by rw [Finset.sum_const, smul_eq_mul])
    have hsum1 : 2 ^ Nat.choose k 2 * ∑ S ∈ K1 e k, (badSamples e S).card ≤
        (K1 e k).card * (4 * Fintype.card (FreeEdge e → Bool)) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun S hS => card_badSamples_K1 (by omega) hS)
        (by rw [Finset.sum_const, smul_eq_mul])
    have hcard_bad : Bad.card ≤ (∑ S ∈ K0 e k, (badSamples e S).card) + (∑ S ∈ K1 e k, (badSamples e S).card) :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    calc 2 ^ Nat.choose k 2 * Bad.card
        ≤ 2 ^ Nat.choose k 2 * (∑ S ∈ K0 e k, (badSamples e S).card) +
          2 ^ Nat.choose k 2 * (∑ S ∈ K1 e k, (badSamples e S).card) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard_bad
      _ ≤ (K0 e k).card * (2 * Fintype.card (FreeEdge e → Bool)) +
          (K1 e k).card * (4 * Fintype.card (FreeEdge e → Bool)) := Nat.add_le_add hsum0 hsum1
      _ = (2 * (K0 e k).card + 4 * (K1 e k).card) * Fintype.card (FreeEdge e → Bool) := by ring
  have hlt_num : 2 * (K0 e k).card + 4 * (K1 e k).card < 2 ^ Nat.choose k 2 := by
    rw [card_K0_eq, card_K1_eq e k (by omega)]; exact lau12_eq11_nat_bound hk
  have hΩ_pos : 0 < Fintype.card (FreeEdge e → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]; exact Nat.two_pow_pos _
  have hcard_lt : Bad.card < (Finset.univ : Finset (FreeEdge e → Bool)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hlt_num hΩ_pos))
  have hdiff_pos : 0 < ((Finset.univ : Finset (FreeEdge e → Bool)) \ Bad).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]; omega
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hdiff_pos
  have hω_not : ω ∉ Bad := (Finset.mem_sdiff.mp hω).2
  refine ⟨⟨ω, fun S hScard => ?_⟩⟩
  rcases kSubset_trichotomy hScard with hdet | hK0 | hK1
  · exact hasSmallerBeforePair_both_colors hdet ω
  · exact both_colors_of_not_bad fun hc =>
      hω_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hK0, hc⟩))
  · exact both_colors_of_not_bad fun hc =>
      hω_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hK1, hc⟩))

/-- For any `H : DiagFlipRamseyModel k` and ANY diagonal coloring `d`, every `k`-subset `S`
contains both a `true`-edge and a `false`-edge under `diagCompleteEdge H.ω d`. -/
theorem diagFlipRamseyModel_both_edges {k : Nat} (H : DiagFlipRamseyModel k)
    (d : Fin (2 ^ (k / 2 - 1)) → Bool)
    {S : Finset (Fin (2 * 2 ^ (k / 2 - 1)))} (hScard : S.card = k) :
    (∃ u ∈ S, ∃ v ∈ S, u.val < v.val ∧ diagCompleteEdge H.ω d u v = true) ∧
    (∃ u ∈ S, ∃ v ∈ S, u.val < v.val ∧ diagCompleteEdge H.ω d u v = false) := by
  obtain ⟨⟨u₁, hu₁, v₁, hv₁, h₁, hc₁⟩, ⟨u₂, hu₂, v₂, hv₂, h₂, hc₂⟩⟩ := H.has_both_nonDiag S hScard
  exact ⟨⟨u₁, hu₁, v₁, hv₁, by omega, by rw [diagCompleteEdge_of_lt_pair H.ω d h₁, hc₁]⟩,
    ⟨u₂, hu₂, v₂, hv₂, by omega, by rw [diagCompleteEdge_of_lt_pair H.ω d h₂, hc₂]⟩⟩

end PNP.Lau12DiagonalFlipRamseyGraphCore
