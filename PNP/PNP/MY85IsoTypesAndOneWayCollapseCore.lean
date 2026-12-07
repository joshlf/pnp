/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MY85PolyIsoAndHonestRedCore
import Mathlib.Data.Fintype.Prod

/-!
# One-Way Function Collapse, `P = UP`, and Infinite `P`-Isomorphism Types Inside `P` (Mahaney–Young 1985)

This module formalizes the three flagship structural theorems of Stephen R. Mahaney and Paul Young,
*"Reductions among polynomial isomorphism types"*, *Theoretical Computer Science* **39**:207–224,
1985 (`doi:10.1016/0304-3975(85)90139-2`):

## Main Results

1. **Worst-Case One-Way Functions, `P = UP`, and `≤_{1-li}^p`-Degree Collapse (`Section 1`):**
   - `HasWorstCaseOneWayFn`: existence of a `1-1`, honest `FP` function that is not `P`-invertible.
   - **Mahaney–Young Equivalence (`my85_p_eq_up_iff_no_worst_case_owf`):**
     `(∀ L, InUP L → InP L) ↔ ¬ HasWorstCaseOneWayFn` (proven bidirectionally: forward via
     prefix-bit `UP` oracle queries and a bounded `InFP.boundedLoop` bit-by-bit inverter; reverse
     via the honest `1-1` witness-encoding function `f(pairWord x w) = if V(x,w) then true::x else false::(x,w)`).
   - **Unconditional `≤_{1-li}^p` Collapse Under `P = UP` (`my85_no_owf_collapses_1li_to_poly_iso`
     and `my85_iso_types_within_m_degree`):**
     When `¬ HasWorstCaseOneWayFn` (equivalently `P = UP`), every `1-1` honest (in particular every
     `≤_{1-li}^p`) reduction is automatically `P`-invertible, so any two `≤_{1-li}^p`-interreducible
     languages across any complexity class are `P`-isomorphic (`A ≅_p B`).
2. **Infinitely Many `P`-Isomorphism Types Inside the Single `≤_m^p`-Degree of `P` (`Section 2`):**
   - All nontrivial sets in `P` (`∃ w₁, A w₁ = true` and `∃ w₀, A w₀ = false`) form a single
     `≤_m^p`-degree (`nontrivial_inP_equivM`).
   - **Finite, Co-Finite, and Sparse-vs.-Dense Separation (`my85_p_has_infinitely_many_iso_types`):**
     Every finite set of exact cardinality `k` forms its own `P`-isomorphism type, every co-finite
     set of exact co-cardinality `k` forms its own type, and even among infinite/co-infinite `P`-sets,
     sparse tally sets cannot be `P`-isomorphic to dense `P`-paddable sets such as `evenLenLang`.
   - **Exponential-Gap Infinite/Co-Infinite Chain (`my85_exp_sparse_p_sets_infinitely_many_iso_types`):**
     Using an explicit iterated-exponential-tower predicate `towerSet i` (`InP`, infinite,
     co-infinite, and sparse), we prove `∀ i j, i ≠ j → ¬ IsPolyIso (towerSet i) (towerSet j)`
     by polynomial-vs.-tower census separation, showing that the single `≤_m^p`-degree of `P` splits
     into infinitely many pairwise non-`P`-isomorphic infinite/co-infinite `P`-isomorphism types!
3. **Partial Order on `P`-Isomorphism Types Inside an `m`-Degree (`Section 3`):**
   - `IsoType`: quotient of `Lang` by `IsPolyIso`.
   - `isoTypeLe`: well-defined preorder induced by `≤_{1-inv}^p` (and `≤_{1-li-inv}^p`) on `IsoType`
     inside any fixed `≤_m^p`-degree (`my85_m_degree_iso_partial_order`), with every `P`-paddable
     set serving as the **unique maximum `P`-isomorphism type** in its `≤_m^p`-degree
     (`my85_paddable_unique_maximum_iso_type`, `my85_iso_type_max_characterization`).
-/

set_option autoImplicit false

namespace PNP.MY85IsoTypesAndOneWayCollapseCore

open PNP.MY85PolyIsoAndHonestRedCore

/-! ## Section 1: Worst-Case One-Way Functions, `P = UP`, and `≤_{1-li}^p` Collapse -/

/-- A function `f : Word → Word` is a worst-case one-way function if it is `FP`-computable,
one-to-one, polynomially honest, and not `P`-invertible. -/
def IsWorstCaseOneWayFn (f : Word → Word) : Prop :=
  InFP f ∧ Function.Injective f ∧ IsHonest f ∧ ¬ IsPolyInvertible f

/-- Existence of a worst-case one-way function. -/
def HasWorstCaseOneWayFn : Prop := ∃ f : Word → Word, IsWorstCaseOneWayFn f

/-- `P = UP` predicate in the concrete `WordProg` model. -/
def PEqualsUP : Prop := ∀ L : Lang, InUP L → InP L

/-- Prefix-membership language for a `1-1` honest function `f`: `prefixLang f c k (pairWord y p)`
holds iff there exists `x` with `|x| ≤ polyBound c k |y|`, `f x = y`, and `p` a prefix of `x`. -/
noncomputable def prefixLang (f : Word → Word) (c k : Nat) : Lang := fun z =>
  let y := fstWord z
  let p := sndWord z
  haveI : Decidable (∃ x : Word, x.length ≤ polyBound c k y.length ∧ f x = y ∧
      p.length ≤ x.length ∧ x.take p.length = p) :=
    Classical.propDecidable _
  decide (∃ x : Word, x.length ≤ polyBound c k y.length ∧ f x = y ∧
    p.length ≤ x.length ∧ x.take p.length = p)

/-- For any `1-1` function `f ∈ FP` and polynomial bound `c, k`, its prefix-membership language
`prefixLang f c k` lies in `UP`. -/
theorem prefixLang_inUP {f : Word → Word} (hf : InFP f) (hinj : Function.Injective f)
    (c k : Nat) : InUP (prefixLang f c k) := by
  let V : Lang := fun z =>
    let y := fstWord (fstWord z)
    let p := sndWord (fstWord z)
    let x := sndWord z
    decide (x.length ≤ polyBound c k y.length) &&
      (f x == y) &&
      decide (p.length ≤ x.length) &&
      (x.take p.length == p)
  have hV_P : InP V := by
    have hy := InFP.fst (InFP.fst InFP.id)
    have hp := InFP.snd (InFP.fst InFP.id)
    have hx := InFP.snd InFP.id
    have h1 : InP (fun z => decide ((sndWord z).length ≤ polyBound c k (fstWord (fstWord z)).length)) :=
      (InFP.lenLe hx ((InFP.polyLen c k).comp hy)).congr fun z => by
        simp [List.length_replicate]
    have h2 : InP (fun z => f (sndWord z) == fstWord (fstWord z)) :=
      InFP.eqWord (hf.comp hx) hy
    have h3 : InP (fun z => decide ((sndWord (fstWord z)).length ≤ (sndWord z).length)) :=
      InFP.lenLe hp hx
    have h4 : InP (fun z => (sndWord z).take (sndWord (fstWord z)).length == sndWord (fstWord z)) :=
      InFP.eqWord (InFP.takeLen hx hp) hp
    exact ((h1.and h2).and h3).and h4
  refine ⟨V, c, k, hV_P, ?_, ?_⟩
  · intro z
    let y := fstWord z
    let p := sndWord z
    have hy_le : y.length ≤ z.length := fstWord_length_le z
    have hpoly_le : polyBound c k y.length ≤ polyBound c k z.length := polyBound_mono hy_le
    simp only [prefixLang, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hlen, hfx, hpl, htake⟩
      refine ⟨x, le_trans hlen hpoly_le, ?_⟩
      simp [V, hlen, hfx, hpl, htake]
    · rintro ⟨x, _, hV⟩
      simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hV
      exact ⟨x, hV.1.1.1, hV.1.1.2, hV.1.2, hV.2⟩
  · intro z w₁ w₂ _ _ hV₁ hV₂
    simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hV₁ hV₂
    exact hinj (hV₁.1.1.2.trans hV₂.1.1.2.symm)

/-- Single bit-extension step of the prefix-search inverter for `f` given a decider `P_pref`
for `prefixLang f c k`. -/
def invertStep (P_pref : Lang) (z : Word) : Word :=
  let y := fstWord z
  let acc := sndWord z
  if P_pref (pairWord y (acc ++ [false])) then acc ++ [false]
  else if P_pref (pairWord y (acc ++ [true])) then acc ++ [true]
  else acc

/-- Prefix-search invariant: if `f x = y` and `x.length ≤ polyBound c k y.length`, then after `t`
steps of `invertStep (prefixLang f c k)` starting from `[]`, the accumulator equals `x.take t`. -/
private theorem iterN_invertStep_eq_take {f : Word → Word} (hinj : Function.Injective f)
    {c k : Nat} {x y : Word} (hfx : f x = y) (hlen : x.length ≤ polyBound c k y.length) :
    ∀ t : Nat, iterN t (fun acc => invertStep (prefixLang f c k) (pairWord y acc)) [] = x.take t := by
  have hpref_iff : ∀ p : Word,
      prefixLang f c k (pairWord y p) = true ↔ p.length ≤ x.length ∧ x.take p.length = p := by
    intro p
    simp only [prefixLang, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
    constructor
    · rintro ⟨x', _, hfx', hpl, htake⟩
      have heq : x' = x := hinj (hfx'.trans hfx.symm)
      subst heq
      exact ⟨hpl, htake⟩
    · rintro ⟨hpl, htake⟩
      exact ⟨x, hlen, hfx, hpl, htake⟩
  have hstep : ∀ t : Nat,
      invertStep (prefixLang f c k) (pairWord y (x.take t)) = x.take (t + 1) := by
    intro t
    unfold invertStep
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases ht : t < x.length
    · have htake_succ : x.take (t + 1) = x.take t ++ [x[t]] := List.take_succ_eq_append_getElem ht
      have hlen_t : (x.take t).length = t := List.length_take_of_le (Nat.le_of_lt ht)
      have hlen_ext : ∀ b : Bool, (x.take t ++ [b]).length = t + 1 := fun b => by
        simp [hlen_t]
      cases hb : x[t] with
      | false =>
          have htrue : prefixLang f c k (pairWord y (x.take t ++ [false])) = true := by
            rw [hpref_iff]
            refine ⟨by rw [hlen_ext]; omega, ?_⟩
            rw [hlen_ext, htake_succ, hb]
          simp [htrue, htake_succ, hb]
      | true =>
          have hfalse : prefixLang f c k (pairWord y (x.take t ++ [false])) = false := by
            apply Bool.eq_false_iff.mpr
            intro htr
            have ⟨_, htk⟩ := (hpref_iff _).mp htr
            rw [hlen_ext, htake_succ, hb] at htk
            have hlast := congrArg List.getLast? htk
            simp at hlast
          have htrue : prefixLang f c k (pairWord y (x.take t ++ [true])) = true := by
            rw [hpref_iff]
            refine ⟨by rw [hlen_ext]; omega, ?_⟩
            rw [hlen_ext, htake_succ, hb]
          simp [hfalse, htrue, htake_succ, hb]
    · have hge : x.length ≤ t := by omega
      have htake_eq : x.take t = x := List.take_of_length_le hge
      have htake_succ : x.take (t + 1) = x := List.take_of_length_le (by omega)
      have hf0 : prefixLang f c k (pairWord y (x ++ [false])) = false := by
        apply Bool.eq_false_iff.mpr
        intro htr
        have ⟨hpl, _⟩ := (hpref_iff _).mp htr
        simp at hpl
      have hf1 : prefixLang f c k (pairWord y (x ++ [true])) = false := by
        apply Bool.eq_false_iff.mpr
        intro htr
        have ⟨hpl, _⟩ := (hpref_iff _).mp htr
        simp at hpl
      simp [htake_eq, htake_succ, hf0, hf1]
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      have hlast : ∀ (m : Nat) (step : Word → Word) (a : Word),
          iterN (m + 1) step a = step (iterN m step a) := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ih' => intro step a; exact ih' step (step a)
      rw [hlast, ih, hstep t]

/-- Length invariant for `invertStep`: each step grows the accumulator by at most `1` bit. -/
private theorem iterN_invertStep_length_le (P_pref : Lang) (y : Word) :
    ∀ (t : Nat) (acc : Word),
      (iterN t (fun a => invertStep P_pref (pairWord y a)) acc).length ≤ acc.length + t := by
  intro t
  induction t with
  | zero => intro acc; simp [iterN]
  | succ t ih =>
      intro acc
      simp only [iterN]
      have h1 : (invertStep P_pref (pairWord y acc)).length ≤ acc.length + 1 := by
        unfold invertStep
        simp only [fstWord_pairWord, sndWord_pairWord]
        split_ifs <;> simp
      exact le_trans (ih _) (by omega)

/-- Forward direction of Mahaney–Young's `P = UP` equivalence: if `P = UP`, then every `1-1`
honest `FP` function is `P`-invertible. -/
theorem p_eq_up_implies_all_honest_11_invertible (hPUP : PEqualsUP)
    {f : Word → Word} (hf : InFP f) (hinj : Function.Injective f) (hhon : IsHonest f) :
    IsPolyInvertible f := by
  rcases hhon with ⟨c, k, hhon⟩
  have hprefP : InP (prefixLang f c k) := hPUP _ (prefixLang_inUP hf hinj c k)
  have hstepFP : InFP (invertStep (prefixLang f c k)) := by
    have hy := InFP.fst InFP.id
    have hacc := InFP.snd InFP.id
    have h0 := InFP.append hacc (InFP.const [false])
    have h1 := InFP.append hacc (InFP.const [true])
    have hc0 := hprefP.comp_fp (InFP.pair hy h0)
    have hc1 := hprefP.comp_fp (InFP.pair hy h1)
    exact (InFP.ite hc0 h0 (InFP.ite hc1 h1 hacc)).congr fun z => by
      unfold invertStep
      simp only [isTrueHead_singleton]
  let g : Word → Word := fun y =>
    iterN (List.replicate (polyBound c k y.length) true).length
      (fun acc => invertStep (prefixLang f c k) (pairWord y acc)) []
  have hgFP : InFP g :=
    InFP.boundedLoop (InFP.polyLen c k) (InFP.const []) hstepFP c k (fun y t ht => by
      simp only [List.length_replicate] at ht
      have hlen := iterN_invertStep_length_le (prefixLang f c k) y t []
      simp only [List.length_nil, Nat.zero_add] at hlen
      omega)
  refine ⟨g, hgFP, fun x => ?_⟩
  dsimp only [g]
  rw [List.length_replicate, iterN_invertStep_eq_take hinj rfl (hhon x)]
  exact List.take_of_length_le (hhon x)

/-- Reverse direction of Mahaney–Young's `P = UP` equivalence: if no worst-case one-way function
exists, then `P = UP`. -/
theorem no_worst_case_owf_implies_p_eq_up (hNoOWF : ¬ HasWorstCaseOneWayFn) : PEqualsUP := by
  intro L hL
  rcases hL with ⟨V, c, k, hV, hspec, huniq⟩
  let P : Word → Bool := fun z =>
    decide ((sndWord z).length ≤ polyBound c k (fstWord z).length) &&
      V (pairWord (fstWord z) (sndWord z)) &&
      (pairWord (fstWord z) (sndWord z) == z)
  let f : Word → Word := fun z => if P z then true :: fstWord z else false :: z
  have hfFP : InFP f := by
    have hx := InFP.fst InFP.id
    have hw := InFP.snd InFP.id
    have hlen : InP (fun z => decide ((sndWord z).length ≤ polyBound c k (fstWord z).length)) :=
      (InFP.lenLe hw ((InFP.polyLen c k).comp hx)).congr fun z => by
        simp [List.length_replicate]
    have hv : InP (fun z => V (pairWord (fstWord z) (sndWord z))) :=
      hV.comp_fp (InFP.pair hx hw)
    have hcan : InP (fun z => pairWord (fstWord z) (sndWord z) == z) :=
      InFP.eqWord (InFP.pair hx hw) InFP.id
    have hcond : InP P := (hlen.and hv).and hcan
    exact (InFP.ite hcond (InFP.consBit true hx) (InFP.consBit false InFP.id)).congr fun z => by
      simp only [f, isTrueHead_singleton]
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ heq
    cases h₁ : P z₁ <;> cases h₂ : P z₂
    · simp only [f, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at heq
      exact heq
    · simp only [f, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq
      exact False.elim heq.1
    · simp only [f, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq
      exact Bool.noConfusion heq.1
    · simp only [f, h₁, h₂, ↓reduceIte, List.cons.injEq, true_and] at heq
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₁ h₂
      have hw : sndWord z₁ = sndWord z₂ :=
        huniq (fstWord z₁) (sndWord z₁) (sndWord z₂) h₁.1.1 (heq ▸ h₂.1.1) h₁.1.2 (heq ▸ h₂.1.2)
      rw [← h₁.2, ← h₂.2, heq, hw]
  have hf_hon : IsHonest f := by
    refine ⟨c + 3, max k 1, fun z => ?_⟩
    cases h : P z with
    | false =>
        simp only [f, h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have h1 : z.length + 1 ≤ (z.length + 1 + 1) ^ max k 1 := by
          calc
            z.length + 1 ≤ z.length + 1 + 1 := Nat.le_succ _
            _ = (z.length + 1 + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (z.length + 1 + 1) ^ max k 1 :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
        have hpos : 1 ≤ (z.length + 1 + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [polyBound]
        nlinarith
    | true =>
        simp only [f, h, ↓reduceIte, List.length_cons]
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        have hz_eq : z = pairWord (fstWord z) (sndWord z) := h.2.symm
        have hz : z.length = 2 * (fstWord z).length + 1 + (sndWord z).length := by
          conv_lhs => rw [hz_eq]
          exact pairWord_length _ _
        have h1 : polyBound c k (fstWord z).length ≤
            polyBound c (max k 1) ((fstWord z).length + 1) := by
          calc
            polyBound c k (fstWord z).length
                ≤ polyBound c (max k 1) (fstWord z).length :=
                  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
            _ ≤ polyBound c (max k 1) ((fstWord z).length + 1) := polyBound_mono (Nat.le_succ _)
        have h2 : (fstWord z).length + 1 ≤ ((fstWord z).length + 1 + 1) ^ max k 1 := by
          calc
            (fstWord z).length + 1 ≤ (fstWord z).length + 1 + 1 := Nat.le_succ _
            _ = ((fstWord z).length + 1 + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ ((fstWord z).length + 1 + 1) ^ max k 1 :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
        have hpos : 1 ≤ ((fstWord z).length + 1 + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hw_le : (sndWord z).length ≤ polyBound c k (fstWord z).length := h.1.1
        simp only [polyBound] at h1 hw_le ⊢
        nlinarith
  have hf_inv : IsPolyInvertible f := by
    by_contra hnot
    exact hNoOWF ⟨f, hfFP, hf_inj, hf_hon, hnot⟩
  rcases hf_inv with ⟨g, hgFP, hgf⟩
  have hdec : InP (fun x => f (g (true :: x)) == true :: x) :=
    InFP.eqWord (hfFP.comp (hgFP.comp (InFP.consBit true InFP.id))) (InFP.consBit true InFP.id)
  refine hdec.congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, hspec x]
  constructor
  · intro heq
    cases hz : P (g (true :: x)) with
    | false =>
        simp only [f, hz, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq
        exact False.elim heq.1
    | true =>
        simp only [f, hz, ↓reduceIte, List.cons.injEq, true_and] at heq
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
        have hlen := hz.1.1
        have hval := hz.1.2
        rw [heq] at hlen hval
        exact ⟨sndWord (g (true :: x)), hlen, hval⟩
  · rintro ⟨w, hlen, hVw⟩
    have hf_pw : f (pairWord x w) = true :: x := by
      simp [f, P, hlen, hVw]
    have hg_tx : g (true :: x) = pairWord x w := by
      rw [← hf_pw, hgf]
    rw [hg_tx, hf_pw]

/-- **Flagship Theorem 1a (Mahaney–Young 1985 `P = UP` Characterization,
`my85_p_eq_up_iff_no_worst_case_owf`):**
`P = UP` if and only if no worst-case one-way function exists (equivalently, every `1-1` honest
`FP` function is `P`-invertible). -/
theorem my85_p_eq_up_iff_no_worst_case_owf :
    PEqualsUP ↔ ¬ HasWorstCaseOneWayFn :=
  ⟨fun hPUP ⟨_, hf, hinj, hhon, hnot⟩ =>
      hnot (p_eq_up_implies_all_honest_11_invertible hPUP hf hinj hhon),
   no_worst_case_owf_implies_p_eq_up⟩

/-- **Flagship Theorem 1b (Mahaney–Young 1985 `≤_{1-li}^p` Collapse Under `P = UP`,
`my85_no_owf_collapses_1li_to_poly_iso`):**
If no worst-case one-way function exists (equivalently `P = UP`), then every `≤_{1-li}^p` reduction
is automatically `≤_{1-li-inv}^p`, and hence any two `≤_{1-li}^p`-interreducible languages across
*any* complexity class are `P`-isomorphic (`A ≅_p B`). -/
theorem my85_no_owf_collapses_1li_to_poly_iso (hNoOWF : ¬ HasWorstCaseOneWayFn) :
    (∀ A B : Lang, IsLengthIncPolyRed A B → IsOneOneLenIncInvRed A B) ∧
    (∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B) := by
  have hPUP : PEqualsUP := no_worst_case_owf_implies_p_eq_up hNoOWF
  have hup : ∀ A B : Lang, IsLengthIncPolyRed A B → IsOneOneLenIncInvRed A B := by
    intro A B ⟨f, hf, hinj, hli, hred⟩
    exact ⟨f, hf, hli, p_eq_up_implies_all_honest_11_invertible hPUP hf hinj hli.honest, hred⟩
  exact ⟨hup, fun A B hAB hBA => my85_cantor_bernstein_poly_iso (hup A B hAB) (hup B A hBA)⟩

/-- Combined Flagship Theorem 1 (`my85_iso_types_within_m_degree`): packages the `P = UP ↔`
no-worst-case-OWF equivalence together with the unconditional collapse of `≤_{1-li}^p`-interreducible
pairs to `IsPolyIso` under `P = UP`. -/
theorem my85_iso_types_within_m_degree :
    (PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
    (PEqualsUP → ∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B) :=
  ⟨my85_p_eq_up_iff_no_worst_case_owf,
   fun hPUP => (my85_no_owf_collapses_1li_to_poly_iso
     (my85_p_eq_up_iff_no_worst_case_owf.mp hPUP)).2⟩

/-! ## Section 2: Infinitely Many `P`-Isomorphism Types Inside the Single `≤_m^p`-Degree of `P` -/

/-- A language is nontrivial if it accepts at least one word and rejects at least one word. -/
def IsNontrivial (A : Lang) : Prop :=
  (∃ w₁ : Word, A w₁ = true) ∧ (∃ w₀ : Word, A w₀ = false)

/-- All nontrivial languages in `P` belong to the same `≤_m^p`-degree. -/
theorem nontrivial_inP_equivM {A B : Lang} (hA : InP A) (hB : InP B)
    (hnA : IsNontrivial A) (hnB : IsNontrivial B) : EquivM A B := by
  have hred : ∀ {X Y : Lang}, InP X → IsNontrivial Y → PolyManyOneRed X Y := by
    intro X Y hX ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩
    refine ⟨fun x => if X x then y₁ else y₀, ?_, fun x => ?_⟩
    · exact (InFP.ite hX (InFP.const y₁) (InFP.const y₀)).congr fun x => by
        simp only [isTrueHead_singleton]
    · dsimp only
      cases X x <;> simp [hy₁, hy₀]
  exact ⟨hred hA hnB, hred hB hnA⟩

/-- A language is sparse if the number of accepted words of length `≤ m` grows at most
polynomially in `m`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c k : Nat, ∀ m : Nat, (wordsOfLenLE m).countP S ≤ polyBound c k m

/-- `P`-isomorphisms preserve polynomial sparsity. -/
theorem IsPolyIso.preserves_sparse {A B : Lang} (hIso : IsPolyIso A B) (hB : IsSparse B) :
    IsSparse A := by
  rcases hIso with ⟨f, g, hf, _, hgf, _, hred⟩
  rcases hf.length_bound with ⟨cf, kf, hlen_f⟩
  rcases hB with ⟨cb, kb, hcard_B⟩
  refine ⟨cb * (cf + 1) ^ kb, kb * kf, fun m => ?_⟩
  have hinj : Function.Injective f := fun x₁ x₂ h => by
    have := congrArg g h; rwa [hgf, hgf] at this
  have hcnt : (wordsOfLenLE m).countP A ≤ (wordsOfLenLE (polyBound cf kf m)).countP B :=
    countP_le_countP_of_inj
      (fun x hx hAx => ⟨le_trans (hlen_f x) (polyBound_mono hx), by rwa [← hred x]⟩)
      (fun _ _ _ _ _ _ hf => hinj hf)
  exact le_trans hcnt (le_trans (hcard_B (polyBound cf kf m)) (polyBound_comp_le cb kb cf kf m))

/-- Finite language accepting exactly the `k` all-`true` words of length `< k`. -/
def finCardLang (k : Nat) : Lang := fun w => w.all id && decide (w.length < k)

/-- Co-finite language rejecting exactly the `k` all-`true` words of length `< k`. -/
def coFinCardLang (k : Nat) : Lang := fun w => !(finCardLang k w)

/-- Every `finCardLang k` lies in `InP`. -/
theorem finCardLang_inP (k : Nat) : InP (finCardLang k) := by
  have hall : InP (fun w => w.all id) := InFP.unary .isAllTrue InFP.id
  have hlt : InP (fun w => decide (w.length < k)) :=
    (InFP.lenLt InFP.id (InFP.const (List.replicate k true))).congr fun w => by simp
  exact hall.and hlt

/-- Every `coFinCardLang k` lies in `InP`. -/
theorem coFinCardLang_inP (k : Nat) : InP (coFinCardLang k) := (finCardLang_inP k).not

/-- For every `k ≥ 1`, `finCardLang k` is nontrivial. -/
theorem finCardLang_nontrivial {k : Nat} (hk : 1 ≤ k) : IsNontrivial (finCardLang k) :=
  ⟨⟨[], by simp [finCardLang]; omega⟩, ⟨[false], by simp [finCardLang]⟩⟩

/-- For every `k ≥ 1`, `coFinCardLang k` is nontrivial. -/
theorem coFinCardLang_nontrivial {k : Nat} (hk : 1 ≤ k) : IsNontrivial (coFinCardLang k) :=
  ⟨⟨[false], by simp [coFinCardLang, finCardLang]⟩, ⟨[], by simp [coFinCardLang, finCardLang]; omega⟩⟩

/-- Exact census count of `finCardLang k` for `m ≥ k`: exactly `k` words. -/
theorem countP_finCardLang {k m : Nat} (hm : k ≤ m) :
    (wordsOfLenLE m).countP (finCardLang k) = k := by
  apply le_antisymm
  · refine countP_le_of_surj_fin (fun i : Fin k => List.replicate i.val true) (fun w _ hw => ?_)
    simp only [finCardLang, Bool.and_eq_true, List.all_eq_true, id_eq, decide_eq_true_eq] at hw
    refine ⟨⟨w.length, hw.2⟩, (List.eq_replicate_iff.mpr ⟨rfl, hw.1⟩).symm⟩
  · refine countP_ge_of_inj_fin (fun i : Fin k => List.replicate i.val true) (fun i => ?_) ?_
    · refine ⟨by simp; omega, ?_⟩
      simp [finCardLang, i.isLt]
    · intro i j h
      have hlen := congrArg List.length h
      simp only [List.length_replicate] at hlen
      exact Fin.ext hlen

/-- Distinct cardinalities `k₁ ≠ k₂` give non-`P`-isomorphic finite `P`-sets. -/
theorem finCardLang_not_polyIso {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) :
    ¬ IsPolyIso (finCardLang k₁) (finCardLang k₂) := by
  intro hIso
  rcases hIso with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  rcases hf.length_bound with ⟨cf, kf, hlen_f⟩
  rcases hg.length_bound with ⟨cg, kg, hlen_g⟩
  have h1 : k₁ ≤ k₂ := by
    let M := max k₂ (polyBound cf kf k₁)
    have hc1 := countP_finCardLang (k := k₁) (m := k₁) (le_refl _)
    have hc2 := countP_finCardLang (k := k₂) (m := M) (le_max_left _ _)
    rw [← hc1, ← hc2]
    refine countP_le_countP_of_inj
      (fun x hx hAx => ⟨le_trans (le_trans (hlen_f x) (polyBound_mono hx)) (le_max_right _ _),
        by rwa [← hred x]⟩)
      (fun x₁ x₂ _ _ _ _ h => by have := congrArg g h; rwa [hgf, hgf] at this)
  have h2 : k₂ ≤ k₁ := by
    let M := max k₁ (polyBound cg kg k₂)
    have hc2 := countP_finCardLang (k := k₂) (m := k₂) (le_refl _)
    have hc1 := countP_finCardLang (k := k₁) (m := M) (le_max_left _ _)
    rw [← hc2, ← hc1]
    refine countP_le_countP_of_inj
      (fun y hy hBy => ⟨le_trans (le_trans (hlen_g y) (polyBound_mono hy)) (le_max_right _ _),
        by have := hred (g y); rwa [hfg y, hBy] at this⟩)
      (fun y₁ y₂ _ _ _ _ h => by have := congrArg f h; rwa [hfg, hfg] at this)
  omega

/-- `IsPolyIso` commutes with complementation. -/
theorem IsPolyIso.compl {A B : Lang} (hIso : IsPolyIso A B) :
    IsPolyIso (fun x => !A x) (fun x => !B x) := by
  rcases hIso with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  exact ⟨f, g, hf, hg, hgf, hfg, fun x => congrArg (!·) (hred x)⟩

/-- Distinct co-cardinalities `k₁ ≠ k₂` give non-`P`-isomorphic co-finite `P`-sets. -/
theorem coFinCardLang_not_polyIso {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) :
    ¬ IsPolyIso (coFinCardLang k₁) (coFinCardLang k₂) := by
  intro hIso
  apply finCardLang_not_polyIso hne
  have hc := IsPolyIso.compl hIso
  rcases hc with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  exact ⟨f, g, hf, hg, hgf, hfg, fun x => by simpa [coFinCardLang] using hred x⟩

/-- Sparse tally language `1^*`: accepts all words consisting solely of `true` bits. -/
def tallyLang : Lang := fun w => w.all id

/-- `tallyLang` is in `InP`. -/
theorem tallyLang_inP : InP tallyLang := InFP.unary .isAllTrue InFP.id

/-- `tallyLang` is sparse (exact census `m + 1` at length `≤ m`). -/
theorem tallyLang_sparse : IsSparse tallyLang := by
  refine ⟨1, 1, fun m => ?_⟩
  simp only [polyBound, Nat.one_mul, Nat.pow_one]
  refine countP_le_of_surj_fin (fun i : Fin (m + 1) => List.replicate i.val true) (fun w hlen hw => ?_)
  simp only [tallyLang, List.all_eq_true, id_eq] at hw
  exact ⟨⟨w.length, Nat.lt_succ_of_le hlen⟩, (List.eq_replicate_iff.mpr ⟨rfl, hw⟩).symm⟩

/-- `tallyLang` is infinite and co-infinite. -/
theorem tallyLang_infinite_coinfinite :
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ tallyLang w = true) ∧
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ tallyLang w = false) :=
  ⟨fun n => ⟨List.replicate n true, by simp, by simp [tallyLang]⟩,
   fun n => ⟨false :: List.replicate n true, by simp, by simp [tallyLang]⟩⟩

/-- Dense `P`-paddable language in `P`: the cylinder `cyl isTrueHead` accepting words whose decoded
first projection starts with `true`. -/
def densePaddableP : Lang := cyl isTrueHead

/-- `densePaddableP` lies in `InP`. -/
theorem densePaddableP_inP : InP densePaddableP := by
  have hhead : InFP (fun w => evalUnaryOp .headBit (fstWord w)) :=
    InFP.unary .headBit (InFP.fst InFP.id)
  exact (InFP.ite hhead (InFP.const [true]) (InFP.const [false])).congr fun w => by
    dsimp only [densePaddableP, cyl, evalUnaryOp]
    cases fstWord w with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-- `densePaddableP` is `P`-paddable. -/
theorem densePaddableP_paddable : IsPaddable densePaddableP := cyl_paddable isTrueHead

/-- `densePaddableP` is infinite and co-infinite. -/
theorem densePaddableP_infinite_coinfinite :
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ densePaddableP w = true) ∧
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ densePaddableP w = false) :=
  ⟨fun n => ⟨pairWord [true] (List.replicate n false), by simp, by simp [densePaddableP, cyl]⟩,
   fun n => ⟨pairWord [false] (List.replicate n false), by simp, by simp [densePaddableP, cyl]⟩⟩

/-- Eventual exponential-beats-polynomial dominance: for all `c k a b`, there exists `m₀` such
that `polyBound c k (a * m + b) < 2 ^ m` for every `m ≥ m₀`. -/
theorem exists_forall_two_pow_gt_polyBound (c k a b : Nat) :
    ∃ m₀ : Nat, ∀ m ≥ m₀, polyBound c k (a * m + b) < 2 ^ m := by
  have hsq : ∀ s : Nat, 4 ≤ s → s * s ≤ 2 ^ s := by
    intro s
    induction s with
    | zero => intro h; omega
    | succ s ih =>
        intro h
        by_cases hs : 4 ≤ s
        · have h1 := ih hs
          have h2 : 2 * s + 1 ≤ s * s := by nlinarith
          rw [Nat.pow_succ]; nlinarith
        · have hs3 : s = 3 := by omega
          subst hs3; decide
  have hmul : ∀ d : Nat, ∃ r₀ : Nat, ∀ r ≥ r₀, d * r + d ≤ 2 ^ r := by
    intro d
    refine ⟨max 4 (2 * d + 2), fun r hr => ?_⟩
    have h1 := hsq r (le_trans (le_max_left _ _) hr)
    have h2 : 2 * d + 2 ≤ r := le_trans (le_max_right _ _) hr
    nlinarith
  let D := (a + b + 1) * (k + 2) + (b + 1)
  rcases hmul D with ⟨r₀, hr₀⟩
  refine ⟨max ((r₀ + 1) * (k + 2)) ((c + 2) * (k + 2)), fun m hm => ?_⟩
  let r := m / (k + 2)
  have hr : r₀ ≤ r := by
    have h1 : r₀ + 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans (le_max_left _ _) hm)
    omega
  have hm_le : m ≤ (r + 1) * (k + 2) := by
    have hdiv := Nat.div_add_mod m (k + 2)
    have hmod : m % (k + 2) < k + 2 := Nat.mod_lt m (by omega)
    have : (k + 2) * r + m % (k + 2) = m := hdiv
    nlinarith
  have h1 : a * m + b + 1 ≤ 2 ^ r := by
    have ham : a * m ≤ a * ((r + 1) * (k + 2)) := Nat.mul_le_mul_left a hm_le
    have hDr : a * ((r + 1) * (k + 2)) + (b + 1) ≤ D * r + D := by
      dsimp only [D]
      have hring : ((a + b + 1) * (k + 2) + (b + 1)) * r + ((a + b + 1) * (k + 2) + (b + 1)) =
          a * ((r + 1) * (k + 2)) + (b + 1) +
            ((b + 1) * (k + 2) * r + (b + 1) * r + (b + 1) * (k + 2)) := by ring
      rw [hring]
      omega
    exact le_trans (by omega) (le_trans hDr (hr₀ r hr))
  have hc_lt : c < 2 ^ r := by
    have hdiv : c + 2 ≤ r :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans (le_max_right _ _) hm)
    have := Nat.lt_two_pow_self (n := r)
    omega
  have hpow : (a * m + b + 1) ^ k ≤ 2 ^ (k * r) := by
    calc
      (a * m + b + 1) ^ k ≤ (2 ^ r) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ (r * k) := (Nat.pow_mul 2 r k).symm
      _ = 2 ^ (k * r) := by rw [Nat.mul_comm]
  have hexp : (k + 1) * r ≤ m := by
    have hdiv : (k + 2) * r ≤ m := Nat.mul_div_le m (k + 2)
    have hle : (k + 1) * r ≤ (k + 2) * r := Nat.mul_le_mul_right r (by omega)
    omega
  calc
    polyBound c k (a * m + b) = c * (a * m + b + 1) ^ k := rfl
    _ < 2 ^ r * 2 ^ (k * r) := by
        have hpos : 0 < 2 ^ (k * r) := Nat.two_pow_pos _
        have hmul1 : c * (a * m + b + 1) ^ k ≤ c * 2 ^ (k * r) := Nat.mul_le_mul_left c hpow
        have hmul2 : c * 2 ^ (k * r) < 2 ^ r * 2 ^ (k * r) :=
          Nat.mul_lt_mul_of_pos_right hc_lt hpos
        omega
    _ = 2 ^ ((k + 1) * r) := by rw [← Nat.pow_add]; congr 1; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hexp

/-- Elementary exponential-beats-polynomial helper: for all `c k a b`, there exists `m` with
`polyBound c k (a * m + b) < 2 ^ m`. -/
theorem exists_two_pow_gt_polyBound (c k a b : Nat) :
    ∃ m : Nat, polyBound c k (a * m + b) < 2 ^ m := by
  rcases exists_forall_two_pow_gt_polyBound c k a b with ⟨m₀, hm₀⟩
  exact ⟨m₀, hm₀ m₀ (le_refl _)⟩

/-- `densePaddableP` is NOT sparse (`countP ≥ 2^m` at length `≤ m + 3`). -/
theorem densePaddableP_not_sparse : ¬ IsSparse densePaddableP := by
  rintro ⟨c, k, hsp⟩
  rcases exists_two_pow_gt_polyBound c k 1 3 with ⟨m, hm⟩
  have hge : 2 ^ m ≤ (wordsOfLenLE (m + 3)).countP densePaddableP := by
    have hlen_w : (wordsOfLen m).length = 2 ^ m := wordsOfLen_length m
    let g : Fin (2 ^ m) → Word := fun i =>
      pairWord [true] ((wordsOfLen m)[i.val]'(by omega))
    refine countP_ge_of_inj_fin g (fun i => ?_) ?_
    · have hw_len : ((wordsOfLen m)[i.val]'(by omega)).length = m :=
        (mem_wordsOfLen_iff m _).mp (List.getElem_mem _)
      refine ⟨by simp only [g, pairWord_length, List.length_singleton, hw_len]; omega,
        by simp [g, densePaddableP, cyl]⟩
    · intro i j hij
      have hp := (pairWord_injective hij).2
      have hnd := wordsOfLen_nodup m
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hp)
  have hle := hsp (m + 3)
  simp only [Nat.one_mul] at hm
  omega

/-- Sparse `tallyLang` is NOT `P`-isomorphic to dense `P`-paddable `densePaddableP`, even though
both are infinite, co-infinite, and belong to `P` (hence share the same `≤_m^p`-degree). -/
theorem tallyLang_not_polyIso_densePaddableP : ¬ IsPolyIso tallyLang densePaddableP :=
  fun hIso => densePaddableP_not_sparse (IsPolyIso.preserves_sparse hIso.symm tallyLang_sparse)

/-- **Flagship Theorem 2a (`my85_p_has_infinitely_many_iso_types`):**
All nontrivial sets in `P` form a single `≤_m^p`-degree, yet `P` contains infinitely many distinct
`P`-isomorphism types: every finite cardinality `k`, every co-finite co-cardinality `k`, and even
infinite/co-infinite sparse (`tallyLang`) versus dense `P`-paddable (`densePaddableP`) sets. -/
theorem my85_p_has_infinitely_many_iso_types :
    (∀ A B : Lang, InP A → InP B → IsNontrivial A → IsNontrivial B → EquivM A B) ∧
    (∀ k₁ k₂ : Nat, k₁ ≠ k₂ →
      InP (finCardLang k₁) ∧ InP (finCardLang k₂) ∧ ¬ IsPolyIso (finCardLang k₁) (finCardLang k₂)) ∧
    (∀ k₁ k₂ : Nat, k₁ ≠ k₂ →
      InP (coFinCardLang k₁) ∧ InP (coFinCardLang k₂) ∧ ¬ IsPolyIso (coFinCardLang k₁) (coFinCardLang k₂)) ∧
    (InP tallyLang ∧ InP densePaddableP ∧ EquivM tallyLang densePaddableP ∧
      ¬ IsPolyIso tallyLang densePaddableP) :=
  ⟨fun _ _ hA hB hnA hnB => nontrivial_inP_equivM hA hB hnA hnB,
   fun k₁ k₂ hne => ⟨finCardLang_inP k₁, finCardLang_inP k₂, finCardLang_not_polyIso hne⟩,
   fun k₁ k₂ hne => ⟨coFinCardLang_inP k₁, coFinCardLang_inP k₂, coFinCardLang_not_polyIso hne⟩,
   ⟨tallyLang_inP, densePaddableP_inP,
    nontrivial_inP_equivM tallyLang_inP densePaddableP_inP
      ⟨⟨[], by simp [tallyLang]⟩, ⟨[false], by simp [tallyLang]⟩⟩
      ⟨⟨pairWord [true] [], by simp [densePaddableP, cyl]⟩,
       ⟨pairWord [false] [], by simp [densePaddableP, cyl]⟩⟩,
    tallyLang_not_polyIso_densePaddableP⟩⟩

/-! ### Exponential-Gap Infinite/Co-Infinite `P`-Sets (`towerSet i`) -/

/-- `2`-tower function `tower 0 = 2`, `tower (k + 1) = 2 ^ (tower k)`. -/
def tower : Nat → Nat
  | 0 => 2
  | k + 1 => 2 ^ tower k

/-- `tower` is strictly positive and strictly increasing (`k + 2 ≤ tower k`). -/
theorem tower_ge (k : Nat) : k + 2 ≤ tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
      simp only [tower]
      have h := Nat.lt_two_pow_self (n := tower k)
      omega

/-- `tower` is strictly monotone (`tower k < tower (k + 1)`). -/
theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) := by
  simp only [tower]
  exact Nat.lt_two_pow_self

/-- `tower` is strictly increasing in its index. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

/-- Exact `2`-tower membership check on binary length `n` via `WordProg`-friendly repeated
power-of-two halving: `isTowerAux fuel n` checks whether `n = tower k` for some `k ≤ fuel`. -/
def isTowerLen (n : Nat) : Bool :=
  -- Iterated bit-length reduction: `n = 2^m` iff `isPow2Bits (natToBits n)` and `m = (natToBits n).length - 1`
  let rec go : Nat → Nat → Bool
    | 0, m => m == 2
    | fuel + 1, m =>
        if m == 2 then true
        else if isPow2Bits (natToBits m) then go fuel ((natToBits m).length - 1)
        else false
  go n n

/-- Exact bit-length of `natToBits (2 ^ m)` is `m + 1`. -/
theorem natToBits_two_pow_length (m : Nat) : (natToBits (2 ^ m)).length = m + 1 := by
  rw [natToBits_two_pow]
  simp

/-- Helper: `isTowerLen.go fuel m = true` iff `∃ k ≤ fuel, m = tower k`. -/
private theorem isTowerLen_go_iff :
    ∀ (fuel m : Nat), isTowerLen.go fuel m = true ↔ ∃ k ≤ fuel, m = tower k := by
  intro fuel
  induction fuel with
  | zero =>
      intro m
      simp only [isTowerLen.go, beq_iff_eq]
      constructor
      · intro hm; exact ⟨0, le_refl 0, hm⟩
      · rintro ⟨k, hk, hm⟩
        obtain rfl : k = 0 := by omega
        exact hm
  | succ fuel ih =>
      intro m
      unfold isTowerLen.go
      by_cases hm2 : m = 2
      · subst hm2
        simp only [beq_self_eq_true, ↓reduceIte, true_iff]
        exact ⟨0, Nat.zero_le _, rfl⟩
      · have hbeq : (m == 2) = false := beq_false_of_ne hm2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : isPow2Bits (natToBits m) = true
        · simp only [hp, ↓reduceIte, ih]
          obtain ⟨r, hr⟩ := (isPow2Bits_natToBits_iff m).mp hp
          rw [hr, natToBits_two_pow_length, Nat.add_sub_cancel]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩
          · rintro ⟨k, hk, heq⟩
            cases k with
            | zero => exact absurd (hr.trans heq) hm2
            | succ k =>
                have hr_eq : r = tower k := Nat.pow_right_injective (by decide : 1 < 2) heq
                exact ⟨k, Nat.le_of_succ_le_succ hk, hr_eq⟩
        · have hpF : isPow2Bits (natToBits m) = false := Bool.eq_false_iff.mpr hp
          simp only [hpF, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨k, _, rfl⟩
          cases k with
          | zero => exact hm2 rfl
          | succ k =>
              exact hp ((isPow2Bits_natToBits_iff (2 ^ tower k)).mpr ⟨tower k, rfl⟩)

/-- `isTowerLen n = true` iff `n` is a `2`-tower number `tower k`. -/
theorem isTowerLen_iff (n : Nat) : isTowerLen n = true ↔ ∃ k : Nat, n = tower k := by
  unfold isTowerLen
  rw [isTowerLen_go_iff]
  constructor
  · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    have := tower_ge k
    exact ⟨k, by omega, rfl⟩

/-- Single unary-length halving step implementing `isTowerLen` inside `InFP.boundedLoop`:
accumulator is a word `u` whose length `m = u.length` is reduced to `log₂ m` whenever `m = 2^r`
and `m ≠ 2`, stopping at `[true, true]` (length `2`, accept) or `[]` (length `0`, reject). -/
def towerStep (u : Word) : Word :=
  if u.length == 2 then u
  else if isPow2Bits (natToBits u.length) then (natToBits u.length).tail
  else []

/-- Exact `towerStep` characterization: iterating `towerStep` `t` times reaches length `2` iff
`u.length = tower k` for some `k ≤ t`. -/
private theorem iterN_towerStep_eq_two_iff :
    ∀ (t : Nat) (u : Word),
      (iterN t towerStep u).length = 2 ↔ ∃ k ≤ t, u.length = tower k := by
  intro t
  induction t with
  | zero =>
      intro u
      simp only [iterN]
      constructor
      · intro h; exact ⟨0, le_refl 0, h⟩
      · rintro ⟨k, hk, h⟩
        have hk0 : k = 0 := by omega
        subst hk0; exact h
  | succ t ih =>
      intro u
      simp only [iterN]
      by_cases h2 : u.length = 2
      · have hst : towerStep u = u := by simp [towerStep, h2]
        rw [hst, ih u]
        constructor
        · rintro _; exact ⟨0, Nat.zero_le _, h2⟩
        · intro _; exact ⟨0, Nat.zero_le _, h2⟩
      · have h2F : (u.length == 2) = false := beq_false_of_ne h2
        by_cases hp : isPow2Bits (natToBits u.length) = true
        · have hst : towerStep u = (natToBits u.length).tail := by
            simp [towerStep, h2F, hp]
          rw [hst, ih]
          obtain ⟨r, hr⟩ := (isPow2Bits_natToBits_iff u.length).mp hp
          have htail_len : (natToBits u.length).tail.length = r := by
            rw [hr, natToBits_two_pow]
            cases r with
            | zero => simp
            | succ r => simp [List.replicate_succ]
          rw [htail_len]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨k + 1, Nat.succ_le_succ hk, hr⟩
          · rintro ⟨k, hk, heq⟩
            cases k with
            | zero => exact absurd heq h2
            | succ k =>
                have hr_eq : r = tower k :=
                  Nat.pow_right_injective (by decide : 1 < 2) (hr.symm.trans heq)
                exact ⟨k, Nat.le_of_succ_le_succ hk, hr_eq⟩
        · have hpF : isPow2Bits (natToBits u.length) = false := Bool.eq_false_iff.mpr hp
          have hst : towerStep u = [] := by simp [towerStep, h2F, hpF]
          rw [hst, ih, List.length_nil]
          constructor
          · rintro ⟨k, _, h0⟩
            have := tower_ge k; omega
          · rintro ⟨k, _, heq⟩
            cases k with
            | zero => exact absurd heq h2
            | succ k =>
                exact absurd ((isPow2Bits_natToBits_iff u.length).mpr ⟨tower k, heq⟩) hp

/-- `towerStep` never increases word length. -/
private theorem towerStep_length_le (u : Word) : (towerStep u).length ≤ u.length := by
  unfold towerStep
  by_cases h2 : u.length = 2
  · simp [h2]
  · have h2F : (u.length == 2) = false := beq_false_of_ne h2
    simp only [h2F, Bool.false_eq_true, ↓reduceIte]
    split
    · have h1 := natToBits_length_le u.length
      simp only [List.length_tail]; omega
    · simp

/-- `isTowerLen x.length` is decidable in `InP`. -/
theorem isTowerLen_inP : InP (fun x : Word => isTowerLen x.length) := by
  have hstepFP : InFP (fun z => towerStep (sndWord z)) := by
    have hu := InFP.snd InFP.id
    have hEq2 : InP (fun z => decide ((sndWord z).length = 2)) :=
      (InP.and (InFP.lenLe hu (InFP.const [true, true]))
        (InFP.lenLe (InFP.const [true, true]) hu)).congr fun z => by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
          omega
    have hPow2 := InFP.unary .isPow2Bits (InFP.unary .lenBits hu)
    have hTail := InFP.tail (InFP.unary .lenBits hu)
    exact (InFP.ite hEq2 hu (InFP.ite hPow2 hTail (InFP.const []))).congr fun z => by
      unfold towerStep
      dsimp only [evalUnaryOp]
      by_cases h2 : (sndWord z).length = 2
      · simp [h2]
      · have h2F : ((sndWord z).length == 2) = false := beq_false_of_ne h2
        simp only [h2, h2F, decide_false, isTrueHead_singleton, Bool.false_eq_true, ↓reduceIte]
  have hloop := InFP.boundedLoop InFP.id InFP.id hstepFP 1 1 (fun x t _ => by
    have heq : iterN t (fun acc => towerStep (sndWord (pairWord x acc))) x = iterN t towerStep x := by
      suffices ∀ (t : Nat) (acc : Word),
          iterN t (fun a => towerStep (sndWord (pairWord x a))) acc = iterN t towerStep acc from this t x
      intro t; induction t with
      | zero => intro acc; rfl
      | succ t _ => intro acc; simp only [iterN, sndWord_pairWord]
    rw [heq]
    have hlen : ∀ (t : Nat) (u : Word), (iterN t towerStep u).length ≤ u.length := by
      intro t; induction t with
      | zero => intro u; exact le_refl _
      | succ t ih => intro u; simp only [iterN]; exact le_trans (ih _) (towerStep_length_le u)
    have := hlen t x
    simp only [polyBound, Nat.one_mul, Nat.pow_one]; omega)
  have hcheck : InP (fun x =>
      decide ((iterN x.length (fun acc => towerStep (sndWord (pairWord x acc))) x).length = 2)) :=
    (InP.and (InFP.lenLe hloop (InFP.const [true, true]))
      (InFP.lenLe (InFP.const [true, true]) hloop)).congr fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
        omega
  refine hcheck.congr fun x => ?_
  have heq : iterN x.length (fun acc => towerStep (sndWord (pairWord x acc))) x =
      iterN x.length towerStep x := by
    suffices ∀ (t : Nat) (acc : Word),
        iterN t (fun a => towerStep (sndWord (pairWord x a))) acc = iterN t towerStep acc from this x.length x
    intro t; induction t with
    | zero => intro acc; rfl
    | succ t _ => intro acc; simp only [iterN, sndWord_pairWord]
  rw [heq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, iterN_towerStep_eq_two_iff, isTowerLen_iff]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have := tower_ge k
    exact ⟨k, by omega, hk⟩

/-- `i`-th exponential-gap infinite/co-infinite `P`-set (`towerSet i`): accepts every binary word
`w` whose length is a `2`-tower number `tower k` and whose suffix `w.drop i` consists solely of
`true` bits. At each tower level `tower r ≥ i`, `towerSet i` contains exactly `2 ^ i` words, so
distinct indices `i ≠ j` yield strictly incompatible polynomial-window census counts. -/
def towerSet (i : Nat) : Lang := fun w => isTowerLen w.length && (w.drop i).all id

/-- Every `towerSet i` lies in `InP`. -/
theorem towerSet_inP (i : Nat) : InP (towerSet i) := by
  have hdrop : InP (fun w : Word => (w.drop i).all id) :=
    (InFP.unary .isAllTrue (InFP.dropLen InFP.id (InFP.const (List.replicate i true)))).congr fun w => by
      simp [evalUnaryOp]
  exact isTowerLen_inP.and hdrop

/-- Every `towerSet i` is infinite and co-infinite (and hence nontrivial). -/
theorem towerSet_infinite_coinfinite (i : Nat) :
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ towerSet i w = true) ∧
    (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ towerSet i w = false) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine ⟨List.replicate (tower n) true, ?_, ?_⟩
    · have := tower_ge n; simp only [List.length_replicate]; omega
    · simp only [towerSet, List.length_replicate, Bool.and_eq_true]
      refine ⟨(isTowerLen_iff _).mpr ⟨n, rfl⟩, ?_⟩
      simp [List.drop_replicate]
  · refine ⟨List.replicate (tower (n + 1) + 1) false, ?_, ?_⟩
    · have := tower_ge (n + 1); simp only [List.length_replicate]; omega
    · simp only [towerSet, List.length_replicate, Bool.and_eq_false_iff]
      left
      apply Bool.eq_false_iff.mpr
      intro htr
      obtain ⟨r, hr⟩ := (isTowerLen_iff _).mp htr
      by_cases hle : r ≤ n + 1
      · have := tower_strictMono.monotone hle; omega
      · have hge : n + 2 ≤ r := by omega
        have h1 : tower (n + 2) ≤ tower r := tower_strictMono.monotone hge
        have h2 : tower (n + 1) + 1 < tower (n + 2) := by
          have hg : 4 ≤ tower (n + 1) := by
            have := tower_ge (n + 1)
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              _ ≤ 2 ^ tower n := Nat.pow_le_pow_right (by decide) (tower_ge n)
              _ = tower (n + 1) := rfl
          have hlt := two_pow_gt_succ_self (tower (n + 1)) hg
          exact hlt
        omega
where
  two_pow_gt_succ_self : ∀ m : Nat, 4 ≤ m → m + 1 < 2 ^ m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
        intro h
        by_cases hm : 4 ≤ m
        · have := ih hm; rw [Nat.pow_succ]; omega
        · have : m = 3 := by omega
          subst this; decide

/-- Every `towerSet i` is nontrivial. -/
theorem towerSet_nontrivial (i : Nat) : IsNontrivial (towerSet i) := by
  rcases towerSet_infinite_coinfinite i with ⟨hinf, hcoinf⟩
  rcases hinf 0 with ⟨w₁, _, hw₁⟩
  rcases hcoinf 0 with ⟨w₀, _, hw₀⟩
  exact ⟨⟨w₁, hw₁⟩, ⟨w₀, hw₀⟩⟩

/-- Every `towerSet i` is sparse (`≤ (m + 1) * 2 ^ i`). -/
theorem towerSet_sparse (i : Nat) : IsSparse (towerSet i) := by
  refine ⟨2 ^ i, 1, fun m => ?_⟩
  simp only [polyBound, Nat.pow_one]
  -- Map `(r, u)` with `r ≤ m`, `u ∈ wordsOfLen (min i r)` via `Fin (m + 1) × Fin (2 ^ i)`
  have hcard : ∀ r ≤ m, (wordsOfLen r).countP (towerSet i) ≤ 2 ^ i := by
    intro r _
    rw [List.countP_eq_length_filter]
    have hnd := (wordsOfLen_nodup r).filter (towerSet i)
    rw [← List.toFinset_card_of_nodup hnd]
    -- Map `w` injectively into `Fin (2 ^ i)` via `bitsToNat (w.take i)`.
    have hfin : ((wordsOfLen r).filter (towerSet i)).toFinset.card ≤
        (Finset.univ : Finset (Fin (2 ^ i))).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => ⟨bitsToNat (w.take i), lt_of_lt_of_le (bitsToNat_lt_two_pow _)
          (Nat.pow_le_pow_right (by decide) (by simp))⟩)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁.length = r ∧ towerSet i w₁ = true := by
        simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] using hw₁
      have hw₂' : w₂.length = r ∧ towerSet i w₂ = true := by
        simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] using hw₂
      have hlen_eq : (w₁.take i).length = (w₂.take i).length := by
        simp [List.length_take, hw₁'.1, hw₂'.1]
      have hbn : bitsToNat (w₁.take i) = bitsToNat (w₂.take i) := congrArg Fin.val heq
      have htake_eq : w₁.take i = w₂.take i := by
        apply lexIndex_injective
        simp [lexIndex, hlen_eq, hbn]
      have hd₁ : (w₁.drop i).all id = true := (Bool.and_eq_true _ _).mp hw₁'.2 |>.2
      have hd₂ : (w₂.drop i).all id = true := (Bool.and_eq_true _ _).mp hw₂'.2 |>.2
      have hdrop_eq : w₁.drop i = w₂.drop i := by
        rw [List.eq_replicate_iff.mpr ⟨rfl, List.all_eq_true.mp hd₁⟩,
            List.eq_replicate_iff.mpr ⟨rfl, List.all_eq_true.mp hd₂⟩]
        simp [hw₁'.1, hw₂'.1]
      rw [← List.take_append_drop i w₁, ← List.take_append_drop i w₂, htake_eq, hdrop_eq]
    simpa using hfin
  induction m with
  | zero =>
      simpa [wordsOfLenLE] using hcard 0 (le_refl 0)
  | succ m ih =>
      simp only [wordsOfLenLE, List.countP_append]
      have h1 := ih (fun r hr => hcard r (Nat.le_succ_of_le hr))
      have h2 := hcard (m + 1) (le_refl _)
      rw [Nat.mul_succ]
      omega

/-- Exact upper census bound for `towerSet i` up to any `M < tower (k + 1)`:
`(wordsOfLenLE M).countP (towerSet i) ≤ (k + 1) * 2 ^ i`. -/
private theorem countP_towerSet_le {i k M : Nat} (hM : M < tower (k + 1)) :
    (wordsOfLenLE M).countP (towerSet i) ≤ (k + 1) * 2 ^ i := by
  -- Every word `w` in `towerSet i` with `w.length ≤ M < tower (k + 1)` has `w.length = tower r` for
  -- some `r < k + 1`, and is uniquely determined by `(r, bitsToNat (w.take i)) ∈ Fin (k + 1) × Fin (2 ^ i)`.
  rw [countP_wordsOfLenLE_eq_card]
  have hcard : ((wordsOfLenLE M).filter (towerSet i)).toFinset.card ≤
      (Finset.univ : Finset (Fin (k + 1) × Fin (2 ^ i))).card := by
    let encode : Word → Fin (k + 1) × Fin (2 ^ i) := fun w =>
      let r := if h : ∃ r < k + 1, w.length = tower r then Classical.choose h else 0
      let hr : r < k + 1 := by
        dsimp only [r]
        split
        · exact (Classical.choose_spec ‹∃ r < k + 1, w.length = tower r›).1
        · exact Nat.succ_pos k
      (⟨r, hr⟩, ⟨bitsToNat (w.take i), lt_of_lt_of_le (bitsToNat_lt_two_pow _)
        (Nat.pow_le_pow_right (by decide) (by simp))⟩)
    refine Finset.card_le_card_of_injOn encode
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : w₁.length ≤ M ∧ towerSet i w₁ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hw₁
    have hw₂' : w₂.length ≤ M ∧ towerSet i w₂ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hw₂
    have hex₁ : ∃ r < k + 1, w₁.length = tower r := by
      obtain ⟨r, hr⟩ := (isTowerLen_iff _).mp ((Bool.and_eq_true _ _).mp hw₁'.2).1
      refine ⟨r, ?_, hr⟩
      by_contra hge
      have := tower_strictMono.monotone (show k + 1 ≤ r by omega)
      omega
    have hex₂ : ∃ r < k + 1, w₂.length = tower r := by
      obtain ⟨r, hr⟩ := (isTowerLen_iff _).mp ((Bool.and_eq_true _ _).mp hw₂'.2).1
      refine ⟨r, ?_, hr⟩
      by_contra hge
      have := tower_strictMono.monotone (show k + 1 ≤ r by omega)
      omega
    have hpair := Prod.mk.inj heq
    have hr_eq : Classical.choose hex₁ = Classical.choose hex₂ := by
      have hval := congrArg Fin.val hpair.1
      simpa [encode, hex₁, hex₂] using hval
    have hlen_eq : w₁.length = w₂.length := by
      rw [(Classical.choose_spec hex₁).2, (Classical.choose_spec hex₂).2, hr_eq]
    have hbn : bitsToNat (w₁.take i) = bitsToNat (w₂.take i) := by
      have hval := congrArg Fin.val hpair.2
      simpa [encode] using hval
    have htake_eq : w₁.take i = w₂.take i := by
      apply lexIndex_injective
      simp [lexIndex, List.length_take, hlen_eq, hbn]
    have hd₁ : (w₁.drop i).all id = true := ((Bool.and_eq_true _ _).mp hw₁'.2).2
    have hd₂ : (w₂.drop i).all id = true := ((Bool.and_eq_true _ _).mp hw₂'.2).2
    have hdrop_eq : w₁.drop i = w₂.drop i := by
      rw [List.eq_replicate_iff.mpr ⟨rfl, List.all_eq_true.mp hd₁⟩,
          List.eq_replicate_iff.mpr ⟨rfl, List.all_eq_true.mp hd₂⟩]
      simp [hlen_eq]
    rw [← List.take_append_drop i w₁, ← List.take_append_drop i w₂, htake_eq, hdrop_eq]
  simpa using hcard

/-- Exact lower census bound for `towerSet j` at `tower k` (when `j ≤ k`):
`(k + 1 - j) * 2 ^ j ≤ (wordsOfLenLE (tower k)).countP (towerSet j)`. -/
private theorem countP_towerSet_ge {j k : Nat} (hjk : j ≤ k) :
    (k + 1 - j) * 2 ^ j ≤ (wordsOfLenLE (tower k)).countP (towerSet j) := by
  rw [countP_wordsOfLenLE_eq_card]
  have hlen_w : (wordsOfLen j).length = 2 ^ j := wordsOfLen_length j
  let g : Fin (k + 1 - j) × Fin (2 ^ j) → Word := fun p =>
    let r := j + p.1.val
    let u := (wordsOfLen j)[p.2.val]'(by omega)
    u ++ List.replicate (tower r - j) true
  have hcard : (Finset.univ : Finset (Fin (k + 1 - j) × Fin (2 ^ j))).card ≤
      ((wordsOfLenLE (tower k)).filter (towerSet j)).toFinset.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro p _
      have hr_le : j + p.1.val ≤ k := by omega
      have htower_ge : j ≤ tower (j + p.1.val) := by have := tower_ge (j + p.1.val); omega
      have hu_len : ((wordsOfLen j)[p.2.val]'(by omega)).length = j :=
        (mem_wordsOfLen_iff j _).mp (List.getElem_mem _)
      have hglen : (g p).length = tower (j + p.1.val) := by
        simp only [g, List.length_append, hu_len, List.length_replicate]; omega
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff]
      refine ⟨hglen ▸ tower_strictMono.monotone hr_le, ?_⟩
      simp only [towerSet, hglen, Bool.and_eq_true]
      refine ⟨(isTowerLen_iff _).mpr ⟨j + p.1.val, rfl⟩, ?_⟩
      simp [g, hu_len]
    · intro p₁ _ p₂ _ heq
      have h1_ge : j ≤ tower (j + p₁.1.val) := by have := tower_ge (j + p₁.1.val); omega
      have h2_ge : j ≤ tower (j + p₂.1.val) := by have := tower_ge (j + p₂.1.val); omega
      have hu1_len : ((wordsOfLen j)[p₁.2.val]'(by omega)).length = j :=
        (mem_wordsOfLen_iff j _).mp (List.getElem_mem _)
      have hu2_len : ((wordsOfLen j)[p₂.2.val]'(by omega)).length = j :=
        (mem_wordsOfLen_iff j _).mp (List.getElem_mem _)
      have hlen_eq : tower (j + p₁.1.val) = tower (j + p₂.1.val) := by
        have hl := congrArg List.length heq
        simp only [g, List.length_append, hu1_len, hu2_len, List.length_replicate] at hl
        omega
      have hp1 : p₁.1 = p₂.1 := Fin.ext (by have := tower_strictMono.injective hlen_eq; omega)
      have htake := congrArg (List.take j) heq
      have htake' : (wordsOfLen j)[p₁.2.val]'(by omega) = (wordsOfLen j)[p₂.2.val]'(by omega) := by
        simpa [g, hu1_len, hu2_len] using htake
      have hp2 : p₁.2 = p₂.2 := Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup j)).mp htake')
      exact Prod.ext hp1 hp2
  simpa using hcard

/-- For `i < j`, `towerSet j` does not even `1-1` polynomial-time reduce to `towerSet i`! -/
theorem towerSet_not_oneOne_of_lt {i j : Nat} (hlt : i < j) :
    ¬ IsOneOnePolyRed (towerSet j) (towerSet i) := by
  rintro ⟨f, hf, hinj, hred⟩
  rcases hf.length_bound with ⟨cf, kf, hlen_f⟩
  rcases exists_forall_two_pow_gt_polyBound cf kf 1 0 with ⟨m₁, hm₁⟩
  let K := max m₁ (2 * j + 1)
  have hK_j : j ≤ K := by omega
  have hK_m1 : m₁ ≤ tower K := by
    have := tower_ge K
    have : m₁ ≤ K := le_max_left _ _
    omega
  have hpoly_lt : polyBound cf kf (tower K) < tower (K + 1) := by
    simpa [tower] using hm₁ (tower K) hK_m1
  have hge := countP_towerSet_ge (j := j) (k := K) hK_j
  have hle := countP_towerSet_le (i := i) (k := K) (M := polyBound cf kf (tower K)) hpoly_lt
  have hcnt : (wordsOfLenLE (tower K)).countP (towerSet j) ≤
      (wordsOfLenLE (polyBound cf kf (tower K))).countP (towerSet i) :=
    countP_le_countP_of_inj
      (fun x hx hxj => ⟨le_trans (hlen_f x) (polyBound_mono hx), by rwa [← hred x]⟩)
      (fun _ _ _ _ _ _ hf => hinj hf)
  have h2pow : 2 * 2 ^ i ≤ 2 ^ j := by
    have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
    rw [Nat.pow_succ] at this
    omega
  have hstrict : (K + 1) * 2 ^ i < (K + 1 - j) * 2 ^ j := by
    have hK_ge : 2 * j + 1 ≤ K := le_max_right _ _
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have h1 : (K + 1) * 2 ^ i < (K + 1 - j) * (2 * 2 ^ i) := by
      have : K + 1 < (K + 1 - j) * 2 := by omega
      calc
        (K + 1) * 2 ^ i < ((K + 1 - j) * 2) * 2 ^ i := Nat.mul_lt_mul_of_pos_right this hpos
        _ = (K + 1 - j) * (2 * 2 ^ i) := by ring
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2pow)
  omega

/-- **Flagship Theorem 2b (Mahaney–Young 1985 Exponential-Gap Infinite/Co-Infinite `P`-Sets,
`my85_exp_sparse_p_sets_infinitely_many_iso_types`):**
The family `{towerSet i | i ∈ ℕ}` consists of infinite, co-infinite, sparse languages in `P`
(all pairwise `≤_m^p`-equivalent inside the single `≤_m^p`-degree of `P`) that are pairwise
non-`P`-isomorphic (`∀ i ≠ j, ¬ IsPolyIso (towerSet i) (towerSet j)`). -/
theorem my85_exp_sparse_p_sets_infinitely_many_iso_types :
    (∀ i : Nat, InP (towerSet i) ∧ IsSparse (towerSet i) ∧
      (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ towerSet i w = true) ∧
      (∀ n : Nat, ∃ w : Word, n ≤ w.length ∧ towerSet i w = false)) ∧
    (∀ i j : Nat, EquivM (towerSet i) (towerSet j)) ∧
    (∀ i j : Nat, i ≠ j → ¬ IsPolyIso (towerSet i) (towerSet j)) := by
  refine ⟨fun i => ⟨towerSet_inP i, towerSet_sparse i, (towerSet_infinite_coinfinite i).1,
      (towerSet_infinite_coinfinite i).2⟩,
    fun i j => nontrivial_inP_equivM (towerSet_inP i) (towerSet_inP j)
      (towerSet_nontrivial i) (towerSet_nontrivial j),
    fun i j hne hIso => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact towerSet_not_oneOne_of_lt hlt hIso.symm.to_polyInvRed.1.to_oneOne
  · exact towerSet_not_oneOne_of_lt hgt hIso.to_polyInvRed.1.to_oneOne

/-! ## Section 3: The Mahaney–Young Partial Order on `P`-Isomorphism Types Inside an `m`-Degree -/

/-- Setoid on languages given by polynomial-time isomorphism `IsPolyIso`. -/
def polyIsoSetoid : Setoid Lang where
  r := IsPolyIso
  iseqv := isPolyIso_equivalence

/-- The type of polynomial-time isomorphism types (`Lang / ≅_p`). -/
abbrev IsoType := Quotient polyIsoSetoid

/-- Canonical projection sending a language `A` to its `P`-isomorphism type `[A]_p`. -/
def isoTypeOf (A : Lang) : IsoType := Quotient.mk polyIsoSetoid A

/-- Two languages have the same `IsoType` iff they are `P`-isomorphic. -/
theorem isoTypeOf_eq_iff {A B : Lang} : isoTypeOf A = isoTypeOf B ↔ IsPolyIso A B :=
  Quotient.eq (r := polyIsoSetoid)

/-- Well-defined `≤_{1-inv}^p` preorder lifted to `P`-isomorphism types (`IsoType`). -/
def isoTypeLe : IsoType → IsoType → Prop :=
  Quotient.lift₂ IsPolyInvertibleRed (fun _ _ _ _ h₁ h₂ => propext
    ⟨fun h => (h₁.symm.to_polyInvRed.1.trans h).trans h₂.to_polyInvRed.1,
     fun h => (h₁.to_polyInvRed.1.trans h).trans h₂.symm.to_polyInvRed.1⟩)

/-- Unfolding equation for `isoTypeLe` on representatives. -/
@[simp] theorem isoTypeLe_mk (A B : Lang) :
    isoTypeLe (isoTypeOf A) (isoTypeOf B) ↔ IsPolyInvertibleRed A B := Iff.rfl

/-- Well-defined `≤_m^p`-degree equivalence lifted to `IsoType`. -/
def isoTypeSameMDegree : IsoType → IsoType → Prop :=
  Quotient.lift₂ EquivM (fun _ _ _ _ h₁ h₂ => propext
    ⟨fun h => equivM_equivalence.trans (equivM_equivalence.trans h₁.symm.to_equivM h) h₂.to_equivM,
     fun h => equivM_equivalence.trans (equivM_equivalence.trans h₁.to_equivM h) h₂.symm.to_equivM⟩)

/-- Unfolding equation for `isoTypeSameMDegree` on representatives. -/
@[simp] theorem isoTypeSameMDegree_mk (A B : Lang) :
    isoTypeSameMDegree (isoTypeOf A) (isoTypeOf B) ↔ EquivM A B := Iff.rfl

/-- Well-defined `P`-paddability predicate lifted to `IsoType`. -/
def isoTypePaddable : IsoType → Prop :=
  Quotient.lift IsPaddable (fun _ _ h => propext ⟨fun hA => h.symm.preserves_paddable hA,
    fun hB => h.preserves_paddable hB⟩)

/-- Unfolding equation for `isoTypePaddable` on representatives. -/
@[simp] theorem isoTypePaddable_mk (A : Lang) :
    isoTypePaddable (isoTypeOf A) ↔ IsPaddable A := Iff.rfl

/-- **Flagship Theorem 3a (`my85_m_degree_iso_partial_order`):**
`isoTypeLe` (induced by `≤_{1-inv}^p`) is a reflexive, transitive order on `P`-isomorphism types,
every `≤_m^p`-degree contains a `P`-paddable isomorphism type (`isoTypeOf (cyl A)`), and inside
any fixed `≤_m^p`-degree the `P`-paddable isomorphism type is the **unique maximum** under
`isoTypeLe` (and every language `B` in the degree embeds into every `P`-paddable `A` in that
degree via `≤_{1-li-inv}^p`). -/
theorem my85_m_degree_iso_partial_order :
    (∀ τ : IsoType, isoTypeLe τ τ) ∧
    (∀ τ₁ τ₂ τ₃ : IsoType, isoTypeLe τ₁ τ₂ → isoTypeLe τ₂ τ₃ → isoTypeLe τ₁ τ₃) ∧
    (∀ A : Lang, ∃ τmax : IsoType,
      isoTypeSameMDegree (isoTypeOf A) τmax ∧
      isoTypePaddable τmax ∧
      (∀ τ : IsoType, isoTypeSameMDegree (isoTypeOf A) τ → isoTypeLe τ τmax) ∧
      (∀ τ : IsoType, isoTypeSameMDegree (isoTypeOf A) τ → isoTypePaddable τ → τ = τmax)) := by
  refine ⟨fun τ => Quotient.inductionOn τ IsPolyInvertibleRed.refl,
    fun τ₁ τ₂ τ₃ => Quotient.inductionOn₃ τ₁ τ₂ τ₃ (fun _ _ _ h₁ h₂ => h₁.trans h₂),
    fun A => ?_⟩
  refine ⟨isoTypeOf (cyl A), cyl_equivM A, cyl_paddable A, ?_, ?_⟩
  · intro τ hsame
    refine Quotient.inductionOn τ (fun B hEq => ?_) hsame
    have hBA : PolyManyOneRed B (cyl A) := hEq.2.trans (cyl_equivM A).1
    exact (my85_paddable_upgrade_manyOne (cyl_paddable A) hBA).to_polyInv
  · intro τ hsame hpad
    refine Quotient.inductionOn τ (fun B hEq hBpad => ?_) hsame hpad
    have hEqBC : EquivM B (cyl A) := equivM_equivalence.trans (equivM_equivalence.symm hEq) (cyl_equivM A)
    exact isoTypeOf_eq_iff.mpr ((my85_paddable_equivalences hBpad).2 (cyl A) (cyl_paddable A) hEqBC)

/-- **Flagship Theorem 3b (`my85_paddable_unique_maximum_iso_type`):**
For any `P`-paddable language `A`:
1. Every language `B` in the `≤_m^p`-degree of `A` embeds into `A` via a `1-1`, strictly
   length-increasing, `P`-invertible reduction `B ≤_{1-li-inv}^p A` (and hence `isoTypeOf B ≤ isoTypeOf A`);
2. Any other `P`-paddable language `B` in the same `≤_m^p`-degree has the exact same `P`-isomorphism
   type (`isoTypeOf B = isoTypeOf A`). -/
theorem my85_paddable_unique_maximum_iso_type {A : Lang} (hA : IsPaddable A) :
    (∀ B : Lang, EquivM B A → IsOneOneLenIncInvRed B A ∧ isoTypeLe (isoTypeOf B) (isoTypeOf A)) ∧
    (∀ B : Lang, EquivM B A → IsPaddable B → isoTypeOf B = isoTypeOf A) :=
  ⟨fun _ hEq =>
      let hred := my85_paddable_upgrade_manyOne hA hEq.1
      ⟨hred, hred.to_polyInv⟩,
   fun _ hEq hB => isoTypeOf_eq_iff.mpr
      ((my85_paddable_equivalences hB).2 A hA hEq)⟩

/-- **Flagship Theorem 3c (`my85_infinite_iso_types_in_p_degree`):**
Inside the single `≤_m^p`-degree of nontrivial sets in `P`, `densePaddableP` is the unique
maximum `P`-isomorphism type, while `{towerSet i | i ∈ ℕ}` forms an infinite family of strictly
sub-maximal (`¬ IsPaddable`, pairwise non-`P`-isomorphic) infinite/co-infinite `P`-isomorphism types
strictly below `isoTypeOf densePaddableP` in `isoTypeLe`. -/
theorem my85_infinite_iso_types_in_p_degree :
    (∀ i : Nat,
      isoTypeSameMDegree (isoTypeOf (towerSet i)) (isoTypeOf densePaddableP) ∧
      isoTypeLe (isoTypeOf (towerSet i)) (isoTypeOf densePaddableP) ∧
      isoTypeOf (towerSet i) ≠ isoTypeOf densePaddableP) ∧
    (∀ i j : Nat, i ≠ j → isoTypeOf (towerSet i) ≠ isoTypeOf (towerSet j)) := by
  refine ⟨fun i => ?_, fun i j hne heq =>
      my85_exp_sparse_p_sets_infinitely_many_iso_types.2.2 i j hne (isoTypeOf_eq_iff.mp heq)⟩
  have hEq : EquivM (towerSet i) densePaddableP :=
    nontrivial_inP_equivM (towerSet_inP i) densePaddableP_inP (towerSet_nontrivial i)
      ⟨⟨pairWord [true] [], by simp [densePaddableP, cyl]⟩,
       ⟨pairWord [false] [], by simp [densePaddableP, cyl]⟩⟩
  refine ⟨hEq, (my85_paddable_unique_maximum_iso_type densePaddableP_paddable).1 _ hEq |>.2, ?_⟩
  intro heq
  have hIso := isoTypeOf_eq_iff.mp heq
  exact densePaddableP_not_sparse (IsPolyIso.preserves_sparse hIso.symm (towerSet_sparse i))

end PNP.MY85IsoTypesAndOneWayCollapseCore
