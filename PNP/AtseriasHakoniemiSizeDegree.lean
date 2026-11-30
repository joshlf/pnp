/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SumOfSquaresCoreAndDuality
import PNP.ABSRWGeneratorLowerBounds

/-!
# Atserias–Hakoniemi Sum-of-Squares & Sherali–Adams Size–Degree Trade-Off

This module mechanizes the Atserias–Hakoniemi (*SICOMP* 2021) size–degree trade-off for static
Sum-of-Squares (`SoSProof`) and static Sherali–Adams (`SAProof`):

1. **Multilinear Function Equivalence & Partial Restrictions (`restrictQMLPoly`):**
   - Proves `qmlPoly_equiv_of_evalQ_eq` (Boolean hypercube uniqueness: agreeing on all `{0, 1}^n`
     assignments implies `QMLPoly.Equiv`).
   - Defines single-variable and list-based partial restrictions `restrictVar`, `derivVar`, and
     `restrictQMLPoly ρ p`, proving linearity, multiplicativity, idempotence, degree bounds,
     and compatibility with `SoSPseudoExpectation` (`SoSPseudoExpectation.eval_restrictVar_eq`).

2. **Atserias–Hakoniemi `SoS` Size–Degree Trade-Off (`sos_degree_to_monomial_size_lb`):**
   - Proves the `Nat` binomial-doubling step `(a + b)^r ≥ 2 * a^r` whenever `r * b ≥ a`.
   - Iteratively hits the most frequent variable among heavy monomials (`deg > k`) in `π : SoSProof`:
     whenever `E[1 - x_v] > 0`, conditions `E` on `x_v = 0` (losing `2` degrees and shrinking
     heavy monomials by `1 - (k + 1) / n`); whenever `E[1 - x_v] = 0`, sets `x_v = 1` with
     **zero** degree loss via `sosPseudo_zero_idem_annihilates`.
   - Deduces `2 ^ (((D - 2 * k - 2) / 2) / ((n + k) / (k + 1))) ≤ π.monomialSize` (and hence
     `≤ π.size`), plus the clean quadratic bound `sos_degree_to_monomial_size_lb_quad`.

3. **Direct Sherali–Adams `SAProof` Size–Degree Trade-Off (`sa_degree_to_size_lb`):**
   - Proves zero-loss/unit-degree conditioning on `SAPseudoExpectation` and derives the direct
     trade-off `2 ^ (((d - k - 1) / ((2 * n + k) / (k + 1)))) ≤ π.termCount ≤ π.size`.

## References

- Albert Atserias and Tuomas Hakoniemi (2021), *Size-degree trade-offs for sums-of-squares and
  Positivstellensatz proofs*, SIAM J. Comput. 50(2), 708–739 (earlier version in *CCC* 2019).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasHakoniemiSizeDegree

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize (dedupLits mem_dedupLits nodup_dedupLits negLit)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier hiding Word

/-! ## Section 1: Hypercube Uniqueness & Partial Restrictions (`restrictQMLPoly`) -/

private theorem mem_erase_iff_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (a x : α) : x ∈ xs.erase a ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      dsimp only [List.erase]
      by_cases hya : y = a
      · subst hya
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
        exact ⟨fun hx => ⟨Or.inr hx, fun hxy => hy (hxy ▸ hx)⟩,
          fun ⟨hor, hne⟩ => hor.elim (fun h => absurd h hne) id⟩
      · have hbeq : (y == a) = false := beq_eq_false_iff_ne.mpr hya
        simp only [hbeq, List.mem_cons, ih hys]
        exact ⟨fun h => h.elim (fun heq => by subst heq; exact ⟨Or.inl rfl, hya⟩)
          (fun ⟨hx, hne⟩ => ⟨Or.inr hx, hne⟩),
          fun ⟨h, hne⟩ => h.elim Or.inl (fun hx => Or.inr ⟨hx, hne⟩)⟩

private theorem monomial_eval_eq_true_iff {n : Nat} (m : Monomial n) (a : Assignment n) :
    m.eval a = true ↔ ∀ v ∈ m.vars, a v = true :=
  List.all_eq_true

private theorem nodup_sublist_eq_of_subset_le {n : Nat} {xs ys : List (Fin n)}
    (hxnd : xs.Nodup) (_hynd : ys.Nodup) (hsub : ∀ v ∈ xs, v ∈ ys) (hlen : ys.length ≤ xs.length) :
    ∀ v : Fin n, v ∈ xs ↔ v ∈ ys := by
  classical
  have hcard : ∀ (u v : List (Fin n)), u.Nodup → (∀ x ∈ u, x ∈ v) → u.length ≤ v.length := by
    intro u
    induction u with
    | nil => intro _ _ _; simp
    | cons a rest ih =>
        intro v hund hsubv
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hund
        have hav : a ∈ v := hsubv a List.mem_cons_self
        have hlenv : (v.erase a).length + 1 = v.length := by
          have := List.length_erase_of_mem hav
          have hpos : 0 < v.length := List.length_pos_of_mem hav
          omega
        have hsub' : ∀ x ∈ rest, x ∈ v.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun hxa => ha (by rw [← hxa]; exact hx))).mpr
            (hsubv x (List.mem_cons_of_mem _ hx))
        have ih' := ih (v.erase a) hrest hsub'
        simp only [List.length_cons]
        omega
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨v, hv⟩
  have hvmem : v ∈ ys ∧ v ∉ xs := by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hsub v h1) h2
    · exact ⟨h2, h1⟩
  have hsub' : ∀ x ∈ xs, x ∈ ys.erase v := fun x hx =>
    (List.mem_erase_of_ne (fun hxv => hvmem.2 (by rw [← hxv]; exact hx))).mpr (hsub x hx)
  have hle' := hcard xs (ys.erase v) hxnd hsub'
  have herase : (ys.erase v).length + 1 = ys.length := by
    have := List.length_erase_of_mem hvmem.1
    have hpos : 0 < ys.length := List.length_pos_of_mem hvmem.1
    omega
  omega

/-- Two multilinear polynomials agreeing on all `{0, 1}^n` Boolean assignments are equivalent
(`QMLPoly.Equiv`). -/
theorem qmlPoly_equiv_of_evalQ_eq {n : Nat} {p q : QMLPoly n}
    (h : ∀ a : Assignment n, p.evalQ a = q.evalQ a) : p.Equiv q := by
  let r := p.sub q
  have hr0 : ∀ a : Assignment n, r.evalQ a = 0 := fun a => by
    simp only [r, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, h a]
    ring
  suffices hz : ∀ k : Nat, ∀ m : Monomial n, m.deg = k → r.coeff m = 0 by
    intro m
    have hm := hz m.deg m rfl
    simp only [r, QMLPoly.coeff_sub] at hm
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro m hdeg
      let a_m : Assignment n := fun v => decide (v ∈ m.vars)
      let S := uniqueMonos (r.terms.map Prod.fst)
      have hSnd : S.Nodup := nodup_uniqueMonos _
      have hSsub : ∀ mc ∈ r.terms, mc.1 ∈ S := fun mc hmem =>
        (mem_uniqueMonos _ _).mpr (List.mem_map_of_mem hmem)
      have hev := hr0 a_m
      rw [QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support r S hSnd hSsub
        (fun x => monoEvalQ x a_m)] at hev
      by_cases hmS : m ∈ S
      · have hother : ∀ x ∈ S, x ≠ m → r.coeff x * monoEvalQ x a_m = 0 := by
          intro x hx hne
          by_cases hlt : x.deg < k
          · rw [ih x.deg hlt x rfl, zero_mul]
          · have hfalse : x.eval a_m = false := by
              by_contra hnt
              have ht : x.eval a_m = true := Bool.eq_true_of_not_eq_false hnt
              have hmem : ∀ v ∈ x.vars, v ∈ m.vars := by
                intro v hv
                have hv' := (monomial_eval_eq_true_iff x a_m).mp ht v hv
                simpa [a_m] using hv'
              have hlen : m.vars.length ≤ x.vars.length := by
                have hk' : k ≤ x.deg := Nat.le_of_not_lt hlt
                change m.deg ≤ x.deg
                omega
              have heqm : x = m := Monomial.ext_mem
                (nodup_sublist_eq_of_subset_le (nodup_of_isMonoSorted x.sorted)
                  (nodup_of_isMonoSorted m.sorted) hmem hlen)
              exact hne heqm
            simp [monoEvalQ, hfalse]
        rw [ratSum_single_nodup hSnd hmS hother] at hev
        have hma : m.eval a_m = true := (monomial_eval_eq_true_iff m a_m).mpr (fun v hv => by
          simp [a_m, hv])
        simpa [monoEvalQ, hma] using hev
      · exact r.coeff_eq_zero_of_not_mem m (fun mc hmem heq => by
          subst heq; exact hmS (hSsub mc hmem))

/-- Set coordinate `v` of Boolean assignment `a` to `b`. -/
def assignSet {n : Nat} (v : Fin n) (b : Bool) (a : Assignment n) : Assignment n :=
  fun w => if w = v then b else a w

/-- Apply a list of coordinate updates `ρ : List (Fin n × Bool)` to assignment `a` in foldr-dual
`foldl` order (matching `restrictQMLPoly` evaluation). -/
def assignUpdate {n : Nat} (ρ : List (Fin n × Bool)) (a : Assignment n) : Assignment n :=
  ρ.foldl (fun acc vb => assignSet vb.1 vb.2 acc) a

private theorem isMonoSorted_cons_iff_local {n : Nat} {u : Fin n} {vs : List (Fin n)} :
    IsMonoSorted (u :: vs) = true ↔ IsMonoSorted vs = true ∧ (∀ v ∈ vs, u.val < v.val) := by
  induction vs generalizing u with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | cons v rest ih =>
      dsimp only [IsMonoSorted]
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (u := v)]
      constructor
      · rintro ⟨huv, hrest, hall⟩
        refine ⟨⟨hrest, hall⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact huv
        · exact Nat.lt_trans huv (hall w hmem)
      · rintro ⟨⟨hrest, hall'⟩, hall⟩
        exact ⟨hall v List.mem_cons_self, hrest, hall'⟩

private theorem isMonoSorted_erase {n : Nat} (v : Fin n) :
    ∀ {vs : List (Fin n)}, IsMonoSorted vs = true → IsMonoSorted (vs.erase v) = true
  | [], _ => rfl
  | x :: rest, hs => by
      obtain ⟨hrest, hall⟩ := isMonoSorted_cons_iff_local.mp hs
      dsimp only [List.erase]
      by_cases hxv : x = v
      · subst hxv
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hrest
      · have hbeq : (x == v) = false := beq_eq_false_iff_ne.mpr hxv
        simp only [hbeq]
        refine isMonoSorted_cons_iff_local.mpr ⟨isMonoSorted_erase v hrest, fun w hw => ?_⟩
        exact hall w (List.mem_of_mem_erase hw)

/-- Erase variable `v` from a `Monomial n`, preserving sortedness. -/
def monoEraseVar {n : Nat} (v : Fin n) (m : Monomial n) : Monomial n :=
  ⟨m.vars.erase v, isMonoSorted_erase v m.sorted⟩

/-- Variables of `monoEraseVar v m` are `w ∈ m.vars ∧ w ≠ v`. -/
@[simp] theorem mem_monoEraseVar {n : Nat} (v w : Fin n) (m : Monomial n) :
    w ∈ (monoEraseVar v m).vars ↔ w ∈ m.vars ∧ w ≠ v := by
  dsimp only [monoEraseVar]
  exact mem_erase_iff_of_nodup (nodup_of_isMonoSorted m.sorted) v w

/-- Degree of `monoEraseVar v m` drops by `1` whenever `v ∈ m.vars`, and stays `m.deg` otherwise. -/
theorem deg_monoEraseVar_le {n : Nat} (v : Fin n) (m : Monomial n) :
    (monoEraseVar v m).deg ≤ m.deg ∧ (v ∈ m.vars → (monoEraseVar v m).deg + 1 = m.deg) := by
  dsimp only [monoEraseVar, Monomial.deg]
  constructor
  · exact List.length_erase_le
  · intro hv
    have h1 := List.length_erase_of_mem hv
    have hpos : 0 < m.vars.length := List.length_pos_of_mem hv
    omega

/-- Restrict a single monomial `m` by `v := b`, returning `none` if annihilated. -/
def restrictMonoVar {n : Nat} (v : Fin n) (b : Bool) (m : Monomial n) : Option (Monomial n) :=
  if v ∈ m.vars then if b then some (monoEraseVar v m) else none else some m

/-- Restrict a polynomial `p : QMLPoly n` by setting variable `v := b`. -/
def qmlRestrictVar {n : Nat} (v : Fin n) (b : Bool) (p : QMLPoly n) : QMLPoly n :=
  ⟨p.terms.filterMap fun mc =>
    match restrictMonoVar v b mc.1 with
    | none => none
    | some m' => some (m', mc.2)⟩

/-- Restrict `p : QMLPoly n` sequentially by a partial assignment `ρ : List (Fin n × Bool)`. -/
def restrictQMLPoly {n : Nat} (ρ : List (Fin n × Bool)) (p : QMLPoly n) : QMLPoly n :=
  ρ.foldr (fun vb acc => qmlRestrictVar vb.1 vb.2 acc) p

/-- Derivative `∂p / ∂x_v`: sum of terms containing `v`, with `v` stripped from each monomial. -/
def qmlDerivVar {n : Nat} (v : Fin n) (p : QMLPoly n) : QMLPoly n :=
  ⟨p.terms.filterMap fun mc =>
    if v ∈ mc.1.vars then some (monoEraseVar v mc.1, mc.2) else none⟩

/-- Evaluation of `restrictMonoVar` on assignment `a` matches `monoEvalQ m (assignSet v b a)`. -/
theorem eval_restrictMonoVar {n : Nat} (v : Fin n) (b : Bool) (m : Monomial n) (a : Assignment n) :
    (match restrictMonoVar v b m with | none => 0 | some m' => monoEvalQ m' a) =
      monoEvalQ m (assignSet v b a) := by
  unfold restrictMonoVar
  by_cases hv : v ∈ m.vars
  · simp only [hv, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : m.eval (assignSet v false a) = false := by
        cases he : m.eval (assignSet v false a) with
        | false => rfl
        | true =>
            have ht := (monomial_eval_eq_true_iff m (assignSet v false a)).mp he v hv
            simp [assignSet] at ht
      simp [monoEvalQ, hf]
    · simp only [↓reduceIte]
      have heq : (monoEraseVar v m).eval a = m.eval (assignSet v true a) := by
        cases h1 : (monoEraseVar v m).eval a with
        | true =>
            symm
            rw [monomial_eval_eq_true_iff]
            intro w hw
            by_cases hwv : w = v
            · subst hwv; simp [assignSet]
            · simp only [assignSet, hwv, ↓reduceIte]
              exact (monomial_eval_eq_true_iff _ a).mp h1 w ((mem_monoEraseVar v w m).mpr ⟨hw, hwv⟩)
        | false =>
            by_contra h2
            have h2t : m.eval (assignSet v true a) = true := by
              cases h : m.eval (assignSet v true a) <;> simp_all
            have h1t : (monoEraseVar v m).eval a = true := by
              rw [monomial_eval_eq_true_iff]
              intro w hw
              rcases (mem_monoEraseVar v w m).mp hw with ⟨hwm, hwne⟩
              have ht := (monomial_eval_eq_true_iff m _).mp h2t w hwm
              simpa [assignSet, hwne] using ht
            rw [h1] at h1t; cases h1t
      simp [monoEvalQ, heq]
  · simp only [hv, ↓reduceIte]
    have heq : m.eval a = m.eval (assignSet v b a) := by
      cases h1 : m.eval a <;> cases h2 : m.eval (assignSet v b a)
      · rfl
      · exfalso
        have h1t : m.eval a = true := by
          rw [monomial_eval_eq_true_iff]
          intro w hw
          have hne : w ≠ v := fun e => hv (e ▸ hw)
          have ht := (monomial_eval_eq_true_iff m _).mp h2 w hw
          simpa [assignSet, hne] using ht
        rw [h1] at h1t; cases h1t
      · exfalso
        have h2t : m.eval (assignSet v b a) = true := by
          rw [monomial_eval_eq_true_iff]
          intro w hw
          have hne : w ≠ v := fun e => hv (e ▸ hw)
          simp only [assignSet, hne, ↓reduceIte]
          exact (monomial_eval_eq_true_iff m a).mp h1 w hw
        rw [h2] at h2t; cases h2t
      · rfl
    simp [monoEvalQ, heq]

/-- Evaluation of `qmlRestrictVar v b p` on `a` equals `p.evalQ (assignSet v b a)`. -/
@[simp] theorem evalQ_qmlRestrictVar {n : Nat} (v : Fin n) (b : Bool) (p : QMLPoly n)
    (a : Assignment n) : (qmlRestrictVar v b p).evalQ a = p.evalQ (assignSet v b a) := by
  unfold QMLPoly.evalQ qmlRestrictVar
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      simp only [List.filterMap_cons, ratSum_cons] at ih ⊢
      have hm := eval_restrictMonoVar v b mc.1 a
      cases hrm : restrictMonoVar v b mc.1 with
      | none =>
          rw [hrm] at hm
          dsimp only at hm
          rw [← hm, mul_zero, zero_add, ih]
      | some m' =>
          rw [hrm] at hm
          dsimp only at hm
          simp only [ratSum_cons, hm, ih]

/-- Evaluation of `restrictQMLPoly ρ p` on `a` equals `p.evalQ (assignUpdate ρ a)`. -/
@[simp] theorem evalQ_restrictQMLPoly {n : Nat} (ρ : List (Fin n × Bool)) (p : QMLPoly n)
    (a : Assignment n) : (restrictQMLPoly ρ p).evalQ a = p.evalQ (assignUpdate ρ a) := by
  induction ρ generalizing a with
  | nil => rfl
  | cons vb rest ih =>
      change (qmlRestrictVar vb.1 vb.2 (restrictQMLPoly rest p)).evalQ a =
        p.evalQ (assignUpdate rest (assignSet vb.1 vb.2 a))
      rw [evalQ_qmlRestrictVar, ih (assignSet vb.1 vb.2 a)]

/-- Single-variable restriction preserves `QMLPoly.Equiv`. -/
theorem qmlRestrictVar_equiv_of_equiv {n : Nat} (v : Fin n) (b : Bool) {p q : QMLPoly n}
    (h : p.Equiv q) : (qmlRestrictVar v b p).Equiv (qmlRestrictVar v b q) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by
    simp only [evalQ_qmlRestrictVar, QMLPoly.evalQ_eq_of_equiv h]

/-- `restrictQMLPoly ρ` preserves `QMLPoly.Equiv`. -/
theorem restrictQMLPoly_equiv_of_equiv {n : Nat} (ρ : List (Fin n × Bool)) {p q : QMLPoly n}
    (h : p.Equiv q) : (restrictQMLPoly ρ p).Equiv (restrictQMLPoly ρ q) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by
    simp only [evalQ_restrictQMLPoly, QMLPoly.evalQ_eq_of_equiv h]

/-- `restrictQMLPoly ρ` commutes with addition up to `QMLPoly.Equiv`. -/
theorem restrictQMLPoly_add_equiv {n : Nat} (ρ : List (Fin n × Bool)) (p q : QMLPoly n) :
    (restrictQMLPoly ρ (p.add q)).Equiv ((restrictQMLPoly ρ p).add (restrictQMLPoly ρ q)) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by simp

/-- `restrictQMLPoly ρ` commutes with scaling up to `QMLPoly.Equiv`. -/
theorem restrictQMLPoly_scale_equiv {n : Nat} (ρ : List (Fin n × Bool)) (c : ℚ) (p : QMLPoly n) :
    (restrictQMLPoly ρ (p.scale c)).Equiv ((restrictQMLPoly ρ p).scale c) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by simp

/-- `restrictQMLPoly ρ` commutes with multiplication up to `QMLPoly.Equiv`. -/
theorem restrictQMLPoly_mul_equiv {n : Nat} (ρ : List (Fin n × Bool)) (p q : QMLPoly n) :
    (restrictQMLPoly ρ (p.mul q)).Equiv ((restrictQMLPoly ρ p).mul (restrictQMLPoly ρ q)) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by simp

/-- `restrictQMLPoly ρ` fixes constants `QMLPoly.const n c`. -/
theorem restrictQMLPoly_const_equiv {n : Nat} (ρ : List (Fin n × Bool)) (c : ℚ) :
    (restrictQMLPoly ρ (QMLPoly.const n c)).Equiv (QMLPoly.const n c) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by simp

private theorem assignUpdate_eq_self_or_const {n : Nat} (ρ : List (Fin n × Bool)) (w : Fin n) :
    (∀ u : Assignment n, assignUpdate ρ u w = u w) ∨
      (∃ b : Bool, (w, b) ∈ ρ ∧ ∀ u : Assignment n, assignUpdate ρ u w = b) := by
  induction ρ with
  | nil => left; intro u; rfl
  | cons vb rest ih =>
      rcases ih with hnone | ⟨b, hmem, hconst⟩
      · by_cases hwv : w = vb.1
        · subst hwv
          right; refine ⟨vb.2, List.mem_cons_self, fun u => ?_⟩
          simp only [assignUpdate, List.foldl_cons]
          have h1 := hnone (assignSet vb.1 vb.2 u)
          simpa [assignUpdate, assignSet] using h1
        · left; intro u
          simp only [assignUpdate, List.foldl_cons]
          have h1 := hnone (assignSet vb.1 vb.2 u)
          simpa [assignUpdate, assignSet, hwv] using h1
      · right; refine ⟨b, List.mem_cons_of_mem _ hmem, fun u => ?_⟩
        simp only [assignUpdate, List.foldl_cons]
        exact hconst (assignSet vb.1 vb.2 u)

/-- Idempotence of `assignUpdate` when composing `ρ` with `ρ`. -/
theorem assignUpdate_idem {n : Nat} (ρ : List (Fin n × Bool)) (a : Assignment n) :
    assignUpdate ρ (assignUpdate ρ a) = assignUpdate ρ a := by
  funext w
  rcases assignUpdate_eq_self_or_const ρ w with hnone | ⟨b, _, hconst⟩
  · exact hnone (assignUpdate ρ a)
  · rw [hconst (assignUpdate ρ a), hconst a]

/-- Idempotence of `restrictQMLPoly ρ` up to `QMLPoly.Equiv`. -/
theorem restrictQMLPoly_idem_equiv {n : Nat} (ρ : List (Fin n × Bool)) (p : QMLPoly n) :
    (restrictQMLPoly ρ (restrictQMLPoly ρ p)).Equiv (restrictQMLPoly ρ p) :=
  qmlPoly_equiv_of_evalQ_eq fun a => by
    simp only [evalQ_restrictQMLPoly, assignUpdate_idem]

/-- Single-variable restriction does not increase `maxDeg`. -/
theorem maxDeg_qmlRestrictVar_le {n : Nat} (v : Fin n) (b : Bool) (p : QMLPoly n) :
    (qmlRestrictVar v b p).maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  unfold qmlRestrictVar at hmem
  rcases List.mem_filterMap.mp hmem with ⟨mc₀, hmem₀, hsome⟩
  cases hrm : restrictMonoVar v b mc₀.1 with
  | none => rw [hrm] at hsome; cases hsome
  | some m' =>
      rw [hrm] at hsome
      cases hsome
      have hdeg0 : mc₀.1.deg ≤ p.maxDeg := QMLPoly.deg_le_maxDeg_of_mem hmem₀ hnz
      unfold restrictMonoVar at hrm
      by_cases hv : v ∈ mc₀.1.vars
      · simp only [hv, ↓reduceIte] at hrm
        cases b
        · simp at hrm
        · simp only [↓reduceIte, Option.some.injEq] at hrm
          subst hrm
          exact Nat.le_trans (deg_monoEraseVar_le v mc₀.1).1 hdeg0
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hrm
        subst hrm
        exact hdeg0

/-- `restrictQMLPoly ρ` does not increase `maxDeg`. -/
theorem maxDeg_restrictQMLPoly_le {n : Nat} (ρ : List (Fin n × Bool)) (p : QMLPoly n) :
    (restrictQMLPoly ρ p).maxDeg ≤ p.maxDeg := by
  induction ρ generalizing p with
  | nil => exact Nat.le_refl _
  | cons vb rest ih =>
      simp only [restrictQMLPoly, List.foldr_cons]
      exact Nat.le_trans (maxDeg_qmlRestrictVar_le vb.1 vb.2 _) (ih p)

/-- Key decomposition identity: `p ≡ qmlRestrictVar v false p + x_v * qmlDerivVar v p` and
`p ≡ qmlRestrictVar v true p - (1 - x_v) * qmlDerivVar v p`. -/
theorem qmlDerivVar_decomposition {n : Nat} (v : Fin n) (p : QMLPoly n) :
    p.Equiv ((qmlRestrictVar v false p).add ((QMLPoly.ofLit ⟨v, true⟩).mul (qmlDerivVar v p))) ∧
    p.Equiv ((qmlRestrictVar v true p).sub ((QMLPoly.ofLit ⟨v, false⟩).mul (qmlDerivVar v p))) := by
  have hev_deriv : ∀ a : Assignment n,
      (qmlDerivVar v p).evalQ a = p.evalQ (assignSet v true a) - p.evalQ (assignSet v false a) := by
    intro a
    rcases p with ⟨ts⟩
    induction ts with
    | nil => simp [qmlDerivVar, QMLPoly.evalQ, ratSum_nil]
    | cons mc rest ih =>
        have ht := eval_restrictMonoVar v true mc.1 a
        have hf := eval_restrictMonoVar v false mc.1 a
        by_cases hv : v ∈ mc.1.vars
        · simp only [restrictMonoVar, hv, ↓reduceIte, Bool.false_eq_true] at ht hf
          have hev_t : (QMLPoly.mk (mc :: rest)).evalQ (assignSet v true a) =
              mc.2 * monoEvalQ mc.1 (assignSet v true a) +
                (QMLPoly.mk rest).evalQ (assignSet v true a) := by
            simp [QMLPoly.evalQ, ratSum_cons]
          have hev_f : (QMLPoly.mk (mc :: rest)).evalQ (assignSet v false a) =
              mc.2 * monoEvalQ mc.1 (assignSet v false a) +
                (QMLPoly.mk rest).evalQ (assignSet v false a) := by
            simp [QMLPoly.evalQ, ratSum_cons]
          have hev_d : (qmlDerivVar v ⟨mc :: rest⟩).evalQ a =
              mc.2 * monoEvalQ (monoEraseVar v mc.1) a + (qmlDerivVar v ⟨rest⟩).evalQ a := by
            simp [qmlDerivVar, QMLPoly.evalQ, hv, ratSum_cons]
          rw [hev_d, hev_t, hev_f, ← ht, ← hf, ih]
          ring
        · simp only [restrictMonoVar, hv, ↓reduceIte, Bool.false_eq_true] at ht hf
          have hev_t : (QMLPoly.mk (mc :: rest)).evalQ (assignSet v true a) =
              mc.2 * monoEvalQ mc.1 (assignSet v true a) +
                (QMLPoly.mk rest).evalQ (assignSet v true a) := by
            simp [QMLPoly.evalQ, ratSum_cons]
          have hev_f : (QMLPoly.mk (mc :: rest)).evalQ (assignSet v false a) =
              mc.2 * monoEvalQ mc.1 (assignSet v false a) +
                (QMLPoly.mk rest).evalQ (assignSet v false a) := by
            simp [QMLPoly.evalQ, ratSum_cons]
          have hev_d : (qmlDerivVar v ⟨mc :: rest⟩).evalQ a = (qmlDerivVar v ⟨rest⟩).evalQ a := by
            simp [qmlDerivVar, QMLPoly.evalQ, hv]
          rw [hev_d, hev_t, hev_f, ← ht, ← hf, ih]
          ring
  have hlit_t : ∀ a : Assignment n,
      (QMLPoly.ofLit ⟨v, true⟩).evalQ a = if a v then 1 else 0 := fun a => by
    simp [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, Lit.eval]
  have hlit_f : ∀ a : Assignment n,
      (QMLPoly.ofLit ⟨v, false⟩).evalQ a = if a v then 0 else 1 := fun a => by
    by_cases hav : a v <;> simp [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, Lit.eval, hav]
  constructor
  · apply qmlPoly_equiv_of_evalQ_eq
    intro a
    simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, evalQ_qmlRestrictVar, hev_deriv, hlit_t]
    have hassign : ∀ b : Bool, a v = b → assignSet v b a = a := by
      intro b hb; funext w; unfold assignSet; split <;> simp_all
    cases hav : a v <;> simp [hassign _ hav]
  · apply qmlPoly_equiv_of_evalQ_eq
    intro a
    have hsub : ((qmlRestrictVar v true p).sub
        ((QMLPoly.ofLit ⟨v, false⟩).mul (qmlDerivVar v p))).evalQ a =
        (qmlRestrictVar v true p).evalQ a -
          (QMLPoly.ofLit ⟨v, false⟩).evalQ a * (qmlDerivVar v p).evalQ a := by
      simp [QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
        sub_eq_add_neg]
    rw [hsub]
    simp only [evalQ_qmlRestrictVar, hev_deriv, hlit_f]
    have hassign : ∀ b : Bool, a v = b → assignSet v b a = a := by
      intro b hb; funext w; unfold assignSet; split <;> simp_all
    cases hav : a v <;> simp [hassign _ hav]

/-- Degree drop for `qmlDerivVar v p`: either `(qmlDerivVar v p).maxDeg + 1 ≤ p.maxDeg` or
`qmlDerivVar v p ≡ 0`. -/
theorem qmlDerivVar_deg_or_zero {n : Nat} (v : Fin n) (p : QMLPoly n) :
    ((qmlDerivVar v p).maxDeg + 1 ≤ p.maxDeg) ∨ (qmlDerivVar v p).Equiv (QMLPoly.zero n) := by
  by_cases h0 : ∀ mc ∈ (qmlDerivVar v p).terms, mc.2 = 0
  · right
    intro m
    rw [QMLPoly.coeff_zero]
    apply ratSum_zero_of_all
    intro mc hmem
    simp [h0 mc hmem]
  · left
    push Not at h0
    rcases h0 with ⟨mc₁, hmem₁, hnz₁⟩
    unfold qmlDerivVar at hmem₁
    rcases List.mem_filterMap.mp hmem₁ with ⟨mc₀, hmem₀, hsome⟩
    split at hsome
    · rename_i hv0
      cases hsome
      have hp1 : 1 ≤ p.maxDeg := by
        have hm0 : mc₀.1.deg ≤ p.maxDeg := QMLPoly.deg_le_maxDeg_of_mem hmem₀ hnz₁
        have hvp : 1 ≤ mc₀.1.vars.length := List.length_pos_of_mem hv0
        exact Nat.le_trans hvp hm0
      have hmax : (qmlDerivVar v p).maxDeg ≤ p.maxDeg - 1 := by
        rw [QMLPoly.maxDeg_le_iff]
        intro mc hmem hnz
        unfold qmlDerivVar at hmem
        rcases List.mem_filterMap.mp hmem with ⟨mc', hmem', hsome'⟩
        split at hsome'
        · rename_i hv'
          have hmc_eq : mc.1 = monoEraseVar v mc'.1 :=
            congrArg Prod.fst (Option.some.inj hsome').symm
          have hnz' : mc'.2 ≠ 0 := by
            have h2 := congrArg Prod.snd (Option.some.inj hsome')
            simpa [← h2] using hnz
          have h1 := (deg_monoEraseVar_le v mc'.1).2 hv'
          have h2 : mc'.1.deg ≤ p.maxDeg := QMLPoly.deg_le_maxDeg_of_mem hmem' hnz'
          rw [hmc_eq]
          omega
        · cases hsome'
      omega
    · cases hsome

/-- Zero-loss restriction invariance on `SoSPseudoExpectation`: if `E[litPoly ⟨v, !b⟩] = 0`,
then `E[qmlRestrictVar v b p] = E[p]` for all `p` with `p.maxDeg ≤ 2 * (D / 2)`. -/
theorem sosPseudo_eval_restrictVar_eq {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (v : Fin n) (b : Bool)
    (hzero : E.eval (QMLPoly.ofLit ⟨v, !b⟩) = 0)
    (p : QMLPoly n) (hp : p.maxDeg ≤ 2 * (D / 2)) :
    E.eval (qmlRestrictVar v b p) = E.eval p := by
  have hdec := qmlDerivVar_decomposition v p
  have hann : E.eval ((QMLPoly.ofLit ⟨v, !b⟩).mul (qmlDerivVar v p)) = 0 := by
    rcases qmlDerivVar_deg_or_zero v p with hdeg | hz
    · exact sosPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨v, !b⟩)
        (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hzero
        (qmlDerivVar v p) (Nat.le_trans hdeg hp)
    · have h0 : ((QMLPoly.ofLit ⟨v, !b⟩).mul (qmlDerivVar v p)).Equiv (QMLPoly.zero n) := by
        intro m
        have := QMLPoly.equiv_mul (QMLPoly.Equiv.refl (QMLPoly.ofLit ⟨v, !b⟩)) hz m
        rw [this]
        rw [QMLPoly.coeff_mul, QMLPoly.coeff_zero]
        exact ratSum_zero_of_all (fun _ _ => rfl)
      rw [E.eval_eq_of_equiv h0]
      rfl
  cases b
  · have h := E.eval_eq_of_equiv hdec.1
    rw [h]
    simp only [Bool.not_false] at hann
    dsimp only [SoSPseudoExpectation.eval] at hann ⊢
    rw [evalLinearQ_add, hann, add_zero]
  · have h := E.eval_eq_of_equiv hdec.2
    rw [h]
    simp only [Bool.not_true] at hann
    dsimp only [SoSPseudoExpectation.eval] at hann ⊢
    rw [evalLinearQ_sub, hann, sub_zero]

/-- A partial assignment `ρ : List (Fin n × Bool)` is compatible with `E` if every assigned
literal's negation has zero pseudo-expectation under `E`. -/
def RespectsPartial {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (ρ : List (Fin n × Bool)) : Prop :=
  ∀ p ∈ ρ, E.eval (QMLPoly.ofLit ⟨p.1, !p.2⟩) = 0

/-- `RespectsPartial` is preserved under conditioning `E` on any idempotent linear polynomial `y`
when `2 ≤ D`. -/
theorem respectsPartial_condition {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) {ρ : List (Fin n × Bool)} (hρ : RespectsPartial E ρ) :
    RespectsPartial (E.condition hD y hy_deg hy_idem hy_pos) ρ := by
  intro vb hvb
  rw [SoSPseudoExpectation.condition_eval]
  have h1 : E.eval ((QMLPoly.ofLit ⟨vb.1, !vb.2⟩).mul y) = 0 :=
    sosPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨vb.1, !vb.2⟩)
      (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) (hρ vb hvb) y (by omega)
  have hcomm : (y.mul (QMLPoly.ofLit ⟨vb.1, !vb.2⟩)).Equiv ((QMLPoly.ofLit ⟨vb.1, !vb.2⟩).mul y) :=
    QMLPoly.mul_comm_equiv _ _
  rw [E.eval_eq_of_equiv hcomm, h1, zero_div]

/-- `RespectsPartial` extends when setting `v := false` via `E.restrictFalse`. -/
theorem respectsPartial_restrictFalse {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (v : Fin n) (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, false⟩))
    {ρ : List (Fin n × Bool)} (hρ : RespectsPartial E ρ) :
    RespectsPartial (E.restrictFalse hD v hpos) ((v, false) :: ρ) := by
  intro vb hvb
  rcases List.mem_cons.mp hvb with rfl | hmem
  · unfold SoSPseudoExpectation.restrictFalse
    rw [SoSPseudoExpectation.condition_eval]
    have hmul : ((QMLPoly.ofLit ⟨v, false⟩).mul (QMLPoly.ofLit ⟨v, true⟩)).Equiv
        (QMLPoly.zero n) := by
      refine (QMLPoly.ofMLPoly_mul_equiv _ _).symm.trans ?_
      refine (QMLPoly.ofMLPoly_equiv_of_equiv (litPoly_mul_negLit_equiv ⟨v, false⟩)).trans ?_
      intro m; simp [QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero, QMLPoly.coeff_zero]
    have hev0 : E.eval ((QMLPoly.ofLit ⟨v, false⟩).mul (QMLPoly.ofLit ⟨v, true⟩)) = 0 := by
      rw [E.eval_eq_of_equiv hmul]; rfl
    simp [hev0]
  · exact respectsPartial_condition E hD (QMLPoly.ofLit ⟨v, false⟩)
      (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hpos hρ vb hmem

/-- `RespectsPartial` extends with **zero degree loss** when `E[1 - x_v] = 0`. -/
theorem respectsPartial_cons_true {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (v : Fin n) (hzero : E.eval (QMLPoly.ofLit ⟨v, false⟩) = 0)
    {ρ : List (Fin n × Bool)} (hρ : RespectsPartial E ρ) :
    RespectsPartial E ((v, true) :: ρ) := by
  intro vb hvb
  rcases List.mem_cons.mp hvb with rfl | hmem
  · simpa using hzero
  · exact hρ vb hmem

/-- Sequential invariance: if `RespectsPartial E ρ`, then `E[restrictQMLPoly ρ p] = E[p]` for all
`p` with `p.maxDeg ≤ 2 * (D / 2)`. -/
theorem eval_restrictQMLPoly_eq {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (ρ : List (Fin n × Bool)) (hρ : RespectsPartial E ρ) (p : QMLPoly n)
    (hp : p.maxDeg ≤ 2 * (D / 2)) : E.eval (restrictQMLPoly ρ p) = E.eval p := by
  induction ρ generalizing p with
  | nil => rfl
  | cons vb rest ih =>
      simp only [restrictQMLPoly, List.foldr_cons]
      have hrest : RespectsPartial E rest := fun x hx => hρ x (List.mem_cons_of_mem _ hx)
      have hdeg_rest : (restrictQMLPoly rest p).maxDeg ≤ 2 * (D / 2) :=
        Nat.le_trans (maxDeg_restrictQMLPoly_le rest p) hp
      have h1 := sosPseudo_eval_restrictVar_eq E vb.1 vb.2 (hρ vb List.mem_cons_self)
        (restrictQMLPoly rest p) hdeg_rest
      exact h1.trans (ih hrest p hp)

/-- Any `SoSProof cnf` cannot have all compressed square/axiom polynomials bounded in degree by
`k` after applying a compatible partial restriction `ρ` when `2 * k + 2 ≤ D`. -/
theorem restricted_sos_blocked_by_pseudoExpectation {n D k : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (ρ : List (Fin n × Bool)) (hρ : RespectsPartial E ρ)
    (hk : 2 * k + 2 ≤ D) (π : SoSProof cnf)
    (hsq : ∀ t ∈ π.sqTerms, (restrictQMLPoly ρ t.poly).compress.maxDeg ≤ k)
    (hax : ∀ t ∈ π.axTerms, (restrictQMLPoly ρ t.mult).compress.maxDeg ≤ k) : False := by
  have heq_comb :
      (restrictQMLPoly ρ (sosCombPoly π.sqTerms π.axTerms)).Equiv (QMLPoly.const n (-1)) := by
    have href : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const n (-1)) :=
      (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    exact (restrictQMLPoly_equiv_of_equiv ρ href).trans (restrictQMLPoly_const_equiv ρ (-1))
  have hval : E.eval (restrictQMLPoly ρ (sosCombPoly π.sqTerms π.axTerms)) = -1 := by
    rw [E.eval_eq_of_equiv heq_comb]
    simp [SoSPseudoExpectation.eval, E.mono_one]
  have hsq_nn : ∀ ts : List (SoSSquareTerm n),
      (∀ t ∈ ts, (restrictQMLPoly ρ t.poly).compress.maxDeg ≤ k) →
      0 ≤ E.eval (restrictQMLPoly ρ
        (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n))) := by
    intro ts hts
    induction ts with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp
        simp only [List.foldr_nil]
        rw [E.eval_eq_of_equiv hz]
        simp [SoSPseudoExpectation.eval]
    | cons t rest ih =>
        simp only [List.foldr_cons]
        rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
        simp only [SoSPseudoExpectation.eval, evalLinearQ_add]
        apply add_nonneg
        · let q := (restrictQMLPoly ρ t.poly).compress
          have hq : 2 * q.maxDeg ≤ D := by
            have := hts t List.mem_cons_self
            dsimp only [q]
            omega
          have hd_eq : (restrictQMLPoly ρ ((t.poly.mul t.poly).scale t.coeff)).Equiv
              ((q.mul q).scale t.coeff) := by
            refine (restrictQMLPoly_scale_equiv ρ t.coeff _).trans ?_
            refine QMLPoly.equiv_scale t.coeff ((restrictQMLPoly_mul_equiv ρ t.poly t.poly).trans ?_)
            exact QMLPoly.equiv_mul
              (restrictQMLPoly ρ t.poly).compress_equiv.symm
              (restrictQMLPoly ρ t.poly).compress_equiv.symm
          rw [evalLinearQ_eq_of_equiv E.mono hd_eq]
          simp only [evalLinearQ_scale]
          exact mul_nonneg t.coeff_nonneg (E.sq_nonneg q hq)
        · exact ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
  have hax_nn : ∀ ts : List (SoSAxiomTerm n),
      ts.all (fun t => decide (t.clause ∈ cnf)) = true →
      (∀ t ∈ ts, (restrictQMLPoly ρ t.mult).compress.maxDeg ≤ k) →
      0 ≤ E.eval (restrictQMLPoly ρ (ts.foldr (fun t acc =>
        (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n))) := by
    intro ts hmem hts
    induction ts with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp
        simp only [List.foldr_nil]
        rw [E.eval_eq_of_equiv hz]
        simp [SoSPseudoExpectation.eval]
    | cons t rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hmem
        simp only [List.foldr_cons]
        rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
        simp only [SoSPseudoExpectation.eval, evalLinearQ_add]
        apply add_nonneg
        · let r := (restrictQMLPoly ρ t.mult).compress
          let P := ((r.mul r).mul (QMLPoly.ofClause t.clause))
          have hPdeg : P.maxDeg ≤ 2 * (D / 2) := by
            have hrk : r.maxDeg ≤ k := hts t List.mem_cons_self
            have h1 := QMLPoly.maxDeg_mul_le (r.mul r) (QMLPoly.ofClause t.clause)
            have h2 := QMLPoly.maxDeg_mul_le r r
            have h3 : (QMLPoly.ofClause t.clause).maxDeg ≤ clauseAxDeg t.clause :=
              QMLPoly.maxDeg_ofClause_le t.clause
            have h4 : clauseAxDeg t.clause ≤ 1 := by unfold clauseAxDeg; split <;> omega
            dsimp only [P, r] at hrk h1 h2 ⊢
            omega
          have hidem_r : (restrictQMLPoly ρ r).Equiv r :=
            (restrictQMLPoly_equiv_of_equiv ρ (restrictQMLPoly ρ t.mult).compress_equiv).trans
              ((restrictQMLPoly_idem_equiv ρ _).trans (restrictQMLPoly ρ t.mult).compress_equiv.symm)
          have hP_eq :
              (restrictQMLPoly ρ (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale
                t.coeff)).Equiv ((restrictQMLPoly ρ P).scale t.coeff) := by
            refine (restrictQMLPoly_scale_equiv ρ t.coeff _).trans ?_
            apply QMLPoly.equiv_scale t.coeff
            refine (restrictQMLPoly_mul_equiv ρ _ _).trans ?_
            have hmr : (restrictQMLPoly ρ (t.mult.mul t.mult)).Equiv (restrictQMLPoly ρ (r.mul r)) := by
              refine (restrictQMLPoly_mul_equiv ρ _ _).trans ?_
              refine (QMLPoly.equiv_mul (restrictQMLPoly ρ t.mult).compress_equiv.symm
                (restrictQMLPoly ρ t.mult).compress_equiv.symm).trans ?_
              exact (QMLPoly.equiv_mul hidem_r.symm hidem_r.symm).trans
                (restrictQMLPoly_mul_equiv ρ r r).symm
            exact (QMLPoly.equiv_mul hmr (QMLPoly.Equiv.refl _)).trans
              (restrictQMLPoly_mul_equiv ρ (r.mul r) (QMLPoly.ofClause t.clause)).symm
          rw [evalLinearQ_eq_of_equiv E.mono hP_eq]
          simp only [evalLinearQ_scale]
          have hP_inv := eval_restrictQMLPoly_eq E ρ hρ P hPdeg
          change t.coeff * E.eval (restrictQMLPoly ρ P) ≥ 0
          rw [hP_inv]
          have hax_deg : 2 * r.maxDeg + clauseAxDeg t.clause ≤ D := by
            have hrk : r.maxDeg ≤ k := hts t List.mem_cons_self
            have h4 : clauseAxDeg t.clause ≤ 1 := by unfold clauseAxDeg; split <;> omega
            dsimp only [r] at hrk ⊢
            omega
          exact mul_nonneg t.coeff_nonneg (E.axiom_nonneg t.clause hmem.1 r hax_deg)
        · exact ih hmem.2 (fun y hy => hts y (List.mem_cons_of_mem _ hy))
  have hnonneg : 0 ≤ E.eval (restrictQMLPoly ρ (sosCombPoly π.sqTerms π.axTerms)) := by
    unfold sosCombPoly
    rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
    simp only [SoSPseudoExpectation.eval, evalLinearQ_add]
    exact add_nonneg (hsq_nn π.sqTerms hsq) (hax_nn π.axTerms π.clauses_valid hax)
  linarith

/-! ## Section 2: Atserias–Hakoniemi Size–Degree Trade-Off for Sum-of-Squares -/

/-- Elementary `Nat` binomial-doubling bound: `(a + b) ^ r ≥ 2 * a ^ r` whenever `r * b ≥ a`. -/
theorem nat_binomial_doubling {a b r : Nat} (hr1 : 1 ≤ r) (hr : a ≤ r * b) :
    2 * a ^ r ≤ (a + b) ^ r := by
  have hlower : ∀ t : Nat, a ^ t + t * a ^ (t - 1) * b ≤ (a + b) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
            rw [Nat.pow_succ (a + b), Nat.mul_add ((a + b) ^ (m + 1))]
            have hm2 : a ^ (m + 1) ≤ (a + b) ^ (m + 1) :=
              Nat.pow_le_pow_left (Nat.le_add_right a b) (m + 1)
            have h1 : a ^ (m + 1) * a + (m + 1) * a ^ m * b * a ≤
                (a + b) ^ (m + 1) * a := by
              have hsub : m + 1 - 1 = m := rfl
              have ih' : a ^ (m + 1) + (m + 1) * a ^ m * b ≤ (a + b) ^ (m + 1) := by
                simpa [hsub] using ih
              have hm := Nat.mul_le_mul_right a ih'
              simpa [Nat.add_mul] using hm
            have h2 : a ^ (m + 1) * b ≤ (a + b) ^ (m + 1) * b := Nat.mul_le_mul_right b hm2
            have hpow : a ^ (m + 2) = a ^ (m + 1) * a := Nat.pow_succ a (m + 1)
            have hpow2 : (m + 2) * a ^ (m + 1) * b =
                (m + 1) * a ^ m * b * a + a ^ (m + 1) * b := by
              rw [Nat.pow_succ a m]
              ring
            have hsub2 : m + 2 - 1 = m + 1 := rfl
            rw [hsub2]
            change a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b ≤
              (a + b) ^ (m + 1) * a + (a + b) ^ (m + 1) * b
            rw [hpow, hpow2]
            omega
  cases r with
  | zero => omega
  | succ m =>
      have hl := hlower (m + 1)
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub] at hl
      have har : a ^ (m + 1) ≤ (m + 1) * a ^ m * b := by
        calc a ^ (m + 1) = a ^ m * a := Nat.pow_succ a m
          _ ≤ a ^ m * ((m + 1) * b) := Nat.mul_le_mul_left _ hr
          _ = (m + 1) * a ^ m * b := by ring
      omega

private theorem nodup_sum_indicator {n : Nat} :
    ∀ (u s : List (Fin n)), u.Nodup → s.Nodup → (∀ x ∈ s, x ∈ u) →
      (u.map (fun v => if v ∈ s then 1 else 0)).sum = s.length
  | [], s, _, _, hs => by
      cases s with
      | nil => simp
      | cons a _ => exact False.elim (by simpa using hs a List.mem_cons_self)
  | a :: tl, s, hund, hsnd, hsub => by
      obtain ⟨ha_nin, htl_nd⟩ := List.nodup_cons.mp hund
      simp only [List.map_cons, List.sum_cons]
      by_cases has : a ∈ s
      · have hle : (s.erase a).length + 1 = s.length := by
          have := List.length_erase_of_mem has
          have hp := List.length_pos_of_mem has
          omega
        have hcongr : tl.map (fun v => if v ∈ s then 1 else 0) =
            tl.map (fun v => if v ∈ s.erase a then 1 else 0) := by
          apply List.map_congr_left
          intro v hv
          have hvne : v ≠ a := fun e => ha_nin (e ▸ hv)
          simp [mem_erase_iff_of_nodup hsnd a v, hvne]
        simp only [has, ↓reduceIte]
        rw [hcongr, nodup_sum_indicator tl (s.erase a) htl_nd (hsnd.erase a)
          (fun x hx => by
            obtain ⟨hxs, hxa⟩ := (mem_erase_iff_of_nodup hsnd a x).mp hx
            rcases List.mem_cons.mp (hsub x hxs) with rfl | hxtl
            · exact absurd rfl hxa
            · exact hxtl)]
        omega
      · have hsub' : ∀ x ∈ s, x ∈ tl := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxtl
          · exact absurd hx has
          · exact hxtl
        simp only [has, ↓reduceIte, Nat.zero_add]
        exact nodup_sum_indicator tl s htl_nd hsnd hsub'

private theorem countMem_finRange_sum {n : Nat} (rem : List (List (Fin n)))
    (hnd : ∀ vs ∈ rem, vs.Nodup) :
    ((List.finRange n).map (fun v => (rem.filter (fun vs => decide (v ∈ vs))).length)).sum =
      (rem.map List.length).sum := by
  induction rem with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : ∀ xs : List (Fin n), (xs.map (fun _ => 0)).sum = 0 := by
        intro xs; induction xs <;> simp [*]
      simp [List.filter_nil, hz]
  | cons vs rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit :
          (List.finRange n).map (fun v => ((vs :: rest).filter (fun s => decide (v ∈ s))).length) =
          (List.finRange n).map (fun v =>
            (if v ∈ vs then 1 else 0) + (rest.filter (fun s => decide (v ∈ s))).length) := by
        apply List.map_congr_left
        intro v _
        rw [List.filter_cons]
        by_cases hv : v ∈ vs <;> simp [hv, Nat.add_comm]
      have hsum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
          (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
        intro α xs f g
        induction xs with
        | nil => simp
        | cons x tl ihtl => simp only [List.map_cons, List.sum_cons, ihtl]; omega
      rw [hsplit, hsum_add, ih (fun s hs => hnd s (List.mem_cons_of_mem _ hs))]
      have hvs := nodup_sum_indicator (List.finRange n) vs (List.nodup_finRange n)
        (hnd vs List.mem_cons_self) (fun x _ => List.mem_finRange x)
      omega

private theorem exists_mem_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hne : xs ≠ []) (hB : B ≤ (xs.map f).sum) : ∃ x ∈ xs, B ≤ xs.length * f x := by
  induction xs generalizing B with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      cases rest with
      | nil => simp_all
      | cons b rest' =>
          by_cases ha : B ≤ (a :: b :: rest').length * f a
          · exact ⟨a, List.mem_cons_self, ha⟩
          · have hrest : B - f a ≤ ((b :: rest').map f).sum := by
              simp only [List.map_cons, List.sum_cons] at hB ⊢
              omega
            obtain ⟨x, hx, hfx⟩ := ih (B - f a) (by simp) hrest
            have hle_ax : f a ≤ f x := by
              by_contra hlt
              have h1 : f x + 1 ≤ f a := Nat.lt_of_not_ge hlt
              have h2 : (b :: rest').length * f x + f a < (b :: rest').length * f a + f a :=
                Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 (by simp)) _
              have hlen : (a :: b :: rest').length = (b :: rest').length + 1 := rfl
              rw [hlen, Nat.succ_mul] at ha
              omega
            refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
            have hlen : (a :: b :: rest').length = (b :: rest').length + 1 := rfl
            rw [hlen, Nat.succ_mul]
            omega

private theorem heavy_var_exists {n k : Nat} (hn : 0 < n)
    (rem : List (List (Fin n))) (hne : rem ≠ [])
    (hnd : ∀ vs ∈ rem, vs.Nodup) (hlen : ∀ vs ∈ rem, k < vs.length) :
    ∃ v : Fin n, (k + 1) * rem.length ≤ n * (rem.filter (fun vs => decide (v ∈ vs))).length ∧
      1 ≤ (rem.filter (fun vs => decide (v ∈ vs))).length := by
  have hsum_rem : (k + 1) * rem.length ≤ (rem.map List.length).sum := by
    clear hne hnd
    induction rem with
    | nil => simp
    | cons vs rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have h1 : k + 1 ≤ vs.length := hlen vs List.mem_cons_self
        have h2 := ih (fun s hs => hlen s (List.mem_cons_of_mem _ hs))
        omega
  have hsum := countMem_finRange_sum rem hnd
  have hne_fin : List.finRange n ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp at this
    omega
  have hex := exists_mem_le_length_mul (List.finRange n)
    (fun v => (rem.filter (fun vs => decide (v ∈ vs))).length)
    ((k + 1) * rem.length) hne_fin (by rw [hsum]; exact hsum_rem)
  rcases hex with ⟨v, _, hv⟩
  rw [List.length_finRange] at hv
  have hpos_rem : 1 ≤ rem.length := List.length_pos_of_ne_nil hne
  have hpos_lhs : 1 ≤ (k + 1) * rem.length := by
    have := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) hpos_rem
    simpa using this
  have hcnt_pos : 1 ≤ (rem.filter (fun vs => decide (v ∈ vs))).length := by
    by_contra h0
    have hz : (rem.filter (fun vs => decide (v ∈ vs))).length = 0 := by omega
    rw [hz, Nat.mul_zero] at hv
    omega
  exact ⟨v, hv, hcnt_pos⟩

/-- Heavy surviving monomials (degree strictly greater than `k`) of `p : QMLPoly n`. -/
def heavyMonos {n : Nat} (k : Nat) (p : QMLPoly n) : List (Monomial n) :=
  p.distinctMonos.filter (fun m => decide (k < m.deg))

private theorem nodup_heavyMonos {n : Nat} (k : Nat) (p : QMLPoly n) :
    (heavyMonos k p).Nodup :=
  p.nodup_distinctMonos.filter _

private theorem mem_heavyMonos_iff {n : Nat} {k : Nat} {p : QMLPoly n} {m : Monomial n} :
    m ∈ heavyMonos k p ↔ p.coeff m ≠ 0 ∧ k < m.deg := by
  simp [heavyMonos, List.mem_filter, QMLPoly.mem_distinctMonos_iff]

private theorem heavyMonos_empty_iff_compress_maxDeg_le {n : Nat} (k : Nat) (p : QMLPoly n) :
    heavyMonos k p = [] ↔ p.compress.maxDeg ≤ k := by
  constructor
  · intro hempty
    rw [QMLPoly.maxDeg_le_iff]
    intro mc hmem hnz
    by_contra hgt
    have hk : k < mc.1.deg := Nat.lt_of_not_ge hgt
    have hcm : p.coeff mc.1 ≠ 0 := by
      rcases List.mem_map.mp hmem with ⟨m, hm, rfl⟩
      exact (p.mem_distinctMonos_iff m).mp hm
    have hm : mc.1 ∈ heavyMonos k p := mem_heavyMonos_iff.mpr ⟨hcm, hk⟩
    rw [hempty] at hm
    cases hm
  · intro hdeg
    by_contra hne
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil (heavyMonos k p) hne
    rw [mem_heavyMonos_iff] at hm
    have hc : p.compress.coeff m ≠ 0 := by
      rw [p.compress_equiv m]
      exact hm.1
    have hle := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero hc
    omega

private theorem coeff_restrictVar_false {n : Nat} (v : Fin n) (p : QMLPoly n) (m : Monomial n) :
    (qmlRestrictVar v false p).coeff m = if v ∈ m.vars then 0 else p.coeff m := by
  unfold QMLPoly.coeff qmlRestrictVar
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      rw [List.filterMap_cons, ratSum_cons]
      dsimp only at ih
      cases hrm : restrictMonoVar v false mc.1 with
      | none =>
          have hv : v ∈ mc.1.vars := by
            unfold restrictMonoVar at hrm
            by_cases h : v ∈ mc.1.vars
            · exact h
            · simp [h] at hrm
          rw [ih]
          by_cases hm : v ∈ m.vars
          · simp [hm]
          · have hne : mc.1 ≠ m := fun e => hm (e ▸ hv)
            simp [hm, hne]
      | some m' =>
          have hm'_eq : m' = mc.1 ∧ v ∉ mc.1.vars := by
            unfold restrictMonoVar at hrm
            by_cases h : v ∈ mc.1.vars
            · simp [h] at hrm
            · simp only [h, ↓reduceIte, Option.some.injEq] at hrm
              exact ⟨hrm.symm, h⟩
          rcases hm'_eq with ⟨rfl, hnin⟩
          rw [ratSum_cons, ih]
          by_cases hm : v ∈ m.vars
          · have hne : mc.1 ≠ m := fun e => hnin (e ▸ hm)
            simp [hm, hne]
          · simp only [hm, ↓reduceIte]

private theorem heavyMonos_restrictVar_false_le {n : Nat} (k : Nat) (v : Fin n) (p : QMLPoly n) :
    (heavyMonos k (qmlRestrictVar v false p)).length +
      ((heavyMonos k p).filter (fun m => decide (v ∈ m.vars))).length ≤
        (heavyMonos k p).length := by
  have hpart :
      ((heavyMonos k p).filter (fun m => decide (v ∉ m.vars))).length +
      ((heavyMonos k p).filter (fun m => decide (v ∈ m.vars))).length =
        (heavyMonos k p).length := by
    induction heavyMonos k p with
    | nil => simp
    | cons m rest ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hv : v ∈ m.vars
        · have h1 : decide (v ∉ m.vars) = false := decide_eq_false (fun h => h hv)
          have h2 : decide (v ∈ m.vars) = true := decide_eq_true hv
          rw [h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have h1 : decide (v ∉ m.vars) = true := decide_eq_true hv
          have h2 : decide (v ∈ m.vars) = false := decide_eq_false hv
          rw [h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
  have hsub :
      (heavyMonos k (qmlRestrictVar v false p)).length ≤
        ((heavyMonos k p).filter (fun m => decide (v ∉ m.vars))).length := by
    refine nodup_length_le_of_subset (heavyMonos k (qmlRestrictVar v false p))
      ((heavyMonos k p).filter (fun m => decide (v ∉ m.vars))) (nodup_heavyMonos k _) ?_
    intro m hm
    rw [mem_heavyMonos_iff, coeff_restrictVar_false] at hm
    rw [List.mem_filter, mem_heavyMonos_iff]
    by_cases hv : v ∈ m.vars
    · simp [hv] at hm
    · simp only [hv, ↓reduceIte] at hm
      exact ⟨⟨hm.1, hm.2⟩, by simp [hv]⟩
  omega

private theorem nodup_length_le_of_injOn {α β : Type} (xs : List α) (ys : List β) (f : α → β)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
      have hfa : f a ∈ ys := hsub a List.mem_cons_self
      have hlen_ys : (ys.erase (f a)).length + 1 = ys.length := by
        have := List.length_erase_of_mem hfa
        have hp := List.length_pos_of_mem hfa
        omega
      have hsub' : ∀ x ∈ rest, f x ∈ ys.erase (f a) := fun x hx =>
        (List.mem_erase_of_ne (fun hfx => ha ((hinj x (List.mem_cons_of_mem _ hx) a
          List.mem_cons_self hfx) ▸ hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hinj' : ∀ x ∈ rest, ∀ y ∈ rest, f x = f y → x = y := fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      have hle := ih (ys.erase (f a)) hrest hsub' hinj'
      have hlen_a : (a :: rest).length = rest.length + 1 := rfl
      omega

private theorem monomial_eraseVar_not_mem {n : Nat} (v : Fin n) (m : Monomial n) :
    v ∉ (monoEraseVar v m).vars := by
  rw [mem_monoEraseVar]
  intro ⟨_, hne⟩
  exact hne rfl

private theorem monomial_eraseVar_self_of_not_mem {n : Nat} {v : Fin n} {m : Monomial n}
    (hv : v ∉ m.vars) : monoEraseVar v m = m := by
  apply Monomial.ext_mem
  intro w
  rw [mem_monoEraseVar]
  exact ⟨fun h => h.1, fun h => ⟨h, fun e => hv (e ▸ h)⟩⟩

private theorem monomial_mul_var_mem {n : Nat} (v : Fin n) (m : Monomial n) :
    v ∈ (m.mul (Monomial.var v)).vars := by
  rw [Monomial.mem_mul]
  right
  simp [Monomial.var]

private theorem monomial_mul_var_eraseVar {n : Nat} {v : Fin n} {m : Monomial n}
    (hv : v ∉ m.vars) : monoEraseVar v (m.mul (Monomial.var v)) = m := by
  apply Monomial.ext_mem
  intro w
  rw [mem_monoEraseVar, Monomial.mem_mul]
  by_cases hwv : w = v
  · subst hwv
    simp [hv]
  · simp [Monomial.var, hwv]

private theorem monomial_eq_mul_var_of_eraseVar {n : Nat} {v : Fin n} {m₀ m : Monomial n}
    (hv₀ : v ∈ m₀.vars) (hv : v ∉ m.vars) (heq : monoEraseVar v m₀ = m) :
    m₀ = m.mul (Monomial.var v) := by
  apply Monomial.ext_mem
  intro w
  rw [Monomial.mem_mul]
  by_cases hwv : w = v
  · subst hwv
    simp [hv₀, Monomial.var]
  · have h1 : w ∈ m₀.vars ↔ w ∈ (monoEraseVar v m₀).vars := by
      rw [mem_monoEraseVar]
      exact ⟨fun h => ⟨h, hwv⟩, fun h => h.1⟩
    rw [heq] at h1
    simp [h1, Monomial.var, hwv]

private theorem coeff_restrictVar_true {n : Nat} (v : Fin n) (p : QMLPoly n) (m : Monomial n) :
    (qmlRestrictVar v true p).coeff m =
      if v ∈ m.vars then 0 else p.coeff m + p.coeff (m.mul (Monomial.var v)) := by
  unfold QMLPoly.coeff qmlRestrictVar
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      rw [List.filterMap_cons, ratSum_cons, ratSum_cons]
      dsimp only at ih
      by_cases hvmc : v ∈ mc.1.vars
      · have hrm : restrictMonoVar v true mc.1 = some (monoEraseVar v mc.1) := by
          simp [restrictMonoVar, hvmc]
        rw [hrm, ratSum_cons, ih]
        by_cases hvm : v ∈ m.vars
        · have hne1 : monoEraseVar v mc.1 ≠ m := fun e =>
            monomial_eraseVar_not_mem v mc.1 (e ▸ hvm)
          simp [hvm, hne1]
        · have hne2 : mc.1 ≠ m := fun e => hvm (e ▸ hvmc)
          have hiff : monoEraseVar v mc.1 = m ↔ mc.1 = m.mul (Monomial.var v) :=
            ⟨fun e => monomial_eq_mul_var_of_eraseVar hvmc hvm e,
             fun e => by rw [e]; exact monomial_mul_var_eraseVar hvm⟩
          simp only [hvm, ↓reduceIte, hne2, hiff]
          split <;> ring
      · have hrm : restrictMonoVar v true mc.1 = some mc.1 := by
          simp [restrictMonoVar, hvmc]
        rw [hrm, ratSum_cons, ih]
        by_cases hvm : v ∈ m.vars
        · have hne1 : mc.1 ≠ m := fun e => hvmc (e ▸ hvm)
          simp [hvm, hne1]
        · have hne3 : mc.1 ≠ m.mul (Monomial.var v) := fun e =>
            hvmc (e ▸ monomial_mul_var_mem v m)
          simp only [hvm, ↓reduceIte, hne3]
          split <;> ring

private theorem heavyMonos_restrictVar_true_le {n : Nat} (k : Nat) (v : Fin n) (p : QMLPoly n) :
    (heavyMonos k (qmlRestrictVar v true p)).length ≤ (heavyMonos k p).length := by
  let lift : Monomial n → Monomial n :=
    fun m => if p.coeff m ≠ 0 then m else m.mul (Monomial.var v)
  refine nodup_length_le_of_injOn (heavyMonos k (qmlRestrictVar v true p)) (heavyMonos k p) lift
    (nodup_heavyMonos k _) ?_ ?_
  · intro m hm
    rw [mem_heavyMonos_iff, coeff_restrictVar_true] at hm
    by_cases hvm : v ∈ m.vars
    · simp [hvm] at hm
    · simp only [hvm, ↓reduceIte] at hm
      dsimp only [lift]
      by_cases hc : p.coeff m ≠ 0
      · split_ifs
        rw [mem_heavyMonos_iff]
        exact ⟨hc, hm.2⟩
      · split_ifs
        rw [mem_heavyMonos_iff]
        have hc2 : p.coeff (m.mul (Monomial.var v)) ≠ 0 := by
          intro h0
          apply hm.1
          have hc0 : p.coeff m = 0 := Classical.not_not.mp hc
          simp [hc0, h0]
        have hdeg : k < (m.mul (Monomial.var v)).deg := by
          have he : monoEraseVar v (m.mul (Monomial.var v)) = m := monomial_mul_var_eraseVar hvm
          have h1 := (deg_monoEraseVar_le v (m.mul (Monomial.var v))).1
          rw [he] at h1
          omega
        exact ⟨hc2, hdeg⟩
  · intro m₁ hm₁ m₂ hm₂ hlift
    rw [mem_heavyMonos_iff, coeff_restrictVar_true] at hm₁ hm₂
    have hv1 : v ∉ m₁.vars := fun h => by simp [h] at hm₁
    have hv2 : v ∉ m₂.vars := fun h => by simp [h] at hm₂
    have he := congrArg (fun m => monoEraseVar v m) hlift
    have h1 : monoEraseVar v (lift m₁) = m₁ := by
      dsimp only [lift]
      split
      · exact monomial_eraseVar_self_of_not_mem hv1
      · exact monomial_mul_var_eraseVar hv1
    have h2 : monoEraseVar v (lift m₂) = m₂ := by
      dsimp only [lift]
      split
      · exact monomial_eraseVar_self_of_not_mem hv2
      · exact monomial_mul_var_eraseVar hv2
    rw [h1, h2] at he
    exact he

private theorem not_mem_restrictVar_coeff_ne_zero {n : Nat} (v : Fin n) (b : Bool)
    (p : QMLPoly n) {m : Monomial n} (h : (qmlRestrictVar v b p).coeff m ≠ 0) : v ∉ m.vars := by
  cases b
  · rw [coeff_restrictVar_false] at h
    intro hv; simp [hv] at h
  · rw [coeff_restrictVar_true] at h
    intro hv; simp [hv] at h

private theorem not_mem_restrictQMLPoly_of_mem {n : Nat} (ρ : List (Fin n × Bool))
    (p : QMLPoly n) {vb : Fin n × Bool} (hvb : vb ∈ ρ) :
    ∀ {m : Monomial n}, m ∈ (restrictQMLPoly ρ p).distinctMonos → vb.1 ∉ m.vars := by
  induction ρ generalizing p with
  | nil => cases hvb
  | cons hd rest ih =>
      intro m hm
      rw [restrictQMLPoly, List.foldr_cons] at hm
      change m ∈ (qmlRestrictVar hd.1 hd.2 (restrictQMLPoly rest p)).distinctMonos at hm
      rcases List.mem_cons.mp hvb with rfl | hmem
      · exact not_mem_restrictVar_coeff_ne_zero vb.1 vb.2 _
          ((QMLPoly.mem_distinctMonos_iff _ _).mp hm)
      · intro hmv
        have hnz : (restrictQMLPoly rest p).coeff m ≠ 0 ∨
            (hd.2 = true ∧ (restrictQMLPoly rest p).coeff (m.mul (Monomial.var hd.1)) ≠ 0) := by
          have hc := (QMLPoly.mem_distinctMonos_iff _ _).mp hm
          cases hdb : hd.2
          · rw [hdb, coeff_restrictVar_false] at hc
            split at hc <;> [exact absurd rfl hc; exact Or.inl hc]
          · rw [hdb, coeff_restrictVar_true] at hc
            split at hc
            · exact absurd rfl hc
            · by_cases h1 : (restrictQMLPoly rest p).coeff m = 0
              · right; refine ⟨rfl, fun h2 => hc ?_⟩; rw [h1, h2, zero_add]
              · left; exact h1
        rcases hnz with hc | ⟨_, hc⟩
        · exact ih p hmem ((QMLPoly.mem_distinctMonos_iff _ _).mpr hc) hmv
        · have hv' : vb.1 ∈ (m.mul (Monomial.var hd.1)).vars := by
            rw [Monomial.mem_mul]; exact Or.inl hmv
          exact ih p hmem ((QMLPoly.mem_distinctMonos_iff _ (m.mul (Monomial.var hd.1))).mpr hc) hv'

private def heavyCount {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) : Nat :=
  (polys.map (fun p => (heavyMonos k (restrictQMLPoly ρ p)).length)).sum

private def heavyVarLists {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) : List (List (Fin n)) :=
  polys.flatMap (fun p => (heavyMonos k (restrictQMLPoly ρ p)).map Monomial.vars)

private theorem heavyVarLists_length {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) :
    (heavyVarLists k polys ρ).length = heavyCount k polys ρ := by
  dsimp only [heavyVarLists, heavyCount]
  induction polys with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]

private theorem heavyVarLists_filter_length {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) (v : Fin n) :
    ((heavyVarLists k polys ρ).filter (fun vs => decide (v ∈ vs))).length =
      (polys.map (fun p => ((heavyMonos k (restrictQMLPoly ρ p)).filter
        (fun m => decide (v ∈ m.vars))).length)).sum := by
  dsimp only [heavyVarLists]
  induction polys with
  | nil => simp
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons, ih]
      congr 1
      induction heavyMonos k (restrictQMLPoly ρ p) with
      | nil => simp
      | cons m ms ihms =>
          rw [List.map_cons, List.filter_cons, List.filter_cons]
          by_cases hv : v ∈ m.vars <;> simp [hv, ihms]

private theorem heavyCount_cons_false_le {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) (v : Fin n) :
    heavyCount k polys ((v, false) :: ρ) +
      ((heavyVarLists k polys ρ).filter (fun vs => decide (v ∈ vs))).length ≤
        heavyCount k polys ρ := by
  rw [heavyVarLists_filter_length]
  dsimp only [heavyCount]
  induction polys with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hstep : restrictQMLPoly ((v, false) :: ρ) p = qmlRestrictVar v false (restrictQMLPoly ρ p) :=
        rfl
      rw [hstep]
      have h1 := heavyMonos_restrictVar_false_le k v (restrictQMLPoly ρ p)
      omega

private theorem heavyCount_cons_true_le {n : Nat} (k : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) (v : Fin n) :
    heavyCount k polys ((v, true) :: ρ) ≤ heavyCount k polys ρ := by
  dsimp only [heavyCount]
  induction polys with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hstep : restrictQMLPoly ((v, true) :: ρ) p = qmlRestrictVar v true (restrictQMLPoly ρ p) :=
        rfl
      rw [hstep]
      have h1 := heavyMonos_restrictVar_true_le k v (restrictQMLPoly ρ p)
      omega

private theorem heavyMonos_length_le_heavyCount {n : Nat} (k : Nat) (ρ : List (Fin n × Bool))
    {p : QMLPoly n} :
    ∀ {qs : List (QMLPoly n)}, p ∈ qs →
      (heavyMonos k (restrictQMLPoly ρ p)).length ≤ heavyCount k qs ρ
  | [], hp => False.elim (by cases hp)
  | q :: rest, hp => by
      dsimp only [heavyCount]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · omega
      · have := heavyMonos_length_le_heavyCount k ρ hmem
        dsimp only [heavyCount] at this
        omega

private theorem heavyCount_pos_of_blocked {n D k : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (hk : 2 * k + 2 ≤ D) (π : SoSProof cnf)
    (ρ : List (Fin n × Bool)) (hρ : RespectsPartial E ρ) :
    1 ≤ heavyCount k (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) ρ := by
  let polys := π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)
  by_contra h0
  change ¬ 1 ≤ heavyCount k polys ρ at h0
  have hz : heavyCount k polys ρ = 0 := by omega
  have hall : ∀ p ∈ polys, (restrictQMLPoly ρ p).compress.maxDeg ≤ k := by
    intro p hp
    rw [← heavyMonos_empty_iff_compress_maxDeg_le]
    have hzero : (heavyMonos k (restrictQMLPoly ρ p)).length = 0 := by
      have hle := heavyMonos_length_le_heavyCount k ρ hp
      omega
    exact List.eq_nil_of_length_eq_zero hzero
  have hsq : ∀ t ∈ π.sqTerms, (restrictQMLPoly ρ t.poly).compress.maxDeg ≤ k := fun t ht =>
    hall t.poly (List.mem_append_left _ (List.mem_map_of_mem ht))
  have hax : ∀ t ∈ π.axTerms, (restrictQMLPoly ρ t.mult).compress.maxDeg ≤ k := fun t ht =>
    hall t.mult (List.mem_append_right _ (List.mem_map_of_mem ht))
  exact restricted_sos_blocked_by_pseudoExpectation E ρ hρ hk π hsq hax

private theorem heavyCount_nil_le_monomialSize {n k : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    heavyCount k (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) [] ≤ π.monomialSize := by
  dsimp only [heavyCount, restrictQMLPoly, List.foldr_nil, SoSProof.monomialSize]
  rw [List.map_append, List.sum_append]
  have hsum_foldl : ∀ {α : Type} (xs : List α) (f : α → Nat),
      (xs.map f).sum = xs.foldl (fun s x => s + f x) 0 := by
    intro α xs f
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.zero_add, ih]
        exact (foldl_add_shift rest f (f x)).symm
  rw [hsum_foldl (π.sqTerms.map (·.poly)), List.foldl_map]
  rw [hsum_foldl (π.axTerms.map (·.mult)), List.foldl_map]
  have hle_heavy : ∀ p : QMLPoly n, (heavyMonos k p).length ≤ p.distinctMonoCount :=
    fun p => List.length_filter_le _ _
  exact Nat.add_le_add
    (foldl_add_le_of_le π.sqTerms (fun t => (heavyMonos k t.poly).length)
      (fun t => t.poly.distinctMonoCount) (fun t _ => hle_heavy t.poly))
    (foldl_add_le_of_le π.axTerms (fun t => (heavyMonos k t.mult).length)
      (fun t => t.mult.distinctMonoCount) (fun t _ => hle_heavy t.mult))

private theorem dedupLits_fin_length_le {n : Nat} (vs : List (Fin n)) :
    (dedupLits vs).length ≤ n := by
  have hnd : (dedupLits vs).Nodup := nodup_dedupLits vs
  have hle := nodup_length_le_of_subset (dedupLits vs) (List.finRange n) hnd
    (fun v _ => List.mem_finRange v)
  simpa using hle

private theorem mem_dedupLits_map_fst_iff {n : Nat} (ρ : List (Fin n × Bool)) (v : Fin n) :
    v ∈ (dedupLits (ρ.map Prod.fst)) ↔ ∃ b : Bool, (v, b) ∈ ρ := by
  rw [mem_dedupLits, List.mem_map]
  constructor
  · rintro ⟨⟨w, b⟩, hmem, rfl⟩; exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩; exact ⟨(v, b), hmem, rfl⟩

private theorem heavy_var_not_in_partial {n k : Nat} (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) (v : Fin n)
    (hcnt : 1 ≤ ((heavyVarLists k polys ρ).filter (fun vs => decide (v ∈ vs))).length) :
    ∀ b : Bool, (v, b) ∉ ρ := by
  intro b hmem
  have hne : (heavyVarLists k polys ρ).filter (fun vs => decide (v ∈ vs)) ≠ [] := by
    intro he; rw [he, List.length_nil] at hcnt; omega
  obtain ⟨vs, hvs⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, decide_eq_true_eq] at hvs
  rcases List.mem_flatMap.mp hvs.1 with ⟨p, _, hmvs⟩
  rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
  have hm_dist : m ∈ (restrictQMLPoly ρ p).distinctMonos :=
    (QMLPoly.mem_distinctMonos_iff _ _).mpr (mem_heavyMonos_iff.mp hm).1
  exact not_mem_restrictQMLPoly_of_mem ρ p hmem hm_dist hvs.2

private theorem dedupLits_cons_length_of_not_mem {n : Nat} (v : Fin n) (vs : List (Fin n))
    (h : v ∉ vs) : (dedupLits (v :: vs)).length = (dedupLits vs).length + 1 := by
  have hnd1 : (v :: dedupLits vs).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => h (mem_dedupLits.mp hm), nodup_dedupLits vs⟩
  have hle1 : (v :: dedupLits vs).length ≤ (dedupLits (v :: vs)).length := by
    refine nodup_length_le_of_subset (v :: dedupLits vs) (dedupLits (v :: vs)) hnd1 ?_
    intro x hx
    rw [mem_dedupLits, List.mem_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (mem_dedupLits.mp hx')
  have hle2 : (dedupLits (v :: vs)).length ≤ (v :: dedupLits vs).length := by
    refine nodup_length_le_of_subset (dedupLits (v :: vs)) (v :: dedupLits vs)
      (nodup_dedupLits _) ?_
    intro x hx
    rw [mem_dedupLits, List.mem_cons] at hx
    rw [List.mem_cons]
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (mem_dedupLits.mpr hx')
  simp only [List.length_cons] at hle1 hle2
  omega

private theorem nat_div_add_ceil_mul {n k : Nat} :
    n ≤ ((n + k) / (k + 1)) * (k + 1) := by
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hdiv := Nat.div_add_mod (n + k) (k + 1)
  have hmod : (n + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt (n + k) hpos)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem sos_ratio_induction {n k : Nat} (hn : 0 < n) {cnf : CNF n} (π : SoSProof cnf) :
    ∀ (D : Nat) (remSlots : Nat) (E : SoSPseudoExpectation D cnf) (ρ : List (Fin n × Bool)),
      n - (dedupLits (ρ.map Prod.fst)).length ≤ remSlots →
      RespectsPartial E ρ → 2 * k + 2 ≤ D →
      2 ^ ((D - 2 * k - 2) / 2) ≤
        (heavyCount k (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) ρ) ^
          ((n + k) / (k + 1)) := by
  let polys := π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)
  let r := (n + k) / (k + 1)
  intro D
  induction D using Nat.strong_induction_on with
  | h D ihD =>
      intro remSlots
      induction remSlots with
      | zero =>
          intro E ρ hslots hρ hD
          by_cases hbase : D < 2 * k + 4
          · have hz : (D - 2 * k - 2) / 2 = 0 := by omega
            rw [hz, Nat.pow_zero]
            have hS := heavyCount_pos_of_blocked E hD π ρ hρ
            exact Nat.one_le_pow _ _ hS
          · exfalso
            have hS := heavyCount_pos_of_blocked E hD π ρ hρ
            change 1 ≤ heavyCount k polys ρ at hS
            have hne : heavyVarLists k polys ρ ≠ [] := by
              intro hemp
              have h0 := heavyVarLists_length k polys ρ
              rw [hemp, List.length_nil] at h0
              omega
            have hnd : ∀ vs ∈ heavyVarLists k polys ρ, vs.Nodup := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, _, rfl⟩
              exact nodup_of_isMonoSorted m.sorted
            have hlen : ∀ vs ∈ heavyVarLists k polys ρ, k < vs.length := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact (mem_heavyMonos_iff.mp hm).2
            obtain ⟨v, _, hcnt_pos⟩ := heavy_var_exists hn (heavyVarLists k polys ρ) hne hnd hlen
            have hnin : ∀ b, (v, b) ∉ ρ := heavy_var_not_in_partial polys ρ v hcnt_pos
            have hnin_fst : v ∉ ρ.map Prod.fst := by
              intro hm
              rcases List.mem_map.mp hm with ⟨⟨w, b⟩, hmem, rfl⟩
              exact hnin b hmem
            have hlen_gt := dedupLits_cons_length_of_not_mem v (ρ.map Prod.fst) hnin_fst
            have hle_n := dedupLits_fin_length_le (v :: ρ.map Prod.fst)
            omega
      | succ remSlots' ihRem =>
          intro E ρ hslots hρ hD
          by_cases hbase : D < 2 * k + 4
          · have hz : (D - 2 * k - 2) / 2 = 0 := by omega
            rw [hz, Nat.pow_zero]
            have hS := heavyCount_pos_of_blocked E hD π ρ hρ
            exact Nat.one_le_pow _ _ hS
          · have hD24 : 2 * k + 4 ≤ D := Nat.le_of_not_lt hbase
            have hS := heavyCount_pos_of_blocked E hD π ρ hρ
            change 1 ≤ heavyCount k polys ρ at hS
            have hne : heavyVarLists k polys ρ ≠ [] := by
              intro hemp
              have h0 := heavyVarLists_length k polys ρ
              rw [hemp, List.length_nil] at h0
              omega
            have hnd : ∀ vs ∈ heavyVarLists k polys ρ, vs.Nodup := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, _, rfl⟩
              exact nodup_of_isMonoSorted m.sorted
            have hlen : ∀ vs ∈ heavyVarLists k polys ρ, k < vs.length := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact (mem_heavyMonos_iff.mp hm).2
            obtain ⟨v, hv_ratio, hcnt_pos⟩ :=
              heavy_var_exists hn (heavyVarLists k polys ρ) hne hnd hlen
            have hnin : ∀ b, (v, b) ∉ ρ := heavy_var_not_in_partial polys ρ v hcnt_pos
            have hnin_fst : v ∉ ρ.map Prod.fst := by
              intro hm
              rcases List.mem_map.mp hm with ⟨⟨w, b⟩, hmem, rfl⟩
              exact hnin b hmem
            have hslots' :
                n - (dedupLits (((v, true) :: ρ).map Prod.fst)).length ≤ remSlots' := by
              simp only [List.map_cons]
              rw [dedupLits_cons_length_of_not_mem v (ρ.map Prod.fst) hnin_fst]
              omega
            have hslots'_f :
                n - (dedupLits (((v, false) :: ρ).map Prod.fst)).length ≤ remSlots' := hslots'
            have hnonneg_v : 0 ≤ E.eval (QMLPoly.ofLit ⟨v, false⟩) :=
              E.eval_ofLit_nonneg (by omega) ⟨v, false⟩
            rcases lt_or_eq_of_le hnonneg_v with hpos | hz
            · let E' := E.restrictFalse (by omega) v hpos
              have hρ' : RespectsPartial E' ((v, false) :: ρ) :=
                respectsPartial_restrictFalse E (by omega) v hpos hρ
              have hD' : D - 2 < D := by omega
              have hD'_ge : 2 * k + 2 ≤ D - 2 := by omega
              have hih := ihD (D - 2) hD' (n - (dedupLits (((v, false) :: ρ).map Prod.fst)).length)
                E' ((v, false) :: ρ) (Nat.le_refl _) hρ' hD'_ge
              let c := ((heavyVarLists k polys ρ).filter (fun vs => decide (v ∈ vs))).length
              let S' := heavyCount k polys ((v, false) :: ρ)
              let S := heavyCount k polys ρ
              have hSc : S' + c ≤ S := heavyCount_cons_false_le k polys ρ v
              have hr_mul : n ≤ r * (k + 1) := nat_div_add_ceil_mul
              have hS_rc : S ≤ r * c := by
                have h1 : (k + 1) * S ≤ n * c := by
                  have hlen_eq := heavyVarLists_length k polys ρ
                  change (k + 1) * (heavyVarLists k polys ρ).length ≤ n * c at hv_ratio
                  simpa [hlen_eq] using hv_ratio
                have h2 : n * c ≤ r * (k + 1) * c := Nat.mul_le_mul_right c hr_mul
                have h3 : (k + 1) * S ≤ (k + 1) * (r * c) := by
                  calc (k + 1) * S ≤ n * c := h1
                    _ ≤ r * (k + 1) * c := h2
                    _ = (k + 1) * (r * c) := by ring
                exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
              have hS'_rc : S' ≤ r * c := Nat.le_trans (by omega) hS_rc
              have hdb := nat_binomial_doubling (Nat.div_pos (by omega) (Nat.succ_pos k)) hS'_rc
              have hpow_le : (S' + c) ^ r ≤ S ^ r := Nat.pow_le_pow_left hSc r
              have hexp : (D - 2 * k - 2) / 2 = (D - 2 - 2 * k - 2) / 2 + 1 := by omega
              rw [hexp, Nat.pow_succ']
              exact Nat.le_trans (Nat.mul_le_mul_left 2 hih) (Nat.le_trans hdb hpow_le)
            · have hρ' : RespectsPartial E ((v, true) :: ρ) :=
                respectsPartial_cons_true E v hz.symm hρ
              have hih := ihRem E ((v, true) :: ρ) hslots' hρ' hD
              have hle : heavyCount k polys ((v, true) :: ρ) ≤ heavyCount k polys ρ :=
                heavyCount_cons_true_le k polys ρ v
              exact Nat.le_trans hih (Nat.pow_le_pow_left hle r)

/-- **Atserias–Hakoniemi (`SoS`) Size–Degree Trade-Off (`sos_degree_to_monomial_size_lb`):**
if `cnf` admits a degree-`D` `SoSPseudoExpectation`, then any `SoSProof cnf` of `monomialSize` `S`
and threshold `k` (`2 * k + 2 ≤ D`) satisfies
`2 ^ (((D - 2 * k - 2) / 2) / ((n + k) / (k + 1))) ≤ S`. -/
theorem sos_degree_to_monomial_size_lb {n D k : Nat} {cnf : CNF n} (hn : 0 < n)
    (E : SoSPseudoExpectation D cnf) (hk : 2 * k + 2 ≤ D) (π : SoSProof cnf) :
    2 ^ (((D - 2 * k - 2) / 2) / ((n + k) / (k + 1))) ≤ π.monomialSize := by
  let r := (n + k) / (k + 1)
  have hr_pos : 0 < r := Nat.div_pos (by omega) (Nat.succ_pos k)
  have hρ0 : RespectsPartial E [] := fun _ h => nomatch h
  have hind := sos_ratio_induction hn π D n E [] (by simp) hρ0 hk
  have hnil := heavyCount_nil_le_monomialSize (k := k) π
  have hcomb : 2 ^ ((D - 2 * k - 2) / 2) ≤ π.monomialSize ^ r :=
    Nat.le_trans hind (Nat.pow_le_pow_left hnil r)
  let q := ((D - 2 * k - 2) / 2) / r
  have hq_mul : q * r ≤ (D - 2 * k - 2) / 2 := Nat.div_mul_le_self _ _
  have hpow : (2 ^ q) ^ r ≤ π.monomialSize ^ r := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hq_mul) hcomb
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hr_pos)).mp hpow

/-- Clean quadratic corollary of `sos_degree_to_monomial_size_lb` (setting `k = (D - 2) / 4`):
if `4 ≤ D`, any `SoSProof cnf` satisfies
`2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize`. -/
theorem sos_degree_to_monomial_size_lb_quad {n D : Nat} {cnf : CNF n} (hn : 0 < n) (hD : 4 ≤ D)
    (E : SoSPseudoExpectation D cnf) (π : SoSProof cnf) :
    2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize := by
  let k := (D - 2) / 4
  have hk : 2 * k + 2 ≤ D := by dsimp only [k]; omega
  have hlb := sos_degree_to_monomial_size_lb hn E hk π
  have hexp : ((D - 2) / 4) ^ 2 / (2 * (n + D)) ≤
      ((D - 2 * k - 2) / 2) / ((n + k) / (k + 1)) := by
    by_cases hk0 : k = 0
    · change k ^ 2 / (2 * (n + D)) ≤ ((D - 2 * k - 2) / 2) / ((n + k) / (k + 1))
      rw [hk0]
      simp
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have h1 : k ≤ (D - 2 * k - 2) / 2 := by dsimp only [k]; omega
      have hr_pos : 0 < (n + k) / (k + 1) := Nat.div_pos (by omega) (Nat.succ_pos k)
      have hdiv_ub : (n + k) / (k + 1) ≤ (n + D) / k := by
        calc (n + k) / (k + 1) ≤ (n + k) / k := Nat.div_le_div_left (Nat.le_succ k) hk_pos
          _ ≤ (n + D) / k := Nat.div_le_div_right (by omega)
      have hstep : k / ((n + D) / k) ≤ ((D - 2 * k - 2) / 2) / ((n + k) / (k + 1)) :=
        Nat.le_trans (Nat.div_le_div_left hdiv_ub hr_pos) (Nat.div_le_div_right h1)
      have hq_pos : 0 < (n + D) / k := Nat.div_pos (by dsimp only [k]; omega) hk_pos
      have hkm : ((n + D) / k) * k ≤ n + D := Nat.div_mul_le_self _ _
      have hdiv_eq : (k * k) / (2 * (n + D)) ≤ k / ((n + D) / k) := by
        calc (k * k) / (2 * (n + D)) ≤ (k * k) / (n + D) :=
              Nat.div_le_div_left (by omega) (by omega)
          _ ≤ (k * k) / (((n + D) / k) * k) :=
              Nat.div_le_div_left hkm (Nat.mul_pos hq_pos hk_pos)
          _ = k / ((n + D) / k) := by
              rw [Nat.mul_comm ((n + D) / k) k, Nat.mul_div_mul_left _ _ hk_pos]
      change k ^ 2 / (2 * (n + D)) ≤ _
      rw [Nat.pow_two k]
      exact Nat.le_trans hdiv_eq hstep
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hlb

/-! ## Section 3: Direct Sherali–Adams (`SAProof`) Size–Degree Trade-Off -/

private theorem saPseudo_sub_junta_nonneg {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) :
    ∀ (ls : List (Lit n)) (K : JuntaTerm n), K.deg + ls.length ≤ d →
      0 ≤ E.eval K.toMLPoly - E.eval (K.toMLPoly.mul (JuntaTerm.mk ls).toMLPoly) := by
  intro ls
  induction ls with
  | nil =>
      intro K _
      have h1 : (K.toMLPoly.mul (JuntaTerm.mk []).toMLPoly).Equiv K.toMLPoly := by
        have hnil : (JuntaTerm.mk ([] : List (Lit n))).toMLPoly = MLPoly.one n := rfl
        rw [hnil]
        exact MLPoly.mul_one_equiv K.toMLPoly
      dsimp only [SAPseudoExpectation.eval]
      rw [evalLinear_eq_of_equiv E.mono h1]
      linarith
  | cons l rest ih =>
      intro K hdeg
      let Kl := K.mul (JuntaTerm.ofLit l)
      let Knl := K.mul (JuntaTerm.ofLit (negLit l))
      have hKnl_deg : Knl.deg ≤ d := by
        have h1 := JuntaTerm.deg_mul_le K (JuntaTerm.ofLit (negLit l))
        simp only [JuntaTerm.deg_ofLit, List.length_cons] at h1 hdeg
        dsimp only [Knl]
        omega
      have hKnl_nn : 0 ≤ E.eval Knl.toMLPoly := E.junta_nonneg Knl hKnl_deg
      have hsplit : E.eval Knl.toMLPoly + E.eval Kl.toMLPoly = E.eval K.toMLPoly := by
        have hadd : (Knl.toMLPoly.add Kl.toMLPoly).Equiv K.toMLPoly := by
          refine (MLPoly.equiv_add
            ((JuntaTerm.toMLPoly_mul_equiv K _).trans
              (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv _)))
            ((JuntaTerm.toMLPoly_mul_equiv K _).trans
              (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv _)))).trans ?_
          refine (MLPoly.mul_add_equiv K.toMLPoly (litPoly (negLit l)) (litPoly l)).symm.trans ?_
          refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (fun m => ?_)).trans
            (MLPoly.mul_one_equiv _)
          have hadd0 := litPoly_add_negLit_equiv l m
          rw [MLPoly.coeff_add] at hadd0 ⊢
          rw [add_comm]
          exact hadd0
        dsimp only [SAPseudoExpectation.eval]
        rw [← evalLinear_add]
        exact evalLinear_eq_of_equiv E.mono hadd
      have hKl_deg : Kl.deg + rest.length ≤ d := by
        have h1 := JuntaTerm.deg_mul_le K (JuntaTerm.ofLit l)
        simp only [JuntaTerm.deg_ofLit, List.length_cons] at h1 hdeg
        dsimp only [Kl]
        omega
      have ih' := ih Kl hKl_deg
      have hmul : (Kl.toMLPoly.mul (JuntaTerm.mk rest).toMLPoly).Equiv
          (K.toMLPoly.mul (JuntaTerm.mk (l :: rest)).toMLPoly) := by
        refine (MLPoly.equiv_mul ((JuntaTerm.toMLPoly_mul_equiv K (JuntaTerm.ofLit l)).trans
          (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv l)))
          (MLPoly.Equiv.refl _)).trans ?_
        refine (MLPoly.mul_assoc_equiv K.toMLPoly (litPoly l) (JuntaTerm.mk rest).toMLPoly).trans ?_
        refine MLPoly.equiv_mul (MLPoly.Equiv.refl _) ?_
        have hj : ((litPoly l).mul (JuntaTerm.mk rest).toMLPoly).Equiv
            ((JuntaTerm.ofLit l).mul ⟨rest⟩).toMLPoly :=
          (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l).symm (MLPoly.Equiv.refl _)).trans
            (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) ⟨rest⟩).symm
        refine hj.trans ?_
        exact JuntaTerm.toMLPoly_equiv_of_mem_iff (fun x => by simp [JuntaTerm.ofLit, JuntaTerm.mul])
      dsimp only [SAPseudoExpectation.eval] at hKnl_nn hsplit ih' ⊢
      rw [evalLinear_eq_of_equiv E.mono hmul] at ih'
      linarith

/-- Zero-loss literal annihilation for `SAPseudoExpectation`: if `E[litPoly l] = 0`, then
`E[litPoly l · J] = 0` for every `J` of degree `J.deg ≤ d - 1`. -/
theorem saPseudo_zero_annihilates {n d : Nat} {cnf : CNF n} (E : SAPseudoExpectation d cnf)
    (l : Lit n) (hz : E.eval (litPoly l) = 0) (J : JuntaTerm n) (hdeg : J.deg + 1 ≤ d) :
    E.eval ((litPoly l).mul J.toMLPoly) = 0 := by
  have hge0 : 0 ≤ E.eval ((litPoly l).mul J.toMLPoly) := by
    have heq : ((JuntaTerm.ofLit l).mul J).toMLPoly.Equiv ((litPoly l).mul J.toMLPoly) :=
      (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) J).trans
        (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l) (MLPoly.Equiv.refl _))
    dsimp only [SAPseudoExpectation.eval]
    rw [← evalLinear_eq_of_equiv E.mono heq]
    have hd_j : ((JuntaTerm.ofLit l).mul J).deg ≤ d := by
      have hm := JuntaTerm.deg_mul_le (JuntaTerm.ofLit l) J
      have hl : (JuntaTerm.ofLit l).deg = 1 := JuntaTerm.deg_ofLit l
      omega
    exact E.junta_nonneg ((JuntaTerm.ofLit l).mul J) hd_j
  have hsub := saPseudo_sub_junta_nonneg E (dedupLits J.lits) (JuntaTerm.ofLit l) (by
    simpa [JuntaTerm.deg_ofLit, JuntaTerm.deg] using Nat.add_comm 1 J.deg ▸ hdeg)
  have h1 : E.eval (JuntaTerm.ofLit l).toMLPoly = 0 := by
    dsimp only [SAPseudoExpectation.eval] at hz ⊢
    rw [evalLinear_eq_of_equiv E.mono (JuntaTerm.toMLPoly_ofLit_equiv l)]
    exact hz
  have h2 : ((JuntaTerm.ofLit l).toMLPoly.mul (JuntaTerm.mk (dedupLits J.lits)).toMLPoly).Equiv
      ((litPoly l).mul J.toMLPoly) := by
    refine MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l) ?_
    exact JuntaTerm.toMLPoly_equiv_of_mem_iff (fun x => mem_dedupLits)
  dsimp only [SAPseudoExpectation.eval] at hge0 h1 hsub ⊢
  rw [h1, evalLinear_eq_of_equiv E.mono h2] at hsub
  linarith

private theorem evalLinear_condition_aux {n : Nat} (μ : Monomial n → ℚ) (y : MLPoly n) (den : ℚ)
    (p : MLPoly n) :
    evalLinear (fun m => evalLinear μ (y.mul (MLPoly.ofMono m 1)) / den) p =
      evalLinear μ (y.mul p) / den := by
  have hm_eq : ∀ m : Monomial n,
      evalLinearQ μ ((QMLPoly.ofMLPoly y).mul (QMLPoly.ofMono m 1)) =
        evalLinear μ (y.mul (MLPoly.ofMono m 1)) := by
    intro m
    have hq : (QMLPoly.ofMono m 1).Equiv (QMLPoly.ofMLPoly (MLPoly.ofMono m 1)) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a
      rw [QMLPoly.evalQ_ofMLPoly]
      have hmo : (MLPoly.ofMono m (1 : Int)) = ⟨[(m, 1)]⟩ := rfl
      have hqm : (QMLPoly.ofMono m (1 : ℚ)) = ⟨[(m, 1)]⟩ := by
        dsimp only [QMLPoly.ofMono]
        simp only [one_ne_zero, ↓reduceIte]
      rw [hmo, hqm, QMLPoly.evalQ, ratSum_cons, ratSum_nil, add_zero, one_mul]
      dsimp only [MLPoly.eval, ThresholdAndNaturalProofsFrontier.intSum]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      cases hm : m.eval a
      · simp [monoEvalQ, hm]
      · simp [monoEvalQ, hm]
    rw [evalLinearQ_eq_of_equiv μ (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hq),
      evalLinearQ_eq_of_equiv μ (QMLPoly.ofMLPoly_mul_equiv y (MLPoly.ofMono m 1)).symm,
      evalLinearQ_ofMLPoly]
  rw [← evalLinearQ_ofMLPoly, ← evalLinearQ_ofMLPoly μ (y.mul p),
    evalLinearQ_eq_of_equiv μ (QMLPoly.ofMLPoly_mul_equiv y p),
    evalLinearQ_mul_ofMono_expand μ (QMLPoly.ofMLPoly y) (QMLPoly.ofMLPoly p)]
  change ratSum (QMLPoly.ofMLPoly p).terms
      (fun mc => mc.2 * (evalLinear μ (y.mul (MLPoly.ofMono mc.1 1)) / den)) =
    ratSum (QMLPoly.ofMLPoly p).terms
      (fun mc => mc.2 * evalLinearQ μ ((QMLPoly.ofMLPoly y).mul (QMLPoly.ofMono mc.1 1))) / den
  induction (QMLPoly.ofMLPoly p).terms with
  | nil => simp [ratSum_nil, zero_div]
  | cons mc rest ih =>
      rw [ratSum_cons, ratSum_cons, hm_eq mc.1, ih]
      ring

/-- Conditioning a degree-`d` `SAPseudoExpectation` (`1 ≤ d`) on literal `l` (`E[litPoly l] > 0`),
yielding a degree-`d - 1` `SAPseudoExpectation`. -/
def saPseudo_condition {n d : Nat} {cnf : CNF n} (E : SAPseudoExpectation d cnf)
    (hd : 1 ≤ d) (l : Lit n) (hpos : 0 < E.eval (litPoly l)) :
    SAPseudoExpectation (d - 1) cnf where
  mono m := E.eval ((litPoly l).mul (MLPoly.ofMono m 1)) / E.eval (litPoly l)
  norm_one := by
    dsimp only [SAPseudoExpectation.eval]
    rw [evalLinear_condition_aux]
    have hmul : ((litPoly l).mul (MLPoly.one n)).Equiv (litPoly l) := MLPoly.mul_one_equiv _
    rw [evalLinear_eq_of_equiv E.mono hmul]
    exact div_self (ne_of_gt hpos)
  junta_nonneg J hJ := by
    dsimp only [SAPseudoExpectation.eval]
    rw [evalLinear_condition_aux]
    have hmul : ((litPoly l).mul J.toMLPoly).Equiv ((JuntaTerm.ofLit l).mul J).toMLPoly :=
      (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l).symm (MLPoly.Equiv.refl _)).trans
        (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) J).symm
    rw [evalLinear_eq_of_equiv E.mono hmul]
    have hdeg : ((JuntaTerm.ofLit l).mul J).deg ≤ d := by
      have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit l) J
      simp only [JuntaTerm.deg_ofLit] at this
      omega
    exact div_nonneg (E.junta_nonneg ((JuntaTerm.ofLit l).mul J) hdeg) (le_of_lt hpos)
  axiom_nonneg c hc J hJ := by
    dsimp only [SAPseudoExpectation.eval]
    rw [evalLinear_condition_aux]
    have hmul : ((litPoly l).mul (J.toMLPoly.mul (clausePoly c))).Equiv
        (((JuntaTerm.ofLit l).mul J).toMLPoly.mul (clausePoly c)) := by
      refine (MLPoly.mul_assoc_equiv _ _ _).symm.trans ?_
      refine MLPoly.equiv_mul ?_ (MLPoly.Equiv.refl _)
      exact (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l).symm (MLPoly.Equiv.refl _)).trans
        (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) J).symm
    rw [evalLinear_eq_of_equiv E.mono hmul]
    have hdeg : ((JuntaTerm.ofLit l).mul J).deg + clauseAxDeg c ≤ d := by
      have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit l) J
      simp only [JuntaTerm.deg_ofLit] at this
      omega
    exact div_nonneg (E.axiom_nonneg c hc ((JuntaTerm.ofLit l).mul J) hdeg) (le_of_lt hpos)

/-- Explicit formula for `(saPseudo_condition E hd l hpos).eval p`. -/
theorem saPseudo_condition_eval {n d : Nat} {cnf : CNF n} (E : SAPseudoExpectation d cnf)
    (hd : 1 ≤ d) (l : Lit n) (hpos : 0 < E.eval (litPoly l)) (p : MLPoly n) :
    (saPseudo_condition E hd l hpos).eval p = E.eval ((litPoly l).mul p) / E.eval (litPoly l) :=
  evalLinear_condition_aux E.mono (litPoly l) (E.eval (litPoly l)) p

/-- Every literal `l` has non-negative pseudo-expectation `0 ≤ E.eval (litPoly l)` when `1 ≤ d`. -/
theorem saPseudo_eval_litPoly_nonneg {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (hd : 1 ≤ d) (l : Lit n) :
    0 ≤ E.eval (litPoly l) := by
  dsimp only [SAPseudoExpectation.eval]
  rw [← evalLinear_eq_of_equiv E.mono (JuntaTerm.toMLPoly_ofLit_equiv l)]
  exact E.junta_nonneg (JuntaTerm.ofLit l) (by simp; omega)

/-- Complementary literals sum to `1`: `E[litPoly ⟨v, true⟩] + E[litPoly ⟨v, false⟩] = 1`. -/
theorem saPseudo_eval_pos_add_neg {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (v : Fin n) :
    E.eval (litPoly ⟨v, true⟩) + E.eval (litPoly ⟨v, false⟩) = 1 := by
  have heq : ((litPoly ⟨v, true⟩).add (litPoly ⟨v, false⟩)).Equiv (MLPoly.one n) :=
    litPoly_add_negLit_equiv ⟨v, true⟩
  dsimp only [SAPseudoExpectation.eval]
  rw [← evalLinear_add]
  have h := evalLinear_eq_of_equiv E.mono heq
  simpa [SAPseudoExpectation.eval, E.norm_one] using h

/-- Compatibility of partial assignment `ρ` with `E : SAPseudoExpectation d cnf`. -/
def RespectsPartialSA {n d : Nat} {cnf : CNF n} (E : SAPseudoExpectation d cnf)
    (ρ : List (Fin n × Bool)) : Prop :=
  ∀ p ∈ ρ, E.eval (litPoly ⟨p.1, !p.2⟩) = 0

private theorem respectsPartialSA_condition {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (hd : 2 ≤ d) (v : Fin n) (b : Bool)
    (hpos : 0 < E.eval (litPoly ⟨v, b⟩)) {ρ : List (Fin n × Bool)} (hρ : RespectsPartialSA E ρ) :
    RespectsPartialSA (saPseudo_condition E (Nat.le_trans (by decide) hd) ⟨v, b⟩ hpos)
      ((v, b) :: ρ) := by
  intro vb hvb
  rw [saPseudo_condition_eval]
  rcases List.mem_cons.mp hvb with rfl | hmem
  · have hmul : ((litPoly ⟨v, b⟩).mul (litPoly ⟨v, !b⟩)).Equiv (MLPoly.zero n) :=
      litPoly_mul_negLit_equiv ⟨v, b⟩
    dsimp only [SAPseudoExpectation.eval]
    rw [evalLinear_eq_of_equiv E.mono hmul]
    have hz0 : evalLinear E.mono (MLPoly.zero n) = 0 := rfl
    rw [hz0, zero_div]
  · have hmul : ((litPoly ⟨v, b⟩).mul (litPoly ⟨vb.1, !vb.2⟩)).Equiv
        ((litPoly ⟨vb.1, !vb.2⟩).mul (JuntaTerm.ofLit ⟨v, b⟩).toMLPoly) :=
      (MLPoly.mul_comm_equiv _ _).trans
        (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv ⟨v, b⟩).symm)
    have h0 := evalLinear_eq_of_equiv E.mono hmul
    have hz := saPseudo_zero_annihilates E ⟨vb.1, !vb.2⟩ (hρ vb hmem)
      (JuntaTerm.ofLit ⟨v, b⟩) (by have hdl := JuntaTerm.deg_ofLit ⟨v, b⟩; omega)
    dsimp only [SAPseudoExpectation.eval] at hz ⊢
    rw [h0, hz, zero_div]

private theorem respectsPartialSA_cons_zero {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (v : Fin n) (b : Bool)
    (hzero : E.eval (litPoly ⟨v, !b⟩) = 0) {ρ : List (Fin n × Bool)} (hρ : RespectsPartialSA E ρ) :
    RespectsPartialSA E ((v, b) :: ρ) := by
  intro vb hvb
  rcases List.mem_cons.mp hvb with rfl | hmem
  · exact hzero
  · exact hρ vb hmem

private def juntaConsistent {n : Nat} (ρ : List (Fin n × Bool)) (J : JuntaTerm n) : Bool :=
  !J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits))

private def survVarsSA {n : Nat} (ρ : List (Fin n × Bool)) (J : JuntaTerm n) : List (Fin n) :=
  dedupLits ((J.lits.filter (fun l => !ρ.any (fun p => p.1 == l.var))).map (·.var))

private def restrictJuntaSA {n : Nat} (ρ : List (Fin n × Bool)) (J : JuntaTerm n) : JuntaTerm n :=
  ⟨J.lits.filter (fun l => !ρ.any (fun p => p.1 == l.var))⟩

private theorem restrictJuntaSA_deg_le_survVarsSA {n : Nat} (ρ : List (Fin n × Bool))
    (J : JuntaTerm n) (hc : juntaConsistent ρ J = true) :
    (restrictJuntaSA ρ J).deg ≤ (survVarsSA ρ J).length := by
  dsimp only [JuntaTerm.deg, survVarsSA, restrictJuntaSA]
  refine nodup_length_le_of_injOn (dedupLits _) (dedupLits _) (·.var)
    (nodup_dedupLits _) ?_ ?_
  · intro l hl
    rw [mem_dedupLits] at hl ⊢
    exact List.mem_map_of_mem hl
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_dedupLits, List.mem_filter] at hl₁ hl₂
    rcases l₁ with ⟨v₁, s₁⟩
    rcases l₂ with ⟨v₂, s₂⟩
    dsimp only at heq
    subst heq
    cases hs : (s₁ == s₂)
    · exfalso
      have hne : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp at hs ⊢
      subst hne
      dsimp only [juntaConsistent] at hc
      have hany : J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits)) =
          true := by
        refine List.any_eq_true.mpr ⟨⟨v₁, s₁⟩, hl₁.1, ?_⟩
        simp [negLit, hl₂.1]
      rw [hany] at hc
      cases hc
    · have : s₁ = s₂ := eq_of_beq hs
      subst this; rfl

private theorem saPseudo_zero_annihilates_clause {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (l : Lit n) (hz : E.eval (litPoly l) = 0)
    (c : Clause n) (J : JuntaTerm n) (hdeg : J.deg + clauseAxDeg c + 1 ≤ d) :
    E.eval ((litPoly l).mul (J.toMLPoly.mul (clausePoly c))) = 0 := by
  cases c with
  | nil =>
      have hneg1 : (QMLPoly.ofMLPoly ((litPoly l).mul (J.toMLPoly.mul (clausePoly [])))).Equiv
          ((QMLPoly.ofMLPoly ((litPoly l).mul J.toMLPoly)).scale (-1)) := by
        apply qmlPoly_equiv_of_evalQ_eq
        intro a
        rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_scale, QMLPoly.evalQ_ofMLPoly]
        dsimp only [clausePoly]
        simp only [MLPoly.eval_mul]
        rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _) a, MLPoly.eval_add,
          List.foldr_nil, MLPoly.eval_zero, MLPoly.eval_const, zero_add]
        push_cast
        ring
      dsimp only [SAPseudoExpectation.eval]
      rw [← evalLinearQ_ofMLPoly, evalLinearQ_eq_of_equiv E.mono hneg1, evalLinearQ_scale,
        evalLinearQ_ofMLPoly]
      have h0 := saPseudo_zero_annihilates E l hz J (by omega)
      dsimp only [SAPseudoExpectation.eval] at h0
      rw [h0, mul_zero]
  | cons l₀ rest =>
      have hax1 : clauseAxDeg (l₀ :: rest) = 1 := rfl
      rw [hax1] at hdeg
      have hsplit_q :
          (QMLPoly.ofMLPoly ((litPoly l).mul (J.toMLPoly.mul (clausePoly (l₀ :: rest))))).Equiv
            ((QMLPoly.ofMLPoly ((litPoly l).mul (J.toMLPoly.mul ((l₀ :: rest).foldr
              (fun x acc => (litPoly x).add acc) (MLPoly.zero n))))).add
              ((QMLPoly.ofMLPoly ((litPoly l).mul J.toMLPoly)).scale (-1))) := by
        apply qmlPoly_equiv_of_evalQ_eq
        intro a
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_ofMLPoly,
          QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly]
        dsimp only [clausePoly]
        simp only [MLPoly.eval_mul]
        rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _) a, MLPoly.eval_add, MLPoly.eval_const]
        push_cast
        ring
      dsimp only [SAPseudoExpectation.eval]
      rw [← evalLinearQ_ofMLPoly, evalLinearQ_eq_of_equiv E.mono hsplit_q, evalLinearQ_add,
        evalLinearQ_scale, evalLinearQ_ofMLPoly, evalLinearQ_ofMLPoly]
      have h1 : E.eval ((litPoly l).mul J.toMLPoly) = 0 :=
        saPseudo_zero_annihilates E l hz J (by omega)
      dsimp only [SAPseudoExpectation.eval] at h1
      have h2 : ∀ ls : Clause n, E.eval ((litPoly l).mul (J.toMLPoly.mul
          (ls.foldr (fun x acc => (litPoly x).add acc) (MLPoly.zero n)))) = 0 := by
        intro ls
        induction ls with
        | nil =>
            dsimp only [List.foldr]
            have hz0 : (QMLPoly.ofMLPoly ((litPoly l).mul (J.toMLPoly.mul (MLPoly.zero n)))).Equiv
                (QMLPoly.zero n) := by
              apply qmlPoly_equiv_of_evalQ_eq
              intro a
              simp [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_mul, MLPoly.eval_zero]
            dsimp only [SAPseudoExpectation.eval]
            rw [← evalLinearQ_ofMLPoly, evalLinearQ_eq_of_equiv E.mono hz0, evalLinearQ_zero]
        | cons x xs ihxs =>
            simp only [List.foldr_cons]
            have hadd : ((litPoly l).mul (J.toMLPoly.mul ((litPoly x).add
                (xs.foldr (fun y acc => (litPoly y).add acc) (MLPoly.zero n))))).Equiv
                (((litPoly l).mul (J.mul (JuntaTerm.ofLit x)).toMLPoly).add
                  ((litPoly l).mul (J.toMLPoly.mul
                    (xs.foldr (fun y acc => (litPoly y).add acc) (MLPoly.zero n))))) := by
              refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (MLPoly.mul_add_equiv _ _ _)).trans ?_
              refine (MLPoly.mul_add_equiv _ _ _).trans ?_
              refine MLPoly.equiv_add ?_ (MLPoly.Equiv.refl _)
              exact MLPoly.equiv_mul (MLPoly.Equiv.refl _)
                ((MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv x).symm).trans
                  (JuntaTerm.toMLPoly_mul_equiv J (JuntaTerm.ofLit x)).symm)
            dsimp only [SAPseudoExpectation.eval] at ihxs ⊢
            rw [evalLinear_eq_of_equiv E.mono hadd, evalLinear_add, ihxs]
            have hx_deg : (J.mul (JuntaTerm.ofLit x)).deg + 1 ≤ d := by
              have := JuntaTerm.deg_mul_le J (JuntaTerm.ofLit x)
              simp only [JuntaTerm.deg_ofLit] at this
              omega
            have hx0 := saPseudo_zero_annihilates E l hz (J.mul (JuntaTerm.ofLit x)) hx_deg
            dsimp only [SAPseudoExpectation.eval] at hx0
            rw [hx0, add_zero]
      dsimp only [SAPseudoExpectation.eval] at h2
      rw [h2 (l₀ :: rest), h1]
      ring

private theorem saPseudo_eval_junta_restrict_eq {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (ρ : List (Fin n × Bool)) (hρ : RespectsPartialSA E ρ)
    (J : JuntaTerm n) (hdeg : J.deg ≤ d) :
    (juntaConsistent ρ J = false → E.eval J.toMLPoly = 0) ∧
    (juntaConsistent ρ J = true → E.eval J.toMLPoly = E.eval (restrictJuntaSA ρ J).toMLPoly) := by
  have hc_false : juntaConsistent ρ J = false → E.eval J.toMLPoly = 0 := by
    intro hcf
    dsimp only [juntaConsistent] at hcf
    have hany : J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits)) =
        true := by cases h : J.lits.any _ <;> simp_all
    rcases List.any_eq_true.mp hany with ⟨l₀, hl₀, hor⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    rcases hor with hρl | hneg
    · let J' : JuntaTerm n := ⟨(dedupLits J.lits).erase l₀⟩
      have hl₀_d : l₀ ∈ dedupLits J.lits := mem_dedupLits.mpr hl₀
      have hJ'_deg : J'.deg + 1 ≤ J.deg := by
        have h1 : (dedupLits J'.lits).length ≤ J'.lits.length :=
          nodup_length_le_of_subset (dedupLits J'.lits) J'.lits (nodup_dedupLits _)
            (fun x hx => mem_dedupLits.mp hx)
        have h2 : J'.lits.length + 1 = (dedupLits J.lits).length := by
          have := List.length_erase_of_mem hl₀_d
          have := List.length_pos_of_mem hl₀_d
          dsimp only [J']; omega
        dsimp only [JuntaTerm.deg]; omega
      have hmul : J.toMLPoly.Equiv ((litPoly l₀).mul J'.toMLPoly) := by
        have h1 : J.toMLPoly.Equiv ((JuntaTerm.ofLit l₀).mul J').toMLPoly :=
          JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => by
            dsimp only [JuntaTerm.ofLit, JuntaTerm.mul, J']
            simp only [List.singleton_append, List.mem_cons]
            by_cases hx : x = l₀
            · subst hx; simp [hl₀]
            · simp only [mem_erase_iff_of_nodup (nodup_dedupLits _) l₀ x, mem_dedupLits, hx,
                ne_eq, not_false_eq_true, and_true, false_or]
        exact h1.trans ((JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l₀) J').trans
          (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l₀) (MLPoly.Equiv.refl _)))
      dsimp only [SAPseudoExpectation.eval]
      rw [evalLinear_eq_of_equiv E.mono hmul]
      have hl0_zero : E.eval (litPoly l₀) = 0 := by
        simpa using hρ (l₀.var, !l₀.sign) hρl
      exact saPseudo_zero_annihilates E l₀ hl0_zero J' (by omega)
    · have h0 : J.toMLPoly.Equiv (MLPoly.zero n) := by
        have hl₀' := J.mul_litPoly_eq_zero_of_negLit_mem hneg
        have habs : J.toMLPoly.Equiv ((litPoly l₀).mul J.toMLPoly) := by
          have h1 : J.toMLPoly.Equiv ((JuntaTerm.ofLit l₀).mul J).toMLPoly :=
            JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => by
              simp [JuntaTerm.ofLit, JuntaTerm.mul]
              intro h; subst h; exact hl₀
          exact h1.trans ((JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l₀) J).trans
            (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l₀) (MLPoly.Equiv.refl _)))
        exact habs.trans hl₀'
      dsimp only [SAPseudoExpectation.eval]
      rw [evalLinear_eq_of_equiv E.mono h0]; rfl
  refine ⟨hc_false, fun hct => ?_⟩
  have heq_sub : ∀ (ls : List (Lit n)) (K : JuntaTerm n), K.deg + ls.length ≤ d →
      (∀ l ∈ ls, ∃ b, (l.var, b) ∈ ρ ∧ l.sign = b) →
      E.eval (K.toMLPoly.mul (JuntaTerm.mk ls).toMLPoly) = E.eval K.toMLPoly := by
    intro ls
    induction ls with
    | nil =>
        intro K _ _
        have h1 : (K.toMLPoly.mul (JuntaTerm.mk []).toMLPoly).Equiv K.toMLPoly := by
          have hnil : (JuntaTerm.mk ([] : List (Lit n))).toMLPoly = MLPoly.one n := rfl
          rw [hnil]
          exact MLPoly.mul_one_equiv K.toMLPoly
        exact evalLinear_eq_of_equiv E.mono h1
    | cons l rest ih =>
        intro K hk hsat
        rcases hsat l List.mem_cons_self with ⟨b, hmem, hsig⟩
        have hsplit : ((litPoly l).add (litPoly (negLit l))).Equiv (MLPoly.one n) :=
          litPoly_add_negLit_equiv l
        have hK1 : (K.toMLPoly.mul ((litPoly l).add (litPoly (negLit l)))).Equiv K.toMLPoly :=
          (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hsplit).trans (MLPoly.mul_one_equiv _)
        have hm1 : E.eval (K.toMLPoly.mul (litPoly (negLit l))) = 0 := by
          dsimp only [SAPseudoExpectation.eval]
          rw [evalLinear_eq_of_equiv E.mono (MLPoly.mul_comm_equiv _ _)]
          have hz_l : E.eval (litPoly (negLit l)) = 0 := by
            rcases l with ⟨v, s⟩
            dsimp only at hsig; subst s
            exact hρ (v, b) hmem
          exact saPseudo_zero_annihilates E (negLit l) hz_l K
            (by simp only [List.length_cons] at hk; omega)
        have hKl_eq : E.eval (K.toMLPoly.mul (litPoly l)) = E.eval K.toMLPoly := by
          have h1 := evalLinear_eq_of_equiv E.mono (hK1.symm.trans (MLPoly.mul_add_equiv _ _ _))
          rw [evalLinear_add] at h1
          dsimp only [SAPseudoExpectation.eval] at hm1 ⊢
          linarith
        let Kr := K.mul (JuntaTerm.ofLit l)
        have hKr_deg : Kr.deg + rest.length ≤ d := by
          have := JuntaTerm.deg_mul_le K (JuntaTerm.ofLit l)
          simp only [JuntaTerm.deg_ofLit, List.length_cons] at this hk
          dsimp only [Kr]
          omega
        have hih := ih Kr hKr_deg (fun x hx => hsat x (List.mem_cons_of_mem _ hx))
        have hmul_eq : (K.toMLPoly.mul (JuntaTerm.mk (l :: rest)).toMLPoly).Equiv
            (Kr.toMLPoly.mul (JuntaTerm.mk rest).toMLPoly) := by
          have hj : (JuntaTerm.mk (l :: rest)).toMLPoly.Equiv
              ((litPoly l).mul (JuntaTerm.mk rest).toMLPoly) :=
            (JuntaTerm.toMLPoly_equiv_of_mem_iff (fun x => by
              simp [JuntaTerm.ofLit, JuntaTerm.mul])).trans
              ((JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) ⟨rest⟩).trans
                (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l) (MLPoly.Equiv.refl _)))
          refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hj).trans ?_
          refine (MLPoly.mul_assoc_equiv _ _ _).symm.trans ?_
          refine MLPoly.equiv_mul ?_ (MLPoly.Equiv.refl _)
          exact ((MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv l).symm).trans
            (JuntaTerm.toMLPoly_mul_equiv K (JuntaTerm.ofLit l)).symm)
        dsimp only [SAPseudoExpectation.eval] at hih ⊢
        rw [evalLinear_eq_of_equiv E.mono hmul_eq, hih]
        have hKr_eq : Kr.toMLPoly.Equiv (K.toMLPoly.mul (litPoly l)) :=
          (JuntaTerm.toMLPoly_mul_equiv K (JuntaTerm.ofLit l)).trans
            (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv l))
        rw [evalLinear_eq_of_equiv E.mono hKr_eq]
        exact hKl_eq
  let dropped := (dedupLits J.lits).filter (fun l => ρ.any (fun p => p.1 == l.var))
  let kept := restrictJuntaSA ρ J
  have hJ_mul : J.toMLPoly.Equiv (kept.toMLPoly.mul (JuntaTerm.mk dropped).toMLPoly) := by
    refine (JuntaTerm.toMLPoly_equiv_of_mem_iff (J₂ := kept.mul ⟨dropped⟩) ?_).trans
      (JuntaTerm.toMLPoly_mul_equiv kept ⟨dropped⟩)
    intro l
    simp only [JuntaTerm.mul, List.mem_append, kept, restrictJuntaSA, dropped,
      List.mem_filter, mem_dedupLits]
    by_cases hρl : ρ.any (fun p => p.1 == l.var) = true
    · simp [hρl]
    · simp [hρl]
  have hdeg_sum : kept.deg + dropped.length ≤ d := by
    have hkept_sub : ∀ l ∈ dedupLits kept.lits, l ∈ (dedupLits J.lits).filter
        (fun x => !ρ.any (fun p => p.1 == x.var)) := fun l hl => by
      rw [mem_dedupLits] at hl
      rw [List.mem_filter, mem_dedupLits]
      exact List.mem_filter.mp hl
    have hkept_len : kept.deg ≤ ((dedupLits J.lits).filter
        (fun x => !ρ.any (fun p => p.1 == x.var))).length :=
      nodup_length_le_of_subset (dedupLits kept.lits)
        ((dedupLits J.lits).filter (fun x => !ρ.any (fun p => p.1 == x.var)))
        (nodup_dedupLits _) hkept_sub
    have hpart : ((dedupLits J.lits).filter (fun x => !ρ.any (fun p => p.1 == x.var))).length +
        dropped.length = (dedupLits J.lits).length := by
      dsimp only [dropped]
      induction dedupLits J.lits with
      | nil => simp
      | cons l ls ih =>
          rw [List.filter_cons, List.filter_cons]
          cases h : ρ.any (fun p => p.1 == l.var) <;> simp [h] <;> omega
    change kept.deg + dropped.length ≤ d
    have hJd : (dedupLits J.lits).length = J.deg := rfl
    omega
  have hsat_drop : ∀ l ∈ dropped, ∃ b, (l.var, b) ∈ ρ ∧ l.sign = b := by
    intro l hl
    rw [List.mem_filter, mem_dedupLits, List.any_eq_true] at hl
    rcases hl.2 with ⟨⟨w, b⟩, hmem, hw⟩
    have hw_eq : w = l.var := eq_of_beq hw
    subst hw_eq
    by_cases hsb : l.sign = b
    · exact ⟨b, hmem, hsb⟩
    · exfalso
      have hns : b = !l.sign := by
        cases hb : b <;> cases hs : l.sign <;> simp [hb, hs] at hsb ⊢
      subst hns
      dsimp only [juntaConsistent] at hct
      have hany : J.lits.any (fun x => decide ((x.var, !x.sign) ∈ ρ) || decide (negLit x ∈ J.lits)) =
          true := List.any_eq_true.mpr ⟨l, hl.1, by simp [hmem]⟩
      rw [hany] at hct
      cases hct
  dsimp only [SAPseudoExpectation.eval]
  rw [evalLinear_eq_of_equiv E.mono hJ_mul]
  exact heq_sub dropped kept hdeg_sum hsat_drop

private theorem evalLinearQ_saPseudo_zero_annihilates_mono {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (l : Lit n) (hz : E.eval (litPoly l) = 0)
    (m : Monomial n) (hdeg : m.deg + 1 ≤ d) :
    evalLinearQ E.mono ((QMLPoly.ofLit l).mul (QMLPoly.ofMono m 1)) = 0 := by
  let J : JuntaTerm n := ⟨m.vars.map (fun v => ⟨v, true⟩)⟩
  have hJ_deg : J.deg ≤ m.deg := by
    dsimp only [J, JuntaTerm.deg, Monomial.deg]
    have h1 := nodup_length_le_of_subset (dedupLits (m.vars.map (fun v => (⟨v, true⟩ : Lit n))))
      (m.vars.map (fun v => (⟨v, true⟩ : Lit n))) (nodup_dedupLits _) (fun x hx => mem_dedupLits.mp hx)
    rw [List.length_map] at h1
    exact h1
  have hJ_eq : (QMLPoly.ofMLPoly J.toMLPoly).Equiv (QMLPoly.ofMono m 1) := by
    apply qmlPoly_equiv_of_evalQ_eq
    intro a
    rw [QMLPoly.evalQ_ofMLPoly, J.toMLPoly_eval a]
    simp only [J, JuntaTerm.evalBool, List.all_map, QMLPoly.evalQ, QMLPoly.ofMono,
      one_ne_zero, ↓reduceIte, ratSum_cons, ratSum_nil, add_zero, one_mul, monoEvalQ]
    cases hm : m.eval a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ v ∈ m.vars, a v = false := by
        by_contra hall
        push Not at hall
        have ht : m.eval a = true := (monomial_eval_eq_true_iff m a).mpr (fun v hv => by
          cases hav : a v <;> simp_all)
        rw [ht] at hm; cases hm
      rcases hex with ⟨v, hv, hav⟩
      have hfalse : (m.vars.all (fun x => (Lit.mk x true).eval a)) = false := by
        by_contra hnt
        have h1 := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv
        simp [Lit.eval, hav] at h1
      have hfalse' : m.vars.all ((fun l : Lit n => l.eval a) ∘ fun v => ⟨v, true⟩) = false := by
        simpa [Function.comp_def] using hfalse
      rw [hfalse']
      simp
    · simp only [↓reduceIte]
      have htrue : (m.vars.all (fun x => (Lit.mk x true).eval a)) = true :=
        List.all_eq_true.mpr fun v hv => by
          simpa [Lit.eval] using (monomial_eval_eq_true_iff m a).mp hm v hv
      have htrue' : m.vars.all ((fun l : Lit n => l.eval a) ∘ fun v => ⟨v, true⟩) = true := by
        simpa [Function.comp_def] using htrue
      rw [htrue']
      simp
  have hmul_eq : ((QMLPoly.ofLit l).mul (QMLPoly.ofMono m 1)).Equiv
      (QMLPoly.ofMLPoly ((litPoly l).mul J.toMLPoly)) :=
    (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hJ_eq.symm).trans
      (QMLPoly.ofMLPoly_mul_equiv (litPoly l) J.toMLPoly).symm
  rw [evalLinearQ_eq_of_equiv E.mono hmul_eq, evalLinearQ_ofMLPoly]
  exact saPseudo_zero_annihilates E l hz J (by omega)

private theorem evalLinearQ_saPseudo_zero_annihilates {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (l : Lit n) (hz : E.eval (litPoly l) = 0)
    (q : QMLPoly n) (hdeg : q.maxDeg + 1 ≤ d) :
    evalLinearQ E.mono ((QMLPoly.ofLit l).mul q) = 0 := by
  have hdecomp : q.Equiv (q.terms.foldr (fun mc acc => (QMLPoly.ofMono mc.1 mc.2).add acc)
      (QMLPoly.zero n)) := by
    have hts : ∀ ts : List (Monomial n × ℚ), (QMLPoly.mk ts).Equiv
        (ts.foldr (fun mc acc => (QMLPoly.ofMono mc.1 mc.2).add acc) (QMLPoly.zero n)) := by
      intro ts m
      induction ts with
      | nil => rfl
      | cons mc rest ih =>
          simp only [List.foldr_cons, QMLPoly.coeff_add]
          rw [← ih]
          by_cases h0 : mc.2 = 0 <;> by_cases heq : mc.1 = m <;>
            simp [QMLPoly.coeff, ratSum_cons, ratSum_nil, QMLPoly.ofMono, h0, heq]
    exact hts q.terms
  have hmul_dec : ((QMLPoly.ofLit l).mul q).Equiv
      ((QMLPoly.ofLit l).mul (q.terms.foldr (fun mc acc => (QMLPoly.ofMono mc.1 mc.2).add acc)
        (QMLPoly.zero n))) := QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hdecomp
  rw [evalLinearQ_eq_of_equiv E.mono hmul_dec]
  clear hdecomp hmul_dec
  suffices hgen : ∀ ts : List (Monomial n × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg + 1 ≤ d) →
      evalLinearQ E.mono ((QMLPoly.ofLit l).mul
        (ts.foldr (fun mc acc => (QMLPoly.ofMono mc.1 mc.2).add acc) (QMLPoly.zero n))) = 0 from
    hgen q.terms (fun mc hmem hnz => by have := QMLPoly.deg_le_maxDeg_of_mem hmem hnz; omega)
  intro ts hts
  induction ts with
  | nil =>
      have hz0 : ((QMLPoly.ofLit l).mul (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
        qmlPoly_equiv_of_evalQ_eq fun a => by simp
      rw [List.foldr_nil, evalLinearQ_eq_of_equiv E.mono hz0, evalLinearQ_zero]
  | cons mc rest ih =>
      simp only [List.foldr_cons]
      have hadd : ((QMLPoly.ofLit l).mul ((QMLPoly.ofMono mc.1 mc.2).add
          (rest.foldr (fun x acc => (QMLPoly.ofMono x.1 x.2).add acc) (QMLPoly.zero n)))).Equiv
          (((QMLPoly.ofLit l).mul (QMLPoly.ofMono mc.1 mc.2)).add
            ((QMLPoly.ofLit l).mul (rest.foldr (fun x acc => (QMLPoly.ofMono x.1 x.2).add acc)
              (QMLPoly.zero n)))) := QMLPoly.mul_add_equiv _ _ _
      rw [evalLinearQ_eq_of_equiv E.mono hadd, evalLinearQ_add,
        ih (fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz), add_zero]
      by_cases h0 : mc.2 = 0
      · have hz_m : ((QMLPoly.ofLit l).mul (QMLPoly.ofMono mc.1 mc.2)).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by
            rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero]
            simp only [QMLPoly.ofMono, h0, ↓reduceIte]
            show (QMLPoly.ofLit l).evalQ a * (QMLPoly.zero n).evalQ a = 0
            rw [QMLPoly.evalQ_zero, mul_zero]
        rw [evalLinearQ_eq_of_equiv E.mono hz_m, evalLinearQ_zero]
      · have hsc : ((QMLPoly.ofLit l).mul (QMLPoly.ofMono mc.1 mc.2)).Equiv
            (((QMLPoly.ofLit l).mul (QMLPoly.ofMono mc.1 1)).scale mc.2) :=
          (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) (qmlPoly_equiv_of_evalQ_eq fun a => by
            rw [QMLPoly.evalQ_scale]
            simp only [QMLPoly.ofMono, h0, ↓reduceIte, one_ne_zero, QMLPoly.evalQ,
              ratSum_cons, ratSum_nil, one_mul, add_zero])).trans
            (QMLPoly.mul_scale_equiv mc.2 _ _)
        rw [evalLinearQ_eq_of_equiv E.mono hsc, evalLinearQ_scale,
          evalLinearQ_saPseudo_zero_annihilates_mono E l hz mc.1 (hts mc List.mem_cons_self h0),
          mul_zero]

private theorem evalLinearQ_restrictVar_eq_of_saPseudo {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (v : Fin n) (b : Bool)
    (hzero : E.eval (litPoly ⟨v, !b⟩) = 0) (p : QMLPoly n) (hp : p.maxDeg ≤ d) :
    evalLinearQ E.mono (qmlRestrictVar v b p) = evalLinearQ E.mono p := by
  have hdec := qmlDerivVar_decomposition v p
  have hann : evalLinearQ E.mono ((QMLPoly.ofLit ⟨v, !b⟩).mul (qmlDerivVar v p)) = 0 := by
    rcases qmlDerivVar_deg_or_zero v p with hdeg | hz
    · exact evalLinearQ_saPseudo_zero_annihilates E ⟨v, !b⟩ hzero (qmlDerivVar v p) (by omega)
    · have h0 : ((QMLPoly.ofLit ⟨v, !b⟩).mul (qmlDerivVar v p)).Equiv (QMLPoly.zero n) :=
        qmlPoly_equiv_of_evalQ_eq fun a => by simp [QMLPoly.evalQ_eq_of_equiv hz]
      rw [evalLinearQ_eq_of_equiv E.mono h0, evalLinearQ_zero]
  cases b
  · have h := evalLinearQ_eq_of_equiv E.mono hdec.1
    rw [h, evalLinearQ_add]
    simp only [Bool.not_false] at hann
    linarith
  · have h := evalLinearQ_eq_of_equiv E.mono hdec.2
    rw [h, evalLinearQ_sub]
    simp only [Bool.not_true] at hann
    linarith

private theorem evalLinearQ_restrictQMLPoly_eq_of_saPseudo {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (ρ : List (Fin n × Bool)) (hρ : RespectsPartialSA E ρ)
    (p : QMLPoly n) (hp : p.maxDeg ≤ d) :
    evalLinearQ E.mono (restrictQMLPoly ρ p) = evalLinearQ E.mono p := by
  induction ρ generalizing p with
  | nil => rfl
  | cons vb rest ih =>
      simp only [restrictQMLPoly, List.foldr_cons]
      have hrest : RespectsPartialSA E rest := fun x hx => hρ x (List.mem_cons_of_mem _ hx)
      have hdeg_rest : (restrictQMLPoly rest p).maxDeg ≤ d :=
        Nat.le_trans (maxDeg_restrictQMLPoly_le rest p) hp
      exact (evalLinearQ_restrictVar_eq_of_saPseudo E vb.1 vb.2 (hρ vb List.mem_cons_self)
        (restrictQMLPoly rest p) hdeg_rest).trans (ih hrest p hp)

private theorem respectsPartialSA_unique {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) {ρ : List (Fin n × Bool)} (hρ : RespectsPartialSA E ρ)
    {v : Fin n} {b₁ b₂ : Bool} (h1 : (v, b₁) ∈ ρ) (h2 : (v, b₂) ∈ ρ) : b₁ = b₂ := by
  by_contra hne
  have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
  subst hb
  have e1 := hρ (v, b₁) h1
  have e2 := hρ (v, !b₁) h2
  have hsum := saPseudo_eval_pos_add_neg E v
  cases b₁ <;> simp_all

private theorem assignUpdate_mem_of_unique {n : Nat} {ρ : List (Fin n × Bool)}
    (huniq : ∀ {v : Fin n} {b₁ b₂ : Bool}, (v, b₁) ∈ ρ → (v, b₂) ∈ ρ → b₁ = b₂)
    (a : Assignment n) {v : Fin n} {b : Bool} (hmem : (v, b) ∈ ρ) :
    assignUpdate ρ a v = b := by
  induction ρ generalizing a with
  | nil => cases hmem
  | cons vb rest ih =>
      simp only [assignUpdate, List.foldl_cons]
      have huniq_rest : ∀ {w : Fin n} {c₁ c₂ : Bool}, (w, c₁) ∈ rest → (w, c₂) ∈ rest → c₁ = c₂ :=
        fun h1 h2 => huniq (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rcases assignUpdate_eq_self_or_const rest v with hnone | ⟨c, hmc, hconst⟩
        · have h1 := hnone (assignSet v b a)
          simpa [assignUpdate, assignSet] using h1
        · have hbe : b = c := huniq List.mem_cons_self (List.mem_cons_of_mem _ hmc)
          rw [hbe]
          exact hconst (assignSet v c a)
      · exact ih huniq_rest (assignSet vb.1 vb.2 a) hrest

private theorem restrictQMLPoly_junta_equiv {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) {ρ : List (Fin n × Bool)} (hρ : RespectsPartialSA E ρ)
    (J : JuntaTerm n) :
    (juntaConsistent ρ J = false →
      (restrictQMLPoly ρ (QMLPoly.ofMLPoly J.toMLPoly)).Equiv (QMLPoly.zero n)) ∧
    (juntaConsistent ρ J = true →
      (restrictQMLPoly ρ (QMLPoly.ofMLPoly J.toMLPoly)).Equiv
        (restrictQMLPoly ρ (QMLPoly.ofMLPoly (restrictJuntaSA ρ J).toMLPoly))) := by
  have huniq : ∀ {v : Fin n} {b₁ b₂ : Bool}, (v, b₁) ∈ ρ → (v, b₂) ∈ ρ → b₁ = b₂ :=
    fun h1 h2 => respectsPartialSA_unique E hρ h1 h2
  constructor
  · intro hcf
    apply qmlPoly_equiv_of_evalQ_eq
    intro a
    rw [evalQ_restrictQMLPoly, QMLPoly.evalQ_ofMLPoly, J.toMLPoly_eval, QMLPoly.evalQ_zero]
    dsimp only [juntaConsistent] at hcf
    have hany : J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits)) =
        true := by cases h : J.lits.any _ <;> simp_all
    rcases List.any_eq_true.mp hany with ⟨l₀, hl₀, hor⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    have hjb : J.evalBool (assignUpdate ρ a) = false := by
      by_contra hnt
      have ht := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt)
      rcases hor with hρl | hneg
      · have h1 := ht l₀ hl₀
        have h2 := assignUpdate_mem_of_unique huniq a hρl
        simp [Lit.eval, h2] at h1
      · have h1 := ht l₀ hl₀
        have h2 := ht (negLit l₀) hneg
        cases hs : l₀.sign <;> simp [negLit, Lit.eval, hs] at h1 h2
        all_goals (rw [h1] at h2; cases h2)
    simp [hjb]
  · intro hct
    apply qmlPoly_equiv_of_evalQ_eq
    intro a
    rw [evalQ_restrictQMLPoly, evalQ_restrictQMLPoly, QMLPoly.evalQ_ofMLPoly,
      QMLPoly.evalQ_ofMLPoly, J.toMLPoly_eval, (restrictJuntaSA ρ J).toMLPoly_eval]
    have hjb : J.evalBool (assignUpdate ρ a) = (restrictJuntaSA ρ J).evalBool (assignUpdate ρ a) := by
      dsimp only [JuntaTerm.evalBool, restrictJuntaSA]
      cases h1 : J.lits.all (fun l => l.eval (assignUpdate ρ a))
      · symm
        by_contra hnt
        have ht := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt)
        have hfall : ∃ l ∈ J.lits, l.eval (assignUpdate ρ a) = false := by
          by_contra hno; push Not at hno
          have htr : J.lits.all (fun l => l.eval (assignUpdate ρ a)) = true :=
            List.all_eq_true.mpr fun l hl => by
              cases hlv : l.eval (assignUpdate ρ a) <;> simp_all
          rw [htr] at h1; cases h1
        rcases hfall with ⟨l₀, hl₀, hfl⟩
        by_cases hρl : ρ.any (fun p => p.1 == l₀.var) = true
        · rcases List.any_eq_true.mp hρl with ⟨⟨w, b⟩, hmem, hw⟩
          have hw_eq : w = l₀.var := eq_of_beq hw
          subst hw_eq
          by_cases hsb : l₀.sign = b
          · subst hsb
            have hau := assignUpdate_mem_of_unique huniq a hmem
            simp [Lit.eval, hau] at hfl
          · have hns : b = !l₀.sign := by
              cases hb : b <;> cases hs : l₀.sign <;> simp [hb, hs] at hsb ⊢
            subst hns
            dsimp only [juntaConsistent] at hct
            have hany : J.lits.any
                (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits)) = true :=
              List.any_eq_true.mpr ⟨l₀, hl₀, by simp [hmem]⟩
            rw [hany] at hct; cases hct
        · have hmem_f : l₀ ∈ J.lits.filter (fun l => !ρ.any (fun p => p.1 == l.var)) :=
            List.mem_filter.mpr ⟨hl₀, by simp [hρl]⟩
          have ht0 := ht l₀ hmem_f
          rw [ht0] at hfl; cases hfl
      · symm
        refine List.all_eq_true.mpr fun l hl => ?_
        exact List.all_eq_true.mp h1 l (List.mem_filter.mp hl).1
    simp [hjb]

private theorem restricted_sa_blocked_by_pseudoExpectation {n d k : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (ρ : List (Fin n × Bool)) (hρ : RespectsPartialSA E ρ)
    (hk : k + 1 ≤ d) (π : SAProof cnf)
    (hax : ∀ t ∈ π.axiomTerms, juntaConsistent ρ t.junta = true →
      (restrictJuntaSA ρ t.junta).deg ≤ k)
    (hju : ∀ h ∈ π.juntaTerms, juntaConsistent ρ h.junta = true →
      (restrictJuntaSA ρ h.junta).deg ≤ k) : False := by
  have href : (restrictQMLPoly ρ (QMLPoly.ofMLPoly (saCombPoly π.axiomTerms π.juntaTerms))).Equiv
      (QMLPoly.const n (-(π.denom : ℚ))) := by
    have heq := (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hq : (QMLPoly.ofMLPoly (saCombPoly π.axiomTerms π.juntaTerms)).Equiv
        (QMLPoly.const n (-(π.denom : ℚ))) :=
      (QMLPoly.ofMLPoly_equiv_of_equiv heq).trans (by
        simpa using QMLPoly.ofMLPoly_const_equiv (-(π.denom : Int)))
    exact (restrictQMLPoly_equiv_of_equiv ρ hq).trans (restrictQMLPoly_const_equiv ρ _)
  have hval : evalLinearQ E.mono
      (restrictQMLPoly ρ (QMLPoly.ofMLPoly (saCombPoly π.axiomTerms π.juntaTerms))) =
      -(π.denom : ℚ) := by
    rw [evalLinearQ_eq_of_equiv E.mono href, evalLinearQ_const, E.mono_one, mul_one]
  have hax_nn : ∀ ts : List (SAAxiomTerm n),
      ts.all (fun t => decide (t.clause ∈ cnf)) = true →
      (∀ t ∈ ts, juntaConsistent ρ t.junta = true → (restrictJuntaSA ρ t.junta).deg ≤ k) →
      0 ≤ evalLinearQ E.mono (restrictQMLPoly ρ (QMLPoly.ofMLPoly
        (ts.foldr (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)))) := by
    intro ts hvalid hdeg
    induction ts with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.ofMLPoly (MLPoly.zero n))).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_zero]
        rw [List.foldr_nil, evalLinearQ_eq_of_equiv E.mono hz, evalLinearQ_zero]
    | cons t rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        simp only [List.foldr_cons]
        let restPoly : MLPoly n := rest.foldr
          (fun x acc => ((x.junta.toMLPoly.mul (clausePoly x.clause)).scale x.coeff).add acc)
          (MLPoly.zero n)
        have hadd : (restrictQMLPoly ρ (QMLPoly.ofMLPoly (((t.junta.toMLPoly.mul
            (clausePoly t.clause)).scale t.coeff).add restPoly))).Equiv
            ((restrictQMLPoly ρ ((QMLPoly.ofMLPoly (t.junta.toMLPoly.mul
              (clausePoly t.clause))).scale (t.coeff : ℚ))).add
              (restrictQMLPoly ρ (QMLPoly.ofMLPoly restPoly))) := by
          refine (restrictQMLPoly_equiv_of_equiv ρ ((QMLPoly.ofMLPoly_add_equiv _ _).trans
            (QMLPoly.equiv_add (QMLPoly.ofMLPoly_scale_equiv _ _) (QMLPoly.Equiv.refl _)))).trans ?_
          exact restrictQMLPoly_add_equiv ρ _ _
        rw [evalLinearQ_eq_of_equiv E.mono hadd, evalLinearQ_add]
        apply add_nonneg
        · rw [evalLinearQ_eq_of_equiv E.mono (restrictQMLPoly_scale_equiv ρ _ _), evalLinearQ_scale]
          apply mul_nonneg (by exact_mod_cast Int.natCast_nonneg t.coeff)
          have hmul_q : (restrictQMLPoly ρ (QMLPoly.ofMLPoly
              (t.junta.toMLPoly.mul (clausePoly t.clause)))).Equiv
              ((restrictQMLPoly ρ (QMLPoly.ofMLPoly t.junta.toMLPoly)).mul
                (restrictQMLPoly ρ (QMLPoly.ofClause t.clause))) :=
            (restrictQMLPoly_equiv_of_equiv ρ (QMLPoly.ofMLPoly_mul_equiv _ _)).trans
              (restrictQMLPoly_mul_equiv ρ _ _)
          rw [evalLinearQ_eq_of_equiv E.mono hmul_q]
          by_cases hct : juntaConsistent ρ t.junta = true
          · let K := restrictJuntaSA ρ t.junta
            let P := (QMLPoly.ofMLPoly K.toMLPoly).mul (QMLPoly.ofClause t.clause)
            have hP_eq : ((restrictQMLPoly ρ (QMLPoly.ofMLPoly t.junta.toMLPoly)).mul
                (restrictQMLPoly ρ (QMLPoly.ofClause t.clause))).Equiv
                (restrictQMLPoly ρ P) :=
              (QMLPoly.equiv_mul ((restrictQMLPoly_junta_equiv E hρ t.junta).2 hct)
                (QMLPoly.Equiv.refl _)).trans (restrictQMLPoly_mul_equiv ρ _ _).symm
            rw [evalLinearQ_eq_of_equiv E.mono hP_eq]
            have hP_deg : P.maxDeg ≤ d := by
              have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofMLPoly K.toMLPoly) (QMLPoly.ofClause t.clause)
              have h2 : (QMLPoly.ofMLPoly K.toMLPoly).maxDeg ≤ K.deg :=
                Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) K.toMLPoly_maxDeg_le
              have h3 : (QMLPoly.ofClause t.clause).maxDeg ≤ clauseAxDeg t.clause :=
                QMLPoly.maxDeg_ofClause_le t.clause
              have h4 : clauseAxDeg t.clause ≤ 1 := by unfold clauseAxDeg; split <;> omega
              have h5 : K.deg ≤ k := hdeg t List.mem_cons_self hct
              dsimp only [P] at h1 ⊢
              omega
            rw [evalLinearQ_restrictQMLPoly_eq_of_saPseudo E ρ hρ P hP_deg]
            have hP_ml : P.Equiv (QMLPoly.ofMLPoly (K.toMLPoly.mul (clausePoly t.clause))) :=
              (QMLPoly.ofMLPoly_mul_equiv K.toMLPoly (clausePoly t.clause)).symm
            rw [evalLinearQ_eq_of_equiv E.mono hP_ml, evalLinearQ_ofMLPoly]
            have hax_d : K.deg + clauseAxDeg t.clause ≤ d := by
              have h4 : clauseAxDeg t.clause ≤ 1 := by unfold clauseAxDeg; split <;> omega
              have h5 : K.deg ≤ k := hdeg t List.mem_cons_self hct
              omega
            exact E.axiom_nonneg t.clause hvalid.1 K hax_d
          · have hcf : juntaConsistent ρ t.junta = false := Bool.eq_false_iff.mpr hct
            have hz : ((restrictQMLPoly ρ (QMLPoly.ofMLPoly t.junta.toMLPoly)).mul
                (restrictQMLPoly ρ (QMLPoly.ofClause t.clause))).Equiv (QMLPoly.zero n) :=
              (QMLPoly.equiv_mul ((restrictQMLPoly_junta_equiv E hρ t.junta).1 hcf)
                (QMLPoly.Equiv.refl _)).trans (qmlPoly_equiv_of_evalQ_eq fun a => by simp)
            rw [evalLinearQ_eq_of_equiv E.mono hz, evalLinearQ_zero]
        · exact ih hvalid.2 (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
  have hju_nn : ∀ hs : List (SAJuntaTerm n),
      (∀ h ∈ hs, juntaConsistent ρ h.junta = true → (restrictJuntaSA ρ h.junta).deg ≤ k) →
      0 ≤ evalLinearQ E.mono (restrictQMLPoly ρ (QMLPoly.ofMLPoly
        (hs.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)))) := by
    intro hs hdeg
    induction hs with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.ofMLPoly (MLPoly.zero n))).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_zero]
        rw [List.foldr_nil, evalLinearQ_eq_of_equiv E.mono hz, evalLinearQ_zero]
    | cons h rest ih =>
        simp only [List.foldr_cons]
        let restJuntaPoly : MLPoly n :=
          rest.foldr (fun x acc => (x.junta.toMLPoly.scale x.coeff).add acc) (MLPoly.zero n)
        have hadd : (restrictQMLPoly ρ (QMLPoly.ofMLPoly
            ((h.junta.toMLPoly.scale h.coeff).add restJuntaPoly))).Equiv
            ((restrictQMLPoly ρ ((QMLPoly.ofMLPoly h.junta.toMLPoly).scale (h.coeff : ℚ))).add
              (restrictQMLPoly ρ (QMLPoly.ofMLPoly restJuntaPoly))) := by
          refine (restrictQMLPoly_equiv_of_equiv ρ ((QMLPoly.ofMLPoly_add_equiv _ _).trans
            (QMLPoly.equiv_add (QMLPoly.ofMLPoly_scale_equiv _ _) (QMLPoly.Equiv.refl _)))).trans ?_
          exact restrictQMLPoly_add_equiv ρ _ _
        rw [evalLinearQ_eq_of_equiv E.mono hadd, evalLinearQ_add]
        apply add_nonneg
        · rw [evalLinearQ_eq_of_equiv E.mono (restrictQMLPoly_scale_equiv ρ _ _), evalLinearQ_scale]
          apply mul_nonneg (by exact_mod_cast Int.natCast_nonneg h.coeff)
          by_cases hct : juntaConsistent ρ h.junta = true
          · let K := restrictJuntaSA ρ h.junta
            rw [evalLinearQ_eq_of_equiv E.mono ((restrictQMLPoly_junta_equiv E hρ h.junta).2 hct)]
            have hK_deg : (QMLPoly.ofMLPoly K.toMLPoly).maxDeg ≤ d := by
              have h2 : (QMLPoly.ofMLPoly K.toMLPoly).maxDeg ≤ K.deg :=
                Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) K.toMLPoly_maxDeg_le
              have h5 : K.deg ≤ k := hdeg h List.mem_cons_self hct
              dsimp only [K] at h2 h5 ⊢
              omega
            rw [evalLinearQ_restrictQMLPoly_eq_of_saPseudo E ρ hρ _ hK_deg, evalLinearQ_ofMLPoly]
            have hK_d : K.deg ≤ d := by
              have h5 : K.deg ≤ k := hdeg h List.mem_cons_self hct
              dsimp only [K] at h5 ⊢
              omega
            exact E.junta_nonneg K hK_d
          · have hcf : juntaConsistent ρ h.junta = false := Bool.eq_false_iff.mpr hct
            rw [evalLinearQ_eq_of_equiv E.mono ((restrictQMLPoly_junta_equiv E hρ h.junta).1 hcf),
              evalLinearQ_zero]
        · exact ih (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
  have hnonneg : 0 ≤ evalLinearQ E.mono
      (restrictQMLPoly ρ (QMLPoly.ofMLPoly (saCombPoly π.axiomTerms π.juntaTerms))) := by
    unfold saCombPoly
    have hsplit : (restrictQMLPoly ρ (QMLPoly.ofMLPoly (_))).Equiv
        ((restrictQMLPoly ρ (QMLPoly.ofMLPoly (π.axiomTerms.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)))).add
          (restrictQMLPoly ρ (QMLPoly.ofMLPoly (π.juntaTerms.foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n))))) :=
      (restrictQMLPoly_equiv_of_equiv ρ (QMLPoly.ofMLPoly_add_equiv _ _)).trans
        (restrictQMLPoly_add_equiv ρ _ _)
    rw [evalLinearQ_eq_of_equiv E.mono hsplit, evalLinearQ_add]
    exact add_nonneg (hax_nn π.axiomTerms π.clauses_valid hax) (hju_nn π.juntaTerms hju)
  have hdp : (0 : ℚ) < (π.denom : ℚ) := by exact_mod_cast π.denom_pos
  linarith

private def heavyJuntasSA {n : Nat} (k : Nat) (juntas : List (JuntaTerm n))
    (ρ : List (Fin n × Bool)) : List (JuntaTerm n) :=
  juntas.filter (fun J => juntaConsistent ρ J && decide (k < (survVarsSA ρ J).length))

private theorem heavyJuntasSA_pos_of_blocked {n d k : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (hk : k + 1 ≤ d) (π : SAProof cnf)
    (ρ : List (Fin n × Bool)) (hρ : RespectsPartialSA E ρ) :
    1 ≤ (heavyJuntasSA k (π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)) ρ).length := by
  let juntas := π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)
  by_contra h0
  change ¬ 1 ≤ (heavyJuntasSA k juntas ρ).length at h0
  have he : heavyJuntasSA k juntas ρ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hall : ∀ J ∈ juntas, juntaConsistent ρ J = true → (restrictJuntaSA ρ J).deg ≤ k := by
    intro J hJ hct
    have hnotin : J ∉ heavyJuntasSA k juntas ρ := by rw [he]; simp
    have hnot_lt : ¬ (k < (survVarsSA ρ J).length) := by
      intro hlt
      apply hnotin
      exact List.mem_filter.mpr ⟨hJ, by simp [hct, hlt]⟩
    exact Nat.le_trans (restrictJuntaSA_deg_le_survVarsSA ρ J hct) (Nat.le_of_not_lt hnot_lt)
  exact restricted_sa_blocked_by_pseudoExpectation E ρ hρ hk π
    (fun t ht => hall t.junta (List.mem_append_left _ (List.mem_map_of_mem ht)))
    (fun h hh => hall h.junta (List.mem_append_right _ (List.mem_map_of_mem hh)))

private theorem juntaConsistent_cons_mono {n : Nat} (v : Fin n) (b : Bool)
    (ρ : List (Fin n × Bool)) (J : JuntaTerm n) :
    juntaConsistent ((v, b) :: ρ) J = true → juntaConsistent ρ J = true := by
  intro hc
  dsimp only [juntaConsistent] at hc ⊢
  by_contra hnt
  have hany : J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ρ) || decide (negLit l ∈ J.lits)) =
      true := by cases h : J.lits.any _ <;> simp_all
  rcases List.any_eq_true.mp hany with ⟨l, hl, hor⟩
  have hany2 : J.lits.any (fun l => decide ((l.var, !l.sign) ∈ ((v, b) :: ρ)) ||
      decide (negLit l ∈ J.lits)) = true := by
    refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor ⊢
    rcases hor with h1 | h2
    · left; exact List.mem_cons_of_mem _ h1
    · right; exact h2
  rw [hany2] at hc; cases hc

private theorem survVarsSA_cons_subset {n : Nat} (v : Fin n) (b : Bool)
    (ρ : List (Fin n × Bool)) (J : JuntaTerm n) :
    ∀ w ∈ survVarsSA ((v, b) :: ρ) J, w ∈ survVarsSA ρ J ∧ w ≠ v := by
  intro w hw
  dsimp only [survVarsSA] at hw ⊢
  rw [mem_dedupLits, List.mem_map] at hw ⊢
  rcases hw with ⟨l, hl, rfl⟩
  rw [List.mem_filter] at hl
  have hne : l.var ≠ v := by
    intro e
    have hany : ((v, b) :: ρ).any (fun p => p.1 == l.var) = true :=
      List.any_eq_true.mpr ⟨(v, b), List.mem_cons_self, by simp [e]⟩
    simp [hany] at hl
  have hnin : ρ.any (fun p => p.1 == l.var) = false := by
    by_contra hnt
    have ht := Bool.eq_true_of_not_eq_false hnt
    have hany : ((v, b) :: ρ).any (fun p => p.1 == l.var) = true := by
      rcases List.any_eq_true.mp ht with ⟨p, hp, hpe⟩
      exact List.any_eq_true.mpr ⟨p, List.mem_cons_of_mem _ hp, hpe⟩
    simp [hany] at hl
  exact ⟨⟨l, List.mem_filter.mpr ⟨hl.1, by simp [hnin]⟩, rfl⟩, hne⟩

private theorem heavyJuntasSA_cons_le {n : Nat} (k : Nat) (juntas : List (JuntaTerm n))
    (ρ : List (Fin n × Bool)) (v : Fin n) (b : Bool) :
    (heavyJuntasSA k juntas ((v, b) :: ρ)).length ≤ (heavyJuntasSA k juntas ρ).length := by
  dsimp only [heavyJuntasSA]
  induction juntas with
  | nil => simp
  | cons J rest ih =>
      rw [List.filter_cons, List.filter_cons]
      by_cases h1 : (juntaConsistent ((v, b) :: ρ) J &&
          decide (k < (survVarsSA ((v, b) :: ρ) J).length)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hc := juntaConsistent_cons_mono v b ρ J h1.1
        have hlen : (survVarsSA ((v, b) :: ρ) J).length ≤ (survVarsSA ρ J).length :=
          nodup_length_le_of_subset (survVarsSA ((v, b) :: ρ) J) (survVarsSA ρ J) (nodup_dedupLits _)
            (fun w hw => (survVarsSA_cons_subset v b ρ J w hw).1)
        have h2 : (juntaConsistent ρ J && decide (k < (survVarsSA ρ J).length)) = true := by
          simp [hc, Nat.lt_of_lt_of_le h1.2 hlen]
        simp [h1.1, h1.2, h2, ih]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp only [List.length_cons]; omega
        · exact ih

private theorem heavyJuntasSA_cons_kill_le {n : Nat} (k : Nat) (juntas : List (JuntaTerm n))
    (ρ : List (Fin n × Bool)) (v : Fin n) (b : Bool) :
    (heavyJuntasSA k juntas ((v, b) :: ρ)).length +
      ((heavyJuntasSA k juntas ρ).filter (fun J => decide (Lit.mk v (!b) ∈ J.lits))).length ≤
        (heavyJuntasSA k juntas ρ).length := by
  dsimp only [heavyJuntasSA]
  induction juntas with
  | nil => simp
  | cons J rest ih =>
      rw [List.filter_cons, List.filter_cons]
      by_cases h1 : (juntaConsistent ((v, b) :: ρ) J &&
          decide (k < (survVarsSA ((v, b) :: ρ) J).length)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hnot : Lit.mk v (!b) ∉ J.lits := by
          intro hmem
          have hcf : juntaConsistent ((v, b) :: ρ) J = false := by
            dsimp only [juntaConsistent]
            have hany : J.lits.any
                (fun l => decide ((l.var, !l.sign) ∈ ((v, b) :: ρ)) ||
                  decide (negLit l ∈ J.lits)) = true :=
              List.any_eq_true.mpr ⟨⟨v, !b⟩, hmem, by simp⟩
            rw [hany]; rfl
          rw [hcf] at h1; cases h1.1
        have hc := juntaConsistent_cons_mono v b ρ J h1.1
        have hlen : (survVarsSA ((v, b) :: ρ) J).length ≤ (survVarsSA ρ J).length :=
          nodup_length_le_of_subset (survVarsSA ((v, b) :: ρ) J) (survVarsSA ρ J)
            (nodup_dedupLits _) (fun w hw => (survVarsSA_cons_subset v b ρ J w hw).1)
        have h2 : (juntaConsistent ρ J && decide (k < (survVarsSA ρ J).length)) = true := by
          simp [hc, Nat.lt_of_lt_of_le h1.2 hlen]
        simp only [h1.1, decide_eq_true h1.2, h2, Bool.and_self, ↓reduceIte, List.filter_cons]
        simp only [decide_eq_false_iff_not.mpr hnot, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rw [List.filter_cons]
          split_ifs <;> simp only [List.length_cons] <;> omega
        · exact ih

private theorem sa_ratio_induction {n k : Nat} (hn : 0 < n) {cnf : CNF n} (π : SAProof cnf) :
    ∀ (d remSlots : Nat) (E : SAPseudoExpectation d cnf) (ρ : List (Fin n × Bool)),
      n - (dedupLits (ρ.map Prod.fst)).length ≤ remSlots →
      RespectsPartialSA E ρ → k + 1 ≤ d →
      2 ^ (d - k - 1) ≤ (heavyJuntasSA k
        (π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)) ρ).length ^
          ((2 * n + k) / (k + 1)) := by
  let juntas := π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)
  let r := (2 * n + k) / (k + 1)
  intro d
  induction d with
  | zero =>
      intro remSlots E ρ _ _ hk
      omega
  | succ d' ihD =>
      intro remSlots
      induction remSlots with
      | zero =>
          intro E ρ hslots hρ hk
          by_cases hbase : d' + 1 = k + 1
          · have hz : (d' + 1) - k - 1 = 0 := by omega
            rw [hz, Nat.pow_zero]
            exact Nat.one_le_pow _ _ (heavyJuntasSA_pos_of_blocked E hk π ρ hρ)
          · exfalso
            have hS := heavyJuntasSA_pos_of_blocked E hk π ρ hρ
            let rem := (heavyJuntasSA k juntas ρ).map (survVarsSA ρ)
            have hne : rem ≠ [] := by
              intro hemp
              have := congrArg List.length hemp
              simp only [rem, juntas, List.length_map, List.length_nil] at this hS
              omega
            have hnd : ∀ vs ∈ rem, vs.Nodup := by
              intro vs hvs
              rcases List.mem_map.mp hvs with ⟨J, _, rfl⟩
              exact nodup_dedupLits _
            have hlen : ∀ vs ∈ rem, k < vs.length := by
              intro vs hvs
              rcases List.mem_map.mp hvs with ⟨J, hJ, rfl⟩
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).2
            obtain ⟨v, _, hcnt_pos⟩ := heavy_var_exists hn rem hne hnd hlen
            obtain ⟨vs, hvs⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcnt_pos)
            rw [List.mem_filter, decide_eq_true_eq] at hvs
            obtain ⟨J, _, hvs_eq⟩ := List.mem_map.mp hvs.1
            have hvJ : v ∈ survVarsSA ρ J := hvs_eq ▸ hvs.2
            dsimp only [survVarsSA] at hvJ
            rw [mem_dedupLits, List.mem_map] at hvJ
            rcases hvJ with ⟨l, hl, hlv⟩
            have hnin_fst : l.var ∉ ρ.map Prod.fst := by
              intro hm
              rcases List.mem_map.mp hm with ⟨p, hmem, hp⟩
              have hfl := (List.mem_filter.mp hl).2
              have hany : ρ.any (fun q => q.1 == l.var) = true :=
                List.any_eq_true.mpr ⟨p, hmem, by simp [hp]⟩
              simp [hany] at hfl
            have h1 := dedupLits_cons_length_of_not_mem l.var (ρ.map Prod.fst) hnin_fst
            have h2 := dedupLits_fin_length_le (l.var :: ρ.map Prod.fst)
            omega
      | succ remSlots' ihRem =>
          intro E ρ hslots hρ hk
          by_cases hbase : d' + 1 = k + 1
          · have hz : (d' + 1) - k - 1 = 0 := by omega
            rw [hz, Nat.pow_zero]
            exact Nat.one_le_pow _ _ (heavyJuntasSA_pos_of_blocked E hk π ρ hρ)
          · have hdk2 : k + 1 ≤ d' := by omega
            have hS := heavyJuntasSA_pos_of_blocked E hk π ρ hρ
            let rem := (heavyJuntasSA k juntas ρ).map (survVarsSA ρ)
            have hne : rem ≠ [] := by
              intro hemp
              have := congrArg List.length hemp
              simp only [rem, juntas, List.length_map, List.length_nil] at this hS
              omega
            have hnd : ∀ vs ∈ rem, vs.Nodup := by
              intro vs hvs
              rcases List.mem_map.mp hvs with ⟨J, _, rfl⟩
              exact nodup_dedupLits _
            have hlen : ∀ vs ∈ rem, k < vs.length := by
              intro vs hvs
              rcases List.mem_map.mp hvs with ⟨J, hJ, rfl⟩
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).2
            obtain ⟨v, hv_ratio, hcnt_pos⟩ := heavy_var_exists hn rem hne hnd hlen
            have hnin_fst : v ∉ ρ.map Prod.fst := by
              obtain ⟨vs, hvs⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcnt_pos)
              rw [List.mem_filter, decide_eq_true_eq] at hvs
              obtain ⟨J, _, hvs_eq⟩ := List.mem_map.mp hvs.1
              have hvJ : v ∈ survVarsSA ρ J := hvs_eq ▸ hvs.2
              dsimp only [survVarsSA] at hvJ
              rw [mem_dedupLits, List.mem_map] at hvJ
              rcases hvJ with ⟨l, hl, hlv⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨p, hmem, hp⟩
              have hany : ρ.any (fun q => q.1 == l.var) = true :=
                List.any_eq_true.mpr ⟨p, hmem, by simp [hp, hlv]⟩
              simp [hany] at hl
            have hslots'_f : ∀ b, n - (dedupLits (((v, b) :: ρ).map Prod.fst)).length ≤ remSlots' :=
              fun b => by
                simp only [List.map_cons]
                rw [dedupLits_cons_length_of_not_mem v (ρ.map Prod.fst) hnin_fst]
                omega
            let hj := heavyJuntasSA k juntas ρ
            let posKilled := hj.filter (fun J => decide (Lit.mk v true ∈ J.lits))
            let negKilled := hj.filter (fun J => decide (Lit.mk v false ∈ J.lits))
            have hcov : (rem.filter (fun vs => decide (v ∈ vs))).length ≤
                posKilled.length + negKilled.length := by
              have hmap_len : (rem.filter (fun vs => decide (v ∈ vs))).length =
                  (hj.filter (fun J => decide (v ∈ survVarsSA ρ J))).length := by
                dsimp only [rem, hj]
                induction heavyJuntasSA k juntas ρ with
                | nil => simp
                | cons J rest ih =>
                    rw [List.map_cons, List.filter_cons, List.filter_cons]
                    by_cases hv : v ∈ survVarsSA ρ J <;> simp [hv, ih]
              rw [hmap_len]
              clear hmap_len hv_ratio hcnt_pos hne hnd hlen
              dsimp only [posKilled, negKilled]
              generalize hj = hjl
              induction hjl with
              | nil => simp
              | cons J rest ih =>
                  rw [List.filter_cons, List.filter_cons, List.filter_cons]
                  by_cases hv : v ∈ survVarsSA ρ J
                  · have hor : Lit.mk v true ∈ J.lits ∨ Lit.mk v false ∈ J.lits := by
                      dsimp only [survVarsSA] at hv
                      rw [mem_dedupLits, List.mem_map] at hv
                      rcases hv with ⟨⟨w, s⟩, hmem, hweq⟩
                      dsimp only at hweq
                      subst hweq
                      have hJ := (List.mem_filter.mp hmem).1
                      cases s
                      · exact Or.inr hJ
                      · exact Or.inl hJ
                    rcases hor with hpos | hneg
                    · simp only [hv, decide_true, ↓reduceIte, hpos]
                      split_ifs <;> simp <;> omega
                    · simp only [hv, decide_true, ↓reduceIte, hneg]
                      split_ifs <;> simp <;> omega
                  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> simp <;> omega
            let b_kill : Bool := if negKilled.length ≤ posKilled.length then false else true
            let c_kill := (hj.filter (fun J => decide (Lit.mk v (!b_kill) ∈ J.lits))).length
            have hc_double : (k + 1) * hj.length ≤ 2 * n * c_kill := by
              have hlen_rem : rem.length = hj.length := List.length_map _
              rw [hlen_rem] at hv_ratio
              have h2c : (rem.filter (fun vs => decide (v ∈ vs))).length ≤ 2 * c_kill := by
                dsimp only [c_kill, b_kill]
                split_ifs with hnp
                · change (rem.filter (fun vs => decide (v ∈ vs))).length ≤ 2 * posKilled.length
                  omega
                · change (rem.filter (fun vs => decide (v ∈ vs))).length ≤ 2 * negKilled.length
                  omega
              calc (k + 1) * hj.length ≤ n * (rem.filter (fun vs => decide (v ∈ vs))).length :=
                    hv_ratio
                _ ≤ n * (2 * c_kill) := Nat.mul_le_mul_left n h2c
                _ = 2 * n * c_kill := by ring
            have hnonneg_v : 0 ≤ E.eval (litPoly ⟨v, b_kill⟩) :=
              saPseudo_eval_litPoly_nonneg E (by omega) ⟨v, b_kill⟩
            rcases lt_or_eq_of_le hnonneg_v with hpos | hz
            · let E' := saPseudo_condition E (by omega) ⟨v, b_kill⟩ hpos
              have hρ' : RespectsPartialSA E' ((v, b_kill) :: ρ) :=
                respectsPartialSA_condition E (by omega) v b_kill hpos hρ
              have hih := ihD (n - (dedupLits (((v, b_kill) :: ρ).map Prod.fst)).length)
                E' ((v, b_kill) :: ρ) (Nat.le_refl _) hρ' hdk2
              let S' := (heavyJuntasSA k juntas ((v, b_kill) :: ρ)).length
              let S := hj.length
              have hSc : S' + c_kill ≤ S := heavyJuntasSA_cons_kill_le k juntas ρ v b_kill
              have hr_mul : 2 * n ≤ r * (k + 1) := nat_div_add_ceil_mul (n := 2 * n) (k := k)
              have hS_rc : S ≤ r * c_kill := by
                have h2 : 2 * n * c_kill ≤ r * (k + 1) * c_kill := Nat.mul_le_mul_right c_kill hr_mul
                have h3 : (k + 1) * S ≤ (k + 1) * (r * c_kill) := by
                  calc (k + 1) * S ≤ 2 * n * c_kill := hc_double
                    _ ≤ r * (k + 1) * c_kill := h2
                    _ = (k + 1) * (r * c_kill) := by ring
                exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
              have hS'_rc : S' ≤ r * c_kill := Nat.le_trans (by omega) hS_rc
              have hdb := nat_binomial_doubling (Nat.div_pos (by omega) (Nat.succ_pos k)) hS'_rc
              have hpow_le : (S' + c_kill) ^ r ≤ S ^ r := Nat.pow_le_pow_left hSc r
              have hexp : (d' + 1) - k - 1 = (d' - k - 1) + 1 := by omega
              rw [hexp, Nat.pow_succ']
              exact Nat.le_trans (Nat.mul_le_mul_left 2 hih) (Nat.le_trans hdb hpow_le)
            · have hρ' : RespectsPartialSA E ((v, !b_kill) :: ρ) := by
                refine respectsPartialSA_cons_zero E v (!b_kill) ?_ hρ
                simpa using hz.symm
              have hih := ihRem E ((v, !b_kill) :: ρ) (hslots'_f (!b_kill)) hρ' hk
              have hle := heavyJuntasSA_cons_le k juntas ρ v (!b_kill)
              exact Nat.le_trans hih (Nat.pow_le_pow_left hle r)

/-- **Direct Sherali–Adams (`SAProof`) Size–Degree Trade-Off (`sa_degree_to_size_lb`):**
if `cnf` admits a degree-`d` `SAPseudoExpectation`, then any `SAProof cnf` satisfies
`2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ π.termCount`. -/
theorem sa_degree_to_size_lb {n d k : Nat} {cnf : CNF n} (hn : 0 < n)
    (E : SAPseudoExpectation d cnf) (hk : k + 1 ≤ d) (π : SAProof cnf) :
    2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ π.termCount := by
  let r := (2 * n + k) / (k + 1)
  have hr_pos : 0 < r := Nat.div_pos (by omega) (Nat.succ_pos k)
  have hρ0 : RespectsPartialSA E [] := fun _ h => nomatch h
  have hind := sa_ratio_induction hn π d n E [] (by simp) hρ0 hk
  have hnil : (heavyJuntasSA k (π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)) []).length ≤
      π.termCount := by
    have h1 := List.length_filter_le
      (fun J : JuntaTerm n => juntaConsistent [] J && decide (k < (survVarsSA [] J).length))
      (π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta))
    have hlen : (π.axiomTerms.map (·.junta) ++ π.juntaTerms.map (·.junta)).length = π.termCount := by
      simp [SAProof.termCount, List.length_append, List.length_map]
    exact Nat.le_trans h1 (Nat.le_of_eq hlen)
  have hcomb : 2 ^ (d - k - 1) ≤ π.termCount ^ r :=
    Nat.le_trans hind (Nat.pow_le_pow_left hnil r)
  let q := (d - k - 1) / r
  have hq_mul : q * r ≤ d - k - 1 := Nat.div_mul_le_self _ _
  have hpow : (2 ^ q) ^ r ≤ π.termCount ^ r := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hq_mul) hcomb
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hr_pos)).mp hpow

/-- Corollary bounding `π.size` directly (`π.termCount ≤ π.size`). -/
theorem sa_degree_to_saSize_lb {n d k : Nat} {cnf : CNF n} (hn : 0 < n)
    (E : SAPseudoExpectation d cnf) (hk : k + 1 ≤ d) (π : SAProof cnf) :
    2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ π.size := by
  have hle : π.termCount ≤ π.size := by
    -- `SAProof.size ≥ axiomTerms.length + juntaTerms.length = π.termCount`:
    have hax : π.axiomTerms.length ≤ π.axiomTerms.foldl
        (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 := by
      have h1 : ∀ (ts : List (SAAxiomTerm n)) (init : Nat),
          init + ts.length ≤ ts.foldl
            (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) init := by
        intro ts
        induction ts with
        | nil => intro init; simp
        | cons t rest ih =>
            intro init
            simp only [List.foldl_cons, List.length_cons]
            have := ih (init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
            omega
      simpa using h1 π.axiomTerms 0
    have hju : π.juntaTerms.length ≤ π.juntaTerms.foldl
        (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0 := by
      have h1 : ∀ (hs : List (SAJuntaTerm n)) (init : Nat),
          init + hs.length ≤ hs.foldl
            (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) init := by
        intro hs
        induction hs with
        | nil => intro init; simp
        | cons h rest ih =>
            intro init
            simp only [List.foldl_cons, List.length_cons]
            have := ih (init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)
            omega
      simpa using h1 π.juntaTerms 0
    unfold SAProof.termCount SAProof.size
    omega
  exact Nat.le_trans (sa_degree_to_size_lb hn E hk π) hle

end PNP.AtseriasHakoniemiSizeDegree
