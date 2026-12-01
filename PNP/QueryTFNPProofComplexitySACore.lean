/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPProofComplexityBridge

/-!
# Multilinear Uniqueness, `SAAlgComb`, and Functional `PHP` Sherali–Adams Core

This module provides the foundational Sherali–Adams algebra and lower-bound infrastructure
for `PNP.QueryTFNPProofComplexitySAResBridge`:

1. **`MLPoly` Uniqueness & `SAAlgComb` Algebra:**
   Proves `MLPoly.equiv_of_eval_eq` (equality on `{0, 1}^N` implies coefficient equivalence),
   defines `SAPolyProof.degree`, and develops `SAAlgComb` for constructive conical Sherali–Adams
   combinations (`juntaWeight` tracking included).
2. **`FPHP` Polynomial Sherali–Adams Lower Bound (`fphp_saPoly_degree_lower_bound`):**
   Defines the functional pigeonhole linear system `fphpSAAxioms n` and proves via
   `SheraliAdamsPHPLowerBound.phpBlockLocalDist` that every `SAPolyProof (fphpSAAxioms n)` has
   degree at least `n`.
-/

set_option maxHeartbeats 1600000

namespace PNP.QueryTFNPBridge


open PNP.QueryTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right
  intSum_const intSum_comm)

/-! ## Section 1: Multilinear Uniqueness (`MLPoly.equiv_of_eval_eq`) & `SAAlgComb` -/

private theorem intSum_zero_of_all {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [intSum_cons, h x List.mem_cons_self, Int.zero_add,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem intSum_single_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → Int} (hz : ∀ w ∈ xs, w ≠ a → f w = 0) :
    intSum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnx, hndRest⟩
    rw [intSum_cons]
    rcases List.mem_cons.mp ha with rfl | hr
    · have h0 : intSum rest f = 0 :=
        intSum_zero_of_all fun w hw => hz w (List.mem_cons_of_mem _ hw)
          (fun hwe => hnx (hwe ▸ hw))
      rw [h0, Int.add_zero]
    · have h0 : f x = 0 := hz x List.mem_cons_self (fun hxe => hnx (hxe ▸ hr))
      rw [h0, Int.zero_add]
      exact ih hndRest hr (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

private theorem nodup_length_lt_of_ssubset {α : Type} [DecidableEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys)
    (hne : ∃ y ∈ ys, y ∉ xs) : xs.length < ys.length := by
  obtain ⟨y, hy_mem, hy_not⟩ := hne
  have hnodup' : (y :: xs).Nodup := List.nodup_cons.mpr ⟨hy_not, hxs⟩
  have hsub' : y :: xs ⊆ ys := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hzx
    · exact hy_mem
    · exact hsub z hzx
  have hle := nodup_length_le_of_subset (y :: xs) ys hnodup' hsub'
  simp only [List.length_cons] at hle
  omega

private theorem monomial_coeff_zero_of_eval_zero {N : Nat} (p : MLPoly N)
    (heval : ∀ a : Assignment N, p.eval a = 0) :
    ∀ k : Nat, ∀ m : Monomial N, m.vars.length ≤ k → p.coeff m = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hnil : m.vars = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    have hm1 : m = Monomial.one N := Monomial.ext_mem fun v => by
      simp [hnil, Monomial.one]
    subst hm1
    let S := dedupLits (Monomial.one N :: p.terms.map Prod.fst)
    have hnd : S.Nodup := nodup_dedupLits _
    have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmc =>
      mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mc, hmc, rfl⟩))
    have hmS : Monomial.one N ∈ S := mem_dedupLits.mpr List.mem_cons_self
    let a0 : Assignment N := fun _ => false
    have hsum := p.intSum_terms_eq_on_support S hnd hpS (fun m' => if m'.eval a0 then 1 else 0)
    have hev0 : intSum p.terms (fun mc => mc.2 * (if mc.1.eval a0 then 1 else 0)) = 0 := by
      have h0 := heval a0
      dsimp only [MLPoly.eval] at h0
      have hfn : (fun mc : Monomial N × Int => mc.2 * (if mc.1.eval a0 then 1 else 0)) =
          (fun mc => if mc.1.eval a0 then mc.2 else 0) :=
        funext fun mc => by cases mc.1.eval a0 <;> simp
      rw [hfn, h0]
    rw [hsum] at hev0
    have hsingle := intSum_single_nodup hnd hmS
      (f := fun m' => p.coeff m' * (if m'.eval a0 then 1 else 0)) fun w _ hne => by
        by_cases hevw : w.eval a0 = true
        · exfalso
          apply hne
          refine Monomial.ext_mem fun v => ?_
          simp only [Monomial.one, List.not_mem_nil, iff_false]
          intro hv
          have hv0 : a0 v = true :=
            (List.all_eq_true.mp hevw) v hv
          change false = true at hv0
          cases hv0
        · simp only [Bool.not_eq_true] at hevw
          simp [hevw]
    rw [hsingle, Monomial.eval_one] at hev0
    simpa using hev0
  | succ k ih =>
    intro m hm
    by_cases hle : m.vars.length ≤ k
    · exact ih m hle
    · let S := dedupLits (m :: p.terms.map Prod.fst)
      have hnd : S.Nodup := nodup_dedupLits _
      have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmc =>
        mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mc, hmc, rfl⟩))
      have hmS : m ∈ S := mem_dedupLits.mpr List.mem_cons_self
      let am : Assignment N := fun v => decide (v ∈ m.vars)
      have hsum := p.intSum_terms_eq_on_support S hnd hpS (fun m' => if m'.eval am then 1 else 0)
      have hev0 : intSum p.terms (fun mc => mc.2 * (if mc.1.eval am then 1 else 0)) = 0 := by
        have h0 := heval am
        dsimp only [MLPoly.eval] at h0
        have hfn : (fun mc : Monomial N × Int => mc.2 * (if mc.1.eval am then 1 else 0)) =
            (fun mc => if mc.1.eval am then mc.2 else 0) :=
          funext fun mc => by cases mc.1.eval am <;> simp
        rw [hfn, h0]
      rw [hsum] at hev0
      have hsingle := intSum_single_nodup hnd hmS
        (f := fun m' => p.coeff m' * (if m'.eval am then 1 else 0)) fun w _ hne => by
          by_cases hevw : w.eval am = true
          · have hsubw : ∀ v ∈ w.vars, v ∈ m.vars := fun v hv =>
              of_decide_eq_true ((List.all_eq_true.mp hevw) v hv)
            have hex : ∃ v ∈ m.vars, v ∉ w.vars := by
              by_contra hnone
              push Not at hnone
              exact hne (Monomial.ext_mem fun v => ⟨hsubw v, hnone v⟩)
            have hlt := nodup_length_lt_of_ssubset (nodup_of_isMonoSorted w.sorted) hsubw hex
            have hwle : w.vars.length ≤ k := by omega
            rw [ih w hwle, Int.zero_mul]
          · simp only [Bool.not_eq_true] at hevw
            simp [hevw]
      have hmev : m.eval am = true :=
        List.all_eq_true.mpr fun v hv => decide_eq_true hv
      rw [hsingle, hmev] at hev0
      simpa using hev0

private theorem mlPoly_eval_neg {N : Nat} (p : MLPoly N) (a : Assignment N) :
    p.neg.eval a = -p.eval a := by
  dsimp only [MLPoly.neg]
  rw [MLPoly.eval_scale]
  omega

/-- **Multilinear Uniqueness on `{0, 1}^N` (`MLPoly.equiv_of_eval_eq`):**
Two `MLPoly N` polynomials that agree on every Boolean assignment `a : Assignment N`
are coefficient-equivalent (`p.Equiv q`). -/
theorem MLPoly.equiv_of_eval_eq {N : Nat} {p q : MLPoly N}
    (h : ∀ a : Assignment N, p.eval a = q.eval a) : p.Equiv q := by
  have hzero : ∀ m : Monomial N, (p.sub q).coeff m = 0 := fun m =>
    monomial_coeff_zero_of_eval_zero (p.sub q) (fun a => by
      dsimp only [MLPoly.sub]
      rw [MLPoly.eval_add, mlPoly_eval_neg, h a]
      omega) m.vars.length m (Nat.le_refl _)
  intro m
  have hm := hzero m
  rw [MLPoly.coeff_sub] at hm
  omega

private theorem equivBool_of_eval_eq {N : Nat} {p q : MLPoly N}
    (h : ∀ a : Assignment N, p.eval a = q.eval a) : p.equivBool q = true :=
  (MLPoly.equivBool_eq_true_iff p q).mpr (MLPoly.equiv_of_eval_eq h)

end PNP.QueryTFNPBridge

namespace PNP.SheraliAdamsCore

/-- Syntactic Sherali–Adams degree `max (deg(J) + maxDeg(ax), deg(H))` of
`π : SAPolyProof axioms`. -/
def SAPolyProof.degree {N : Nat} {axioms : List (MLPoly N)} (π : SAPolyProof axioms) : Nat :=
  max
    (π.axiomTerms.foldl
      (fun d t => max d (t.junta.deg + (axioms.getD t.axIdx (MLPoly.zero N)).maxDeg)) 0)
    (π.juntaTerms.foldl (fun d h => max d h.junta.deg) 0)

private theorem foldl_max_spec_poly {α : Type*} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun d x => max d (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun d x => max d (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ hx => nomatch hx⟩
  | cons x rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 y hmem

/-- `π.degree ≤ d` iff every axiom term has `t.junta.deg + ax.maxDeg ≤ d` and every
junta term has `h.junta.deg ≤ d`. -/
theorem SAPolyProof.degree_le_iff {N : Nat} {axioms : List (MLPoly N)}
    (π : SAPolyProof axioms) (d : Nat) :
    π.degree ≤ d ↔
      (∀ t ∈ π.axiomTerms,
        t.junta.deg + (axioms.getD t.axIdx (MLPoly.zero N)).maxDeg ≤ d) ∧
      (∀ h ∈ π.juntaTerms, h.junta.deg ≤ d) := by
  dsimp only [SAPolyProof.degree]
  rw [Nat.max_le]
  have hA := foldl_max_spec_poly π.axiomTerms
    (fun t => t.junta.deg + (axioms.getD t.axIdx (MLPoly.zero N)).maxDeg) 0
  have hJ := foldl_max_spec_poly π.juntaTerms (fun h => h.junta.deg) 0
  constructor
  · rintro ⟨ha, hj⟩
    exact ⟨fun t ht => Nat.le_trans (hA.2 t ht) ha, fun h hh => Nat.le_trans (hJ.2 h hh) hj⟩
  · rintro ⟨ha, hj⟩
    constructor
    · suffices hs : ∀ (ts : List (SAPolyAxTerm N)) (init : Nat), init ≤ d →
          (∀ x ∈ ts, x.junta.deg + (axioms.getD x.axIdx (MLPoly.zero N)).maxDeg ≤ d) →
          ts.foldl (fun acc x =>
            max acc (x.junta.deg + (axioms.getD x.axIdx (MLPoly.zero N)).maxDeg)) init ≤ d from
        hs π.axiomTerms 0 (Nat.zero_le _) ha
      intro ts
      induction ts with
      | nil => intro init hi _; exact hi
      | cons x xs ihx =>
        intro init hi hx
        dsimp only [List.foldl_cons]
        exact ihx (max init _) (Nat.max_le.mpr ⟨hi, hx x List.mem_cons_self⟩)
          fun y hy => hx y (List.mem_cons_of_mem _ hy)
    · suffices hs : ∀ (hs' : List (SAJuntaTerm N)) (init : Nat), init ≤ d →
          (∀ h ∈ hs', h.junta.deg ≤ d) →
          hs'.foldl (fun acc h => max acc h.junta.deg) init ≤ d from
        hs π.juntaTerms 0 (Nat.zero_le _) hj
      intro hs'
      induction hs' with
      | nil => intro init hi _; exact hi
      | cons h hh ihh =>
        intro init hi hbd
        dsimp only [List.foldl_cons]
        exact ihh (max init h.junta.deg) (Nat.max_le.mpr ⟨hi, hbd h List.mem_cons_self⟩)
          fun y hy => hbd y (List.mem_cons_of_mem _ hy)

end PNP.SheraliAdamsCore

namespace PNP.QueryTFNPBridge

open PNP.QueryTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right
  intSum_const intSum_comm)

/-- Combined `MLPoly N` represented by axiom terms `axT` and pure junta terms `juT`. -/
def saPolyCombML {N : Nat} (axioms : List (MLPoly N))
    (axT : List (SAPolyAxTerm N)) (juT : List (SAJuntaTerm N)) : MLPoly N :=
  (axT.foldr
    (fun t acc => ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero N))).scale t.coeff).add acc)
    (MLPoly.zero N)).add
  (juT.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero N))

private theorem eval_axT_foldr {N : Nat} (axioms : List (MLPoly N))
    (axT : List (SAPolyAxTerm N)) (a : Assignment N) :
    (axT.foldr
      (fun t acc => ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero N))).scale t.coeff).add acc)
      (MLPoly.zero N)).eval a =
      (axT.map fun t => (t.coeff : Int) *
        (t.junta.toMLPoly.eval a * (axioms.getD t.axIdx (MLPoly.zero N)).eval a)).sum := by
  induction axT with
  | nil => simp [MLPoly.eval_zero]
  | cons t rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons,
      MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul, ih]

private theorem eval_juT_foldr {N : Nat} (juT : List (SAJuntaTerm N)) (a : Assignment N) :
    (juT.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero N)).eval a =
      (juT.map fun h => (h.coeff : Int) * h.junta.toMLPoly.eval a).sum := by
  induction juT with
  | nil => simp [MLPoly.eval_zero]
  | cons h rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons,
      MLPoly.eval_add, MLPoly.eval_scale, ih]

private theorem eval_saPolyCombML {N : Nat} (axioms : List (MLPoly N))
    (axT : List (SAPolyAxTerm N)) (juT : List (SAJuntaTerm N)) (a : Assignment N) :
    (saPolyCombML axioms axT juT).eval a =
      (axT.map fun t => (t.coeff : Int) *
        (t.junta.toMLPoly.eval a * (axioms.getD t.axIdx (MLPoly.zero N)).eval a)).sum +
      (juT.map fun h => (h.coeff : Int) * h.junta.toMLPoly.eval a).sum := by
  dsimp only [saPolyCombML]
  rw [MLPoly.eval_add, eval_axT_foldr, eval_juT_foldr]

/-- Explicit conical Sherali–Adams polynomial combination over `axioms : List (MLPoly N)`. -/
structure SAAlgComb {N : Nat} (axioms : List (MLPoly N)) where
  axiomTerms : List (SAPolyAxTerm N)
  juntaTerms : List (SAJuntaTerm N)
  indices_valid : axiomTerms.all (fun t => decide (t.axIdx < axioms.length)) = true

namespace SAAlgComb

/-- Evaluate an `SAAlgComb` on `{0, 1}^N`. -/
def eval {N : Nat} {axioms : List (MLPoly N)} (c : SAAlgComb axioms) (a : Assignment N) : Int :=
  (saPolyCombML axioms c.axiomTerms c.juntaTerms).eval a

/-- Degree bound `c.degBound d` asserting every axiom and junta term has degree `≤ d`. -/
def degBound {N : Nat} {axioms : List (MLPoly N)} (c : SAAlgComb axioms) (d : Nat) : Prop :=
  (∀ t ∈ c.axiomTerms,
    t.junta.deg + (axioms.getD t.axIdx (MLPoly.zero N)).maxDeg ≤ d) ∧
  (∀ h ∈ c.juntaTerms, h.junta.deg ≤ d)

/-- Monotonicity of `SAAlgComb.degBound`. -/
theorem degBound_mono {N : Nat} {axioms : List (MLPoly N)} {c : SAAlgComb axioms} {d₁ d₂ : Nat}
    (h : d₁ ≤ d₂) (hb : c.degBound d₁) : c.degBound d₂ :=
  ⟨fun t ht => Nat.le_trans (hb.1 t ht) h, fun j hj => Nat.le_trans (hb.2 j hj) h⟩

/-- Zero combination. -/
def zero {N : Nat} (axioms : List (MLPoly N)) : SAAlgComb axioms where
  axiomTerms := []
  juntaTerms := []
  indices_valid := rfl

/-- Evaluation of `SAAlgComb.zero` is `0`. -/
@[simp] theorem eval_zero {N : Nat} (axioms : List (MLPoly N)) (a : Assignment N) :
    (zero axioms).eval a = 0 := by
  simp [eval, zero, eval_saPolyCombML]

/-- `SAAlgComb.zero` satisfies `degBound d` for every `d`. -/
theorem degBound_zero {N : Nat} (axioms : List (MLPoly N)) (d : Nat) :
    (zero axioms).degBound d :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

/-- Addition of two conical `SAAlgComb`s. -/
def add {N : Nat} {axioms : List (MLPoly N)} (c₁ c₂ : SAAlgComb axioms) : SAAlgComb axioms where
  axiomTerms := c₁.axiomTerms ++ c₂.axiomTerms
  juntaTerms := c₁.juntaTerms ++ c₂.juntaTerms
  indices_valid := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨c₁.indices_valid, c₂.indices_valid⟩

/-- Evaluation of `add c₁ c₂` is `c₁.eval a + c₂.eval a`. -/
@[simp] theorem eval_add {N : Nat} {axioms : List (MLPoly N)}
    (c₁ c₂ : SAAlgComb axioms) (a : Assignment N) :
    (add c₁ c₂).eval a = c₁.eval a + c₂.eval a := by
  simp only [eval, add, eval_saPolyCombML, List.map_append, List.sum_append]
  omega

/-- `add` preserves `degBound d`. -/
theorem degBound_add {N : Nat} {axioms : List (MLPoly N)} {c₁ c₂ : SAAlgComb axioms} {d : Nat}
    (h₁ : c₁.degBound d) (h₂ : c₂.degBound d) : (add c₁ c₂).degBound d := by
  refine ⟨fun t ht => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.mp ht with ht1 | ht2
    · exact h₁.1 t ht1
    · exact h₂.1 t ht2
  · rcases List.mem_append.mp hj with hj1 | hj2
    · exact h₁.2 j hj1
    · exact h₂.2 j hj2

/-- Multiply every term of `c : SAAlgComb axioms` by a junta `J : JuntaTerm N`. -/
def mulJunta {N : Nat} {axioms : List (MLPoly N)} (J : JuntaTerm N)
    (c : SAAlgComb axioms) : SAAlgComb axioms where
  axiomTerms := c.axiomTerms.map fun t => { t with junta := J.mul t.junta }
  juntaTerms := c.juntaTerms.map fun h => { h with junta := J.mul h.junta }
  indices_valid := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact List.all_eq_true.mp c.indices_valid t₀ ht₀

/-- Evaluation of `mulJunta J c` equals `J.toMLPoly.eval a * c.eval a`. -/
@[simp] theorem eval_mulJunta {N : Nat} {axioms : List (MLPoly N)}
    (J : JuntaTerm N) (c : SAAlgComb axioms) (a : Assignment N) :
    (mulJunta J c).eval a = J.toMLPoly.eval a * c.eval a := by
  dsimp only [eval, mulJunta]
  rw [eval_saPolyCombML, eval_saPolyCombML]
  have h1 : ((c.axiomTerms.map fun t => { t with junta := J.mul t.junta }).map fun t =>
      (t.coeff : Int) * (t.junta.toMLPoly.eval a * (axioms.getD t.axIdx (MLPoly.zero N)).eval a)).sum =
      J.toMLPoly.eval a * (c.axiomTerms.map fun t =>
      (t.coeff : Int) * (t.junta.toMLPoly.eval a * (axioms.getD t.axIdx (MLPoly.zero N)).eval a)).sum := by
    induction c.axiomTerms with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hJ : (J.mul t.junta).toMLPoly.eval a = J.toMLPoly.eval a * t.junta.toMLPoly.eval a := by
        rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv J t.junta) a, MLPoly.eval_mul]
      rw [hJ]
      ring
  have h2 : ((c.juntaTerms.map fun h => { h with junta := J.mul h.junta }).map fun h =>
      (h.coeff : Int) * h.junta.toMLPoly.eval a).sum =
      J.toMLPoly.eval a * (c.juntaTerms.map fun h =>
      (h.coeff : Int) * h.junta.toMLPoly.eval a).sum := by
    induction c.juntaTerms with
    | nil => simp
    | cons h rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hJ : (J.mul h.junta).toMLPoly.eval a = J.toMLPoly.eval a * h.junta.toMLPoly.eval a := by
        rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv J h.junta) a, MLPoly.eval_mul]
      rw [hJ]
      ring
  rw [h1, h2, mul_add]

/-- Degree bound for `mulJunta J c`: increases `degBound d` by at most `J.deg`. -/
theorem degBound_mulJunta {N : Nat} {axioms : List (MLPoly N)}
    (J : JuntaTerm N) {c : SAAlgComb axioms} {d : Nat} (hb : c.degBound d) :
    (mulJunta J c).degBound (J.deg + d) := by
  refine ⟨fun t ht => ?_, fun h hh => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have hm := JuntaTerm.deg_mul_le J t₀.junta
    have hd := hb.1 t₀ ht₀
    dsimp only
    omega
  · obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    have hm := JuntaTerm.deg_mul_le J h₀.junta
    have hd := hb.2 h₀ hh₀
    dsimp only
    omega

/-- Single pure-junta conical term `1 · J`. -/
def ofJunta {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N) : SAAlgComb axioms where
  axiomTerms := []
  juntaTerms := [⟨1, J⟩]
  indices_valid := rfl

/-- Evaluation of `ofJunta axioms J` is `J.toMLPoly.eval a`. -/
@[simp] theorem eval_ofJunta {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N)
    (a : Assignment N) : (ofJunta axioms J).eval a = J.toMLPoly.eval a := by
  simp [eval, ofJunta, eval_saPolyCombML]

/-- `ofJunta axioms J` satisfies `degBound d` whenever `J.deg ≤ d`. -/
theorem degBound_ofJunta {N : Nat} (axioms : List (MLPoly N)) {J : JuntaTerm N} {d : Nat}
    (hJ : J.deg ≤ d) : (ofJunta axioms J).degBound d :=
  ⟨fun _ h => False.elim (List.not_mem_nil h),
   fun h hh => by obtain rfl := List.mem_singleton.mp hh; exact hJ⟩

/-- Single axiom-junta conical term `1 · J · axioms[idx]`. -/
def ofAxiom {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N) (idx : Nat)
    (hidx : idx < axioms.length) : SAAlgComb axioms where
  axiomTerms := [⟨1, J, idx⟩]
  juntaTerms := []
  indices_valid := by simp [hidx]

/-- Evaluation of `ofAxiom axioms J idx hidx`. -/
@[simp] theorem eval_ofAxiom {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N)
    (idx : Nat) (hidx : idx < axioms.length) (a : Assignment N) :
    (ofAxiom axioms J idx hidx).eval a =
      J.toMLPoly.eval a * (axioms.getD idx (MLPoly.zero N)).eval a := by
  simp [eval, ofAxiom, eval_saPolyCombML]

/-- `ofAxiom` satisfies `degBound d` whenever `J.deg + axioms[idx].maxDeg ≤ d`. -/
theorem degBound_ofAxiom {N : Nat} (axioms : List (MLPoly N)) {J : JuntaTerm N}
    {idx : Nat} (hidx : idx < axioms.length) {d : Nat}
    (hdeg : J.deg + (axioms.getD idx (MLPoly.zero N)).maxDeg ≤ d) :
    (ofAxiom axioms J idx hidx).degBound d :=
  ⟨fun t ht => by obtain rfl := List.mem_singleton.mp ht; exact hdeg, fun _ h => nomatch h⟩

/-- Compile any `c : SAAlgComb axioms` with `degBound d` and `∀ a, c.eval a = -1` into a valid
`SAPolyProof axioms` with `denom = 1` and `degree ≤ d`. -/
def toSAPolyProof {N : Nat} {axioms : List (MLPoly N)} (c : SAAlgComb axioms) {d : Nat}
    (hdeg : c.degBound d) (href : ∀ a : Assignment N, c.eval a = -1) :
    { π : SAPolyProof axioms // π.degree ≤ d } :=
  let π : SAPolyProof axioms :=
    { denom := 1
      denom_pos := Nat.zero_lt_one
      axiomTerms := c.axiomTerms
      juntaTerms := c.juntaTerms
      indices_valid := c.indices_valid
      refutes := equivBool_of_eval_eq fun a => by
        rw [MLPoly.eval_const]
        exact href a }
  ⟨π, (SAPolyProof.degree_le_iff π d).mpr hdeg⟩

/-- Total coefficient sum of all conical junta terms in `c : SAAlgComb axioms`. -/
def juntaWeight {N : Nat} {axioms : List (MLPoly N)} (c : SAAlgComb axioms) : Nat :=
  (c.juntaTerms.map SAJuntaTerm.coeff).sum

/-- `juntaWeight` of `SAAlgComb.zero` is `0`. -/
@[simp] theorem juntaWeight_zero {N : Nat} (axioms : List (MLPoly N)) :
    (zero axioms).juntaWeight = 0 := rfl

/-- `juntaWeight` of `SAAlgComb.add` is additive. -/
@[simp] theorem juntaWeight_add {N : Nat} {axioms : List (MLPoly N)}
    (c₁ c₂ : SAAlgComb axioms) :
    (add c₁ c₂).juntaWeight = c₁.juntaWeight + c₂.juntaWeight := by
  simp [juntaWeight, add, List.map_append, List.sum_append]

/-- `juntaWeight` is invariant under `SAAlgComb.mulJunta`. -/
@[simp] theorem juntaWeight_mulJunta {N : Nat} {axioms : List (MLPoly N)}
    (J : JuntaTerm N) (c : SAAlgComb axioms) :
    (mulJunta J c).juntaWeight = c.juntaWeight := by
  simp [juntaWeight, mulJunta, List.map_map, Function.comp_def]

/-- `juntaWeight` of `SAAlgComb.ofJunta` is `1`. -/
@[simp] theorem juntaWeight_ofJunta {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N) :
    (ofJunta axioms J).juntaWeight = 1 := rfl

/-- `juntaWeight` of `SAAlgComb.ofAxiom` is `0`. -/
@[simp] theorem juntaWeight_ofAxiom {N : Nat} (axioms : List (MLPoly N)) (J : JuntaTerm N)
    (idx : Nat) (hidx : idx < axioms.length) :
    (ofAxiom axioms J idx hidx).juntaWeight = 0 := rfl

/-- `juntaWeight` of `toSAPolyProof c hdeg href` equals `c.juntaWeight`. -/
theorem toSAPolyProof_juntaWeight {N : Nat} {axioms : List (MLPoly N)} (c : SAAlgComb axioms)
    {d : Nat} (hdeg : c.degBound d) (href : ∀ a : Assignment N, c.eval a = -1) :
    ((c.toSAPolyProof hdeg href).1.juntaTerms.map SAJuntaTerm.coeff).sum = c.juntaWeight := rfl

end SAAlgComb

/-! ## Section 2: `FPHP` Linear Sherali–Adams Axioms & Exact `Ω(n)` Lower Bound -/

/-- Exact-one totality lower axiom `(∑_{j < n} x_{i, j}) - 1 ≥ 0` for pigeon `i < n + 1`. -/
def fphpSATotPos (n : Nat) (i : Fin (n + 1)) : MLPoly ((n + 1) * n) :=
  ((List.finRange n).foldr (fun j acc => (MLPoly.var (phpVar n i j)).add acc)
    (MLPoly.zero ((n + 1) * n))).add (MLPoly.const ((n + 1) * n) (-1))

/-- Exact-one totality upper axiom `1 - ∑_{j < n} x_{i, j} ≥ 0` for pigeon `i < n + 1`. -/
def fphpSATotNeg (n : Nat) (i : Fin (n + 1)) : MLPoly ((n + 1) * n) :=
  (MLPoly.one ((n + 1) * n)).add
    ((List.finRange n).foldr (fun j acc => (MLPoly.var (phpVar n i j)).add acc)
      (MLPoly.zero ((n + 1) * n))).neg

/-- Complete linear Sherali–Adams inequality list for Functional Pigeonhole `FPHP_n`:
`pigeonTotPos`, `pigeonTotNeg`, and pairwise hole injectivity `clausePoly (phpInjectivityClause)`. -/
def fphpSAAxioms (n : Nat) : List (MLPoly ((n + 1) * n)) :=
  (List.finRange (n + 1)).map (fphpSATotPos n) ++
  (List.finRange (n + 1)).map (fphpSATotNeg n) ++
  (List.finRange (n + 1)).flatMap (fun i₁ =>
    ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
      (List.finRange n).map (fun j => clausePoly (phpInjectivityClause n i₁ i₂ j))))

private theorem foldr_var_eval {N : Nat} {α : Type*} (xs : List α) (f : α → Fin N)
    (a : Assignment N) :
    (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).eval a =
      (xs.map fun x => if a (f x) then (1 : Int) else 0).sum := by
  induction xs with
  | nil => simp [MLPoly.eval_zero]
  | cons x rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, ih]
    congr 1
    dsimp only [MLPoly.var, MLPoly.eval]
    rw [intSum_cons, intSum_nil, Int.add_zero, Monomial.eval_var]

private theorem foldr_var_maxDeg_le_one {N : Nat} {α : Type*} (xs : List α) (f : α → Fin N) :
    ∀ mc ∈ (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).terms,
      mc.1.deg ≤ 1 := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro mc hmc
    dsimp only [List.foldr_cons, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with hx | hr
    · obtain rfl := List.mem_singleton.mp hx
      simp [Monomial.var, Monomial.deg]
    · exact ih mc hr

/-- Evaluating `fphpSATotPos n i` yields `(∑_j x_{i,j}) - 1`. -/
theorem fphpSATotPos_eval (n : Nat) (i : Fin (n + 1)) (a : Assignment ((n + 1) * n)) :
    (fphpSATotPos n i).eval a =
      ((List.finRange n).map fun j => if a (phpVar n i j) then (1 : Int) else 0).sum - 1 := by
  dsimp only [fphpSATotPos]
  rw [MLPoly.eval_add, foldr_var_eval, MLPoly.eval_const]
  omega

/-- Evaluating `fphpSATotNeg n i` yields `1 - ∑_j x_{i,j}`. -/
theorem fphpSATotNeg_eval (n : Nat) (i : Fin (n + 1)) (a : Assignment ((n + 1) * n)) :
    (fphpSATotNeg n i).eval a =
      1 - ((List.finRange n).map fun j => if a (phpVar n i j) then (1 : Int) else 0).sum := by
  dsimp only [fphpSATotNeg]
  rw [MLPoly.eval_add, MLPoly.eval_one, mlPoly_eval_neg, foldr_var_eval]
  omega

/-- Membership of `fphpSATotPos n i` in `fphpSAAxioms n`. -/
theorem fphpSATotPos_mem (n : Nat) (i : Fin (n + 1)) :
    fphpSATotPos n i ∈ fphpSAAxioms n := by
  simp only [fphpSAAxioms, List.mem_append, List.mem_map]
  left; left
  exact ⟨i, List.mem_finRange i, rfl⟩

/-- Membership of `fphpSATotNeg n i` in `fphpSAAxioms n`. -/
theorem fphpSATotNeg_mem (n : Nat) (i : Fin (n + 1)) :
    fphpSATotNeg n i ∈ fphpSAAxioms n := by
  simp only [fphpSAAxioms, List.mem_append, List.mem_map]
  left; right
  exact ⟨i, List.mem_finRange i, rfl⟩

/-- Membership of injectivity clause polynomial `clausePoly (phpInjectivityClause n i₁ i₂ j)` in
`fphpSAAxioms n`. -/
theorem fphpInjClause_mem (n : Nat) {i₁ i₂ : Fin (n + 1)} (hlt : i₁.val < i₂.val)
    (j : Fin n) : clausePoly (phpInjectivityClause n i₁ i₂ j) ∈ fphpSAAxioms n := by
  simp only [fphpSAAxioms, List.mem_append, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, List.mem_map]
  right
  exact ⟨i₁, List.mem_finRange i₁, i₂, ⟨List.mem_finRange i₂, hlt⟩, j, List.mem_finRange j, rfl⟩

private theorem mem_getD_mem {α : Type*} (xs : List α) (idx : Nat) (dflt : α)
    (h : idx < xs.length) : xs.getD idx dflt ∈ xs := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem maxDeg_le_of_all_deg {N : Nat} {p : MLPoly N} {d : Nat}
    (h : ∀ mc ∈ p.terms, mc.1.deg ≤ d) : p.maxDeg ≤ d := by
  dsimp only [MLPoly.maxDeg]
  suffices hs : ∀ (ts : List (Monomial N × Int)) (init : Nat), init ≤ d →
      (∀ mc ∈ ts, mc.1.deg ≤ d) →
      ts.foldl (fun acc mc => if mc.2 = 0 then acc else max acc mc.1.deg) init ≤ d from
    hs p.terms 0 (Nat.zero_le d) h
  intro ts
  induction ts with
  | nil => intro init hi _; exact hi
  | cons mc rest ih =>
    intro init hi hmc
    dsimp only [List.foldl_cons]
    split_ifs
    · exact ih init hi fun x hx => hmc x (List.mem_cons_of_mem _ hx)
    · exact ih (max init mc.1.deg) (Nat.max_le.mpr ⟨hi, hmc mc List.mem_cons_self⟩)
        fun x hx => hmc x (List.mem_cons_of_mem _ hx)

/-- Every axiom in `fphpSAAxioms n` has multilinear syntactic degree at most `1`. -/
theorem fphpSAAxiom_maxDeg_le_one {n : Nat} {f : MLPoly ((n + 1) * n)}
    (hf : f ∈ fphpSAAxioms n) : f.maxDeg ≤ 1 := by
  simp only [fphpSAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i₁, _, i₂, _, j, _, rfl⟩
  · refine maxDeg_le_of_all_deg fun mc hmc => ?_
    dsimp only [fphpSATotPos, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · exact foldr_var_maxDeg_le_one (List.finRange n) (phpVar n i) mc h1
    · have hc : MLPoly.const ((n + 1) * n) (-1) = ⟨[(Monomial.one _, -1)]⟩ := rfl
      rw [hc] at h2
      obtain rfl := List.mem_singleton.mp h2
      simp [Monomial.one, Monomial.deg]
  · refine maxDeg_le_of_all_deg fun mc hmc => ?_
    dsimp only [fphpSATotNeg, MLPoly.add, MLPoly.neg, MLPoly.scale] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · obtain rfl := List.mem_singleton.mp h1
      simp [Monomial.one, Monomial.deg]
    · by_cases hcz : (-1 : Int) = 0
      · omega
      · simp only [hcz, ↓reduceIte] at h2
        obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp h2
        exact foldr_var_maxDeg_le_one (List.finRange n) (phpVar n i) mc₀ hmc₀
  · refine Nat.le_trans (clausePoly_maxDeg_le _) ?_
    simp [clauseAxDeg, phpInjectivityClause]

private theorem list_sum_ite_eq_one {α : Type*} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) {x₀ : α} (hx₀ : x₀ ∈ xs) :
    (xs.map fun x => if x = x₀ then (1 : Int) else 0).sum = 1 := by
  induction xs with
  | nil => cases hx₀
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnx, hndR⟩
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmr
    · have hz : (rest.map fun y => if y = x₀ then (1 : Int) else 0).sum = 0 := by
        apply List.sum_eq_zero; intro u hu
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
        have hne : y ≠ x₀ := fun h => hnx (h ▸ hy)
        simp [hne]
      simp [hz]
    · have hne : x ≠ x₀ := fun h => hnx (h ▸ hmr)
      simp [hne, ih hndR hmr]

private theorem mlPoly_eval_single_eq_eval_false_of_coeff_zero {N : Nat} (p : MLPoly N)
    (v : Fin N) (hcz : p.coeff (Monomial.var v) = 0) :
    p.eval (fun u => decide (u = v)) = p.eval (fun _ => false) := by
  let m0 : Monomial N := Monomial.var v
  let a0 : Assignment N := fun _ => false
  let a1 : Assignment N := fun u => decide (u = v)
  let S := dedupLits (m0 :: p.terms.map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmc =>
    mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mc, hmc, rfl⟩))
  have hS1 := p.intSum_terms_eq_on_support S hnd hpS (fun m => if m.eval a1 then 1 else 0)
  have hS0 := p.intSum_terms_eq_on_support S hnd hpS (fun m => if m.eval a0 then 1 else 0)
  have hmul1 : p.eval a1 = intSum S (fun m => p.coeff m * (if m.eval a1 then 1 else 0)) := by
    rw [← hS1]
    dsimp only [MLPoly.eval]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval a1 <;> simp
  have hmul0 : p.eval a0 = intSum S (fun m => p.coeff m * (if m.eval a0 then 1 else 0)) := by
    rw [← hS0]
    dsimp only [MLPoly.eval]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval a0 <;> simp
  rw [hmul1, hmul0]
  refine intSum_congr fun m _ => ?_
  by_cases hm0 : m = m0
  · subst hm0; simp [m0, hcz]
  · by_cases ha1 : m.eval a1 = true
    · have hnil : m.vars = [] := by
        by_contra hne
        obtain ⟨u, _, hu⟩ := List.exists_cons_of_ne_nil hne
        have hmem : u ∈ m.vars := by rw [hu]; exact List.mem_cons_self
        have hueq : u = v := of_decide_eq_true ((List.all_eq_true.mp ha1) u hmem)
        have hsub : ∀ w ∈ m.vars, w = v := fun w hw =>
          of_decide_eq_true ((List.all_eq_true.mp ha1) w hw)
        exact hm0 (Monomial.ext_mem fun w => by
          simp only [m0, Monomial.var, List.mem_singleton]
          exact ⟨hsub w, fun hweq => by subst hweq; exact hueq ▸ hmem⟩)
      have ha0 : m.eval a0 = true := by simp [Monomial.eval, hnil]
      simp [ha1, ha0]
    · simp only [Bool.not_eq_true] at ha1
      have ha0 : m.eval a0 = false := by
        cases h2 : m.eval a0
        · rfl
        · exfalso
          have hv0 := List.all_eq_true.mp h2
          cases hmv : m.vars with
          | nil =>
            have h1' : m.eval a1 = true := by simp [Monomial.eval, hmv]
            rw [h1'] at ha1; cases ha1
          | cons u _ =>
            have hu0 := hv0 u (by rw [hmv]; exact List.mem_cons_self)
            change false = true at hu0
            cases hu0
      simp [ha1, ha0]

private theorem fphpSAAxiom_one_le_maxDeg {n : Nat} (hn : 1 ≤ n)
    {f : MLPoly ((n + 1) * n)} (hf : f ∈ fphpSAAxioms n) : 1 ≤ f.maxDeg := by
  let j0 : Fin n := ⟨0, hn⟩
  have hsingle_eval : ∀ (i : Fin (n + 1)),
      ((List.finRange n).map fun j =>
        if (decide (phpVar n i j = phpVar n i j0)) then (1 : Int) else 0).sum = 1 := by
    intro i
    have hcongr : ((List.finRange n).map fun j =>
        if (decide (phpVar n i j = phpVar n i j0)) then (1 : Int) else 0) =
        (List.finRange n).map (fun j => if j = j0 then (1 : Int) else 0) := by
      congr 1; funext j
      have heq : (phpVar n i j = phpVar n i j0) ↔ j = j0 := by
        constructor
        · intro h
          have h' := congrArg (decodePhpVar n) h
          rw [decodePhpVar_phpVar, decodePhpVar_phpVar] at h'
          exact (Prod.ext_iff.mp h').2
        · intro h; subst h; rfl
      simp [heq]
    rw [hcongr]
    exact list_sum_ite_eq_one (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j0)
  simp only [fphpSAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i₁, _, i₂, hlt, j, _, rfl⟩
  · let m0 : Monomial ((n + 1) * n) := Monomial.var (phpVar n i j0)
    suffices hnz : (fphpSATotPos n i).coeff m0 ≠ 0 by
      have hdeg := MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := fphpSATotPos n i) (m := m0) hnz
      have hm1 : m0.deg = 1 := by simp [m0, Monomial.var, Monomial.deg]
      omega
    intro hcz
    have heq := mlPoly_eval_single_eq_eval_false_of_coeff_zero (fphpSATotPos n i) (phpVar n i j0) hcz
    rw [fphpSATotPos_eval, fphpSATotPos_eval, hsingle_eval i] at heq
    simp at heq
  · let m0 : Monomial ((n + 1) * n) := Monomial.var (phpVar n i j0)
    suffices hnz : (fphpSATotNeg n i).coeff m0 ≠ 0 by
      have hdeg := MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := fphpSATotNeg n i) (m := m0) hnz
      have hm1 : m0.deg = 1 := by simp [m0, Monomial.var, Monomial.deg]
      omega
    intro hcz
    have heq := mlPoly_eval_single_eq_eval_false_of_coeff_zero (fphpSATotNeg n i) (phpVar n i j0) hcz
    rw [fphpSATotNeg_eval, fphpSATotNeg_eval, hsingle_eval i] at heq
    simp at heq
  · let v1 := phpVar n i₁ j
    let m0 : Monomial ((n + 1) * n) := Monomial.var v1
    suffices hnz : (clausePoly (phpInjectivityClause n i₁ i₂ j)).coeff m0 ≠ 0 by
      have hdeg := MLPoly.deg_le_maxDeg_of_coeff_ne_zero
        (p := clausePoly (phpInjectivityClause n i₁ i₂ j)) (m := m0) hnz
      have hm1 : m0.deg = 1 := by simp [m0, Monomial.var, Monomial.deg]
      omega
    intro hcz
    have heq := mlPoly_eval_single_eq_eval_false_of_coeff_zero
      (clausePoly (phpInjectivityClause n i₁ i₂ j)) v1 hcz
    have hv12 : phpVar n i₁ j ≠ phpVar n i₂ j := by
      intro h
      have h' := congrArg (decodePhpVar n) h
      rw [decodePhpVar_phpVar, decodePhpVar_phpVar] at h'
      have hfi : i₁ = i₂ := (Prod.ext_iff.mp h').1
      have hlt' : i₁.val < i₂.val := hlt.2
      rw [hfi] at hlt'
      exact Nat.lt_irrefl _ hlt'
    rw [clausePoly_eval_eq, clausePoly_eval_eq] at heq
    simp [phpInjectivityClause, Lit.eval, v1, hv12.symm, intSum_cons, intSum_nil] at heq

private theorem ratSum_cons_q {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    SheraliAdamsCore.ratSum (x :: xs) f = f x + SheraliAdamsCore.ratSum xs f := rfl

private theorem ratSum_nil_q {α : Type} (f : α → ℚ) :
    SheraliAdamsCore.ratSum ([] : List α) f = 0 := rfl

private theorem ratSum_nonneg_q {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ SheraliAdamsCore.ratSum xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons x rest ih =>
    rw [ratSum_cons_q]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem ratSum_congr_q {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) :
    SheraliAdamsCore.ratSum xs f = SheraliAdamsCore.ratSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [ratSum_cons_q, ratSum_cons_q, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem allInjections_dom {α β : Type} [DecidableEq β] :
    ∀ {P : List α} {holes : List β} {σ : List (α × β)},
      σ ∈ allInjections P holes → ∀ {q : α × β}, q ∈ σ → q.1 ∈ P ∧ q.2 ∈ holes
  | [], _, σ, hσ, q, hq => by
    obtain rfl := List.mem_singleton.mp hσ; cases hq
  | p :: ps, holes, σ, hσ, q, hq => by
    dsimp only [allInjections] at hσ
    obtain ⟨h, hh, hmap⟩ := List.mem_flatMap.mp hσ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨List.mem_cons_self, hh⟩
    · obtain ⟨hp', hh'⟩ := allInjections_dom hσ' hq'
      exact ⟨List.mem_cons_of_mem _ hp', (List.mem_filter.mp hh').1⟩

private theorem allInjections_tot_unique {α β : Type} [DecidableEq β] :
    ∀ {P : List α} (_hnd : P.Nodup) {holes : List β} {σ : List (α × β)},
      σ ∈ allInjections P holes →
      ∀ i ∈ P, ∃ j ∈ holes, (i, j) ∈ σ ∧ ∀ j', (i, j') ∈ σ → j' = j
  | [], _, _, _, _, _, hi => nomatch hi
  | p :: ps, hnd, holes, σ, hσ, i, hi => by
    rcases List.nodup_cons.mp hnd with ⟨hnp, hndRest⟩
    dsimp only [allInjections] at hσ
    obtain ⟨h, hh, hmap⟩ := List.mem_flatMap.mp hσ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
    rcases List.mem_cons.mp hi with rfl | hi'
    · refine ⟨h, hh, List.mem_cons_self, fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with hhead | htail
      · exact (Prod.ext_iff.mp hhead).2
      · exfalso
        exact hnp (allInjections_dom hσ' htail).1
    · obtain ⟨j, hj, hmem, huniq⟩ := allInjections_tot_unique hndRest hσ' i hi'
      refine ⟨j, (List.mem_filter.mp hj).1, List.mem_cons_of_mem _ hmem, fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with hhead | htail
      · exfalso
        have hpeq : i = p := (Prod.ext_iff.mp hhead).1
        exact hnp (hpeq ▸ hi')
      · exact huniq j' htail

private theorem injAssign_pigeon_hole_unique_local {n : Nat} {P : List (Fin (n + 1))}
    (hnd : P.Nodup) {σ : List (Fin (n + 1) × Fin n)}
    (hσ : σ ∈ allInjections P (List.finRange n)) {i : Fin (n + 1)} (hi : i ∈ P) :
    ∃ j0 : Fin n, injAssign n σ (phpVar n i j0) = true ∧
      ∀ j : Fin n, j ≠ j0 → injAssign n σ (phpVar n i j) = false := by
  obtain ⟨j0, _, hmem, huniq⟩ := allInjections_tot_unique hnd hσ i hi
  refine ⟨j0, ?_, fun j hj => ?_⟩
  · simp [injAssign, decodePhpVar_phpVar, hmem]
  · simp only [injAssign, decodePhpVar_phpVar, decide_eq_false_iff_not]
    intro hm
    exact hj (huniq j hm)

private theorem foldr_var_varsIn {N : Nat} {α : Type*} (xs : List α) (f : α → Fin N)
    {P : Fin N → Prop} (hxs : ∀ x ∈ xs, P (f x)) :
    (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).varsIn P := by
  induction xs with
  | nil => intro mc hmc; cases hmc
  | cons x rest ih =>
    intro mc hmc v hv
    dsimp only [List.foldr_cons, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with hx | hr
    · obtain rfl := List.mem_singleton.mp hx
      simp only [Monomial.var, List.mem_singleton] at hv
      subst hv; exact hxs x List.mem_cons_self
    · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) mc hr v hv

private theorem fphpSAAxioms_blocks_and_nonneg (n : Nat) (hn : 1 ≤ n)
    {f : MLPoly ((n + 1) * n)} (hf : f ∈ fphpSAAxioms n) :
    ∃ bs : List (Fin (n + 1)), bs.length ≤ 2 ∧
      f.varsIn (fun v => (decodePhpVar n v).1 ∈ bs) ∧
      ∀ (P : List (Fin (n + 1))) (_hnd : P.Nodup) (_hlen : P.length ≤ n),
        (∀ b ∈ bs, b ∈ P) →
        ∀ a ∈ (phpBlockLocalDist n hn).support P, 0 ≤ f.eval a := by
  have hsum_one : ∀ (P : List (Fin (n + 1))) (hnd : P.Nodup) (i : Fin (n + 1)) (hi : i ∈ P)
      (σ : List (Fin (n + 1) × Fin n)) (hσ : σ ∈ allInjections P (List.finRange n)),
      ((List.finRange n).map fun j =>
        if injAssign n σ (phpVar n i j) then (1 : Int) else 0).sum = 1 := by
    intro P hnd i hi σ hσ
    obtain ⟨j₀, hj₀, hoth⟩ := injAssign_pigeon_hole_unique_local hnd hσ hi
    have hcongr : ((List.finRange n).map fun j =>
        if injAssign n σ (phpVar n i j) then (1 : Int) else 0) =
        (List.finRange n).map (fun j => if j = j₀ then (1 : Int) else 0) := by
      congr 1; funext j
      by_cases heq : j = j₀
      · subst heq; simp [hj₀]
      · have hf := hoth j heq; simp [heq, hf]
    rw [hcongr]
    exact list_sum_ite_eq_one (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j₀)
  simp only [fphpSAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i₁, _, i₂, ⟨_, hlt⟩, j, _, rfl⟩
  · refine ⟨[i], by simp, ?_, ?_⟩
    · intro mc hmc v hv
      dsimp only [fphpSATotPos, MLPoly.add] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · exact foldr_var_varsIn (P := fun v => (decodePhpVar n v).1 ∈ [i])
          (List.finRange n) (phpVar n i)
          (fun j _ => by simp only [decodePhpVar_phpVar, List.mem_singleton]) mc h1 v hv
      · have hc : MLPoly.const ((n + 1) * n) (-1) = ⟨[(Monomial.one _, -1)]⟩ := rfl
        rw [hc] at h2
        obtain rfl := List.mem_singleton.mp h2
        cases hv
    · intro P hnd _ hP a ha
      dsimp only [phpBlockLocalDist] at ha
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
      rw [fphpSATotPos_eval, hsum_one P hnd i (hP i List.mem_cons_self) σ hσ]
      omega
  · refine ⟨[i], by simp, ?_, ?_⟩
    · intro mc hmc v hv
      dsimp only [fphpSATotNeg, MLPoly.add, MLPoly.neg, MLPoly.scale] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · obtain rfl := List.mem_singleton.mp h1
        cases hv
      · by_cases hcz : (-1 : Int) = 0
        · omega
        · simp only [hcz, ↓reduceIte] at h2
          obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp h2
          exact foldr_var_varsIn (P := fun v => (decodePhpVar n v).1 ∈ [i])
            (List.finRange n) (phpVar n i)
            (fun j _ => by simp only [decodePhpVar_phpVar, List.mem_singleton]) mc₀ hmc₀ v hv
    · intro P hnd _ hP a ha
      dsimp only [phpBlockLocalDist] at ha
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
      rw [fphpSATotNeg_eval, hsum_one P hnd i (hP i List.mem_cons_self) σ hσ]
      omega
  · refine ⟨[i₁, i₂], by simp, ?_, ?_⟩
    · intro mc hmc v hv
      let raw := ((phpInjectivityClause n i₁ i₂ j).foldr
        (fun l acc => (litPoly l).add acc) (MLPoly.zero _)).add (MLPoly.const _ (-1))
      have hc : mc ∈ raw.compress.terms := hmc
      dsimp only [MLPoly.compress] at hc
      obtain ⟨m, hm_in, hfm⟩ := List.mem_filterMap.mp hc
      by_cases hz : raw.coeff m = 0
      · simp only [hz, ↓reduceIte] at hfm; cases hfm
      · simp only [hz, ↓reduceIte, Option.some.injEq] at hfm
        rw [← hfm] at hv
        obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hm_in)
        dsimp only at hv
        dsimp only [raw, phpInjectivityClause, MLPoly.add] at hmc₀
        rcases List.mem_append.mp hmc₀ with h1 | h2
        · rcases List.mem_append.mp h1 with hl1 | hl2
          · dsimp only [litPoly, MLPoly.var] at hl1
            rcases List.mem_cons.mp hl1 with rfl | hr1
            · cases hv
            · obtain rfl := List.mem_singleton.mp hr1
              simp only [Monomial.var, List.mem_singleton] at hv
              subst hv; simp [decodePhpVar_phpVar]
          · rcases List.mem_append.mp hl2 with hl2a | hl2b
            · dsimp only [litPoly, MLPoly.var] at hl2a
              rcases List.mem_cons.mp hl2a with rfl | hr2
              · cases hv
              · obtain rfl := List.mem_singleton.mp hr2
                simp only [Monomial.var, List.mem_singleton] at hv
                subst hv; simp [decodePhpVar_phpVar]
            · cases hl2b
        · have hc1 : MLPoly.const ((n + 1) * n) (-1) = ⟨[(Monomial.one _, -1)]⟩ := rfl
          rw [hc1] at h2
          obtain rfl := List.mem_singleton.mp h2
          cases hv
    · intro P hnd hlen hP a ha
      have hsat : (phpInjectivityClause n i₁ i₂ j).eval a = true := by
        refine (phpBlockLocalDist n hn).clause_satisfied P (phpInjectivityClause n i₁ i₂ j)
          hnd hlen (phpInjectivityClause_mem_phpCNF hlt j) (fun l hl => ?_) a ha ?_
        · simp only [phpInjectivityClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [decodePhpVar_phpVar, hP]
        · dsimp only [phpBlockLocalDist]
          exact div_pos zero_lt_one (Nat.cast_pos.mpr (fallingFact_pos hlen))
      exact clausePoly_eval_nonneg (phpInjectivityClause n i₁ i₂ j) a hsat

private def juntaML {n : Nat} (J : JuntaTerm n) : MLPoly n :=
  (dedupLits J.lits).foldr (fun l acc => (litPoly l).mul acc) (MLPoly.one n)

private theorem juntaML_eval {n : Nat} (J : JuntaTerm n) (a : Assignment n) :
    (juntaML J).eval a = J.toMLPoly.eval a := by
  have h1 : (juntaML J).eval a = if J.evalBool a then 1 else 0 := by
    dsimp only [juntaML]
    have hmem : ∀ (ls : List (Lit n)) (a : Assignment n),
        (ls.foldr (fun l acc => (litPoly l).mul acc) (MLPoly.one n)).eval a =
          if ls.all (fun l => l.eval a) then 1 else 0 := by
      intro ls a
      induction ls with
      | nil => simp [MLPoly.eval_one]
      | cons l rest ih =>
        rw [List.foldr_cons, MLPoly.eval_mul, litPoly_eval, ih, List.all_cons]
        cases l.eval a <;> cases rest.all (fun l => l.eval a) <;> simp
    have hall : (dedupLits J.lits).all (fun l => l.eval a) = J.evalBool a := by
      dsimp only [JuntaTerm.evalBool]
      cases h : J.lits.all (fun l => l.eval a) with
      | true =>
        exact List.all_eq_true.mpr fun l hl =>
          (List.all_eq_true.mp h) l (mem_dedupLits.mp hl)
      | false =>
        cases h2 : (dedupLits J.lits).all (fun l => l.eval a) with
        | false => rfl
        | true =>
          exfalso
          have ht : J.lits.all (fun l => l.eval a) = true :=
            List.all_eq_true.mpr fun l hl =>
              (List.all_eq_true.mp h2) l (mem_dedupLits.mpr hl)
          rw [ht] at h; cases h
    rw [hmem, hall]
  rw [h1, J.toMLPoly_eval]

private theorem juntaML_equiv {n : Nat} (J : JuntaTerm n) :
    J.toMLPoly.Equiv (juntaML J) :=
  MLPoly.equiv_of_eval_eq fun a => (juntaML_eval J a).symm

private theorem litPoly_varsIn {n : Nat} {P : Fin n → Prop} (l : Lit n) (hl : P l.var) :
    (litPoly l).varsIn P := by
  intro mc hmc v hv
  rcases l with ⟨w, (_ | _)⟩ <;> dsimp only [litPoly, MLPoly.var] at hmc
  · rcases List.mem_cons.mp hmc with rfl | hr
    · cases hv
    · obtain rfl := List.mem_singleton.mp hr
      simp only [Monomial.var, List.mem_singleton] at hv
      subst hv; exact hl
  · obtain rfl := List.mem_singleton.mp hmc
    simp only [Monomial.var, List.mem_singleton] at hv
    subst hv; exact hl

private theorem listLitPoly_varsIn {n : Nat} {P : Fin n → Prop} :
    ∀ (ls : List (Lit n)), (∀ l ∈ ls, P l.var) →
      (ls.foldr (fun l acc => (litPoly l).mul acc) (MLPoly.one n)).varsIn P
  | [], _, mc, hmc, v, hv => by
    dsimp only [List.foldr_nil, MLPoly.one] at hmc
    obtain rfl := List.mem_singleton.mp hmc
    cases hv
  | l :: rest, hls, mc, hmc, v, hv => by
    dsimp only [List.foldr_cons, MLPoly.mul] at hmc
    obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
    obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
    rcases (Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv with hv1 | hv2
    · exact litPoly_varsIn l (hls l List.mem_cons_self) mc₁ hmc₁ v hv1
    · exact listLitPoly_varsIn rest (fun x hx => hls x (List.mem_cons_of_mem _ hx)) mc₂ hmc₂ v hv2

private theorem juntaML_varsIn {n B : Nat} (blockOf : Fin n → Fin B) (J : JuntaTerm n)
    (P : List (Fin B)) (hsub : ∀ l ∈ J.lits, blockOf l.var ∈ P) :
    (juntaML J).varsIn (fun v => blockOf v ∈ P) :=
  listLitPoly_varsIn (dedupLits J.lits) fun l hl => hsub l (mem_dedupLits.mp hl)

/-- **Unconditional Linear `Ω(n)` Lower Bound on `SAPolyProof (fphpSAAxioms n)`
(`fphp_saPoly_degree_lower_bound`):**
Every static polynomial Sherali–Adams refutation `π : SAPolyProof (fphpSAAxioms n)` requires
degree at least `n` (so `n - 1 < π.degree` for `1 ≤ n`), blocked by `phpBlockLocalDist`. -/
theorem fphp_saPoly_degree_lower_bound (n : Nat) (π : SAPolyProof (fphpSAAxioms n)) :
    n ≤ π.degree := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    by_contra hlt
    have hdeg : π.degree ≤ m := by omega
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let L := phpBlockLocalDist n hn
    let blockOf : Fin ((n + 1) * n) → Fin (n + 1) := fun v => (decodePhpVar n v).1
    have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have heval := evalLinear_eq_of_equiv L.mono href
    have hnorm : evalLinear L.mono (MLPoly.const ((n + 1) * n) (-(π.denom : Int))) =
        -(π.denom : ℚ) := by
      rw [evalLinear_const]
      have hone : L.mono (Monomial.one ((n + 1) * n)) = 1 := by
        have hp1 := L.evalLinear_eq_expectation (P := []) List.nodup_nil (Nat.zero_le n)
          (fun mc hmc v hv => by
            change mc ∈ (MLPoly.one ((n + 1) * n)).terms at hmc
            dsimp only [MLPoly.one] at hmc
            rcases List.mem_singleton.mp hmc with rfl
            cases hv)
        rw [evalLinear_one] at hp1
        rw [hp1]
        have h1 : SheraliAdamsCore.ratSum (L.support [])
            (fun a => L.weight [] a * ((MLPoly.one ((n + 1) * n)).eval a : ℚ)) =
            SheraliAdamsCore.ratSum (L.support []) (L.weight []) :=
          ratSum_congr_q fun a _ => by rw [MLPoly.eval_one, Int.cast_one, mul_one]
        rw [h1]
        exact L.weight_sum_one [] List.nodup_nil (Nat.zero_le n)
      rw [hone, mul_one, Int.cast_neg, Int.cast_natCast]
    rw [hnorm, evalLinear_add] at heval
    obtain ⟨hax_deg, hju_deg⟩ := (SAPolyProof.degree_le_iff π m).mp hdeg
    have hax_nn : 0 ≤ evalLinear L.mono (π.axiomTerms.foldr
        (fun t acc => ((t.junta.toMLPoly.mul ((fphpSAAxioms n).getD t.axIdx
          (MLPoly.zero ((n + 1) * n)))).scale t.coeff).add acc)
        (MLPoly.zero ((n + 1) * n))) := by
      suffices hs : ∀ (ts : List (SAPolyAxTerm ((n + 1) * n))),
          (∀ t ∈ ts, decide (t.axIdx < (fphpSAAxioms n).length) = true) →
          (∀ t ∈ ts, t.junta.deg + ((fphpSAAxioms n).getD t.axIdx (MLPoly.zero _)).maxDeg ≤ m) →
          0 ≤ evalLinear L.mono (ts.foldr
            (fun t acc => ((t.junta.toMLPoly.mul ((fphpSAAxioms n).getD t.axIdx
              (MLPoly.zero ((n + 1) * n)))).scale t.coeff).add acc)
            (MLPoly.zero ((n + 1) * n))) from
        hs π.axiomTerms (List.all_eq_true.mp π.indices_valid) hax_deg
      intro ts
      induction ts with
      | nil => intro _ _; rw [List.foldr_nil, evalLinear_zero]
      | cons t rest ih =>
        intro hv hd
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        have hlt_idx : t.axIdx < (fphpSAAxioms n).length :=
          of_decide_eq_true (hv t List.mem_cons_self)
        let f := (fphpSAAxioms n).getD t.axIdx (MLPoly.zero ((n + 1) * n))
        have hf_mem : f ∈ fphpSAAxioms n := mem_getD_mem _ _ _ hlt_idx
        have hf_deg1 : 1 ≤ f.maxDeg := fphpSAAxiom_one_le_maxDeg hn hf_mem
        have ht_deg := hd t List.mem_cons_self
        have hm_pos : 1 ≤ m := by change t.junta.deg + f.maxDeg ≤ m at ht_deg; omega
        have hJ_deg : t.junta.deg ≤ m - 1 := by change t.junta.deg + f.maxDeg ≤ m at ht_deg; omega
        obtain ⟨bs, hbs_len, hbs_vars, hbs_nn⟩ := fphpSAAxioms_blocks_and_nonneg n hn hf_mem
        let P := dedupLits ((dedupLits t.junta.lits).map (fun l => blockOf l.var) ++ bs)
        have hP_nd : P.Nodup := nodup_dedupLits _
        have hP_len : P.length ≤ n := by
          have h1 := length_dedupLits_le ((dedupLits t.junta.lits).map (fun l => blockOf l.var) ++ bs)
          rw [List.length_append, List.length_map] at h1
          have h2 : (dedupLits t.junta.lits).length = t.junta.deg := rfl
          have hnm : n = m + 1 := rfl
          calc P.length ≤ (dedupLits t.junta.lits).length + bs.length := h1
            _ ≤ (m - 1) + 2 := Nat.add_le_add (h2 ▸ hJ_deg) hbs_len
            _ ≤ n := by omega
        have hvars : ((juntaML t.junta).mul f).varsIn (fun v => blockOf v ∈ P) := by
          intro mc hmc v hv'
          dsimp only [MLPoly.mul] at hmc
          obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
          obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
          rcases (Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv' with hv1 | hv2
          · exact mem_dedupLits.mpr (List.mem_append_left _
              (juntaML_varsIn blockOf t.junta ((dedupLits t.junta.lits).map (fun l => blockOf l.var))
                (fun l hl => List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩) mc₁ hmc₁ v hv1))
          · exact mem_dedupLits.mpr (List.mem_append_right _ (hbs_vars mc₂ hmc₂ v hv2))
        have heq_mul : (t.junta.toMLPoly.mul f).Equiv ((juntaML t.junta).mul f) :=
          MLPoly.equiv_mul (juntaML_equiv t.junta) (MLPoly.Equiv.refl f)
        have hexp := L.evalLinear_eq_expectation hP_nd hP_len hvars
        have hterm_nn : 0 ≤ evalLinear L.mono (t.junta.toMLPoly.mul f) := by
          rw [evalLinear_eq_of_equiv L.mono heq_mul, hexp]
          refine ratSum_nonneg_q fun a ha => ?_
          have hw := L.weight_nonneg P hP_nd hP_len a ha
          have hf_a := hbs_nn P hP_nd hP_len (fun b hb =>
            mem_dedupLits.mpr (List.mem_append_right _ hb)) a ha
          have hJ_a : (0 : ℚ) ≤ ((juntaML t.junta).eval a : ℚ) := by
            rw [juntaML_eval]
            exact_mod_cast t.junta.toMLPoly_eval_nonneg a
          rw [MLPoly.eval_mul, Int.cast_mul]
          exact mul_nonneg hw (mul_nonneg hJ_a (by exact_mod_cast hf_a))
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hterm_nn)
          (ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
            (fun x hx => hd x (List.mem_cons_of_mem _ hx)))
    have hju_nn : 0 ≤ evalLinear L.mono (π.juntaTerms.foldr
        (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
        (MLPoly.zero ((n + 1) * n))) := by
      suffices hs : ∀ (hs' : List (SAJuntaTerm ((n + 1) * n))),
          (∀ h ∈ hs', h.junta.deg ≤ m) →
          0 ≤ evalLinear L.mono (hs'.foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero ((n + 1) * n))) from
        hs π.juntaTerms hju_deg
      intro hs'
      induction hs' with
      | nil => intro _; rw [List.foldr_nil, evalLinear_zero]
      | cons h rest ih =>
        intro hd
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        let P := dedupLits ((dedupLits h.junta.lits).map (fun l => blockOf l.var))
        have hP_nd : P.Nodup := nodup_dedupLits _
        have hP_len : P.length ≤ n := by
          have h1 := length_dedupLits_le ((dedupLits h.junta.lits).map (fun l => blockOf l.var))
          rw [List.length_map] at h1
          have hd0 := hd h List.mem_cons_self
          have h2 : (dedupLits h.junta.lits).length = h.junta.deg := rfl
          have hnm : n = m + 1 := rfl
          calc P.length ≤ (dedupLits h.junta.lits).length := h1
            _ ≤ m := h2 ▸ hd0
            _ ≤ n := by omega
        have hvars := juntaML_varsIn blockOf h.junta P fun l hl =>
          mem_dedupLits.mpr (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
        have hterm_nn : 0 ≤ evalLinear L.mono h.junta.toMLPoly := by
          rw [evalLinear_eq_of_equiv L.mono (juntaML_equiv h.junta),
            L.evalLinear_eq_expectation hP_nd hP_len hvars]
          refine ratSum_nonneg_q fun a ha => ?_
          have hj_a : (0 : ℚ) ≤ ((juntaML h.junta).eval a : ℚ) := by
            rw [juntaML_eval]
            exact_mod_cast h.junta.toMLPoly_eval_nonneg a
          exact mul_nonneg (L.weight_nonneg P hP_nd hP_len a ha) hj_a
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hterm_nn)
          (ih fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hdenom : (0 : ℚ) < (π.denom : ℚ) := Nat.cast_pos.mpr π.denom_pos
    linarith

end PNP.QueryTFNPBridge
