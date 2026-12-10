/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ROABPAndEvalDimensionCore
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.KS01IsolatingWeightCore
import PNP.SchwartzZippelAndPITCore
import PNP.AFSSV16ReadKOABPCore

/-!
# Regularly Interleaving Sequences, Inlined `GG '20` ROABP Hitting Sets, & Read-`k` PIT (`AFSSV '16` §5)

This module formalizes Section 5 of Matthew Anderson, Michael A. Forbes, Ramprasad Saptharishi,
Amir Shpilka, and Ben Lee Volk (*CCC '16*, `doi:10.4230/LIPIcs.CCC.2016.30`; *ACM ToCT* 10(2),
2018, `doi:10.1145/3170709`; `ECCC TR15-184`), together with an inlined self-contained proof of
the basis-isolating ROABP hitting set of Zeyu Guo and Rohit Gurjar (*APPROX/RANDOM '20*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2020.4`, Definition 7 & Lemmas 8–9) built directly atop
`PNP.KS01IsolatingWeightCore.ks01_prime_mod_isolation` (`doi:10.1145/380752.380801`):

1. **Erdős–Szekeres & Iterated Per-Read-Monotone Extraction (`Section 1`, Thm 5.3, Lem 5.5):**
   - `erdos_szekeres_finset` proves the exact Seidenberg pigeonhole bound `|X| ≤ |X'| ^ 2` for
     monotone subsequences.
   - `afssv16_lemma_5_5` iterates Erdős–Szekeres `k - 1` times to extract a per-read-monotone
     subset `X' ⊆ X` with `|X| ≤ |X'| ^ (2 ^ (k - 1))`.
2. **Regularly Interleaving Pruning (`Section 2`, Def 5.6, Lems 5.7–5.8, Cor 5.10):**
   - Formalizes `Is2RegularlyInterleaving` and `IsKRegularlyInterleaving` via explicit block maps
     with one-line downward closure.
   - `afssv16_lemma_5_7_separation` proves that increasing and decreasing reads never interleave.
   - `afssv16_lemma_5_8` proves exact `|X| ≤ 3 * |X'|` pruning via the closed-interval bound
     `2 * |A| ≥ r + 1` and `2 * |A| + |E| ≤ 2 * r + 1 < 4 * |A|`.
   - `afssv16_corollary_5_10` iterates Lemma 5.8 across all `k * (k - 1) / 2` pairs of reads to
     obtain `|X| ≤ 3 ^ (k * (k - 1) / 2) * |X'|`.
3. **Mixed-Block `gapCount ≤ k` & ROABP Compilation (`Section 3`, Lems 5.11–5.12, Cor 5.14):**
   - Proves both increasing and decreasing adjacency lemmas (`afssv16_lemma_5_12_inc`,
     `afssv16_lemma_5_12_dec`) and combines them into the full mixed-block gap bound
     `afssv16_lemma_5_11` (`blockCount ≤ k`), lifting via `foldInactive` and `afssv16_lemma_2_10`
     to width-`w ^ (2 * k)`, degree-`≤ k * d` ROABPs over `FractionRing (MvPolynomial (Fin n) F)`
     (`afssv16_corollary_5_14`).
4. **Inlined `GG '20` Basis Isolation & `k`-Pass PIT (`Section 4`, GG '20 Lems 8–9, Cor 5.1):**
   - Witnesses the `u = 1` zero-weight bug at `(p = 2, d = 1)` (`gg20_u1_zero_weight_counterexample`)
     and repairs it uniformly via `ggWeight m D h u ps i = h ^ u + ∑_j w_{p_j}(i) * h ^ (u - 1 - j)`.
   - Proves `gg20_lemma_8_basis_isolating_nonzero` and bottom-up binary-merge
     `gg20_lemma_9_roabp_basis_isolation` over every `[Field K]`, deriving the arbitrary-characteristic
     explicit ROABP hitting set (`gg20_roabp_hitting_set_spec`) and `k`-pass PIT
     (`afssv16_corollary_5_1`).
5. **Exact Rational Bernoulli Lemma 5.16 & Algorithm 1 Read-`k` PIT (`Section 5`, Lem 5.16, Thm 5.15):**
   - Proves Lemma 5.16 without calculus via exact rational/real Bernoulli
     `(1 - t) ^ (q - 1) ≤ (1 - (1 - 1 / q) * t) ^ q`.
   - Constructs Algorithm 1's order-aware partition and Cartesian-product hitting set, proving
     hitting soundness and the subexponential size bound of `afssv16_theorem_5_15` over every
     sufficiently large field `[Field F]` of arbitrary characteristic.
-/

set_option autoImplicit false

namespace PNP.AFSSV16InterleavingAndReadKPIT

open scoped BigOperators Polynomial
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KS01IsolatingWeightCore
open PNP.SchwartzZippelPIT
open PNP.AFSSV16ReadKOABPCore

/-! ## Section 1: Erdős–Szekeres Theorem (Thm 5.3) & Iterated Extraction (Lemma 5.5) -/

section ErdosSzekeresAndMonotone

/-- **Erdős–Szekeres Theorem (`erdos_szekeres_finset`, AFSSV Theorem 5.3):**
Given a finite set `X` and two functions `f, g : α → Nat` injective on `X`, there exists a subset
`X' ⊆ X` with `X.card ≤ X'.card * X'.card` on which `g` is either strictly increasing or strictly
decreasing with respect to `f`. -/
theorem erdos_szekeres_finset {α : Type*} [DecidableEq α] (X : Finset α) (f g : α → Nat)
    (hf : Set.InjOn f (X : Set α)) (hg : Set.InjOn g (X : Set α)) :
    ∃ X' : Finset α, X' ⊆ X ∧ X.card ≤ X'.card * X'.card ∧
      ((∀ u ∈ X', ∀ v ∈ X', f u < f v → g u < g v) ∨
       (∀ u ∈ X', ∀ v ∈ X', f u < f v → g v < g u)) := by
  classical
  by_cases hX : X = ∅
  · subst hX; exact ⟨∅, Finset.Subset.refl _, by simp, Or.inl fun _ h => by simp at h⟩
  let incChains (x : α) : Finset (Finset α) :=
    X.powerset.filter fun S =>
      x ∈ S ∧ (∀ u ∈ S, f u ≤ f x) ∧ (∀ u ∈ S, ∀ v ∈ S, f u < f v → g u < g v)
  let decChains (x : α) : Finset (Finset α) :=
    X.powerset.filter fun S =>
      x ∈ S ∧ (∀ u ∈ S, f u ≤ f x) ∧ (∀ u ∈ S, ∀ v ∈ S, f u < f v → g v < g u)
  have hinc_ne : ∀ x ∈ X, (incChains x).Nonempty := fun x hx =>
    ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
      Finset.mem_singleton_self x, fun u hu => by rw [Finset.mem_singleton.mp hu],
      fun u hu v hv hlt => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hlt; omega⟩⟩
  have hdec_ne : ∀ x ∈ X, (decChains x).Nonempty := fun x hx =>
    ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
      Finset.mem_singleton_self x, fun u hu => by rw [Finset.mem_singleton.mp hu],
      fun u hu v hv hlt => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hlt; omega⟩⟩
  let incLen (x : α) : Nat := (incChains x).sup Finset.card
  let decLen (x : α) : Nat := (decChains x).sup Finset.card
  have hinc_pos : ∀ x ∈ X, 1 ≤ incLen x := fun x hx => by
    obtain ⟨S, hS⟩ := hinc_ne x hx
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, (Finset.mem_filter.mp hS).2.1⟩
    exact le_trans h1 (Finset.le_sup (f := Finset.card) hS)
  have hdec_pos : ∀ x ∈ X, 1 ≤ decLen x := fun x hx => by
    obtain ⟨S, hS⟩ := hdec_ne x hx
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, (Finset.mem_filter.mp hS).2.1⟩
    exact le_trans h1 (Finset.le_sup (f := Finset.card) hS)
  have hinc_att : ∀ x ∈ X, ∃ S ∈ incChains x, S.card = incLen x := fun x hx => by
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (incChains x) Finset.card (hinc_ne x hx)
    exact ⟨S, hS, le_antisymm (Finset.le_sup (f := Finset.card) hS)
      (Finset.sup_le fun T hT => hmax T hT)⟩
  have hdec_att : ∀ x ∈ X, ∃ S ∈ decChains x, S.card = decLen x := fun x hx => by
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (decChains x) Finset.card (hdec_ne x hx)
    exact ⟨S, hS, le_antisymm (Finset.le_sup (f := Finset.card) hS)
      (Finset.sup_le fun T hT => hmax T hT)⟩
  have hinj : Set.InjOn (fun x => (incLen x, decLen x)) (X : Set α) := by
    intro u hu v hv heq
    by_contra huv
    have hstep : ∀ a ∈ X, ∀ b ∈ X, f a < f b → incLen a < incLen b ∨ decLen a < decLen b := by
      intro a ha b hb hfab
      have hgab : g a ≠ g b := fun h => by
        have hab : a = b := hg ha hb h
        rw [hab] at hfab; exact lt_irrefl _ hfab
      rcases Nat.lt_or_gt_of_ne hgab with hglt | hggt
      · left
        obtain ⟨S, hS, hScard⟩ := hinc_att a ha
        obtain ⟨hSsub, haS, hSle, hSinc⟩ := Finset.mem_filter.mp hS
        have hbNotS : b ∉ S := fun hbS => by have := hSle b hbS; omega
        have hmem : insert b S ∈ incChains b := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hb (Finset.mem_powerset.mp hSsub)),
            Finset.mem_insert_self b S, ?_, ?_⟩
          · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact le_refl _
            · exact le_trans (hSle w hwS) (le_of_lt hfab)
          · intro w₁ hw₁ w₂ hw₂ hlt
            rcases Finset.mem_insert.mp hw₁ with rfl | hw₁S <;>
              rcases Finset.mem_insert.mp hw₂ with rfl | hw₂S
            · exact absurd hlt (lt_irrefl _)
            · have := hSle w₂ hw₂S; omega
            · have h1 := hSle w₁ hw₁S
              rcases Nat.eq_or_lt_of_le h1 with hfeq | hflt
              · have : w₁ = a := hf (Finset.mem_powerset.mp hSsub hw₁S) ha hfeq
                rw [this]; exact hglt
              · exact lt_trans (hSinc w₁ hw₁S a haS hflt) hglt
            · exact hSinc w₁ hw₁S w₂ hw₂S hlt
        have hle := Finset.le_sup (f := Finset.card) hmem
        rw [Finset.card_insert_of_notMem hbNotS, hScard] at hle
        exact hle
      · right
        obtain ⟨S, hS, hScard⟩ := hdec_att a ha
        obtain ⟨hSsub, haS, hSle, hSdec⟩ := Finset.mem_filter.mp hS
        have hbNotS : b ∉ S := fun hbS => by have := hSle b hbS; omega
        have hmem : insert b S ∈ decChains b := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hb (Finset.mem_powerset.mp hSsub)),
            Finset.mem_insert_self b S, ?_, ?_⟩
          · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact le_refl _
            · exact le_trans (hSle w hwS) (le_of_lt hfab)
          · intro w₁ hw₁ w₂ hw₂ hlt
            rcases Finset.mem_insert.mp hw₁ with rfl | hw₁S <;>
              rcases Finset.mem_insert.mp hw₂ with rfl | hw₂S
            · exact absurd hlt (lt_irrefl _)
            · have := hSle w₂ hw₂S; omega
            · have h1 := hSle w₁ hw₁S
              rcases Nat.eq_or_lt_of_le h1 with hfeq | hflt
              · have : w₁ = a := hf (Finset.mem_powerset.mp hSsub hw₁S) ha hfeq
                rw [this]; exact hggt
              · exact lt_trans hggt (hSdec w₁ hw₁S a haS hflt)
            · exact hSdec w₁ hw₁S w₂ hw₂S hlt
        have hle := Finset.le_sup (f := Finset.card) hmem
        rw [Finset.card_insert_of_notMem hbNotS, hScard] at hle
        exact hle
    have hne_f : f u ≠ f v := fun h => huv (hf hu hv h)
    rcases Nat.lt_or_gt_of_ne hne_f with hlt | hgt
    · rcases hstep u hu v hv hlt with h1 | h2
      · have h := congrArg Prod.fst heq; dsimp only at h; omega
      · have h := congrArg Prod.snd heq; dsimp only at h; omega
    · rcases hstep v hv u hu hgt with h1 | h2
      · have h := congrArg Prod.fst heq; dsimp only at h; omega
      · have h := congrArg Prod.snd heq; dsimp only at h; omega
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
  obtain ⟨x_inc, hx_inc, hmax_inc⟩ := Finset.exists_max_image X incLen hXne
  obtain ⟨x_dec, hx_dec, hmax_dec⟩ := Finset.exists_max_image X decLen hXne
  let M_inc := incLen x_inc
  let M_dec := decLen x_dec
  have hcard_le : X.card ≤ M_inc * M_dec := by
    let box : Finset (Nat × Nat) := Finset.Icc 1 M_inc ×ˢ Finset.Icc 1 M_dec
    have hsub : X.image (fun x => (incLen x, decLen x)) ⊆ box := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hinc_pos x hx, hmax_inc x hx⟩,
         Finset.mem_Icc.mpr ⟨hdec_pos x hx, hmax_dec x hx⟩⟩
    calc X.card = (X.image fun x => (incLen x, decLen x)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = (Finset.Icc 1 M_inc).card * (Finset.Icc 1 M_dec).card := Finset.card_product _ _
      _ = M_inc * M_dec := by simp
  by_cases hcmp : M_dec ≤ M_inc
  · obtain ⟨S, hS, hScard⟩ := hinc_att x_inc hx_inc
    obtain ⟨hSsub, _, _, hSinc⟩ := Finset.mem_filter.mp hS
    refine ⟨S, Finset.mem_powerset.mp hSsub, ?_, Or.inl hSinc⟩
    rw [hScard]
    exact le_trans hcard_le (Nat.mul_le_mul_left M_inc hcmp)
  · obtain ⟨S, hS, hScard⟩ := hdec_att x_dec hx_dec
    obtain ⟨hSsub, _, _, hSdec⟩ := Finset.mem_filter.mp hS
    refine ⟨S, Finset.mem_powerset.mp hSsub, ?_, Or.inr hSdec⟩
    rw [hScard]
    exact le_trans hcard_le (Nat.mul_le_mul_right M_dec (Nat.le_of_not_le hcmp))

/-- Position-map representation of an exact read-`k` sequence over `Fin n`:
`occur v c` is the layer index of the `c`-th occurrence of variable `v`. -/
def IsValidOccurMap {n k : Nat} (occur : Fin n → Fin k → Nat) : Prop :=
  (∀ v : Fin n, ∀ c₁ c₂ : Fin k, c₁ < c₂ → occur v c₁ < occur v c₂) ∧
  (∀ v₁ v₂ : Fin n, ∀ c₁ c₂ : Fin k, occur v₁ c₁ = occur v₂ c₂ → v₁ = v₂ ∧ c₁ = c₂)

/-- Construct the canonical `occur` map from any exact read-`k` sequence `readSeq : Fin L → Fin n`. -/
noncomputable def occurOfReadSeq {n L k : Nat} (readSeq : Fin L → Fin n)
    (hExact : IsExactReadK readSeq k) (v : Fin n) (c : Fin k) : Nat :=
  ((Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).orderEmbOfFin (hExact v) c).val

/-- `occurOfReadSeq` is a valid occurrence map with `readSeq ⟨occur v c, _⟩ = v`. -/
theorem occurOfReadSeq_spec {n L k : Nat} (readSeq : Fin L → Fin n)
    (hExact : IsExactReadK readSeq k) :
    IsValidOccurMap (occurOfReadSeq readSeq hExact) ∧
    ∀ (v : Fin n) (c : Fin k),
      ∃ hlt : occurOfReadSeq readSeq hExact v c < L,
        readSeq ⟨occurOfReadSeq readSeq hExact v c, hlt⟩ = v := by
  have hmem : ∀ (v : Fin n) (c : Fin k),
      ((Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).orderEmbOfFin (hExact v) c) ∈
        Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v := fun v c =>
    Finset.orderEmbOfFin_mem _ (hExact v) c
  refine ⟨⟨fun v c₁ c₂ hlt => ?_, fun v₁ v₂ c₁ c₂ heq => ?_⟩, fun v c => ?_⟩
  · exact ((Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).orderEmbOfFin (hExact v)).strictMono hlt
  · have hfin : (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v₁).orderEmbOfFin (hExact v₁) c₁ =
        (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v₂).orderEmbOfFin (hExact v₂) c₂ :=
      Fin.ext heq
    have hv1 : readSeq _ = v₁ := (Finset.mem_filter.mp (hmem v₁ c₁)).2
    have hv2 : readSeq _ = v₂ := (Finset.mem_filter.mp (hmem v₂ c₂)).2
    have hveq : v₁ = v₂ := by rw [← hv1, hfin, hv2]
    subst hveq
    exact ⟨rfl, ((Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v₁).orderEmbOfFin (hExact v₁)).injective hfin⟩
  · let ℓ := (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).orderEmbOfFin (hExact v) c
    exact ⟨ℓ.isLt, (Finset.mem_filter.mp (hmem v c)).2⟩

/-- Read `c` is strictly increasing on `X` with respect to variable order `ord`. -/
def IsIncRead {n k : Nat} (occur : Fin n → Fin k → Nat) (X : Finset (Fin n))
    (ord : Fin n → Nat) (c : Fin k) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ord u < ord v → occur u c < occur v c

/-- Read `c` is strictly decreasing on `X` with respect to variable order `ord`. -/
def IsDecRead {n k : Nat} (occur : Fin n → Fin k → Nat) (X : Finset (Fin n))
    (ord : Fin n → Nat) (c : Fin k) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ord u < ord v → occur v c < occur u c

/-- **Per-Read-Monotone Predicate (AFSSV Definition 5.2):**
Every read `c : Fin k` is either strictly increasing or strictly decreasing on `X` with respect to
`ord` (which is injective on `X`). -/
def IsPerReadMonotone {n k : Nat} (occur : Fin n → Fin k → Nat) (X : Finset (Fin n))
    (ord : Fin n → Nat) : Prop :=
  Set.InjOn ord (X : Set (Fin n)) ∧
  ∀ c : Fin k, IsIncRead occur X ord c ∨ IsDecRead occur X ord c

/-- Downward closure of `IsPerReadMonotone`. -/
theorem IsPerReadMonotone.mono {n k : Nat} {occur : Fin n → Fin k → Nat}
    {X Y : Finset (Fin n)} {ord : Fin n → Nat}
    (h : IsPerReadMonotone occur X ord) (hYX : Y ⊆ X) :
    IsPerReadMonotone occur Y ord :=
  ⟨h.1.mono hYX, fun c => by
    rcases h.2 c with hinc | hdec
    · exact Or.inl fun u hu v hv => hinc u (hYX hu) v (hYX hv)
    · exact Or.inr fun u hu v hv => hdec u (hYX hu) v (hYX hv)⟩

/-- **AFSSV '16 Lemma 5.5 (Iterated Erdős–Szekeres Per-Read-Monotone Extraction):**
Given a valid occurrence map `occur` (`1 ≤ k`) and any variable subset `X ⊆ Fin n`, setting
`ord v := occur v ⟨0, hk⟩`, there exists `X' ⊆ X` such that
`X.card ≤ X'.card ^ (2 ^ (k - 1))`, read `0` is increasing, and `IsPerReadMonotone occur X' ord`. -/
theorem afssv16_lemma_5_5 {n k : Nat} (hk : 1 ≤ k)
    (occur : Fin n → Fin k → Nat) (hval : IsValidOccurMap occur) (X : Finset (Fin n)) :
    let ord : Fin n → Nat := fun v => occur v ⟨0, hk⟩
    ∃ X' : Finset (Fin n), X' ⊆ X ∧
      X.card ≤ X'.card ^ (2 ^ (k - 1)) ∧
      IsIncRead occur X' ord ⟨0, hk⟩ ∧
      IsPerReadMonotone occur X' ord := by
  intro ord
  have hord_inj : Set.InjOn ord (X : Set (Fin n)) := fun u _ v _ heq =>
    (hval.2 u v ⟨0, hk⟩ ⟨0, hk⟩ heq).1
  have hiter : ∀ (r : Nat) (hr : 1 ≤ r) (hrk : r ≤ k),
      ∃ Y : Finset (Fin n), Y ⊆ X ∧
        X.card ≤ Y.card ^ (2 ^ (r - 1)) ∧
        (∀ c : Fin k, c.val < r → IsIncRead occur Y ord c ∨ IsDecRead occur Y ord c) := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ r ih =>
        intro _ hrk
        cases r with
        | zero =>
            refine ⟨X, Finset.Subset.refl X, by simp, fun c hc => ?_⟩
            have hc0 : c = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
            subst hc0
            exact Or.inl fun _ _ _ _ hlt => hlt
        | succ r' =>
            obtain ⟨Y, hYX, hYcard, hYmono⟩ := ih (by omega) (by omega)
            let cNew : Fin k := ⟨r' + 1, hrk⟩
            have hg_inj : Set.InjOn (fun v => occur v cNew) (Y : Set (Fin n)) :=
              fun u _ v _ heq => (hval.2 u v cNew cNew heq).1
            obtain ⟨Y', hY'Y, hY'sq, hY'mono⟩ :=
              erdos_szekeres_finset Y ord (fun v => occur v cNew) (hord_inj.mono hYX) hg_inj
            refine ⟨Y', hY'Y.trans hYX, ?_, fun c hc => ?_⟩
            · have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ, Nat.mul_comm]
              calc X.card ≤ Y.card ^ (2 ^ r') := hYcard
                _ ≤ (Y'.card * Y'.card) ^ (2 ^ r') := Nat.pow_le_pow_left hY'sq _
                _ = (Y'.card ^ 2) ^ (2 ^ r') := by rw [pow_two]
                _ = Y'.card ^ (2 ^ (r' + 1)) := by rw [← pow_mul, hpow]
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
              · rcases hYmono c hlt with hinc | hdec
                · exact Or.inl fun u hu v hv => hinc u (hY'Y hu) v (hY'Y hv)
                · exact Or.inr fun u hu v hv => hdec u (hY'Y hu) v (hY'Y hv)
              · have hc_eq : c = cNew := Fin.ext heq
                subst hc_eq; exact hY'mono
  obtain ⟨X', hX'X, hcard, hmono⟩ := hiter k hk (le_refl k)
  exact ⟨X', hX'X, hcard, fun _ _ _ _ hlt => hlt,
    ⟨hord_inj.mono hX'X, fun c => hmono c c.isLt⟩⟩

end ErdosSzekeresAndMonotone

/-! ## Section 2: Regularly Interleaving Sequences (`Def 5.6`, `Lems 5.7–5.8`, `Cor 5.10`) -/

section RegularlyInterleaving

/-- **2-Regularly-Interleaving Predicate (AFSSV Definition 5.6):**
For reads `c₁ < c₂`, there exists a block assignment `blk : Fin n → Nat` on `X` such that:
- within any block (`blk u = blk v`), every `c₁`-occurrence precedes every `c₂`-occurrence;
- across distinct blocks (`blk u < blk v`), both occurrences of `u` precede both of `v`. -/
def Is2RegularlyInterleaving {n k : Nat} (occur : Fin n → Fin k → Nat) (X : Finset (Fin n))
    (c₁ c₂ : Fin k) : Prop :=
  ∃ blk : Fin n → Nat,
    (∀ u ∈ X, ∀ v ∈ X, blk u = blk v → occur u c₁ < occur v c₂) ∧
    (∀ u ∈ X, ∀ v ∈ X, blk u < blk v → occur u c₂ < occur v c₁)

/-- **`k`-Regularly-Interleaving Predicate (AFSSV Definition 5.6):**
Every pair of distinct reads `c₁ < c₂` is 2-regularly-interleaving on `X`. -/
def IsKRegularlyInterleaving {n k : Nat} (occur : Fin n → Fin k → Nat) (X : Finset (Fin n)) : Prop :=
  ∀ c₁ c₂ : Fin k, c₁ < c₂ → Is2RegularlyInterleaving occur X c₁ c₂

/-- Downward closure of `Is2RegularlyInterleaving`. -/
theorem Is2RegularlyInterleaving.mono {n k : Nat} {occur : Fin n → Fin k → Nat}
    {X Y : Finset (Fin n)} {c₁ c₂ : Fin k}
    (h : Is2RegularlyInterleaving occur X c₁ c₂) (hYX : Y ⊆ X) :
    Is2RegularlyInterleaving occur Y c₁ c₂ := by
  obtain ⟨blk, hsame, hdiff⟩ := h
  exact ⟨blk, fun u hu v hv => hsame u (hYX hu) v (hYX hv),
    fun u hu v hv => hdiff u (hYX hu) v (hYX hv)⟩

/-- Downward closure of `IsKRegularlyInterleaving`. -/
theorem IsKRegularlyInterleaving.mono {n k : Nat} {occur : Fin n → Fin k → Nat}
    {X Y : Finset (Fin n)} (h : IsKRegularlyInterleaving occur X) (hYX : Y ⊆ X) :
    IsKRegularlyInterleaving occur Y := fun c₁ c₂ hlt => (h c₁ c₂ hlt).mono hYX

/-- **AFSSV '16 Lemma 5.7 (Opposite-Monotonicity Separation):**
If `c₁ < c₂` have opposite monotonicities (one increasing, one decreasing) on `X` with respect to
an injective ordering `ord`, then EVERY `c₁`-occurrence strictly precedes EVERY `c₂`-occurrence on
`X`. -/
theorem afssv16_lemma_5_7_separation {n k : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {X : Finset (Fin n)} {ord : Fin n → Nat}
    (hord : Set.InjOn ord (X : Set (Fin n)))
    {c₁ c₂ : Fin k} (hlt : c₁ < c₂)
    (hopp : (IsIncRead occur X ord c₁ ∧ IsDecRead occur X ord c₂) ∨
            (IsDecRead occur X ord c₁ ∧ IsIncRead occur X ord c₂)) :
    ∀ u ∈ X, ∀ v ∈ X, occur u c₁ < occur v c₂ := by
  intro u hu v hv
  rcases lt_trichotomy (ord u) (ord v) with hlt' | heq | hgt'
  · rcases hopp with ⟨hinc1, _⟩ | ⟨_, hinc2⟩
    · exact lt_trans (hinc1 u hu v hv hlt') (hval.1 v c₁ c₂ hlt)
    · exact lt_trans (hval.1 u c₁ c₂ hlt) (hinc2 u hu v hv hlt')
  · rw [hord hu hv heq]; exact hval.1 v c₁ c₂ hlt
  · rcases hopp with ⟨_, hdec2⟩ | ⟨hdec1, _⟩
    · exact lt_trans (hval.1 u c₁ c₂ hlt) (hdec2 v hv u hu hgt')
    · exact lt_trans (hdec1 v hv u hu hgt') (hval.1 v c₁ c₂ hlt)

/-- Core increasing-pair case of AFSSV Lemma 5.8 (`|X| ≤ 3 * |X'|`). -/
private theorem lemma_5_8_both_inc {n k : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {c₁ c₂ : Fin k} (hlt : c₁ < c₂) :
    ∀ (m : Nat) (X : Finset (Fin n)) (ord : Fin n → Nat),
      X.card ≤ m →
      Set.InjOn ord (X : Set (Fin n)) →
      IsIncRead occur X ord c₁ → IsIncRead occur X ord c₂ →
      ∃ X' : Finset (Fin n), X' ⊆ X ∧ X.card ≤ 3 * X'.card ∧
        Is2RegularlyInterleaving occur X' c₁ c₂ := by
  classical
  intro m
  induction m with
  | zero =>
      intro X _ hcard _ _ _
      have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hX
      exact ⟨∅, Finset.Subset.refl _, by simp, ⟨fun _ => 0, fun _ h => by simp at h,
        fun _ h => by simp at h⟩⟩
  | succ m ih =>
      intro X ord hcard hord hinc1 hinc2
      by_cases hX0 : X = ∅
      · subst hX0
        exact ⟨∅, Finset.Subset.refl _, by simp, ⟨fun _ => 0, fun _ h => by simp at h,
          fun _ h => by simp at h⟩⟩
      have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
      let occOf : Fin n × Bool → Nat := fun p => if p.2 then occur p.1 c₂ else occur p.1 c₁
      let dom : Finset (Fin n × Bool) := X ×ˢ Finset.univ
      have hocc_inj : Set.InjOn occOf (dom : Set (Fin n × Bool)) := by
        rintro ⟨u, b₁⟩ _ ⟨v, b₂⟩ _ heq
        cases b₁ <;> cases b₂ <;> simp only [occOf, ↓reduceIte, Bool.false_eq_true] at heq
        · exact Prod.ext (hval.2 u v c₁ c₁ heq).1 rfl
        · have hc := (hval.2 u v c₁ c₂ heq).2; exact absurd hc (ne_of_lt hlt)
        · have hc := (hval.2 u v c₂ c₁ heq).2; exact absurd hc (ne_of_gt hlt)
        · exact Prod.ext (hval.2 u v c₂ c₂ heq).1 rfl
      let rank : Fin n × Bool → Nat := fun p => (dom.filter fun q => occOf q < occOf p).card
      have hrank_lt_iff : ∀ p ∈ dom, ∀ q ∈ dom, rank p < rank q ↔ occOf p < occOf q := by
        intro p hp q hq
        constructor
        · intro hrlt
          by_contra hge
          have hle : occOf q ≤ occOf p := Nat.le_of_not_lt hge
          have hsub : dom.filter (fun z => occOf z < occOf q) ⊆
              dom.filter (fun z => occOf z < occOf p) := fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hle⟩
          have := Finset.card_le_card hsub
          dsimp only [rank] at hrlt; omega
        · intro holt
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨p, Finset.mem_filter.mpr ⟨hp, holt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro z hz
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              lt_trans (Finset.mem_filter.mp hz).2 holt⟩
      have hrank_inj : Set.InjOn rank (dom : Set (Fin n × Bool)) := by
        intro p hp q hq heq
        rcases lt_trichotomy (occOf p) (occOf q) with h1 | h2 | h3
        · have := (hrank_lt_iff p hp q hq).mpr h1; omega
        · exact hocc_inj hp hq h2
        · have := (hrank_lt_iff q hq p hp).mpr h3; omega
      have hrank_1_lt_2 : ∀ z ∈ X, rank (z, false) < rank (z, true) := fun z hz =>
        (hrank_lt_iff (z, false) (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)
          (z, true) (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)).mpr (hval.1 z c₁ c₂ hlt)
      let dist (z : Fin n) : Nat := rank (z, true) - rank (z, false)
      obtain ⟨x, hxX, hx_max⟩ := Finset.exists_max_image X dist hXne
      let r := dist x
      have hr_pos : 1 ≤ r := by have := hrank_1_lt_2 x hxX; dsimp only [r, dist]; omega
      let lo0 := rank (x, false)
      let hi0 := rank (x, true)
      have hhi0_eq : hi0 = lo0 + r := by have := hrank_1_lt_2 x hxX; dsimp only [lo0, hi0, r, dist]; omega
      -- Every rank in `[lo0, hi0]` corresponds to an element of `dom`.
      let A := X.filter fun z => lo0 ≤ rank (z, false) ∧ rank (z, false) ≤ hi0
      let B := X.filter fun z => lo0 ≤ rank (z, true) ∧ rank (z, true) ≤ hi0
      have hAB_sum : r + 1 ≤ A.card + B.card := by
        let J : Finset (Fin n × Bool) := dom.filter fun p => lo0 ≤ rank p ∧ rank p ≤ hi0
        have hJ_card : J.card = r + 1 := by
          have hsub_dom : ∀ k : Nat, lo0 ≤ k → k ≤ hi0 → ∃ p ∈ dom, rank p = k := by
            have hvals : dom.image rank = Finset.range dom.card := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro k hk
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
                refine Finset.mem_range.mpr (Finset.card_lt_card ?_)
                rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ dom)]
                exact ⟨p, hp, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
              · rw [Finset.card_image_of_injOn hrank_inj, Finset.card_range]
            intro k hlo hhi
            have hlt_dom : k < dom.card := by
              have hhi_lt : hi0 < dom.card := by
                have hmem : hi0 ∈ dom.image rank :=
                  Finset.mem_image_of_mem rank (Finset.mem_product.mpr ⟨hxX, Finset.mem_univ _⟩)
                rw [hvals, Finset.mem_range] at hmem; exact hmem
              omega
            have hmem : k ∈ dom.image rank := by rw [hvals, Finset.mem_range]; exact hlt_dom
            exact Finset.mem_image.mp hmem
          have himg : J.image rank = Finset.Icc lo0 hi0 := by
            ext k; simp only [Finset.mem_image, J, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨p, ⟨_, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              obtain ⟨p, hp, hrp⟩ := hsub_dom k h1 h2
              exact ⟨p, ⟨hp, hrp.symm ▸ h1, hrp.symm ▸ h2⟩, hrp⟩
          calc J.card = (J.image rank).card :=
                  (Finset.card_image_of_injOn (hrank_inj.mono (Finset.filter_subset _ dom))).symm
            _ = (Finset.Icc lo0 hi0).card := by rw [himg]
            _ = r + 1 := by rw [Nat.card_Icc]; omega
        have hJ_split : J ⊆ (A.image fun z => (z, false)) ∪ (B.image fun z => (z, true)) := by
          rintro ⟨z, b⟩ hp
          obtain ⟨hdom, h1, h2⟩ := Finset.mem_filter.mp hp
          have hzX : z ∈ X := (Finset.mem_product.mp hdom).1
          cases b
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzX, h1, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzX, h1, h2⟩))
        calc r + 1 = J.card := hJ_card.symm
          _ ≤ ((A.image fun z => (z, false)) ∪ (B.image fun z => (z, true))).card := Finset.card_le_card hJ_split
          _ ≤ (A.image fun z => (z, false)).card + (B.image fun z => (z, true)).card := Finset.card_union_le _ _
          _ ≤ A.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      -- Helper to close the recursive split given a kept block `K ⊆ X` inside `[Ilo, Ihi]` containing `x`.
      have hcombine : ∀ (K : Finset (Fin n)) (Ilo Ihi : Nat),
          K ⊆ X → x ∈ K →
          (∀ u ∈ K, ∀ v ∈ K, occur u c₁ < occur v c₂) →
          (∀ z ∈ K, Ilo ≤ rank (z, false) ∧ rank (z, true) ≤ Ihi) →
          Ihi - Ilo ≤ 2 * r →
          r + 1 ≤ 2 * K.card →
          ∃ X' : Finset (Fin n), X' ⊆ X ∧ X.card ≤ 3 * X'.card ∧
            Is2RegularlyInterleaving occur X' c₁ c₂ := by
        intro K Ilo Ihi hKX hxK hK_reg hK_in hIlen hK_lb
        have hx_in := hK_in x hxK
        let E := (X \ K).filter fun w =>
          (Ilo ≤ rank (w, false) ∧ rank (w, false) ≤ Ihi) ∨
          (Ilo ≤ rank (w, true) ∧ rank (w, true) ≤ Ihi)
        have hKE_bound : K.card + E.card ≤ 3 * K.card := by
          let Kdom : Finset (Fin n × Bool) := K ×ˢ Finset.univ
          let Edom : Finset (Fin n × Bool) := E.image fun w =>
            if Ilo ≤ rank (w, false) ∧ rank (w, false) ≤ Ihi then (w, false) else (w, true)
          have hdisj : Disjoint Kdom Edom := by
            rw [Finset.disjoint_left]
            rintro ⟨z, b⟩ h1 h2
            obtain ⟨w, hwE, heq⟩ := Finset.mem_image.mp h2
            have hzw : w = z := by split_ifs at heq <;> exact congrArg Prod.fst heq
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwE).1).2 (hzw ▸ (Finset.mem_product.mp h1).1)
          have hEdom_card : Edom.card = E.card := Finset.card_image_of_injOn fun w₁ _ w₂ _ heq => by
            split_ifs at heq <;> exact congrArg Prod.fst heq
          have hKdom_card : Kdom.card = 2 * K.card := by
            rw [Finset.card_product]; simp [Nat.mul_comm]
          have hsub_Icc : (Kdom ∪ Edom).image rank ⊆ Finset.Icc Ilo Ihi := by
            intro k hk
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
            rcases Finset.mem_union.mp hp with hK | hE
            · rcases p with ⟨z, b⟩
              have hzK : z ∈ K := (Finset.mem_product.mp hK).1
              have h12 := hK_in z hzK
              have hltz := hrank_1_lt_2 z (hKX hzK)
              cases b <;> exact Finset.mem_Icc.mpr (by omega)
            · obtain ⟨w, hwE, rfl⟩ := Finset.mem_image.mp hE
              rcases (Finset.mem_filter.mp hwE).2 with h1 | h2
              · simp only [h1, and_self, ↓reduceIte]; exact Finset.mem_Icc.mpr h1
              · split_ifs with h1
                · exact Finset.mem_Icc.mpr h1
                · exact Finset.mem_Icc.mpr h2
          have hsub_dom : Kdom ∪ Edom ⊆ dom := by
            refine Finset.union_subset (Finset.product_subset_product_left hKX) ?_
            intro p hp
            obtain ⟨w, hwE, rfl⟩ := Finset.mem_image.mp hp
            have hwX : w ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwE).1).1
            split_ifs <;> exact Finset.mem_product.mpr ⟨hwX, Finset.mem_univ _⟩
          have hle_Icc : 2 * K.card + E.card ≤ Ihi - Ilo + 1 := by
            calc 2 * K.card + E.card = Kdom.card + Edom.card := by rw [hKdom_card, hEdom_card]
              _ = (Kdom ∪ Edom).card := (Finset.card_union_of_disjoint hdisj).symm
              _ = ((Kdom ∪ Edom).image rank).card :=
                  (Finset.card_image_of_injOn (hrank_inj.mono hsub_dom)).symm
              _ ≤ (Finset.Icc Ilo Ihi).card := Finset.card_le_card hsub_Icc
              _ = Ihi - Ilo + 1 := by
                  have := hrank_1_lt_2 x hxX
                  rw [Nat.card_Icc]; omega
          omega
        let Xrem := (X \ K) \ E
        let Xleft := Xrem.filter fun w => rank (w, true) < Ilo
        let Xright := Xrem.filter fun w => Ihi < rank (w, false)
        have hrem_split : Xrem = Xleft ∪ Xright := by
          ext w
          simp only [Xleft, Xright, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hw
            have hwX : w ∈ X := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
            have hwNotE : w ∉ E := (Finset.mem_sdiff.mp hw).2
            have hnotIn : ¬ ((Ilo ≤ rank (w, false) ∧ rank (w, false) ≤ Ihi) ∨
                (Ilo ≤ rank (w, true) ∧ rank (w, true) ≤ Ihi)) := fun h =>
              hwNotE (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
            have hltw := hrank_1_lt_2 w hwX
            have hdistw : dist w ≤ r := hx_max w hwX
            dsimp only [dist] at hdistw
            by_cases h1 : rank (w, true) < Ilo
            · exact Or.inl ⟨hw, h1⟩
            · by_cases h2 : Ihi < rank (w, false)
              · exact Or.inr ⟨hw, h2⟩
              · exfalso; dsimp only [lo0, hi0] at hx_in hhi0_eq; omega
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        have hLR_disj : Disjoint Xleft Xright := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have hwX : w ∈ X := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
          have hltw := hrank_1_lt_2 w hwX
          have hltx := hrank_1_lt_2 x hxX
          omega
        have hL_sub : Xleft ⊆ X :=
          (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
        have hR_sub : Xright ⊆ X :=
          (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
        have hxNotL : x ∉ Xleft := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hxK
        have hxNotR : x ∉ Xright := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hxK
        have hL_le_m : Xleft.card ≤ m := by
          have hlt_c : Xleft.card < X.card := Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset hL_sub).mpr ⟨x, hxX, hxNotL⟩)
          omega
        have hR_le_m : Xright.card ≤ m := by
          have hlt_c : Xright.card < X.card := Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset hR_sub).mpr ⟨x, hxX, hxNotR⟩)
          omega
        obtain ⟨XL', hXL'_sub, hXL'_card, ⟨blkL, hblkL_same, hblkL_diff⟩⟩ :=
          ih Xleft ord hL_le_m (hord.mono hL_sub)
            (fun u hu v hv => hinc1 u (hL_sub hu) v (hL_sub hv))
            (fun u hu v hv => hinc2 u (hL_sub hu) v (hL_sub hv))
        obtain ⟨XR', hXR'_sub, hXR'_card, ⟨blkR, hblkR_same, hblkR_diff⟩⟩ :=
          ih Xright ord hR_le_m (hord.mono hR_sub)
            (fun u hu v hv => hinc1 u (hR_sub hu) v (hR_sub hv))
            (fun u hu v hv => hinc2 u (hR_sub hu) v (hR_sub hv))
        have hdisj_LK : Disjoint XL' K := Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hXL'_sub h1)).1).1).2 h2
        have hdisj_RK : Disjoint XR' K := Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hXR'_sub h1)).1).1).2 h2
        have hdisj_LR' : Disjoint XL' XR' := Disjoint.mono hXL'_sub hXR'_sub hLR_disj
        let X' := XL' ∪ K ∪ XR'
        have hX'_card : X'.card = XL'.card + K.card + XR'.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LR', hdisj_RK.symm⟩),
            Finset.card_union_of_disjoint hdisj_LK]
        have hX_split_card : X.card = Xleft.card + (K.card + E.card) + Xright.card := by
          have h1 : X.card = (X \ K).card + K.card := by
            rw [Finset.card_sdiff_of_subset hKX]; have := Finset.card_le_card hKX; omega
          have hE_sub : E ⊆ X \ K := Finset.filter_subset _ _
          have h2 : (X \ K).card = Xrem.card + E.card := by
            rw [Finset.card_sdiff_of_subset hE_sub]; have := Finset.card_le_card hE_sub; omega
          have h3 : Xrem.card = Xleft.card + Xright.card := by
            rw [hrem_split, Finset.card_union_of_disjoint hLR_disj]
          omega
        let M_L : Nat := XL'.sup blkL + 1
        let blk : Fin n → Nat := fun w =>
          if w ∈ XL' then blkL w else if w ∈ K then M_L else M_L + 1 + blkR w
        have hblkL_lt : ∀ w ∈ XL', blkL w < M_L := fun w hw =>
          Nat.lt_succ_of_le (Finset.le_sup (f := blkL) hw)
        have hocc_of_rank : ∀ u ∈ X, ∀ v ∈ X, ∀ b₁ b₂ : Bool,
            rank (u, b₁) < rank (v, b₂) → occOf (u, b₁) < occOf (v, b₂) := fun u hu v hv b₁ b₂ hr =>
          (hrank_lt_iff (u, b₁) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)
            (v, b₂) (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)).mp hr
        refine ⟨X', Finset.union_subset (Finset.union_subset (hXL'_sub.trans hL_sub) hKX)
          (hXR'_sub.trans hR_sub), by omega, ⟨blk, ?_, ?_⟩⟩
        · intro u hu v hv hbeq
          have hu_mem := Finset.mem_union.mp hu
          have hv_mem := Finset.mem_union.mp hv
          by_cases huL : u ∈ XL' <;> by_cases hvL : v ∈ XL'
          · exact hblkL_same u huL v hvL (by simpa [blk, huL, hvL] using hbeq)
          · have : blkL u < M_L := hblkL_lt u huL
            simp only [blk, huL, hvL, ↓reduceIte] at hbeq
            split_ifs at hbeq <;> omega
          · have : blkL v < M_L := hblkL_lt v hvL
            simp only [blk, huL, hvL, ↓reduceIte] at hbeq
            split_ifs at hbeq <;> omega
          · by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
            · exact hK_reg u huK v hvK
            · simp only [blk, huL, hvL, huK, hvK, ↓reduceIte] at hbeq; omega
            · simp only [blk, huL, hvL, huK, hvK, ↓reduceIte] at hbeq; omega
            · have huR : u ∈ XR' := by
                rcases hu_mem with h1 | h2
                · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                · exact h2
              have hvR : v ∈ XR' := by
                rcases hv_mem with h1 | h2
                · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                · exact h2
              have hbr : blkR u = blkR v := by simp only [blk, huL, hvL, huK, hvK, ↓reduceIte] at hbeq; omega
              exact hblkR_same u huR v hvR hbr
        · intro u hu v hv hblt
          have hu_mem := Finset.mem_union.mp hu
          have hv_mem := Finset.mem_union.mp hv
          by_cases huL : u ∈ XL'
          · have huX : u ∈ X := hL_sub (hXL'_sub huL)
            have hu_lt_Ilo : rank (u, true) < Ilo := (Finset.mem_filter.mp (hXL'_sub huL)).2
            by_cases hvL : v ∈ XL'
            · exact hblkL_diff u huL v hvL (by simpa [blk, huL, hvL] using hblt)
            · by_cases hvK : v ∈ K
              · exact hocc_of_rank u huX v (hKX hvK) true false (lt_of_lt_of_le hu_lt_Ilo (hK_in v hvK).1)
              · have hvR : v ∈ XR' := by
                  rcases hv_mem with h1 | h2
                  · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                  · exact h2
                have hv_gt_Ihi : Ihi < rank (v, false) := (Finset.mem_filter.mp (hXR'_sub hvR)).2
                have hltx := hrank_1_lt_2 x hxX
                exact hocc_of_rank u huX v (hR_sub (hXR'_sub hvR)) true false (by omega)
          · by_cases huK : u ∈ K
            · have hu_le_Ihi : rank (u, true) ≤ Ihi := (hK_in u huK).2
              by_cases hvL : v ∈ XL'
              · have := hblkL_lt v hvL; simp only [blk, huL, huK, hvL, ↓reduceIte] at hblt; omega
              · by_cases hvK : v ∈ K
                · simp only [blk, huL, huK, hvL, hvK, ↓reduceIte] at hblt; omega
                · have hvR : v ∈ XR' := by
                    rcases hv_mem with h1 | h2
                    · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                    · exact h2
                  have hv_gt_Ihi : Ihi < rank (v, false) := (Finset.mem_filter.mp (hXR'_sub hvR)).2
                  exact hocc_of_rank u (hKX huK) v (hR_sub (hXR'_sub hvR)) true false
                    (lt_of_le_of_lt hu_le_Ihi hv_gt_Ihi)
            · have huR : u ∈ XR' := by
                rcases hu_mem with h1 | h2
                · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                · exact h2
              by_cases hvL : v ∈ XL'
              · have := hblkL_lt v hvL; simp only [blk, huL, huK, hvL, ↓reduceIte] at hblt; omega
              · by_cases hvK : v ∈ K
                · simp only [blk, huL, huK, hvL, hvK, ↓reduceIte] at hblt; omega
                · have hvR : v ∈ XR' := by
                    rcases hv_mem with h1 | h2
                    · rcases Finset.mem_union.mp h1 with h | h <;> contradiction
                    · exact h2
                  have hbr : blkR u < blkR v := by simp only [blk, huL, huK, hvL, hvK, ↓reduceIte] at hblt; omega
                  exact hblkR_diff u huR v hvR hbr
      -- Split on whether `A` or `B` has `2 * card ≥ r + 1`.
      by_cases hA : r + 1 ≤ 2 * A.card
      · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxX, le_refl _, le_of_lt (hrank_1_lt_2 x hxX)⟩
        obtain ⟨y, hyA, hy_max⟩ := Finset.exists_max_image A (fun z => rank (z, true)) ⟨x, hxA⟩
        have hyX : y ∈ X := (Finset.mem_filter.mp hyA).1
        have hIhi_le : rank (y, true) - lo0 ≤ 2 * r := by
          have hy1 := (Finset.mem_filter.mp hyA).2
          have hy_dist : dist y ≤ r := hx_max y hyX
          dsimp only [dist] at hy_dist
          omega
        refine hcombine A lo0 (rank (y, true)) (Finset.filter_subset _ X) hxA ?_ ?_ hIhi_le hA
        · intro u hu v hv
          have huX : u ∈ X := (Finset.mem_filter.mp hu).1
          have hvX : v ∈ X := (Finset.mem_filter.mp hv).1
          have hu_le : rank (u, false) ≤ hi0 := (Finset.mem_filter.mp hu).2.2
          have hv_ge_lo : lo0 ≤ rank (v, false) := (Finset.mem_filter.mp hv).2.1
          have hx_le_v_ord : ord x ≤ ord v := by
            by_contra hgt
            have hlt_ord : ord v < ord x := Nat.lt_of_not_le hgt
            have hlt_r := (hrank_lt_iff (v, false) (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩)
              (x, false) (Finset.mem_product.mpr ⟨hxX, Finset.mem_univ _⟩)).mpr (hinc1 v hvX x hxX hlt_ord)
            dsimp only [lo0] at hv_ge_lo; omega
          have hhi_le_v : hi0 ≤ rank (v, true) := by
            rcases Nat.eq_or_lt_of_le hx_le_v_ord with heq | hlt_ord
            · dsimp only [hi0]; rw [hord hxX hvX heq]
            · exact le_of_lt ((hrank_lt_iff (x, true) (Finset.mem_product.mpr ⟨hxX, Finset.mem_univ _⟩)
                (v, true) (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩)).mpr (hinc2 x hxX v hvX hlt_ord))
          have hne_r : rank (u, false) ≠ rank (v, true) := fun h => by
            have := hrank_inj (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)
              (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩) h
            cases congrArg Prod.snd this
          exact (hrank_lt_iff (u, false) (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)
            (v, true) (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩)).mp (by omega)
        · intro z hz
          exact ⟨(Finset.mem_filter.mp hz).2.1, hy_max z hz⟩
      · have hB : r + 1 ≤ 2 * B.card := by omega
        have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxX, le_of_lt (hrank_1_lt_2 x hxX), le_refl _⟩
        obtain ⟨y, hyB, hy_min⟩ := Finset.exists_min_image B (fun z => rank (z, false)) ⟨x, hxB⟩
        have hyX : y ∈ X := (Finset.mem_filter.mp hyB).1
        have hIhi_le : hi0 - rank (y, false) ≤ 2 * r := by
          have hy2 := (Finset.mem_filter.mp hyB).2
          have hy_dist : dist y ≤ r := hx_max y hyX
          dsimp only [dist] at hy_dist
          omega
        refine hcombine B (rank (y, false)) hi0 (Finset.filter_subset _ X) hxB ?_ ?_ hIhi_le hB
        · intro u hu v hv
          have huX : u ∈ X := (Finset.mem_filter.mp hu).1
          have hvX : v ∈ X := (Finset.mem_filter.mp hv).1
          have hv_ge : lo0 ≤ rank (v, true) := (Finset.mem_filter.mp hv).2.1
          have hu_le_hi : rank (u, true) ≤ hi0 := (Finset.mem_filter.mp hu).2.2
          have hu_le_x_ord : ord u ≤ ord x := by
            by_contra hgt
            have hlt_ord : ord x < ord u := Nat.lt_of_not_le hgt
            have hlt_r := (hrank_lt_iff (x, true) (Finset.mem_product.mpr ⟨hxX, Finset.mem_univ _⟩)
              (u, true) (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)).mpr (hinc2 x hxX u huX hlt_ord)
            dsimp only [hi0] at hu_le_hi; omega
          have hu_le_lo : rank (u, false) ≤ lo0 := by
            rcases Nat.eq_or_lt_of_le hu_le_x_ord with heq | hlt_ord
            · dsimp only [lo0]; rw [hord huX hxX heq]
            · exact le_of_lt ((hrank_lt_iff (u, false) (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)
                (x, false) (Finset.mem_product.mpr ⟨hxX, Finset.mem_univ _⟩)).mpr (hinc1 u huX x hxX hlt_ord))
          have hne_r : rank (u, false) ≠ rank (v, true) := fun h => by
            have := hrank_inj (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)
              (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩) h
            cases congrArg Prod.snd this
          exact (hrank_lt_iff (u, false) (Finset.mem_product.mpr ⟨huX, Finset.mem_univ _⟩)
            (v, true) (Finset.mem_product.mpr ⟨hvX, Finset.mem_univ _⟩)).mp (by omega)
        · intro z hz
          exact ⟨hy_min z hz, (Finset.mem_filter.mp hz).2.2⟩

/-- **AFSSV '16 Lemma 5.8 (`afssv16_lemma_5_8`, Exact `1/3`-Density Pruning):**
For any per-read-monotone subset `X` and any pair of reads `c₁ < c₂`, there exists `X' ⊆ X` with
`X.card ≤ 3 * X'.card` that is 2-regularly-interleaving on `(c₁, c₂)`. -/
theorem afssv16_lemma_5_8 {n k : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {X : Finset (Fin n)} {ord : Fin n → Nat}
    (hmono : IsPerReadMonotone occur X ord) {c₁ c₂ : Fin k} (hlt : c₁ < c₂) :
    ∃ X' : Finset (Fin n), X' ⊆ X ∧ X.card ≤ 3 * X'.card ∧
      Is2RegularlyInterleaving occur X' c₁ c₂ := by
  rcases hmono.2 c₁ with hinc1 | hdec1 <;> rcases hmono.2 c₂ with hinc2 | hdec2
  · exact lemma_5_8_both_inc hval hlt X.card X ord (le_refl _) hmono.1 hinc1 hinc2
  · exact ⟨X, Finset.Subset.refl X, by omega, ⟨fun _ => 0,
      fun u hu v hv _ => afssv16_lemma_5_7_separation hval hmono.1 hlt (Or.inl ⟨hinc1, hdec2⟩) u hu v hv,
      fun _ _ _ _ h => absurd h (lt_irrefl 0)⟩⟩
  · exact ⟨X, Finset.Subset.refl X, by omega, ⟨fun _ => 0,
      fun u hu v hv _ => afssv16_lemma_5_7_separation hval hmono.1 hlt (Or.inr ⟨hdec1, hinc2⟩) u hu v hv,
      fun _ _ _ _ h => absurd h (lt_irrefl 0)⟩⟩
  · -- Both decreasing: reverse `ord` via `M - ord v` so both reads become increasing.
    let M := X.sup ord
    let ordRev : Fin n → Nat := fun v => M - ord v
    have hrev_inj : Set.InjOn ordRev (X : Set (Fin n)) := fun u hu v hv heq => by
      have huM : ord u ≤ M := Finset.le_sup (f := ord) hu
      have hvM : ord v ≤ M := Finset.le_sup (f := ord) hv
      exact hmono.1 hu hv (by dsimp only [ordRev] at heq; omega)
    have hrev_inc : ∀ c : Fin k, IsDecRead occur X ord c → IsIncRead occur X ordRev c :=
      fun c hdec u hu v hv hlt' => by
        have huM : ord u ≤ M := Finset.le_sup (f := ord) hu
        have hvM : ord v ≤ M := Finset.le_sup (f := ord) hv
        exact hdec v hv u hu (by dsimp only [ordRev] at hlt'; omega)
    exact lemma_5_8_both_inc hval hlt X.card X ordRev (le_refl _) hrev_inj
      (hrev_inc c₁ hdec1) (hrev_inc c₂ hdec2)

/-- **AFSSV '16 Corollary 5.10 (`afssv16_corollary_5_10`):**
Iterating Lemma 5.8 over all `k * (k - 1) / 2` pairs of reads `c₁ < c₂` yields a subset `X' ⊆ X`
that is both per-read-monotone and `k`-regularly-interleaving, with
`X.card ≤ 3 ^ (k * (k - 1) / 2) * X'.card`. -/
theorem afssv16_corollary_5_10 {n k : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {X : Finset (Fin n)} {ord : Fin n → Nat}
    (hmono : IsPerReadMonotone occur X ord) :
    ∃ X' : Finset (Fin n), X' ⊆ X ∧
      X.card ≤ 3 ^ (k * (k - 1) / 2) * X'.card ∧
      IsPerReadMonotone occur X' ord ∧
      IsKRegularlyInterleaving occur X' := by
  classical
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2
  have hpairs_card : pairs.card = k * (k - 1) / 2 := by
    have h2 : 2 * pairs.card = k * (k - 1) := by
      let revPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k => p.2 < p.1
      have hdisj : Disjoint pairs revPairs := Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hrev_eq : revPairs.card = pairs.card := Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      let diag : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2
      have hdiag_card : diag.card = k := by
        calc diag.card = (Finset.univ.image fun c : Fin k => (c, c)).card := by
                congr 1; ext ⟨a, b⟩; simp [diag, eq_comm]
          _ = k := by rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp
      have hall : pairs ∪ revPairs ∪ diag = Finset.univ := by
        ext ⟨a, b⟩; simp only [pairs, revPairs, diag, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy a b with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
        · exact Or.inl (Or.inr h3)
      have hdisjD : Disjoint (pairs ∪ revPairs) diag := Finset.disjoint_left.mpr fun p h1 h2 => by
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; exact lt_irrefl _ this
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; exact lt_irrefl _ this
      have htot := congrArg Finset.card hall
      rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisj,
        hrev_eq, hdiag_card] at htot
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      cases k with
      | zero =>
          have hpe : pairs = ∅ := Finset.eq_empty_of_isEmpty pairs
          simp [hpe]
      | succ k' =>
          have hsub1 : k' + 1 - 1 = k' := rfl
          rw [hsub1]
          have : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
          omega
    omega
  have hgen : ∀ S : Finset (Fin k × Fin k), S ⊆ pairs →
      ∃ Y : Finset (Fin n), Y ⊆ X ∧ X.card ≤ 3 ^ S.card * Y.card ∧
        ∀ p ∈ S, Is2RegularlyInterleaving occur Y p.1 p.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨X, Finset.Subset.refl X, by simp, fun _ h => by simp at h⟩
    | @insert p T hp ih =>
        intro hsub
        obtain ⟨Y, hYX, hYcard, hYreg⟩ := ih (Finset.Subset.trans (Finset.subset_insert p T) hsub)
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self p T))).2
        obtain ⟨Y', hY'Y, hY'card, hY'p⟩ := afssv16_lemma_5_8 hval (hmono.mono hYX) hp_lt
        refine ⟨Y', hY'Y.trans hYX, ?_, fun q hq => ?_⟩
        · rw [Finset.card_insert_of_notMem hp, pow_succ]
          calc X.card ≤ 3 ^ T.card * Y.card := hYcard
            _ ≤ 3 ^ T.card * (3 * Y'.card) := Nat.mul_le_mul_left _ hY'card
            _ = 3 ^ T.card * 3 * Y'.card := by ring
        · rcases Finset.mem_insert.mp hq with rfl | hqT
          · exact hY'p
          · exact (hYreg q hqT).mono hY'Y
  obtain ⟨X', hX'X, hcard, hreg⟩ := hgen pairs (Finset.Subset.refl pairs)
  rw [hpairs_card] at hcard
  exact ⟨X', hX'X, hcard, hmono.mono hX'X, fun c₁ c₂ hlt =>
    hreg (c₁, c₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩

end RegularlyInterleaving

/-! ## Section 3: Mixed-Block `gapCount ≤ k` (`Lems 5.11–5.12`) & ROABP Compilation (`Cor 5.14`) -/

section MixedBlockGapCountAndCompile

/-- **AFSSV '16 Lemma 5.12 (Increasing Adjacency):**
Suppose `X` is sorted by `ord` (`x : Fin m → Fin n`, strictly increasing in `ord`), `occur` is
per-read-monotone and `k`-regularly-interleaving on `X`. If `occur (x j₁) c₁ < occur (x j₂) c₂`
are adjacent in the sorted occurrence sequence of `X`, BOTH `c₁` and `c₂` are increasing, and
`j₁ < j₂`, then `j₂.val = j₁.val + 1`. -/
theorem afssv16_lemma_5_12_inc {n k m : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {X : Finset (Fin n)} {ord : Fin n → Nat}
    (hreg : IsKRegularlyInterleaving occur X)
    (x : Fin m → Fin n) (hx_mem : ∀ j, x j ∈ X)
    (hx_ord : ∀ j₁ j₂ : Fin m, j₁ < j₂ → ord (x j₁) < ord (x j₂))
    {c₁ c₂ : Fin k} (hinc1 : IsIncRead occur X ord c₁) (hinc2 : IsIncRead occur X ord c₂)
    {j₁ j₂ : Fin m} (hjlt : j₁ < j₂)
    (hocc_lt : occur (x j₁) c₁ < occur (x j₂) c₂)
    (hadj : ∀ (j : Fin m) (c : Fin k),
      ¬ (occur (x j₁) c₁ < occur (x j) c ∧ occur (x j) c < occur (x j₂) c₂)) :
    j₂.val = j₁.val + 1 := by
  by_contra hne
  have hmid_lt : j₁.val + 1 < j₂.val := by omega
  let jm : Fin m := ⟨j₁.val + 1, lt_trans hmid_lt j₂.isLt⟩
  have h1m : ord (x j₁) < ord (x jm) := hx_ord j₁ jm (show j₁.val < jm.val by dsimp [jm]; omega)
  have hm2 : ord (x jm) < ord (x j₂) := hx_ord jm j₂ hmid_lt
  by_cases hc : c₁ = c₂
  · subst hc
    exact hadj jm c₁ ⟨hinc1 (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) h1m,
      hinc1 (x jm) (hx_mem jm) (x j₂) (hx_mem j₂) hm2⟩
  · rcases lt_or_gt_of_ne hc with hclt | hcgt
    · exact hadj jm c₁ ⟨hinc1 (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) h1m,
        lt_trans (hval.1 (x jm) c₁ c₂ hclt) (hinc2 (x jm) (hx_mem jm) (x j₂) (hx_mem j₂) hm2)⟩
    · obtain ⟨blk, hsame, hdiff⟩ := hreg c₂ c₁ hcgt
      have hb_lt : blk (x j₁) < blk (x j₂) := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have := hsame (x j₂) (hx_mem j₂) (x j₁) (hx_mem j₁) heq; omega
        · have := hdiff (x j₂) (hx_mem j₂) (x j₁) (hx_mem j₁) hgt
          have := hval.1 (x j₁) c₂ c₁ hcgt
          have := hval.1 (x j₂) c₂ c₁ hcgt
          omega
      by_cases hbm1 : blk (x jm) ≤ blk (x j₁)
      · rcases Nat.eq_or_lt_of_le hbm1 with heq | hlt'
        · exact hadj jm c₁ ⟨hinc1 (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) h1m,
            hdiff (x jm) (hx_mem jm) (x j₂) (hx_mem j₂) (heq.symm ▸ hb_lt)⟩
        · have h1 := hdiff (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hlt'
          have h2 := hval.1 (x j₁) c₂ c₁ hcgt
          have h3 := hinc1 (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) h1m
          omega
      · exact hadj jm c₂ ⟨hdiff (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) (Nat.lt_of_not_le hbm1),
          hinc2 (x jm) (hx_mem jm) (x j₂) (hx_mem j₂) hm2⟩

/-- **AFSSV '16 Lemma 5.12 (Decreasing Adjacency):**
Symmetric reversed counterpart of `afssv16_lemma_5_12_inc`: if both `c₁` and `c₂` are decreasing,
`occur (x j₁) c₁ < occur (x j₂) c₂` are adjacent, and `j₂ < j₁`, then `j₁.val = j₂.val + 1`. -/
theorem afssv16_lemma_5_12_dec {n k m : Nat} {occur : Fin n → Fin k → Nat}
    (hval : IsValidOccurMap occur) {X : Finset (Fin n)} {ord : Fin n → Nat}
    (hreg : IsKRegularlyInterleaving occur X)
    (x : Fin m → Fin n) (hx_mem : ∀ j, x j ∈ X)
    (hx_ord : ∀ j₁ j₂ : Fin m, j₁ < j₂ → ord (x j₁) < ord (x j₂))
    {c₁ c₂ : Fin k} (hdec1 : IsDecRead occur X ord c₁) (hdec2 : IsDecRead occur X ord c₂)
    {j₁ j₂ : Fin m} (hjgt : j₂ < j₁)
    (hocc_lt : occur (x j₁) c₁ < occur (x j₂) c₂)
    (hadj : ∀ (j : Fin m) (c : Fin k),
      ¬ (occur (x j₁) c₁ < occur (x j) c ∧ occur (x j) c < occur (x j₂) c₂)) :
    j₁.val = j₂.val + 1 := by
  by_contra hne
  have hmid_lt : j₂.val + 1 < j₁.val := by omega
  let jm : Fin m := ⟨j₂.val + 1, lt_trans hmid_lt j₁.isLt⟩
  have h2m : ord (x j₂) < ord (x jm) := hx_ord j₂ jm (show j₂.val < jm.val by dsimp [jm]; omega)
  have hm1 : ord (x jm) < ord (x j₁) := hx_ord jm j₁ hmid_lt
  by_cases hc : c₁ = c₂
  · subst hc
    exact hadj jm c₁ ⟨hdec1 (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hm1,
      hdec1 (x j₂) (hx_mem j₂) (x jm) (hx_mem jm) h2m⟩
  · rcases lt_or_gt_of_ne hc with hclt | hcgt
    · exact hadj jm c₁ ⟨hdec1 (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hm1,
        lt_trans (hval.1 (x jm) c₁ c₂ hclt) (hdec2 (x j₂) (hx_mem j₂) (x jm) (hx_mem jm) h2m)⟩
    · obtain ⟨blk, hsame, hdiff⟩ := hreg c₂ c₁ hcgt
      have hb_lt : blk (x j₁) < blk (x j₂) := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have := hsame (x j₂) (hx_mem j₂) (x j₁) (hx_mem j₁) heq; omega
        · have := hdiff (x j₂) (hx_mem j₂) (x j₁) (hx_mem j₁) hgt
          have := hval.1 (x j₁) c₂ c₁ hcgt
          have := hval.1 (x j₂) c₂ c₁ hcgt
          omega
      by_cases hbm1 : blk (x jm) ≤ blk (x j₁)
      · rcases Nat.eq_or_lt_of_le hbm1 with heq | hlt'
        · exact hadj jm c₁ ⟨hdec1 (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hm1,
            hdiff (x jm) (hx_mem jm) (x j₂) (hx_mem j₂) (heq.symm ▸ hb_lt)⟩
        · have h1 := hdiff (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hlt'
          have h2 := hval.1 (x j₁) c₂ c₁ hcgt
          have h3 := hdec1 (x jm) (hx_mem jm) (x j₁) (hx_mem j₁) hm1
          omega
      · exact hadj jm c₂ ⟨hdiff (x j₁) (hx_mem j₁) (x jm) (hx_mem jm) (Nat.lt_of_not_le hbm1),
          hdec2 (x j₂) (hx_mem j₂) (x jm) (hx_mem jm) h2m⟩

/-- **AFSSV '16 Lemma 5.11 (Full Mixed-Block `gapCount ≤ k` Bound, `afssv16_lemma_5_11`):**
Let `readSeq : Fin L → Fin m` be exact read-`k` (`1 ≤ k`) whose `occur` map is per-read-monotone
(w.r.t. the identity variable order `VarOrder.id m`, i.e., `j ↦ j.val`) and `k`-regularly-interleaving
on `Finset.univ`. Then for every prefix `i ≤ m`,
`gapCount (roabpPrefixSet (VarOrder.id m) i) readSeq ≤ k`. -/
theorem afssv16_lemma_5_11 {m L k : Nat} (hk : 1 ≤ k)
    (readSeq : Fin L → Fin m) (hExact : IsExactReadK readSeq k)
    (hmono : IsPerReadMonotone (occurOfReadSeq readSeq hExact) Finset.univ Fin.val)
    (hreg : IsKRegularlyInterleaving (occurOfReadSeq readSeq hExact) Finset.univ)
    (i : Nat) (hi : i ≤ m) :
    gapCount (roabpPrefixSet (VarOrder.id m) i) readSeq ≤ k := by
  classical
  let occ := occurOfReadSeq readSeq hExact
  have hval : IsValidOccurMap occ := (occurOfReadSeq_spec readSeq hExact).1
  let S := roabpPrefixSet (VarOrder.id m) i
  let P : Fin L → Bool := fun ℓ => decide (readSeq ℓ ∈ S)
  have hmem_S : ∀ v : Fin m, v ∈ S ↔ v.val < i := fun v => by
    simp only [S, roabpPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hP_iff : ∀ ℓ : Fin L, P ℓ = true ↔ (readSeq ℓ).val < i := fun ℓ => by
    simp only [P, decide_eq_true_eq, hmem_S]
  have hP_false_iff : ∀ ℓ : Fin L, P ℓ = false ↔ i ≤ (readSeq ℓ).val := fun ℓ => by
    simp only [P, decide_eq_false_iff_not, hmem_S, not_lt]
  change blockCount P ≤ k
  by_cases hi0 : i = 0
  · subst hi0
    have hP0 : ∀ ℓ : Fin L, P ℓ = false := fun ℓ => by
      simp [P, S, roabpPrefixSet, VarOrder.id]
    have : blockCount P = 0 := by unfold blockCount; simp [isRunStart, hP0]
    omega
  by_cases him : i = m
  · subst him
    have hP1 : ∀ ℓ : Fin L, P ℓ = true := fun ℓ => by
      simp [P, S, roabpPrefixSet, VarOrder.id]
    have hle1 : blockCount P ≤ 1 := by
      unfold blockCount
      have hsub : (Finset.univ.filter fun ℓ : Fin L => isRunStart P ℓ = true) ⊆
          Finset.univ.filter fun ℓ : Fin L => ℓ.val = 0 := by
        intro ℓ hℓ
        have hst := (Finset.mem_filter.mp hℓ).2
        unfold isRunStart at hst
        by_cases h0 : ℓ.val = 0
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
          simp [hP1, hpos] at hst
      calc (Finset.univ.filter fun ℓ : Fin L => isRunStart P ℓ = true).card
          ≤ (Finset.univ.filter fun ℓ : Fin L => ℓ.val = 0).card := Finset.card_le_card hsub
        _ ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
            Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    omega
  have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
  have hi_lt : i < m := lt_of_le_of_ne hi him
  have hm_ge2 : 2 ≤ m := by omega
  let vb : Fin m := ⟨i - 1, by omega⟩
  let vLast : Fin m := ⟨m - 1, by omega⟩
  have hvLast_notS : vLast ∉ S := by rw [hmem_S]; dsimp only [vLast]; omega
  have hreadIdx_ex : ∀ ℓ : Fin L, ∃ c : Fin k, occ (readSeq ℓ) c = ℓ.val := fun ℓ => by
    let s := Finset.univ.filter fun ℓ' : Fin L => readSeq ℓ' = readSeq ℓ
    have hmem : ℓ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hrange : ℓ ∈ Set.range (s.orderEmbOfFin (hExact (readSeq ℓ))) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨c, hc⟩ := hrange
    exact ⟨c, congrArg Fin.val hc⟩
  let readIdx : Fin L → Fin k := fun ℓ => Classical.choose (hreadIdx_ex ℓ)
  have hreadIdx_spec : ∀ ℓ : Fin L, occ (readSeq ℓ) (readIdx ℓ) = ℓ.val :=
    fun ℓ => Classical.choose_spec (hreadIdx_ex ℓ)
  have hnot_both : ∀ c : Fin k, ¬ (IsIncRead occ Finset.univ Fin.val c ∧
      IsDecRead occ Finset.univ Fin.val c) := fun c ⟨hinc, hdec⟩ => by
    have h1 := hinc ⟨0, by omega⟩ (Finset.mem_univ _) ⟨1, by omega⟩ (Finset.mem_univ _) (by dsimp; omega)
    have h2 := hdec ⟨0, by omega⟩ (Finset.mem_univ _) ⟨1, by omega⟩ (Finset.mem_univ _) (by dsimp; omega)
    omega
  have hadj_succ : ∀ (ℓ₁ ℓ₂ : Fin L), ℓ₂.val = ℓ₁.val + 1 →
      ∀ (j : Fin m) (c : Fin k), ¬ (occ (readSeq ℓ₁) (readIdx ℓ₁) < occ j c ∧
        occ j c < occ (readSeq ℓ₂) (readIdx ℓ₂)) := fun ℓ₁ ℓ₂ hsucc j c ⟨h1, h2⟩ => by
    rw [hreadIdx_spec ℓ₁] at h1; rw [hreadIdx_spec ℓ₂] at h2; omega
  have hdec_gt0 : ∀ ℓ : Fin L, IsDecRead occ Finset.univ Fin.val (readIdx ℓ) → P ℓ = true →
      0 < ℓ.val := fun ℓ hdec hPℓ => by
    have hlt_i : (readSeq ℓ).val < i := (hP_iff ℓ).mp hPℓ
    have hlt_last : (readSeq ℓ).val < vLast.val := by dsimp [vLast]; omega
    have h1 := hdec (readSeq ℓ) (Finset.mem_univ _) vLast (Finset.mem_univ _) hlt_last
    rw [hreadIdx_spec ℓ] at h1; omega
  have hinc_ltL : ∀ ℓ : Fin L, IsIncRead occ Finset.univ Fin.val (readIdx ℓ) → P ℓ = true →
      ℓ.val + 1 < L := fun ℓ hinc hPℓ => by
    have hlt_i : (readSeq ℓ).val < i := (hP_iff ℓ).mp hPℓ
    have hlt_last : (readSeq ℓ).val < vLast.val := by dsimp [vLast]; omega
    have h1 := hinc (readSeq ℓ) (Finset.mem_univ _) vLast (Finset.mem_univ _) hlt_last
    rw [hreadIdx_spec ℓ] at h1
    obtain ⟨hltL, _⟩ := (occurOfReadSeq_spec readSeq hExact).2 vLast (readIdx ℓ)
    dsimp only [occ] at h1; omega
  have hno_inc_dec_adj : ∀ (ℓ₁ ℓ₂ : Fin L), ℓ₂.val = ℓ₁.val + 1 →
      IsIncRead occ Finset.univ Fin.val (readIdx ℓ₁) →
      IsDecRead occ Finset.univ Fin.val (readIdx ℓ₂) →
      P ℓ₁ = false ∧ P ℓ₂ = false := by
    intro ℓ₁ ℓ₂ hsucc hinc1 hdec2
    have hne : readIdx ℓ₁ ≠ readIdx ℓ₂ := fun h => hnot_both _ ⟨hinc1, h ▸ hdec2⟩
    have hclt : readIdx ℓ₁ < readIdx ℓ₂ := by
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact h1
      · have hsep := afssv16_lemma_5_7_separation hval (Set.injOn_of_injective Fin.val_injective)
          h2 (Or.inr ⟨hdec2, hinc1⟩) (readSeq ℓ₂) (Finset.mem_univ _) (readSeq ℓ₁) (Finset.mem_univ _)
        rw [hreadIdx_spec ℓ₁, hreadIdx_spec ℓ₂] at hsep; omega
    have h1_last : readSeq ℓ₁ = vLast := by
      by_contra hne_v
      have hne_val : (readSeq ℓ₁).val ≠ m - 1 := fun h => hne_v (Fin.ext h)
      have hlt_v : (readSeq ℓ₁).val < vLast.val := by
        change (readSeq ℓ₁).val < m - 1; have := (readSeq ℓ₁).isLt; omega
      have hmid1 := hinc1 (readSeq ℓ₁) (Finset.mem_univ _) vLast (Finset.mem_univ _) hlt_v
      have hmid2 := afssv16_lemma_5_7_separation hval (Set.injOn_of_injective Fin.val_injective)
        hclt (Or.inl ⟨hinc1, hdec2⟩) vLast (Finset.mem_univ _) (readSeq ℓ₂) (Finset.mem_univ _)
      exact hadj_succ ℓ₁ ℓ₂ hsucc vLast (readIdx ℓ₁) ⟨hmid1, hmid2⟩
    have h2_last : readSeq ℓ₂ = vLast := by
      by_contra hne_v
      have hne_val : (readSeq ℓ₂).val ≠ m - 1 := fun h => hne_v (Fin.ext h)
      have hlt_v : (readSeq ℓ₂).val < vLast.val := by
        change (readSeq ℓ₂).val < m - 1; have := (readSeq ℓ₂).isLt; omega
      have hmid1 := afssv16_lemma_5_7_separation hval (Set.injOn_of_injective Fin.val_injective)
        hclt (Or.inl ⟨hinc1, hdec2⟩) (readSeq ℓ₁) (Finset.mem_univ _) vLast (Finset.mem_univ _)
      have hmid2 := hdec2 (readSeq ℓ₂) (Finset.mem_univ _) vLast (Finset.mem_univ _) hlt_v
      exact hadj_succ ℓ₁ ℓ₂ hsucc vLast (readIdx ℓ₂) ⟨hmid1, hmid2⟩
    exact ⟨by simp [P, h1_last, hvLast_notS], by simp [P, h2_last, hvLast_notS]⟩
  let runEnd (a : Fin L) : Fin L :=
    let s := Finset.univ.filter fun b : Fin L =>
      a.val ≤ b.val ∧ ∀ q : Fin L, a.val ≤ q.val → q.val ≤ b.val → P q = true
    if h : s.Nonempty then s.max' h else a
  have hrunEnd_spec : ∀ a : Fin L, P a = true →
      a.val ≤ (runEnd a).val ∧
      (∀ q : Fin L, a.val ≤ q.val → q.val ≤ (runEnd a).val → P q = true) ∧
      ∀ hnext : (runEnd a).val + 1 < L, P ⟨(runEnd a).val + 1, hnext⟩ = false := by
    intro a hPa
    let s := Finset.univ.filter fun b : Fin L =>
      a.val ≤ b.val ∧ ∀ q : Fin L, a.val ≤ q.val → q.val ≤ b.val → P q = true
    have ha_mem : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, fun q h1 h2 => by
      have : q = a := Fin.ext (le_antisymm h2 h1); subst this; exact hPa⟩
    have hs_ne : s.Nonempty := ⟨a, ha_mem⟩
    have hre : runEnd a = s.max' hs_ne := by
      change (if h : s.Nonempty then s.max' h else a) = s.max' hs_ne
      split_ifs
      rfl
    rw [hre]
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem s hs_ne)
    refine ⟨hmax_mem.2.1, hmax_mem.2.2, fun hnext => ?_⟩
    by_contra htrue
    have hPt : P ⟨(s.max' hs_ne).val + 1, hnext⟩ = true := by
      cases h : P ⟨(s.max' hs_ne).val + 1, hnext⟩
      · exact absurd h htrue
      · rfl
    have hmem_next : (⟨(s.max' hs_ne).val + 1, hnext⟩ : Fin L) ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change a.val ≤ (s.max' hs_ne).val + 1; have := hmax_mem.2.1; omega, fun q h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le h2 with hlt' | heq'
      · exact hmax_mem.2.2 q h1 (Nat.le_of_lt_succ hlt')
      · have : q = ⟨(s.max' hs_ne).val + 1, hnext⟩ := Fin.ext heq'
        subst this; exact hPt
    have hle := Finset.le_max' s _ hmem_next
    change (s.max' hs_ne).val + 1 ≤ (s.max' hs_ne).val at hle
    omega
  let bdry (a : Fin L) : Fin L :=
    if IsDecRead occ Finset.univ Fin.val (readIdx a) then a else runEnd a
  have hbdry_mem : ∀ a : Fin L, isRunStart P a = true →
      readSeq (bdry a) = vb ∧ a.val ≤ (bdry a).val ∧ (bdry a).val ≤ (runEnd a).val := by
    intro a hstart
    have hPa : P a = true := by unfold isRunStart at hstart; cases h : P a <;> simp [h] at hstart; rfl
    obtain ⟨hle_end, hall_true, hnext_false⟩ := hrunEnd_spec a hPa
    by_cases hdec : IsDecRead occ Finset.univ Fin.val (readIdx a)
    · have ha_pos : 0 < a.val := hdec_gt0 a hdec hPa
      let aPrev : Fin L := ⟨a.val - 1, by omega⟩
      have hPrev_false : P aPrev = false := by
        unfold isRunStart at hstart
        simp only [hPa, ha_pos, ↓reduceDIte, Bool.true_and, Bool.not_eq_true'] at hstart
        exact hstart
      have hdec_prev : IsDecRead occ Finset.univ Fin.val (readIdx aPrev) := by
        rcases hmono.2 (readIdx aPrev) with hinc_p | hdec_p
        · exfalso
          have hfalse := (hno_inc_dec_adj aPrev a (by dsimp [aPrev]; omega) hinc_p hdec).2
          exact Bool.false_ne_true (hfalse.symm.trans hPa)
        · exact hdec_p
      have hja : (readSeq a).val < i := (hP_iff a).mp hPa
      have hjp : i ≤ (readSeq aPrev).val := (hP_false_iff aPrev).mp hPrev_false
      have hsucc_j := afssv16_lemma_5_12_dec hval hreg id (fun _ => Finset.mem_univ _)
        (fun _ _ h => h) hdec_prev hdec (show readSeq a < readSeq aPrev by omega)
        (by dsimp only [id]; rw [hreadIdx_spec aPrev, hreadIdx_spec a]; dsimp only [aPrev]; omega)
        (hadj_succ aPrev a (by dsimp only [aPrev]; omega))
      simp only [bdry, hdec, ↓reduceIte]
      exact ⟨Fin.ext (by dsimp [vb]; omega), le_refl _, hle_end⟩
    · have hinc_a : IsIncRead occ Finset.univ Fin.val (readIdx a) :=
        (hmono.2 (readIdx a)).resolve_right hdec
      have hinc_end : IsIncRead occ Finset.univ Fin.val (readIdx (runEnd a)) := by
        have hstep_inc : ∀ d : Nat, ∀ q : Fin L, a.val ≤ q.val → q.val ≤ (runEnd a).val →
            q.val - a.val = d → IsIncRead occ Finset.univ Fin.val (readIdx q) := by
          intro d
          induction d with
          | zero =>
              intro q h1 _ hd
              have : q = a := Fin.ext (by omega); subst this; exact hinc_a
          | succ d ih =>
              intro q h1 h2 hd
              let qPrev : Fin L := ⟨q.val - 1, by omega⟩
              have hinc_p := ih qPrev (by dsimp [qPrev]; omega) (by dsimp [qPrev]; omega)
                (by dsimp [qPrev]; omega)
              rcases hmono.2 (readIdx q) with hinc_q | hdec_q
              · exact hinc_q
              · exfalso
                have hPq := hall_true q h1 h2
                have hfalse := (hno_inc_dec_adj qPrev q (by dsimp [qPrev]; omega) hinc_p hdec_q).2
                exact Bool.false_ne_true (hfalse.symm.trans hPq)
        exact hstep_inc ((runEnd a).val - a.val) (runEnd a) hle_end (le_refl _) rfl
      have hPb : P (runEnd a) = true := hall_true (runEnd a) hle_end (le_refl _)
      have hnext_lt : (runEnd a).val + 1 < L := hinc_ltL (runEnd a) hinc_end hPb
      let bNext : Fin L := ⟨(runEnd a).val + 1, hnext_lt⟩
      have hNext_false : P bNext = false := hnext_false hnext_lt
      have hinc_next : IsIncRead occ Finset.univ Fin.val (readIdx bNext) := by
        rcases hmono.2 (readIdx bNext) with hinc_n | hdec_n
        · exact hinc_n
        · exfalso
          have hfalse := (hno_inc_dec_adj (runEnd a) bNext rfl hinc_end hdec_n).1
          exact Bool.false_ne_true (hfalse.symm.trans hPb)
      have hjb : (readSeq (runEnd a)).val < i := (hP_iff (runEnd a)).mp hPb
      have hjn : i ≤ (readSeq bNext).val := (hP_false_iff bNext).mp hNext_false
      have hsucc_j := afssv16_lemma_5_12_inc hval hreg id (fun _ => Finset.mem_univ _)
        (fun _ _ h => h) hinc_end hinc_next (show readSeq (runEnd a) < readSeq bNext by omega)
        (by dsimp only [id]; rw [hreadIdx_spec (runEnd a), hreadIdx_spec bNext]; dsimp only [bNext]; omega)
        (hadj_succ (runEnd a) bNext rfl)
      simp only [bdry, hdec, ↓reduceIte]
      exact ⟨Fin.ext (by dsimp [vb]; omega), hle_end, le_refl _⟩
  have hbdry_inj : Set.InjOn bdry (Finset.univ.filter fun a : Fin L => isRunStart P a = true : Set (Fin L)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hst1 : isRunStart P a₁ = true := (Finset.mem_filter.mp ha₁).2
    have hst2 : isRunStart P a₂ = true := (Finset.mem_filter.mp ha₂).2
    have hP1 : P a₁ = true := by unfold isRunStart at hst1; cases h : P a₁ <;> simp [h] at hst1; rfl
    have hP2 : P a₂ = true := by unfold isRunStart at hst2; cases h : P a₂ <;> simp [h] at hst2; rfl
    have hstep_contra : ∀ x y : Fin L, isRunStart P x = true → isRunStart P y = true →
        P x = true → x.val < y.val → bdry x = bdry y → False := by
      intro x y hstx hsty hPx hxy hbeq
      have hbx := hbdry_mem x hstx
      have hby := hbdry_mem y hsty
      have hre := hrunEnd_spec x hPx
      have hy_pos : 0 < y.val := by omega
      let yPrev : Fin L := ⟨y.val - 1, by omega⟩
      have hPrev_false : P yPrev = false := by
        unfold isRunStart at hsty
        have hPy : P y = true := by cases h : P y <;> simp [h] at hsty; rfl
        simp only [hPy, hy_pos, ↓reduceDIte, Bool.true_and, Bool.not_eq_true'] at hsty
        exact hsty
      have hPrev_true : P yPrev = true :=
        hre.2.1 yPrev (by dsimp [yPrev]; omega) (by dsimp [yPrev]; rw [hbeq] at hbx; omega)
      exact Bool.false_ne_true (hPrev_false.symm.trans hPrev_true)
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact hstep_contra a₁ a₂ hst1 hst2 hP1 hlt' heq
    · exact hstep_contra a₂ a₁ hst2 hst1 hP2 hgt' heq.symm
  calc blockCount P = (Finset.univ.filter fun a : Fin L => isRunStart P a = true).card := rfl
    _ ≤ (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = vb).card :=
        Finset.card_le_card_of_injOn bdry
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbdry_mem a (Finset.mem_filter.mp ha).2).1⟩)
          hbdry_inj
    _ = k := hExact vb

/-- **AFSSV '16 Corollary 5.14 (Read-`k` Regularly Interleaving Subset Compilation Over Extension Field):**
Given `B : ReadKOABP F n L w` (`hExact : IsExactReadK B.readSeq k`, `1 ≤ k`, layer length `≤ d + 1`),
a subset `X ⊆ Fin n` of size `m` that is per-read-monotone and `k`-regularly-interleaving,
and any field extension `K` with `ι : F →+* K` and off-`X` values `valOff : Fin n → K`, there exists
an `ROABP K m (w ^ (2 * k))` in `VarOrder.id m` with `maxLayerLen ≤ k * d + 1` computing the
`X`-projected polynomial. -/
theorem afssv16_corollary_5_14 {F K : Type} [CommRing F] [Field K] {n L w k d : Nat}
    (B : ReadKOABP F n L w) (hExact : IsExactReadK B.readSeq k) (hk : 1 ≤ k)
    (hdeg : ∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1)
    (X : Finset (Fin n)) (ord : Fin n → Nat)
    (hmono : IsPerReadMonotone (occurOfReadSeq B.readSeq hExact) X ord)
    (hreg : IsKRegularlyInterleaving (occurOfReadSeq B.readSeq hExact) X)
    (ι : F →+* K) (valOff : Fin n → K) :
    let m := X.card
    ∃ (xEmb : Fin m ≃ X) (R : ROABP K m (w ^ (2 * k))),
      (∀ j₁ j₂ : Fin m, j₁ < j₂ → ord (xEmb j₁).val < ord (xEmb j₂).val) ∧
      R.order = VarOrder.id m ∧
      R.maxLayerLen ≤ k * d + 1 ∧
      R.toMvPoly = B.evalHom (MvPolynomial.C.comp ι)
        (fun v => if hv : v ∈ X then MvPolynomial.X (xEmb.symm ⟨v, hv⟩) else MvPolynomial.C (valOff v)) := by
  classical
  intro m
  let ordImg : Finset Nat := X.image ord
  have hordImg_card : ordImg.card = m := Finset.card_image_of_injOn hmono.1
  let embNat : Fin m ↪o Nat := ordImg.orderEmbOfFin hordImg_card
  have hex_x : ∀ j : Fin m, ∃ v ∈ X, ord v = embNat j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem ordImg hordImg_card j)
  let xFn : Fin m → X := fun j => ⟨Classical.choose (hex_x j), (Classical.choose_spec (hex_x j)).1⟩
  have hxFn_ord : ∀ j : Fin m, ord (xFn j).val = embNat j := fun j =>
    (Classical.choose_spec (hex_x j)).2
  have hxFn_inj : Function.Injective xFn := fun j₁ j₂ h =>
    embNat.injective ((hxFn_ord j₁).symm.trans ((congrArg (fun z : X => ord z.val) h).trans (hxFn_ord j₂)))
  have hxFn_bij : Function.Bijective xFn :=
    (Fintype.bijective_iff_injective_and_card xFn).mpr ⟨hxFn_inj, by simp [m]⟩
  let xEmb : Fin m ≃ X := Equiv.ofBijective xFn hxFn_bij
  have hxEmb_ord : ∀ j₁ j₂ : Fin m, j₁ < j₂ → ord (xEmb j₁).val < ord (xEmb j₂).val := fun j₁ j₂ h => by
    change ord (xFn j₁).val < ord (xFn j₂).val
    rw [hxFn_ord j₁, hxFn_ord j₂]; exact embNat.strictMono h
  let Xlayers : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ ∈ X
  have hXlayers_card : Xlayers.card = k * m := by
    have hbi : Xlayers = X.biUnion fun v => Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v := by
      ext ℓ; simp [Xlayers]
    rw [hbi, Finset.card_biUnion]
    · calc ∑ v ∈ X, (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card
          = ∑ _v ∈ X, k := Finset.sum_congr rfl fun v _ => hExact v
        _ = k * m := by simp [m, Nat.mul_comm]
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ℓ h1 h2; exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let posEmb : Fin (k * m) ↪o Fin L := Xlayers.orderEmbOfFin hXlayers_card
  let actVar : Fin (k * m) → Fin m := fun p =>
    xEmb.symm ⟨B.readSeq (posEmb p), (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Xlayers hXlayers_card p)).2⟩
  let BX : ReadKOABP K m (k * m) w := B.foldInactive ι valOff posEmb actVar
  have hBX_exact : IsExactReadK BX.readSeq k := by
    intro j
    have hbij : (Finset.univ.filter fun p : Fin (k * m) => BX.readSeq p = j).card =
        (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = (xEmb j).val).card := by
      refine Finset.card_bij (fun p _ => posEmb p) ?_ (fun a _ b _ h => posEmb.injective h) ?_
      · intro p hp
        have hact : actVar p = j := (Finset.mem_filter.mp hp).2
        have heq := congrArg (fun z : Fin m => (xEmb z).val) hact
        simp only [actVar, Equiv.apply_symm_apply] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      · intro ℓ hℓ
        have hread : B.readSeq ℓ = (xEmb j).val := (Finset.mem_filter.mp hℓ).2
        have hℓX : ℓ ∈ Xlayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hread.symm ▸ (xEmb j).2⟩
        have hrange : ℓ ∈ Set.range posEmb := by rw [Finset.range_orderEmbOfFin]; exact hℓX
        obtain ⟨p, hp⟩ := hrange
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
        change actVar p = j
        apply xEmb.injective; apply Subtype.ext
        simp only [actVar, Equiv.apply_symm_apply, hp, hread]
    rw [hbij, hExact (xEmb j).val]
  have hocc_rel : ∀ (j : Fin m) (c : Fin k),
      (posEmb ⟨occurOfReadSeq BX.readSeq hBX_exact j c,
        ((occurOfReadSeq_spec BX.readSeq hBX_exact).2 j c).1⟩).val =
      occurOfReadSeq B.readSeq hExact (xEmb j).val c := by
    intro j
    let sX := Finset.univ.filter fun p : Fin (k * m) => BX.readSeq p = j
    let sL := Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = (xEmb j).val
    let f : Fin k ↪o Fin L := (sX.orderEmbOfFin (hBX_exact j)).trans posEmb
    have hrange : Set.range f = (sL : Set (Fin L)) := by
      ext ℓ
      simp only [Set.mem_range, Finset.mem_coe, sL, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, rfl⟩
        change B.readSeq (posEmb ((sX.orderEmbOfFin (hBX_exact j)) c)) = (xEmb j).val
        have hmem := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sX (hBX_exact j) c)).2
        have heq := congrArg (fun z : Fin m => (xEmb z).val) hmem
        simpa [BX, ReadKOABP.foldInactive, actVar] using heq
      · intro hread
        have hℓX : ℓ ∈ Xlayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hread.symm ▸ (xEmb j).2⟩
        have hmem_rng : ℓ ∈ Set.range posEmb := by rw [Finset.range_orderEmbOfFin]; exact hℓX
        obtain ⟨p, hp⟩ := hmem_rng
        have hp_sX : p ∈ sX := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change actVar p = j
          apply xEmb.injective; apply Subtype.ext
          simp only [actVar, Equiv.apply_symm_apply]
          rw [hp, hread]
        have hp_rng : p ∈ Set.range (sX.orderEmbOfFin (hBX_exact j)) := by
          rw [Finset.range_orderEmbOfFin]; exact hp_sX
        obtain ⟨c, hc⟩ := hp_rng
        refine ⟨c, ?_⟩
        change posEmb ((sX.orderEmbOfFin (hBX_exact j)) c) = ℓ
        rw [hc, hp]
    have hf_eq : (f : Fin k → Fin L) = (sL.orderEmbOfFin (hExact (xEmb j).val) : Fin k → Fin L) :=
      Finset.orderEmbOfFin_unique (hExact (xEmb j).val)
        (fun c => by rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self c) f.strictMono
    intro c
    have hc : (posEmb ((sX.orderEmbOfFin (hBX_exact j)) c)).val =
        ((sL.orderEmbOfFin (hExact (xEmb j).val)) c).val := congrArg Fin.val (congrFun hf_eq c)
    have hfin : (⟨occurOfReadSeq BX.readSeq hBX_exact j c,
        ((occurOfReadSeq_spec BX.readSeq hBX_exact).2 j c).1⟩ : Fin (k * m)) =
        (sX.orderEmbOfFin (hBX_exact j)) c := Fin.ext rfl
    rw [hfin]
    exact hc
  have hocc_lt_iff : ∀ (j₁ j₂ : Fin m) (c₁ c₂ : Fin k),
      occurOfReadSeq BX.readSeq hBX_exact j₁ c₁ < occurOfReadSeq BX.readSeq hBX_exact j₂ c₂ ↔
      occurOfReadSeq B.readSeq hExact (xEmb j₁).val c₁ < occurOfReadSeq B.readSeq hExact (xEmb j₂).val c₂ := by
    intro j₁ j₂ c₁ c₂
    rw [← hocc_rel j₁ c₁, ← hocc_rel j₂ c₂]
    exact posEmb.lt_iff_lt.symm
  have hBX_mono : IsPerReadMonotone (occurOfReadSeq BX.readSeq hBX_exact) Finset.univ Fin.val := by
    refine ⟨Set.injOn_of_injective Fin.val_injective, fun c => ?_⟩
    rcases hmono.2 c with hinc | hdec
    · exact Or.inl fun j₁ _ j₂ _ hlt => (hocc_lt_iff j₁ j₂ c c).mpr
        (hinc (xEmb j₁).val (xEmb j₁).2 (xEmb j₂).val (xEmb j₂).2 (hxEmb_ord j₁ j₂ hlt))
    · exact Or.inr fun j₁ _ j₂ _ hlt => (hocc_lt_iff j₂ j₁ c c).mpr
        (hdec (xEmb j₁).val (xEmb j₁).2 (xEmb j₂).val (xEmb j₂).2 (hxEmb_ord j₁ j₂ hlt))
  have hBX_reg : IsKRegularlyInterleaving (occurOfReadSeq BX.readSeq hBX_exact) Finset.univ := by
    intro c₁ c₂ hlt
    obtain ⟨blk, hsame, hdiff⟩ := hreg c₁ c₂ hlt
    exact ⟨fun j => blk (xEmb j).val,
      fun j₁ _ j₂ _ h => (hocc_lt_iff j₁ j₂ c₁ c₂).mpr (hsame _ (xEmb j₁).2 _ (xEmb j₂).2 h),
      fun j₁ _ j₂ _ h => (hocc_lt_iff j₁ j₂ c₂ c₁).mpr (hdiff _ (xEmb j₁).2 _ (xEmb j₂).2 h)⟩
  have hBX_gap : ∀ i : Nat, i ≤ m → gapCount (roabpPrefixSet (VarOrder.id m) i) BX.readSeq ≤ k :=
    fun i hi => afssv16_lemma_5_11 hk BX.readSeq hBX_exact hBX_mono hBX_reg i hi
  have hBX_deg : ∀ p : Fin (k * m), (BX.layers p).length ≤ d + 1 := fun p => by
    rw [ReadKOABP.layerLen_foldInactive]
    exact hdeg (posEmb p)
  have hBX_indiv : IsIndivDegLe BX.toMvPoly (k * d) :=
    BX.isIndivDegLe_toMvPoly (fun j => le_of_eq (hBX_exact j)) hBX_deg
  obtain ⟨R, hR_ord, hR_poly, hR_len⟩ := afssv16_lemma_2_10 BX (VarOrder.id m) hBX_gap hBX_indiv
  refine ⟨xEmb, R, hxEmb_ord, hR_ord, hR_len, ?_⟩
  rw [hR_poly]
  unfold ReadKOABP.toMvPoly
  exact B.evalHom_foldInactive ι valOff posEmb actVar (fun _ _ h => posEmb.strictMono h)
    MvPolynomial.C MvPolynomial.X
    (fun v => if hv : v ∈ X then MvPolynomial.X (xEmb.symm ⟨v, hv⟩) else MvPolynomial.C (valOff v))
    (fun p => by
      have hmem : B.readSeq (posEmb p) ∈ X :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Xlayers hXlayers_card p)).2
      simp only [hmem, ↓reduceDIte, actVar])
    (fun ℓ hnot => by
      have hnotX : B.readSeq ℓ ∉ X := fun hX => by
        have hℓX : ℓ ∈ Xlayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩
        obtain ⟨p, hp⟩ := (Finset.range_orderEmbOfFin Xlayers hXlayers_card ▸ hℓX : ℓ ∈ Set.range posEmb)
        exact hnot p hp
      simp only [hnotX, ↓reduceDIte])

end MixedBlockGapCountAndCompile

/-! ## Section 4: Inlined `GG '20` Uniform-Radix Basis Isolation & `k`-Pass PIT (`Cor 5.1`) -/

section GG20BasisIsolationAndROABPPIT

/-- **GG '20 `u = 1` Zero-Weight Counterexample (`gg20_u1_zero_weight_counterexample`):**
When `p ∣ (d + 1)` (witnessed at `n = 2`, `d = 1`, `p = 2`), `modKroneckerWeight 2 1 2 1 = 0`, so
an un-offset single-level weight assignment `w(x_i) = (d + 1)^i % p` collapses the degree-`1`
monomial `X_1` onto the constant monomial `1` (`monomialWeight = 0`), violating positivity of
monomial weights in GG '20 Claim 11. -/
theorem gg20_u1_zero_weight_counterexample :
    let w := modKroneckerWeight 2 1 2
    let α : Fin 2 →₀ Nat := Finsupp.single 1 1
    let β : Fin 2 →₀ Nat := 0
    α ≠ β ∧ (∀ i, α i ≤ 1) ∧ (∀ i, β i ≤ 1) ∧
      w 1 = 0 ∧ monomialWeight w α = monomialWeight w β := by
  refine ⟨by simp, fun i => by fin_cases i <;> simp, fun _ => by simp, by decide, ?_⟩
  simp [monomialWeight, modKroneckerWeight]

/-- Explicit KS01 prime ceiling `ks01KroneckerPrimeBound m D (m * W ^ 4)` used at every merge level
of the inlined GG '20 construction for `m`-variable, width-`W`, individual-degree-`≤ D` ROABPs. -/
def ggPrimeBound (m W D : Nat) : Nat :=
  ks01KroneckerPrimeBound m D (m * W ^ 4)

/-- Binary merge tree depth `Nat.clog 2 (max m 1)` for `m` variables. -/
def ggDepth (m : Nat) : Nat :=
  Nat.clog 2 (max m 1)

/-- Strictly positive uniform radix `max m 1 * max D 1 * P + 1` exceeding `m * D * P` and `P`. -/
def ggRadix (m D P : Nat) : Nat :=
  max m 1 * max D 1 * P + 1

/-- Uniformly offset GG '20 radix weight vector:
`ggWeight m D h u ps i = h ^ u + ∑ j : Fin u, modKroneckerWeight m D (ps j) i * h ^ (u - 1 - j)`.
Adding the leading `h ^ u` term uniformly fixes the `u = 1` zero-weight bug (`ggWeight ≥ 1` for
every `u ≥ 0`, `h ≥ 1`) while preserving exact base-`h` recursion across all levels `u ≥ 0`. -/
def ggWeight (m D h u : Nat) (ps : Fin u → Nat) (i : Fin m) : Nat :=
  h ^ u + ∑ j : Fin u, modKroneckerWeight m D (ps j) i * h ^ (u - 1 - j.val)

/-- Univariate degree ceiling `m * D * (2 * h ^ u)` of `substWeights (ggWeight ...)` on
individual-degree-`≤ D` polynomials in `m` variables. -/
def ggMaxDeg (m W D : Nat) : Nat :=
  m * D * (2 * ggRadix m D (ggPrimeBound m W D) ^ ggDepth m)

/-- Base-level weight (`u = 0`): every variable receives weight `1`. -/
@[simp] theorem ggWeight_zero (m D h : Nat) (ps : Fin 0 → Nat) (i : Fin m) :
    ggWeight m D h 0 ps i = 1 := by
  simp [ggWeight]

/-- Exact base-`h` recursion for `ggWeight` upon appending one prime `p` (`u → u + 1`). -/
theorem ggWeight_snoc (m D h u : Nat) (ps : Fin u → Nat) (p : Nat) (i : Fin m) :
    ggWeight m D h (u + 1) (Fin.snoc ps p) i =
      ggWeight m D h u ps i * h + modKroneckerWeight m D p i := by
  unfold ggWeight
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  have hsub0 : u + 1 - 1 - (Fin.last u).val = 0 := by simp
  rw [hsub0, pow_zero, mul_one]
  have hterm : ∑ j : Fin u,
      modKroneckerWeight m D ((Fin.snoc (α := fun _ => Nat) ps p) j.castSucc) i *
        h ^ (u + 1 - 1 - j.castSucc.val) =
      (∑ j : Fin u, modKroneckerWeight m D (ps j) i * h ^ (u - 1 - j.val)) * h := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc]
    have hexp : u + 1 - 1 - j.castSucc.val = (u - 1 - j.val) + 1 := by
      have := j.isLt; simp only [Fin.val_castSucc]; omega
    rw [hexp, pow_succ, mul_assoc]
  rw [hterm, pow_succ]
  ring

/-- Every coordinate of `ggWeight` is strictly positive whenever `1 ≤ h`. -/
theorem one_le_ggWeight {m D h u : Nat} (hh : 1 ≤ h) (ps : Fin u → Nat) (i : Fin m) :
    1 ≤ ggWeight m D h u ps i := by
  unfold ggWeight
  have hpow : 1 ≤ h ^ u := Nat.one_le_pow u h hh
  omega

/-- Strict upper bound `ggWeight m D h u ps i < 2 * h ^ u` whenever all primes lie in
`Nat.primesLE P` and `P ≤ h`. -/
theorem ggWeight_lt_two_mul_pow {m D P h u : Nat} (hPh : P ≤ h)
    (ps : Fin u → Nat) (hps : ∀ j : Fin u, ps j ∈ Nat.primesLE P) (i : Fin m) :
    ggWeight m D h u ps i < 2 * h ^ u := by
  induction u with
  | zero => simp [ggWeight]
  | succ u ih =>
      have hsnoc : Fin.snoc (Fin.init ps) (ps (Fin.last u)) = ps := Fin.snoc_init_self ps
      rw [← hsnoc, ggWeight_snoc]
      have hih : ggWeight m D h u (Fin.init ps) i < 2 * h ^ u :=
        ih (Fin.init ps) fun j => hps j.castSucc
      have hlast_mem := hps (Fin.last u)
      have hlast_pos : 0 < ps (Fin.last u) := (Nat.prime_of_mem_primesLE hlast_mem).pos
      have hlast_le : ps (Fin.last u) ≤ P := Nat.le_of_mem_primesLE hlast_mem
      have hw_lt : modKroneckerWeight m D (ps (Fin.last u)) i < h :=
        lt_of_lt_of_le (modKroneckerWeight_lt hlast_pos i) (le_trans hlast_le hPh)
      have hstep : (ggWeight m D h u (Fin.init ps) i + 1) * h ≤ (2 * h ^ u) * h :=
        Nat.mul_le_mul_right h hih
      rw [pow_succ]
      nlinarith

/-- Monomial weight recursion under `Fin.snoc`:
`monomialWeight wt' α = monomialWeight wt α * h + monomialWeight (modKroneckerWeight m D p) α`. -/
theorem monomialWeight_ggWeight_snoc (m D h u : Nat) (ps : Fin u → Nat) (p : Nat)
    (α : Fin m →₀ Nat) :
    monomialWeight (ggWeight m D h (u + 1) (Fin.snoc ps p)) α =
      monomialWeight (ggWeight m D h u ps) α * h +
        monomialWeight (modKroneckerWeight m D p) α := by
  unfold monomialWeight
  simp_rw [ggWeight_snoc, Nat.mul_add, Finset.sum_add_distrib, ← Nat.mul_assoc, ← Finset.sum_mul]

/-- Any individual-degree-`≤ D` monomial has modular-Kronecker weight strictly less than
`ggRadix m D P` whenever `p ∈ Nat.primesLE P`. -/
theorem monomialWeight_modKronecker_lt_ggRadix {m D P p : Nat}
    (hp : p ∈ Nat.primesLE P) {α : Fin m →₀ Nat} (hdeg : ∀ i : Fin m, α i ≤ D) :
    monomialWeight (modKroneckerWeight m D p) α < ggRadix m D P := by
  have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
  have hp_le : p ≤ P := Nat.le_of_mem_primesLE hp
  have hle : monomialWeight (modKroneckerWeight m D p) α ≤ m * D * P :=
    monomialWeight_le_of_indiv_le hdeg fun i =>
      le_of_lt (lt_of_lt_of_le (modKroneckerWeight_lt hp_pos i) hp_le)
  have hprod : m * D * P ≤ max m 1 * max D 1 * P :=
    Nat.mul_le_mul_right P (Nat.mul_le_mul (le_max_left m 1) (le_max_left D 1))
  unfold ggRadix
  omega

/-- Strict order preservation of `ggWeight_snoc` on individual-degree-`≤ D` monomials. -/
theorem ggWeight_snoc_strictMono {m D P u p : Nat} (hp : p ∈ Nat.primesLE P)
    (ps : Fin u → Nat) {α β : Fin m →₀ Nat} (hα : ∀ i, α i ≤ D)
    (hlt : monomialWeight (ggWeight m D (ggRadix m D P) u ps) α <
      monomialWeight (ggWeight m D (ggRadix m D P) u ps) β) :
    monomialWeight (ggWeight m D (ggRadix m D P) (u + 1) (Fin.snoc ps p)) α <
      monomialWeight (ggWeight m D (ggRadix m D P) (u + 1) (Fin.snoc ps p)) β := by
  set h := ggRadix m D P
  rw [monomialWeight_ggWeight_snoc, monomialWeight_ggWeight_snoc]
  have hlt_h : monomialWeight (modKroneckerWeight m D p) α < h :=
    monomialWeight_modKronecker_lt_ggRadix hp hα
  have hmul : (monomialWeight (ggWeight m D h u ps) α + 1) * h ≤
      monomialWeight (ggWeight m D h u ps) β * h :=
    Nat.mul_le_mul_right h hlt
  nlinarith

/-- Tie-breaking lemma for `ggWeight_snoc`: equal `wt'`-weights on individual-degree-`≤ D` monomials
force equal `modKroneckerWeight m D p`-weights (as well as equal previous-level weights). -/
theorem ggWeight_snoc_eq_imp {m D P u p : Nat} (hp : p ∈ Nat.primesLE P)
    (ps : Fin u → Nat) {α β : Fin m →₀ Nat} (hα : ∀ i, α i ≤ D) (hβ : ∀ i, β i ≤ D)
    (heq : monomialWeight (ggWeight m D (ggRadix m D P) (u + 1) (Fin.snoc ps p)) α =
      monomialWeight (ggWeight m D (ggRadix m D P) (u + 1) (Fin.snoc ps p)) β) :
    monomialWeight (modKroneckerWeight m D p) α =
      monomialWeight (modKroneckerWeight m D p) β := by
  set h := ggRadix m D P
  have hwt_eq : monomialWeight (ggWeight m D h u ps) α =
      monomialWeight (ggWeight m D h u ps) β := by
    rcases lt_trichotomy (monomialWeight (ggWeight m D h u ps) α)
        (monomialWeight (ggWeight m D h u ps) β) with h1 | h2 | h3
    · exact absurd heq (ne_of_lt (ggWeight_snoc_strictMono hp ps hα h1))
    · exact h2
    · exact absurd heq.symm (ne_of_lt (ggWeight_snoc_strictMono hp ps hβ h3))
  rw [monomialWeight_ggWeight_snoc, monomialWeight_ggWeight_snoc, hwt_eq] at heq
  omega

/-- Coefficient matrix of monomial `α` inside a matrix of multivariate polynomials `M`. -/
noncomputable def matCoeff {K : Type} [CommSemiring K] {m W : Nat}
    (M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)) (α : Fin m →₀ Nat) :
    Matrix (Fin W) (Fin W) K :=
  Matrix.of fun i j => (M i j).coeff α

/-- Finite monomial support of a matrix of multivariate polynomials `M`. -/
noncomputable def matSupport {K : Type} [CommSemiring K] {m W : Nat}
    (M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)) : Finset (Fin m →₀ Nat) :=
  (Finset.univ : Finset (Fin W × Fin W)).biUnion fun ij => (M ij.1 ij.2).support

/-- Monomials outside `matSupport M` have zero coefficient matrix. -/
theorem matCoeff_eq_zero_of_notMem_matSupport {K : Type} [CommSemiring K] {m W : Nat}
    (M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)) {α : Fin m →₀ Nat}
    (hα : α ∉ matSupport M) : matCoeff M α = 0 := by
  ext i j
  simp only [matCoeff, Matrix.of_apply, Matrix.zero_apply]
  by_contra hne
  exact hα (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr hne⟩)

/-- Cauchy-product formula for coefficient matrices of a matrix polynomial product `M₁ * M₂`. -/
theorem matCoeff_mul {K : Type} [CommSemiring K] {m W : Nat}
    (M₁ M₂ : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)) (γ : Fin m →₀ Nat) :
    matCoeff (M₁ * M₂) γ =
      ∑ ab ∈ Finset.antidiagonal γ, matCoeff M₁ ab.1 * matCoeff M₂ ab.2 := by
  ext i j
  simp only [matCoeff, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_mul]
  exact Finset.sum_comm

/-- **GG '20 Definition 7 (`IsBasisIsolatingWeight`):**
Weight vector `wt : Fin m → Nat` is basis-isolating for matrix polynomial `M` with witness basis
monomial set `S` if `S ⊆ matSupport M`, the coefficient matrices `{matCoeff M α : α ∈ S}` are
`K`-linearly independent, `wt` isolates `S`, and every monomial `α ∉ S` has `matCoeff M α` inside
the `K`-span of strictly lighter monomials in `S`. -/
def IsBasisIsolatingWeight (K : Type) [Field K] {m W : Nat}
    (M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K))
    (wt : Fin m → Nat) (S : Finset (Fin m →₀ Nat)) : Prop :=
  S ⊆ matSupport M ∧
  LinearIndependent K (fun α : S => matCoeff M α.val) ∧
  IsIsolatingWeight wt S ∧
  ∀ α : Fin m →₀ Nat, α ∉ S →
    matCoeff M α ∈ Submodule.span K (Set.image (matCoeff M)
      ((S.filter fun β => monomialWeight wt β < monomialWeight wt α) : Set (Fin m →₀ Nat)))

/-- Every basis-isolating witness set `S` for a `W × W` matrix polynomial has `S.card ≤ W ^ 2`. -/
theorem IsBasisIsolatingWeight.card_le {K : Type} [Field K] {m W : Nat}
    {M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)}
    {wt : Fin m → Nat} {S : Finset (Fin m →₀ Nat)}
    (h : IsBasisIsolatingWeight K M wt S) : S.card ≤ W ^ 2 := by
  have hle := h.2.1.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, ← sq] at hle
  exact hle

/-- **GG '20 Lemma 8 (`gg20_lemma_8_basis_isolating_nonzero`):**
If `wt` is basis-isolating for `M` over any field `[Field K]`, then for every pair of vectors
`u, v : Fin W → K`, whenever `g = (vecMul (C ∘ u) M) ⬝ᵥ (C ∘ v) ≠ 0`, the univariate
substitution `substWeights wt g` is nonzero. -/
theorem gg20_lemma_8_basis_isolating_nonzero {K : Type} [Field K] {m W : Nat}
    {M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)}
    {wt : Fin m → Nat} {S : Finset (Fin m →₀ Nat)}
    (hbi : IsBasisIsolatingWeight K M wt S)
    (u v : Fin W → K)
    (hg : (vecMul (fun i => MvPolynomial.C (u i)) M) ⬝ᵥ (fun j => MvPolynomial.C (v j)) ≠ 0) :
    substWeights wt
      ((vecMul (fun i => MvPolynomial.C (u i)) M) ⬝ᵥ (fun j => MvPolynomial.C (v j))) ≠ 0 := by
  classical
  set g := (vecMul (fun i => MvPolynomial.C (u i)) M) ⬝ᵥ (fun j => MvPolynomial.C (v j))
  let φ : Matrix (Fin W) (Fin W) K →ₗ[K] K :=
    { toFun := fun A => (vecMul u A) ⬝ᵥ v
      map_add' := fun A B => by
        simp [dotProduct, vecMul, Finset.sum_mul, Finset.sum_add_distrib, mul_add, add_mul]
      map_smul' := fun c A => by
        simp [dotProduct, vecMul, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm] }
  have hcoeff : ∀ α : Fin m →₀ Nat, g.coeff α = φ (matCoeff M α) := fun α => by
    simp only [g, φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, vecMul, matCoeff,
      Matrix.of_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => MvPolynomial.coeff_C_mul _ _ _
  have hsupp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := Finset.exists_min_image g.support (monomialWeight wt) hsupp_ne
  have hmin_in_S : ∀ α ∈ g.support, monomialWeight wt α = monomialWeight wt α₀ → α ∈ S := by
    intro α hα_mem hα_wt
    by_contra hnotS
    have hspan := hbi.2.2.2 α hnotS
    have hker : matCoeff M α ∈ LinearMap.ker φ := by
      refine (Submodule.span_le.mpr ?_) hspan
      rintro A ⟨β, hβ_mem, rfl⟩
      have hβ_lt : monomialWeight wt β < monomialWeight wt α₀ := by
        have hlt := (Finset.mem_filter.mp hβ_mem).2
        omega
      have hβ_not : β ∉ g.support := fun hmem => not_le_of_gt hβ_lt (hα₀_min β hmem)
      change φ (matCoeff M β) = 0
      rw [← hcoeff β]
      exact MvPolynomial.notMem_support_iff.mp hβ_not
    rw [LinearMap.mem_ker, ← hcoeff α] at hker
    exact MvPolynomial.mem_support_iff.mp hα_mem hker
  have hα₀_S : α₀ ∈ S := hmin_in_S α₀ hα₀_mem rfl
  refine substWeights_ne_zero_of_hasIsolatedMonomial ⟨α₀, hα₀_mem, fun β hβ hne heq => ?_⟩
  have hβ_S : β ∈ S := hmin_in_S β hβ heq
  exact hne (hbi.2.2.1 β hβ_S α₀ hα₀_S heq)

-- Helper: non-recursive greedy basis extraction from any `wt`-isolated candidate set `T`.
private theorem exists_greedy_basis_on_isolated {K : Type} [Field K] {m W : Nat}
    (M : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K))
    (wt : Fin m → Nat) (T : Finset (Fin m →₀ Nat)) (hiso : IsIsolatingWeight wt T) :
    ∃ S : Finset (Fin m →₀ Nat), S ⊆ T ∧ S ⊆ matSupport M ∧
      LinearIndependent K (fun α : S => matCoeff M α.val) ∧
      IsIsolatingWeight wt S ∧
      (∀ γ ∈ T, γ ∉ S →
        matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
          ((S.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat)))) := by
  classical
  let S : Finset (Fin m →₀ Nat) := T.filter fun γ =>
    matCoeff M γ ∉ Submodule.span K (Set.image (matCoeff M)
      ((T.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat)))
  have hST : S ⊆ T := Finset.filter_subset _ T
  have hS_supp : S ⊆ matSupport M := by
    intro γ hγ
    by_contra hnot
    have h0 : matCoeff M γ = 0 := matCoeff_eq_zero_of_notMem_matSupport M hnot
    exact (Finset.mem_filter.mp hγ).2 (h0 ▸ Submodule.zero_mem _)
  have hS_iso : IsIsolatingWeight wt S := fun u hu v hv => hiso u (hST hu) v (hST hv)
  have hS_indep : LinearIndependent K (fun α : S => matCoeff M α.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let U : Finset S := Finset.univ.filter fun α : S => c α ≠ 0
    have hU_ne : U.Nonempty := by
      obtain ⟨α, hα⟩ := hne
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    obtain ⟨α₀, hα₀_U, hα₀_max⟩ := Finset.exists_max_image U (fun α : S => monomialWeight wt α.val) hU_ne
    have hc0 : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_U).2
    have hsum_U : ∑ α ∈ U, c α • matCoeff M α.val = 0 := by
      rw [← hc]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot => ?_
      have : c α = 0 := by
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [this]
    have hsplit : c α₀ • matCoeff M α₀.val +
        ∑ α ∈ U.erase α₀, c α • matCoeff M α.val = 0 := by
      rw [Finset.add_sum_erase U (fun α => c α • matCoeff M α.val) hα₀_U]
      exact hsum_U
    have hrew : matCoeff M α₀.val =
        ∑ α ∈ U.erase α₀, (-(c α₀)⁻¹ * c α) • matCoeff M α.val := by
      have h1 : c α₀ • matCoeff M α₀.val = - ∑ α ∈ U.erase α₀, c α • matCoeff M α.val :=
        eq_neg_of_add_eq_zero_left hsplit
      calc matCoeff M α₀.val = (c α₀)⁻¹ • (c α₀ • matCoeff M α₀.val) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c α₀)⁻¹ • (- ∑ α ∈ U.erase α₀, c α • matCoeff M α.val) := by rw [h1]
        _ = ∑ α ∈ U.erase α₀, (-(c α₀)⁻¹ * c α) • matCoeff M α.val := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [smul_smul, ← neg_smul, neg_mul]
    have hmem_span : matCoeff M α₀.val ∈ Submodule.span K (Set.image (matCoeff M)
        ((T.filter fun δ => monomialWeight wt δ < monomialWeight wt α₀.val) : Set (Fin m →₀ Nat))) := by
      rw [hrew]
      refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
      have hα_U : α ∈ U := (Finset.mem_erase.mp hα).2
      have hle := hα₀_max α hα_U
      have hne_w : monomialWeight wt α.val ≠ monomialWeight wt α₀.val := fun heq =>
        hα_ne (Subtype.ext (hS_iso α.val α.2 α₀.val α₀.2 heq))
      exact ⟨α.val, Finset.mem_filter.mpr ⟨hST α.2, lt_of_le_of_ne hle hne_w⟩, rfl⟩
    exact (Finset.mem_filter.mp α₀.2).2 hmem_span
  have hT_span : ∀ (w : Nat) (γ : Fin m →₀ Nat), γ ∈ T → monomialWeight wt γ ≤ w →
      matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
        ((S.filter fun δ => monomialWeight wt δ ≤ monomialWeight wt γ) : Set (Fin m →₀ Nat))) ∧
      (γ ∉ S → matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
        ((S.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat)))) := by
    intro w
    induction w with
    | zero =>
        intro γ hγ hw0
        have h0 : monomialWeight wt γ = 0 := Nat.eq_zero_of_le_zero hw0
        have hlt_emp : T.filter (fun δ => monomialWeight wt δ < monomialWeight wt γ) = ∅ := by
          ext δ; simp [h0]
        by_cases hγS : γ ∈ S
        · exact ⟨Submodule.subset_span ⟨γ, Finset.mem_filter.mpr ⟨hγS, le_refl _⟩, rfl⟩,
            fun h => absurd hγS h⟩
        · have hmem0 : matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
              ((T.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat))) := by
            by_contra hnot; exact hγS (Finset.mem_filter.mpr ⟨hγ, hnot⟩)
          rw [hlt_emp, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
            Submodule.mem_bot] at hmem0
          exact ⟨hmem0 ▸ Submodule.zero_mem _, fun _ => hmem0 ▸ Submodule.zero_mem _⟩
    | succ w ih =>
        intro γ hγ hle
        by_cases hγS : γ ∈ S
        · exact ⟨Submodule.subset_span ⟨γ, Finset.mem_filter.mpr ⟨hγS, le_refl _⟩, rfl⟩,
            fun h => absurd hγS h⟩
        · have hmemT : matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
              ((T.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat))) := by
            by_contra hnot; exact hγS (Finset.mem_filter.mpr ⟨hγ, hnot⟩)
          have hstrict : matCoeff M γ ∈ Submodule.span K (Set.image (matCoeff M)
              ((S.filter fun δ => monomialWeight wt δ < monomialWeight wt γ) : Set (Fin m →₀ Nat))) := by
            refine (Submodule.span_le.mpr ?_) hmemT
            rintro A ⟨δ, hδ, rfl⟩
            have hδT : δ ∈ T := (Finset.mem_filter.mp hδ).1
            have hδ_lt : monomialWeight wt δ < monomialWeight wt γ := (Finset.mem_filter.mp hδ).2
            have hih := (ih δ hδT (by omega)).1
            refine Submodule.span_mono ?_ hih
            rintro B ⟨η, hη, rfl⟩
            have hηS : η ∈ S := (Finset.mem_filter.mp hη).1
            have hη_le : monomialWeight wt η ≤ monomialWeight wt δ := (Finset.mem_filter.mp hη).2
            exact ⟨η, Finset.mem_filter.mpr ⟨hηS, lt_of_le_of_lt hη_le hδ_lt⟩, rfl⟩
          refine ⟨Submodule.span_mono ?_ hstrict, fun _ => hstrict⟩
          rintro B ⟨η, hη, rfl⟩
          exact ⟨η, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hη).1,
            le_of_lt (Finset.mem_filter.mp hη).2⟩, rfl⟩
  exact ⟨S, hST, hS_supp, hS_indep, hS_iso, fun γ hγ => (hT_span (monomialWeight wt γ) γ hγ (le_refl _)).2⟩

-- Helper: monomial support of a single univariate layer matrix `evalMatPoly C (X v) mp`.
private theorem matSupport_evalMatPoly_single_var {K : Type} [CommRing K] {m W : Nat}
    (v : Fin m) :
    ∀ (mp : MatPoly K W) (α : Fin m →₀ Nat),
      α ∈ matSupport (evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp) →
      ∃ e < mp.length, α = Finsupp.single v e
  | [], α, hα => by
      simp only [evalMatPoly, matSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Matrix.zero_apply, MvPolynomial.support_zero, Finset.notMem_empty] at hα
      obtain ⟨_, h⟩ := hα
      exact False.elim h
  | A :: As, α, hα => by
      obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp hα
      simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul] at hmem
      rcases Finset.mem_union.mp (MvPolynomial.support_add hmem) with hC | hX
      · have h0 : α = 0 := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp hC (by simp [MvPolynomial.coeff_C, Ne.symm hne])
        exact ⟨0, Nat.succ_pos _, by simp [h0]⟩
      · have hne : (MvPolynomial.X v * evalMatPoly MvPolynomial.C (MvPolynomial.X v) As i j).coeff α ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hX
        rw [MvPolynomial.coeff_mul] at hne
        obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have ha : a = Finsupp.single v 1 := by
          by_contra hne_a
          have h0 : (MvPolynomial.X v : MvPolynomial (Fin m) K).coeff a = 0 := by
            simp [MvPolynomial.coeff_X, Ne.symm hne_a]
          exact hterm (by simp [h0])
        have hb : b ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X v) As i j).support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; exact hterm (by simp [h0])
        have hb_supp : b ∈ matSupport (evalMatPoly MvPolynomial.C (MvPolynomial.X v) As) :=
          Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hb⟩
        obtain ⟨e, he_lt, he_eq⟩ := matSupport_evalMatPoly_single_var v As b hb_supp
        refine ⟨e + 1, Nat.succ_lt_succ he_lt, ?_⟩
        have hsum : a + b = α := Finset.mem_antidiagonal.mp hab
        rw [← hsum, ha, he_eq, ← Finsupp.single_add, Nat.add_comm]

-- Helper: disjoint-variable decomposition of `matCoeff (M₁ * M₂)` and `matSupport (M₁ * M₂)`.
private theorem matCoeff_mul_disjoint {K : Type} [CommRing K] {m W : Nat}
    {M₁ M₂ : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)}
    {V₁ V₂ : Finset (Fin m)} (hdisj : Disjoint V₁ V₂)
    (hV₁ : ∀ α ∈ matSupport M₁, ∀ v : Fin m, α v ≠ 0 → v ∈ V₁)
    (hV₂ : ∀ α ∈ matSupport M₂, ∀ v : Fin m, α v ≠ 0 → v ∈ V₂)
    {α₁ α₂ : Fin m →₀ Nat}
    (h1 : ∀ v : Fin m, α₁ v ≠ 0 → v ∈ V₁) (h2 : ∀ v : Fin m, α₂ v ≠ 0 → v ∈ V₂) :
    matCoeff (M₁ * M₂) (α₁ + α₂) = matCoeff M₁ α₁ * matCoeff M₂ α₂ := by
  rw [matCoeff_mul]
  rw [Finset.sum_eq_single (α₁, α₂)]
  · intro ⟨b₁, b₂⟩ hmem hne
    by_cases hb1 : b₁ ∈ matSupport M₁
    · by_cases hb2 : b₂ ∈ matSupport M₂
      · exfalso
        have hsum : b₁ + b₂ = α₁ + α₂ := Finset.mem_antidiagonal.mp hmem
        have hb1_eq : b₁ = α₁ := by
          ext v
          have hv := congrArg (fun f : Fin m →₀ Nat => f v) hsum
          simp only [Finsupp.coe_add, Pi.add_apply] at hv
          by_cases hv1 : v ∈ V₁
          · have hv2 : v ∉ V₂ := Finset.disjoint_left.mp hdisj hv1
            have h0a : b₂ v = 0 := by by_contra h; exact hv2 (hV₂ b₂ hb2 v h)
            have h0b : α₂ v = 0 := by by_contra h; exact hv2 (h2 v h)
            omega
          · have h0a : b₁ v = 0 := by by_contra h; exact hv1 (hV₁ b₁ hb1 v h)
            have h0b : α₁ v = 0 := by by_contra h; exact hv1 (h1 v h)
            omega
        have hb2_eq : b₂ = α₂ := by
          ext v
          have hv := congrArg (fun f : Fin m →₀ Nat => f v) hsum
          simp only [Finsupp.coe_add, Pi.add_apply] at hv
          have := congrArg (fun f : Fin m →₀ Nat => f v) hb1_eq
          omega
        exact hne (Prod.ext hb1_eq hb2_eq)
      · rw [matCoeff_eq_zero_of_notMem_matSupport M₂ hb2, mul_zero]
    · rw [matCoeff_eq_zero_of_notMem_matSupport M₁ hb1, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]

-- Helper: every `α ∈ matSupport (M₁ * M₂)` splits as `α₁ + α₂` with `αᵢ ∈ matSupport Mᵢ`.
private theorem mem_matSupport_mul_split {K : Type} [CommRing K] {m W : Nat}
    {M₁ M₂ : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)} {α : Fin m →₀ Nat}
    (hα : α ∈ matSupport (M₁ * M₂)) :
    ∃ α₁ ∈ matSupport M₁, ∃ α₂ ∈ matSupport M₂, α₁ + α₂ = α := by
  have hne : matCoeff (M₁ * M₂) α ≠ 0 := by
    obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp hα
    intro h0
    have hij := congrArg (fun A : Matrix (Fin W) (Fin W) K => A i j) h0
    exact MvPolynomial.mem_support_iff.mp hmem hij
  rw [matCoeff_mul] at hne
  obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ha : a ∈ matSupport M₁ := by
    by_contra hnot; exact hterm (by rw [matCoeff_eq_zero_of_notMem_matSupport M₁ hnot, zero_mul])
  have hb : b ∈ matSupport M₂ := by
    by_contra hnot; exact hterm (by rw [matCoeff_eq_zero_of_notMem_matSupport M₂ hnot, mul_zero])
  exact ⟨a, ha, b, hb, Finset.mem_antidiagonal.mp hab⟩

-- Helper: GG '20 Claim 11 binary-merge preservation of `IsBasisIsolatingWeight`.
private theorem gg20_binary_merge_basis_isolating {K : Type} [Field K] {m W D P u p : Nat}
    (hp : p ∈ Nat.primesLE P) (ps : Fin u → Nat)
    {M₁ M₂ : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)}
    {V₁ V₂ : Finset (Fin m)} (hdisj : Disjoint V₁ V₂)
    (hV₁ : ∀ α ∈ matSupport M₁, (∀ v, α v ≠ 0 → v ∈ V₁) ∧ ∀ v, α v ≤ D)
    (hV₂ : ∀ α ∈ matSupport M₂, (∀ v, α v ≠ 0 → v ∈ V₂) ∧ ∀ v, α v ≤ D)
    {S₁ S₂ : Finset (Fin m →₀ Nat)}
    (hbi₁ : IsBasisIsolatingWeight K M₁ (ggWeight m D (ggRadix m D P) u ps) S₁)
    (hbi₂ : IsBasisIsolatingWeight K M₂ (ggWeight m D (ggRadix m D P) u ps) S₂)
    (hp_iso : IsIsolatingWeight (modKroneckerWeight m D p)
      ((S₁ ×ˢ S₂).image fun ab => ab.1 + ab.2)) :
    ∃ S : Finset (Fin m →₀ Nat),
      IsBasisIsolatingWeight K (M₁ * M₂)
        (ggWeight m D (ggRadix m D P) (u + 1) (Fin.snoc ps p)) S := by
  classical
  set h := ggRadix m D P
  set wt := ggWeight m D h u ps
  set wt' := ggWeight m D h (u + 1) (Fin.snoc ps p)
  let T : Finset (Fin m →₀ Nat) := (S₁ ×ˢ S₂).image fun ab => ab.1 + ab.2
  have hdeg_add : ∀ {α₁ α₂ : Fin m →₀ Nat},
      (∀ v, α₁ v ≠ 0 → v ∈ V₁) → (∀ v, α₁ v ≤ D) →
      (∀ v, α₂ v ≠ 0 → v ∈ V₂) → (∀ v, α₂ v ≤ D) →
      ∀ v, (α₁ + α₂) v ≤ D := by
    intro α₁ α₂ h1v h1d h2v h2d v
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases hv1 : v ∈ V₁
    · have hv2 : v ∉ V₂ := Finset.disjoint_left.mp hdisj hv1
      have h0 : α₂ v = 0 := by by_contra hc; exact hv2 (h2v v hc)
      have := h1d v; omega
    · have h0 : α₁ v = 0 := by by_contra hc; exact hv1 (h1v v hc)
      have := h2d v; omega
  have hT_deg : ∀ γ ∈ T, ∀ v, γ v ≤ D := by
    intro γ hγ
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hγ
    have ha := hV₁ a (hbi₁.1 (Finset.mem_product.mp hab).1)
    have hb := hV₂ b (hbi₂.1 (Finset.mem_product.mp hab).2)
    exact hdeg_add ha.1 ha.2 hb.1 hb.2
  have hT_iso : IsIsolatingWeight wt' T := fun γ₁ h₁ γ₂ h₂ heq =>
    hp_iso γ₁ h₁ γ₂ h₂ (ggWeight_snoc_eq_imp hp ps (hT_deg γ₁ h₁) (hT_deg γ₂ h₂) heq)
  obtain ⟨S, hST, hS_supp, hS_indep, hS_iso, hT_notS⟩ :=
    exists_greedy_basis_on_isolated (M₁ * M₂) wt' T hT_iso
  refine ⟨S, hS_supp, hS_indep, hS_iso, ?_⟩
  -- Claim 11: strong induction on `monomialWeight wt' α`.
  have hclaim : ∀ (w : Nat) (α : Fin m →₀ Nat), monomialWeight wt' α ≤ w → α ∉ S →
      matCoeff (M₁ * M₂) α ∈ Submodule.span K (Set.image (matCoeff (M₁ * M₂))
        ((S.filter fun δ => monomialWeight wt' δ < monomialWeight wt' α) : Set (Fin m →₀ Nat))) := by
    intro w
    induction w with
    | zero =>
        intro α hw0 hnotS
        by_cases hαT : α ∈ T
        · exact hT_notS α hαT hnotS
        · by_cases hαM : α ∈ matSupport (M₁ * M₂)
          · obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := mem_matSupport_mul_split hαM
            have h1 := hV₁ α₁ hα₁
            have h2 := hV₂ α₂ hα₂
            have hα1_not_or_2 : α₁ ∉ S₁ ∨ α₂ ∉ S₂ := by
              by_contra hall
              push Not at hall
              exact hαT (Finset.mem_image.mpr ⟨(α₁, α₂), Finset.mem_product.mpr hall, rfl⟩)
            have h0_split : monomialWeight wt' α₁ = 0 ∧ monomialWeight wt' α₂ = 0 := by
              rw [monomialWeight_add] at hw0; omega
            rcases hα1_not_or_2 with hnot1 | hnot2
            · have hsp1 := hbi₁.2.2.2 α₁ hnot1
              have hfilt0 : S₁.filter (fun β => monomialWeight wt β < monomialWeight wt α₁) = ∅ := by
                ext β; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
                intro hβS
                by_contra hlt_wt
                have hlt' := ggWeight_snoc_strictMono hp ps (hV₁ β (hbi₁.1 hβS)).2 (lt_of_not_ge hlt_wt)
                dsimp only [wt', h] at h0_split
                omega
              rw [hfilt0, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
                Submodule.mem_bot] at hsp1
              rw [matCoeff_mul_disjoint hdisj (fun a ha => (hV₁ a ha).1) (fun b hb => (hV₂ b hb).1)
                h1.1 h2.1, hsp1, zero_mul]
              exact Submodule.zero_mem _
            · have hsp2 := hbi₂.2.2.2 α₂ hnot2
              have hfilt0 : S₂.filter (fun β => monomialWeight wt β < monomialWeight wt α₂) = ∅ := by
                ext β; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
                intro hβS
                by_contra hlt_wt
                have hlt' := ggWeight_snoc_strictMono hp ps (hV₂ β (hbi₂.1 hβS)).2 (lt_of_not_ge hlt_wt)
                dsimp only [wt', h] at h0_split
                omega
              rw [hfilt0, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
                Submodule.mem_bot] at hsp2
              rw [matCoeff_mul_disjoint hdisj (fun a ha => (hV₁ a ha).1) (fun b hb => (hV₂ b hb).1)
                h1.1 h2.1, hsp2, mul_zero]
              exact Submodule.zero_mem _
          · rw [matCoeff_eq_zero_of_notMem_matSupport (M₁ * M₂) hαM]
            exact Submodule.zero_mem _
    | succ w ih =>
        intro α hle hnotS
        by_cases hαT : α ∈ T
        · exact hT_notS α hαT hnotS
        · by_cases hαM : α ∈ matSupport (M₁ * M₂)
          · obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := mem_matSupport_mul_split hαM
            have h1 := hV₁ α₁ hα₁
            have h2 := hV₂ α₂ hα₂
            have hα1_not_or_2 : α₁ ∉ S₁ ∨ α₂ ∉ S₂ := by
              by_contra hall
              push Not at hall
              exact hαT (Finset.mem_image.mpr ⟨(α₁, α₂), Finset.mem_product.mpr hall, rfl⟩)
            have hreduce : ∀ γ : Fin m →₀ Nat, monomialWeight wt' γ < monomialWeight wt' (α₁ + α₂) →
                matCoeff (M₁ * M₂) γ ∈ Submodule.span K (Set.image (matCoeff (M₁ * M₂))
                  ((S.filter fun δ => monomialWeight wt' δ < monomialWeight wt' (α₁ + α₂)) :
                    Set (Fin m →₀ Nat))) := by
              intro γ hlt_γ
              by_cases hγS : γ ∈ S
              · exact Submodule.subset_span ⟨γ, Finset.mem_filter.mpr ⟨hγS, hlt_γ⟩, rfl⟩
              · refine Submodule.span_mono ?_ (ih γ (by omega) hγS)
                rintro B ⟨δ, hδ, rfl⟩
                exact ⟨δ, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1,
                  lt_trans (Finset.mem_filter.mp hδ).2 hlt_γ⟩, rfl⟩
            rw [matCoeff_mul_disjoint hdisj (fun a ha => (hV₁ a ha).1) (fun b hb => (hV₂ b hb).1)
              h1.1 h2.1]
            rcases hα1_not_or_2 with hnot1 | hnot2
            · have hsp1 := hbi₁.2.2.2 α₁ hnot1
              let Rmap : Matrix (Fin W) (Fin W) K →ₗ[K] Matrix (Fin W) (Fin W) K :=
                LinearMap.mulRight K (matCoeff M₂ α₂)
              have hmem_im : Rmap (matCoeff M₁ α₁) ∈
                  Submodule.map Rmap (Submodule.span K (Set.image (matCoeff M₁)
                    ((S₁.filter fun β => monomialWeight wt β < monomialWeight wt α₁) :
                      Set (Fin m →₀ Nat)))) :=
                Submodule.mem_map_of_mem hsp1
              rw [Submodule.map_span] at hmem_im
              refine (Submodule.span_le.mpr ?_) hmem_im
              rintro B ⟨A, ⟨β, hβ, rfl⟩, rfl⟩
              have hβS : β ∈ S₁ := (Finset.mem_filter.mp hβ).1
              have hβ_lt : monomialWeight wt β < monomialWeight wt α₁ := (Finset.mem_filter.mp hβ).2
              have hβV := hV₁ β (hbi₁.1 hβS)
              have hEq : Rmap (matCoeff M₁ β) = matCoeff (M₁ * M₂) (β + α₂) := by
                change matCoeff M₁ β * matCoeff M₂ α₂ = matCoeff (M₁ * M₂) (β + α₂)
                exact (matCoeff_mul_disjoint hdisj (fun a ha => (hV₁ a ha).1)
                  (fun b hb => (hV₂ b hb).1) hβV.1 h2.1).symm
              rw [hEq]
              have hlt' : monomialWeight wt' (β + α₂) < monomialWeight wt' (α₁ + α₂) := by
                rw [monomialWeight_add, monomialWeight_add]
                exact Nat.add_lt_add_right (ggWeight_snoc_strictMono hp ps hβV.2 hβ_lt) _
              exact hreduce (β + α₂) hlt'
            · have hsp2 := hbi₂.2.2.2 α₂ hnot2
              let Lmap : Matrix (Fin W) (Fin W) K →ₗ[K] Matrix (Fin W) (Fin W) K :=
                LinearMap.mulLeft K (matCoeff M₁ α₁)
              have hmem_im : Lmap (matCoeff M₂ α₂) ∈
                  Submodule.map Lmap (Submodule.span K (Set.image (matCoeff M₂)
                    ((S₂.filter fun β => monomialWeight wt β < monomialWeight wt α₂) :
                      Set (Fin m →₀ Nat)))) :=
                Submodule.mem_map_of_mem hsp2
              rw [Submodule.map_span] at hmem_im
              refine (Submodule.span_le.mpr ?_) hmem_im
              rintro B ⟨A, ⟨β, hβ, rfl⟩, rfl⟩
              have hβS : β ∈ S₂ := (Finset.mem_filter.mp hβ).1
              have hβ_lt : monomialWeight wt β < monomialWeight wt α₂ := (Finset.mem_filter.mp hβ).2
              have hβV := hV₂ β (hbi₂.1 hβS)
              have hEq : Lmap (matCoeff M₂ β) = matCoeff (M₁ * M₂) (α₁ + β) := by
                change matCoeff M₁ α₁ * matCoeff M₂ β = matCoeff (M₁ * M₂) (α₁ + β)
                exact (matCoeff_mul_disjoint hdisj (fun a ha => (hV₁ a ha).1)
                  (fun b hb => (hV₂ b hb).1) h1.1 hβV.1).symm
              rw [hEq]
              have hlt' : monomialWeight wt' (α₁ + β) < monomialWeight wt' (α₁ + α₂) := by
                rw [monomialWeight_add, monomialWeight_add]
                exact Nat.add_lt_add_left (ggWeight_snoc_strictMono hp ps hβV.2 hβ_lt) _
              exact hreduce (α₁ + β) hlt'
          · rw [matCoeff_eq_zero_of_notMem_matSupport (M₁ * M₂) hαM]
            exact Submodule.zero_mem _
  exact fun α hnotS => hclaim (monomialWeight wt' α) α (le_refl _) hnotS

/-- **Inlined `GG '20` Lemma 9 (`gg20_lemma_9_roabp_basis_isolation`):**
Over every field `[Field K]` of arbitrary characteristic, for any `B : ROABP K m W` in ANY variable
ordering `B.order` with `B.maxLayerLen ≤ D + 1`, there exists a prime tuple
`ps : Fin (ggDepth m) → Nat` with every `ps j ∈ Nat.primesLE (ggPrimeBound m W D)` and a basis
monomial set `S` such that `ggWeight m D (ggRadix m D (ggPrimeBound m W D)) (ggDepth m) ps` is
basis-isolating for the full ROABP layer product `B.evalLayerList MvPolynomial.C MvPolynomial.X
(List.finRange m)`. Also proves `IsIndivDegLe B.toMvPoly D`. -/
theorem gg20_lemma_9_roabp_basis_isolation {K : Type} [Field K] {m W D : Nat}
    (B : ROABP K m W) (hdeg : B.maxLayerLen ≤ D + 1) :
    let P := ggPrimeBound m W D
    let u := ggDepth m
    let h := ggRadix m D P
    IsIndivDegLe B.toMvPoly D ∧
    ∃ (ps : Fin u → Nat) (S : Finset (Fin m →₀ Nat)),
      (∀ j : Fin u, ps j ∈ Nat.primesLE P) ∧
      IsBasisIsolatingWeight K
        (B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange m))
        (ggWeight m D h u ps) S := by
  classical
  intro P u h
  let layerMat : Nat → Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K) := fun idx =>
    if hj : idx < m then
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar ⟨idx, hj⟩)) (B.layers ⟨idx, hj⟩)
    else 1
  let blockMat : Nat → Nat → Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K) := fun ℓ q =>
    prodMatList ((List.range (2 ^ ℓ)).map fun r => layerMat (q * 2 ^ ℓ + r))
  let blockVars : Nat → Nat → Finset (Fin m) := fun ℓ q =>
    (Finset.range (2 ^ ℓ)).biUnion fun r =>
      if hj : q * 2 ^ ℓ + r < m then {B.order.posToVar ⟨q * 2 ^ ℓ + r, hj⟩} else ∅
  have hblock_zero : ∀ q, blockMat 0 q = layerMat q := fun q => by
    simp [blockMat, prodMatList]
  have hblock_succ : ∀ ℓ q, blockMat (ℓ + 1) q = blockMat ℓ (2 * q) * blockMat ℓ (2 * q + 1) := by
    intro ℓ q
    unfold blockMat
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    rw [hpow, List.range_add, List.map_append, prodMatList_append]
    congr 1
    · congr 1; refine List.map_congr_left fun r _ => ?_; congr 1; ring
    · rw [List.map_map]; congr 1; refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply]; congr 1; ring
  have hblock_disj : ∀ ℓ q, Disjoint (blockVars ℓ (2 * q)) (blockVars ℓ (2 * q + 1)) := by
    intro ℓ q
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨r₁, hr₁, hmem1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨r₂, hr₂, hmem2⟩ := Finset.mem_biUnion.mp hv2
    rw [Finset.mem_range] at hr₁ hr₂
    split_ifs at hmem1 with h1
    · split_ifs at hmem2 with h2
      · have heq : B.order.posToVar ⟨2 * q * 2 ^ ℓ + r₁, h1⟩ =
            B.order.posToVar ⟨(2 * q + 1) * 2 ^ ℓ + r₂, h2⟩ :=
          (Finset.mem_singleton.mp hmem1).symm.trans (Finset.mem_singleton.mp hmem2)
        have hidx := congrArg Fin.val (B.order.posToVar_injective heq)
        dsimp only at hidx
        nlinarith
      · simp at hmem2
    · simp at hmem1
  have hblock_vars_deg : ∀ ℓ q (α : Fin m →₀ Nat), α ∈ matSupport (blockMat ℓ q) →
      (∀ v, α v ≠ 0 → v ∈ blockVars ℓ q) ∧ ∀ v, α v ≤ D := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro q α hα
        rw [hblock_zero] at hα
        dsimp only [layerMat] at hα
        split_ifs at hα with hq
        · obtain ⟨e, he_lt, rfl⟩ := matSupport_evalMatPoly_single_var _ _ α hα
          have hlen := le_trans (B.layerLen_le_maxLayerLen ⟨q, hq⟩) hdeg
          refine ⟨fun v hv => ?_, fun v => ?_⟩
          · have hv_eq : v = B.order.posToVar ⟨q, hq⟩ := by
              by_contra hne; exact hv (Finsupp.single_eq_of_ne hne)
            subst hv_eq
            refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
            simp [hq]
          · by_cases hv : v = B.order.posToVar ⟨q, hq⟩
            · subst hv; simp; omega
            · rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
        · have h0 : α = 0 := by
            obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp hα
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.one_apply_eq] at hmem
              by_contra hne
              exact MvPolynomial.mem_support_iff.mp hmem
                (by simp [MvPolynomial.coeff_one, Ne.symm hne])
            · simp [Matrix.one_apply_ne hij] at hmem
          subst h0
          exact ⟨fun _ hv => absurd rfl hv, fun _ => Nat.zero_le _⟩
    | succ ℓ ih =>
        intro q α hα
        rw [hblock_succ] at hα
        obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := mem_matSupport_mul_split hα
        have h1 := ih (2 * q) α₁ hα₁
        have h2 := ih (2 * q + 1) α₂ hα₂
        have hdisj := hblock_disj ℓ q
        have hsub1 : blockVars ℓ (2 * q) ⊆ blockVars (ℓ + 1) q := by
          intro v hv
          obtain ⟨r, hr, hmem⟩ := Finset.mem_biUnion.mp hv
          rw [Finset.mem_range] at hr
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by rw [pow_succ]; omega), ?_⟩
          have heq : q * 2 ^ (ℓ + 1) + r = 2 * q * 2 ^ ℓ + r := by rw [pow_succ]; ring
          simpa only [heq] using hmem
        have hsub2 : blockVars ℓ (2 * q + 1) ⊆ blockVars (ℓ + 1) q := by
          intro v hv
          obtain ⟨r, hr, hmem⟩ := Finset.mem_biUnion.mp hv
          rw [Finset.mem_range] at hr
          refine Finset.mem_biUnion.mpr ⟨2 ^ ℓ + r, Finset.mem_range.mpr (by rw [pow_succ]; omega), ?_⟩
          have heq : q * 2 ^ (ℓ + 1) + (2 ^ ℓ + r) = (2 * q + 1) * 2 ^ ℓ + r := by rw [pow_succ]; ring
          simpa only [heq] using hmem
        refine ⟨fun v hv => ?_, fun v => ?_⟩
        · simp only [Finsupp.coe_add, Pi.add_apply] at hv
          by_cases hv1 : α₁ v = 0
          · exact hsub2 (h2.1 v (by omega))
          · exact hsub1 (h1.1 v hv1)
        · simp only [Finsupp.coe_add, Pi.add_apply]
          by_cases hv1 : v ∈ blockVars ℓ (2 * q)
          · have hv2 : v ∉ blockVars ℓ (2 * q + 1) := Finset.disjoint_left.mp hdisj hv1
            have h0 : α₂ v = 0 := by by_contra hc; exact hv2 (h2.1 v hc)
            have := h1.2 v; omega
          · have h0 : α₁ v = 0 := by by_contra hc; exact hv1 (h1.1 v hc)
            have := h2.2 v; omega
  -- `blockMat u 0` equals `B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange m)`.
  have hblock_top : blockMat u 0 =
      B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange m) := by
    have hm_le : m ≤ 2 ^ u := le_trans (le_max_left m 1) (Nat.le_pow_clog (by decide : 1 < 2) (max m 1))
    have hsplit : List.range (2 ^ u) = List.range m ++ (List.range (2 ^ u - m)).map (· + m) := by
      have : 2 ^ u = m + (2 ^ u - m) := by omega
      conv_lhs => rw [this, List.range_add]
      congr 1; refine List.map_congr_left fun r _ => by omega
    unfold blockMat ROABP.evalLayerList
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [hsplit, List.map_append, prodMatList_append]
    have htail : prodMatList (((List.range (2 ^ u - m)).map (· + m)).map layerMat) = 1 := by
      have hgen : ∀ xs : List Nat, (∀ x ∈ xs, m ≤ x) → prodMatList (xs.map layerMat) = 1 := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hge
            simp only [List.map_cons, prodMatList]
            have hx : ¬ x < m := Nat.not_lt.mpr (hge x List.mem_cons_self)
            have h1 : layerMat x = 1 := by simp [layerMat, hx]
            rw [h1, one_mul, ih fun y hy => hge y (List.mem_cons_of_mem x hy)]
      refine hgen _ fun x hx => ?_
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      omega
    rw [htail, mul_one]
    congr 1
    have hlen : (List.range m).length = (List.finRange m).length := by simp
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
    have him : i < m := by simpa using hi1
    simp [layerMat, him]
  -- Extract `IsIndivDegLe B.toMvPoly D` directly from `hblock_vars_deg u 0`.
  have hindiv_B : IsIndivDegLe B.toMvPoly D := by
    intro α hα i
    have hα_supp : α ∈ matSupport (blockMat u 0) := by
      by_contra hnot
      have h0 := matCoeff_eq_zero_of_notMem_matSupport (blockMat u 0) hnot
      have hc0 : B.toMvPoly.coeff α = 0 := by
        unfold ROABP.toMvPoly ROABP.evalHom
        rw [← hblock_top]
        simp only [dotProduct, vecMul, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        have hinner : ∑ r : Fin W, (MvPolynomial.C (B.init r) * blockMat u 0 r c).coeff α = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [MvPolynomial.coeff_C_mul]
          have hrc := congrArg (fun A : Matrix (Fin W) (Fin W) K => A r c) h0
          simp only [matCoeff, Matrix.of_apply, Matrix.zero_apply] at hrc
          rw [hrc, mul_zero]
        rw [hinner, mul_zero]
      exact MvPolynomial.mem_support_iff.mp hα hc0
    exact (hblock_vars_deg u 0 α hα_supp).2 i
  -- Bottom-up induction over levels `ℓ ≤ u`.
  have htree : ∀ ℓ : Nat, ℓ ≤ u →
      ∃ ps : Fin ℓ → Nat, (∀ j : Fin ℓ, ps j ∈ Nat.primesLE P) ∧
        ∀ q : Nat, q < 2 ^ (u - ℓ) →
          ∃ S : Finset (Fin m →₀ Nat),
            IsBasisIsolatingWeight K (blockMat ℓ q) (ggWeight m D h ℓ ps) S := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro _
        refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun q _ => ?_⟩
        rw [hblock_zero]
        have hiso0 : IsIsolatingWeight (ggWeight m D h 0 Fin.elim0) (matSupport (layerMat q)) := by
          intro α₁ h₁ α₂ h₂ heq
          dsimp only [layerMat] at h₁ h₂
          split_ifs at h₁ h₂ with hq
          · obtain ⟨e₁, _, rfl⟩ := matSupport_evalMatPoly_single_var _ _ α₁ h₁
            obtain ⟨e₂, _, rfl⟩ := matSupport_evalMatPoly_single_var _ _ α₂ h₂
            simp only [ggWeight_zero, monomialWeight, Finsupp.single_apply, mul_one,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at heq
            rw [heq]
          · have hzero : ∀ α ∈ matSupport (1 : Matrix (Fin W) (Fin W) (MvPolynomial (Fin m) K)),
                α = 0 := fun α hα => by
              obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp hα
              by_cases hij : i = j
              · subst hij; simp only [Matrix.one_apply_eq] at hmem
                by_contra hne
                exact MvPolynomial.mem_support_iff.mp hmem
                  (by simp [MvPolynomial.coeff_one, Ne.symm hne])
              · simp [Matrix.one_apply_ne hij] at hmem
            rw [hzero α₁ h₁, hzero α₂ h₂]
        obtain ⟨S, _, hS_supp, hS_indep, hS_iso, hS_not⟩ :=
          exists_greedy_basis_on_isolated (layerMat q) (ggWeight m D h 0 Fin.elim0)
            (matSupport (layerMat q)) hiso0
        refine ⟨S, hS_supp, hS_indep, hS_iso, fun α hnotS => ?_⟩
        by_cases hαM : α ∈ matSupport (layerMat q)
        · exact hS_not α hαM hnotS
        · rw [matCoeff_eq_zero_of_notMem_matSupport _ hαM]; exact Submodule.zero_mem _
    | succ ℓ ih =>
        intro hℓu
        obtain ⟨ps, hps, hblk⟩ := ih (by omega)
        have hpow_pred : 2 ^ (u - 1 - ℓ) < m := by
          have hu_pos : 1 ≤ u := by omega
          have hm_gt1 : 1 < max m 1 := by
            by_contra hle1
            have : max m 1 = 1 := by omega
            have hu0 : u = 0 := by simp [u, ggDepth, this]
            omega
          have hlt_u : u - 1 < u := by omega
          change u - 1 < Nat.clog 2 (max m 1) at hlt_u
          have hpow_lt : 2 ^ (u - 1) < max m 1 := by
            by_contra hge
            have hle := Nat.clog_le_of_le_pow (b := 2) (Nat.le_of_not_lt hge)
            omega
          have hm_eq : max m 1 = m := by omega
          rw [hm_eq] at hpow_lt
          exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hpow_lt
        have hsub_idx : ∀ q : Nat, q < 2 ^ (u - (ℓ + 1)) →
            2 * q < 2 ^ (u - ℓ) ∧ 2 * q + 1 < 2 ^ (u - ℓ) := by
          intro q hq
          have hexp : u - ℓ = (u - (ℓ + 1)) + 1 := by omega
          rw [hexp, pow_succ]; omega
        let SOf : ∀ q : Nat, q < 2 ^ (u - ℓ) → Finset (Fin m →₀ Nat) :=
          fun q hq => Classical.choose (hblk q hq)
        have hSOf_spec : ∀ q (hq : q < 2 ^ (u - ℓ)),
            IsBasisIsolatingWeight K (blockMat ℓ q) (ggWeight m D h ℓ ps) (SOf q hq) :=
          fun q hq => Classical.choose_spec (hblk q hq)
        let Tq : Nat → Finset (Fin m →₀ Nat) := fun q =>
          if hq : q < 2 ^ (u - (ℓ + 1)) then
            ((SOf (2 * q) (hsub_idx q hq).1) ×ˢ (SOf (2 * q + 1) (hsub_idx q hq).2)).image
              fun ab => ab.1 + ab.2
          else ∅
        let Munion : Finset (Fin m →₀ Nat) := (Finset.range (2 ^ (u - (ℓ + 1)))).biUnion Tq
        have hM_card : Munion.card ≤ m * W ^ 4 := by
          have h1 : Munion.card ≤ ∑ q ∈ Finset.range (2 ^ (u - (ℓ + 1))), (Tq q).card :=
            Finset.card_biUnion_le
          have h2 : ∑ q ∈ Finset.range (2 ^ (u - (ℓ + 1))), (Tq q).card ≤
              ∑ _q ∈ Finset.range (2 ^ (u - (ℓ + 1))), W ^ 4 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq' : q < 2 ^ (u - (ℓ + 1)) := Finset.mem_range.mp hq
            simp only [Tq, hq', ↓reduceDIte]
            calc (((SOf (2 * q) (hsub_idx q hq').1) ×ˢ
                    (SOf (2 * q + 1) (hsub_idx q hq').2)).image fun ab => ab.1 + ab.2).card
                ≤ ((SOf (2 * q) (hsub_idx q hq').1) ×ˢ
                    (SOf (2 * q + 1) (hsub_idx q hq').2)).card := Finset.card_image_le
              _ = (SOf (2 * q) (hsub_idx q hq').1).card *
                    (SOf (2 * q + 1) (hsub_idx q hq').2).card := Finset.card_product _ _
              _ ≤ W ^ 2 * W ^ 2 :=
                  Nat.mul_le_mul (hSOf_spec (2 * q) (hsub_idx q hq').1).card_le
                    (hSOf_spec (2 * q + 1) (hsub_idx q hq').2).card_le
              _ = W ^ 4 := by ring
          have h3 : (∑ _q ∈ Finset.range (2 ^ (u - (ℓ + 1))), W ^ 4) =
              2 ^ (u - (ℓ + 1)) * W ^ 4 := by simp
          have h4 : 2 ^ (u - (ℓ + 1)) ≤ m := by
            have : u - (ℓ + 1) = u - 1 - ℓ := by omega
            rw [this]; exact le_of_lt hpow_pred
          exact le_trans (le_trans h1 (h3 ▸ h2)) (Nat.mul_le_mul_right _ h4)
        have hM_deg : ∀ γ ∈ Munion, ∀ i : Fin m, γ i ≤ D := by
          intro γ hγ
          obtain ⟨q, hq, hγq⟩ := Finset.mem_biUnion.mp hγ
          have hq' : q < 2 ^ (u - (ℓ + 1)) := Finset.mem_range.mp hq
          simp only [Tq, hq', ↓reduceDIte] at hγq
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hγq
          have ha := hblock_vars_deg ℓ (2 * q) a
            ((hSOf_spec (2 * q) (hsub_idx q hq').1).1 (Finset.mem_product.mp hab).1)
          have hb := hblock_vars_deg ℓ (2 * q + 1) b
            ((hSOf_spec (2 * q + 1) (hsub_idx q hq').2).1 (Finset.mem_product.mp hab).2)
          have hdisj := hblock_disj ℓ q
          intro v
          simp only [Finsupp.coe_add, Pi.add_apply]
          by_cases hv1 : v ∈ blockVars ℓ (2 * q)
          · have hv2 : v ∉ blockVars ℓ (2 * q + 1) := Finset.disjoint_left.mp hdisj hv1
            have h0 : b v = 0 := by by_contra hc; exact hv2 (hb.1 v hc)
            have := ha.2 v; omega
          · have h0 : a v = 0 := by by_contra hc; exact hv1 (ha.1 v hc)
            have := hb.2 v; omega
        obtain ⟨p_new, hp_mem, _, _, hp_iso⟩ := ks01_prime_mod_isolation hM_card hM_deg
        refine ⟨Fin.snoc ps p_new, fun j => ?_, fun q hq => ?_⟩
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Fin.snoc_last]; exact hp_mem
          · rw [Fin.snoc_castSucc]; exact hps j'
        · rw [hblock_succ]
          have hsub_M : ((SOf (2 * q) (hsub_idx q hq).1) ×ˢ
              (SOf (2 * q + 1) (hsub_idx q hq).2)).image (fun ab => ab.1 + ab.2) ⊆ Munion := by
            intro γ hγ
            refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, ?_⟩
            simp only [Tq, hq, ↓reduceDIte]; exact hγ
          exact gg20_binary_merge_basis_isolating hp_mem ps (hblock_disj ℓ q)
            (hblock_vars_deg ℓ (2 * q)) (hblock_vars_deg ℓ (2 * q + 1))
            (hSOf_spec (2 * q) (hsub_idx q hq).1) (hSOf_spec (2 * q + 1) (hsub_idx q hq).2)
            (fun γ₁ h₁ γ₂ h₂ => hp_iso γ₁ (hsub_M h₁) γ₂ (hsub_M h₂))
  obtain ⟨ps, hps, htop⟩ := htree u (le_refl u)
  obtain ⟨S, hbi⟩ := htop 0 (by simp)
  rw [hblock_top] at hbi
  exact ⟨hindiv_B, ps, S, hps, hbi⟩

/-- Explicit order-oblivious GG '20 + KS01 ROABP hitting set over `[Field F]`:
evaluates every uniform-radix weight vector `ggWeight m D h u ps` (`ps ∈ (Nat.primesLE P)^u`)
at every point `a ∈ EvalPts`. -/
def ggRoabpHittingSet {F : Type} [Field F] [DecidableEq F]
    (m W D : Nat) (EvalPts : Finset F) : Finset (Fin m → F) :=
  let P := ggPrimeBound m W D
  let u := ggDepth m
  let h := ggRadix m D P
  let primeTuples : Finset (Fin u → Nat) := Fintype.piFinset fun _ => Nat.primesLE P
  (primeTuples ×ˢ EvalPts).image fun pa i => pa.2 ^ ggWeight m D h u pa.1 i

/-- Explicit quasipolynomial cardinality bound for `ggRoabpHittingSet`:
`|H| ≤ |primesLE (ggPrimeBound m W D)| ^ (ggDepth m) * |EvalPts|`. -/
theorem card_ggRoabpHittingSet_le {F : Type} [Field F] [DecidableEq F]
    (m W D : Nat) (EvalPts : Finset F) :
    (ggRoabpHittingSet m W D EvalPts).card ≤
      (Nat.primesLE (ggPrimeBound m W D)).card ^ ggDepth m * EvalPts.card := by
  unfold ggRoabpHittingSet
  calc ((Fintype.piFinset (fun _ : Fin (ggDepth m) => Nat.primesLE (ggPrimeBound m W D)) ×ˢ
          EvalPts).image _).card
      ≤ (Fintype.piFinset (fun _ : Fin (ggDepth m) => Nat.primesLE (ggPrimeBound m W D)) ×ˢ
          EvalPts).card := Finset.card_image_le
    _ = (Fintype.piFinset (fun _ : Fin (ggDepth m) => Nat.primesLE (ggPrimeBound m W D))).card *
          EvalPts.card := Finset.card_product _ _
    _ = (Nat.primesLE (ggPrimeBound m W D)).card ^ ggDepth m * EvalPts.card := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Explicit membership constructor for `ggRoabpHittingSet`. -/
theorem mem_ggRoabpHittingSet {F : Type} [Field F] [DecidableEq F]
    {m W D : Nat} {EvalPts : Finset F}
    {ps : Fin (ggDepth m) → Nat} (hps : ∀ j, ps j ∈ Nat.primesLE (ggPrimeBound m W D))
    {r : F} (hr : r ∈ EvalPts) :
    (fun i => r ^ ggWeight m D (ggRadix m D (ggPrimeBound m W D)) (ggDepth m) ps i) ∈
      ggRoabpHittingSet m W D EvalPts := by
  unfold ggRoabpHittingSet
  refine Finset.mem_image.mpr ⟨(ps, r), Finset.mem_product.mpr ⟨?_, hr⟩, rfl⟩
  exact Fintype.mem_piFinset.mpr hps

/-- **Explicit Order-Oblivious ROABP Hitting Set Theorem (`gg20_roabp_hitting_set_spec`):**
Over every field `[Field F]` of arbitrary characteristic, for any finite evaluation set
`EvalPts : Finset F` with `ggMaxDeg m W D < EvalPts.card`, `ggRoabpHittingSet m W D EvalPts`
hits every nonzero `B : ROABP F m W` of `B.maxLayerLen ≤ D + 1` in ANY variable ordering
`B.order`. -/
theorem gg20_roabp_hitting_set_spec {F : Type} [Field F] [DecidableEq F]
    {m W D : Nat} (EvalPts : Finset F) (hEval : ggMaxDeg m W D < EvalPts.card)
    (B : ROABP F m W) (hdeg : B.maxLayerLen ≤ D + 1) (hnz : B.toMvPoly ≠ 0) :
    ∃ a ∈ ggRoabpHittingSet m W D EvalPts, MvPolynomial.eval a B.toMvPoly ≠ 0 := by
  obtain ⟨hindiv, ps, S, hps, hbi⟩ := gg20_lemma_9_roabp_basis_isolation B hdeg
  let P := ggPrimeBound m W D
  let u := ggDepth m
  let h := ggRadix m D P
  let wt := ggWeight m D h u ps
  have hsub_nz : substWeights wt B.toMvPoly ≠ 0 :=
    gg20_lemma_8_basis_isolating_nonzero hbi B.init B.final hnz
  have hPh : P ≤ h := by
    change P ≤ max m 1 * max D 1 * P + 1
    have h1 : 1 ≤ max m 1 * max D 1 := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hwt_le : ∀ i : Fin m, wt i ≤ 2 * h ^ u := fun i =>
    le_of_lt (ggWeight_lt_two_mul_pow hPh ps hps i)
  have hdeg_le : (substWeights wt B.toMvPoly).natDegree ≤ ggMaxDeg m W D :=
    natDegree_substWeights_le_indivDeg hindiv hwt_le
  have hroots_lt : (EvalPts.filter fun r => (substWeights wt B.toMvPoly).eval r = 0).card <
      EvalPts.card :=
    lt_of_le_of_lt (card_filter_poly_eval_zero_le _ hsub_nz EvalPts) (lt_of_le_of_lt hdeg_le hEval)
  have hex_r : ∃ r ∈ EvalPts, (substWeights wt B.toMvPoly).eval r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfilt : EvalPts.filter (fun r => (substWeights wt B.toMvPoly).eval r = 0) = EvalPts :=
      Finset.filter_true_of_mem hall
    rw [hfilt] at hroots_lt
    exact lt_irrefl _ hroots_lt
  obtain ⟨r, hr_mem, hr_nz⟩ := hex_r
  exact ⟨fun i => r ^ wt i, mem_ggRoabpHittingSet hps hr_mem, by rwa [← eval_substWeights]⟩

/-- **Symbolic-Extension Pullback Hitting Set Lemma (`gg20_roabp_hitting_set_pullback`):**
Given a nonzero polynomial `g : MvPolynomial (Fin n) F`, a variable block `X ⊆ Fin n` (`m = X.card`)
with bijection `xEmb : Fin m ≃ X`, and an `ROABP K m W` over `K := FractionRing (MvPolynomial (Fin n) F)`
computing the `X`-projected image of `g` (`R.maxLayerLen ≤ D + 1`), there exists a block assignment
`a ∈ ggRoabpHittingSet m W D EvalPts` whose partial evaluation `partialEval X (push a) g` remains
nonzero in `MvPolynomial (Fin n) F`, for any `EvalPts : Finset F` with `ggMaxDeg m W D < EvalPts.card`. -/
theorem gg20_roabp_hitting_set_pullback {F : Type} [Field F] [DecidableEq F]
    {n W D : Nat} (X : Finset (Fin n)) (xEmb : Fin X.card ≃ X)
    (g : MvPolynomial (Fin n) F) (hg : g ≠ 0)
    (R : ROABP (FractionRing (MvPolynomial (Fin n) F)) X.card W)
    (hdeg : R.maxLayerLen ≤ D + 1)
    (hR_eq : R.toMvPoly = MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp ((algebraMap (MvPolynomial (Fin n) F)
        (FractionRing (MvPolynomial (Fin n) F))).comp MvPolynomial.C))
      (fun v => if hv : v ∈ X then MvPolynomial.X (xEmb.symm ⟨v, hv⟩)
        else MvPolynomial.C (algebraMap (MvPolynomial (Fin n) F)
          (FractionRing (MvPolynomial (Fin n) F)) (MvPolynomial.X v))) g)
    (EvalPts : Finset F) (hEval : ggMaxDeg X.card W D < EvalPts.card) :
    ∃ a ∈ ggRoabpHittingSet X.card W D EvalPts,
      partialEval X (fun v => if hv : v ∈ X then a (xEmb.symm ⟨v, hv⟩) else 0) g ≠ 0 := by
  classical
  let K := FractionRing (MvPolynomial (Fin n) F)
  let ιK : MvPolynomial (Fin n) F →+* K := algebraMap (MvPolynomial (Fin n) F) K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (MvPolynomial (Fin n) F) K
  -- Step 1: `R.toMvPoly ≠ 0` because evaluating `y_i ↦ ιK (X (xEmb i))` recovers `ιK g ≠ 0`.
  have hR_nz : R.toMvPoly ≠ 0 := by
    intro hR0
    have hev : MvPolynomial.eval (fun i : Fin X.card => ιK (MvPolynomial.X (xEmb i).val)) R.toMvPoly =
        ιK g := by
      rw [hR_eq]
      change (MvPolynomial.eval (fun i : Fin X.card => ιK (MvPolynomial.X (xEmb i).val))).comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C)) _) g = ιK g
      have hcomp : (MvPolynomial.eval (fun i : Fin X.card => ιK (MvPolynomial.X (xEmb i).val))).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
            (fun v => if hv : v ∈ X then MvPolynomial.X (xEmb.symm ⟨v, hv⟩)
              else MvPolynomial.C (ιK (MvPolynomial.X v)))) = ιK := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; by_cases hv : v ∈ X <;> simp [hv]
      exact congrFun (congrArg DFunLike.coe hcomp) g
    rw [hR0, map_zero] at hev
    exact hg (hιK_inj (hev.symm.trans (map_zero ιK).symm))
  -- Step 2: Apply GG '20 Lemmas 9 & 8 over `K`.
  obtain ⟨hindiv, ps, S, hps, hbi⟩ := gg20_lemma_9_roabp_basis_isolation R hdeg
  let P := ggPrimeBound X.card W D
  let u := ggDepth X.card
  let h := ggRadix X.card D P
  let wt := ggWeight X.card D h u ps
  have hsubK_nz : substWeights wt R.toMvPoly ≠ 0 :=
    gg20_lemma_8_basis_isolating_nonzero hbi R.init R.final hR_nz
  have hPh : P ≤ h := by
    change P ≤ max X.card 1 * max D 1 * P + 1
    have h1 : 1 ≤ max X.card 1 * max D 1 := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hdegK_le : (substWeights wt R.toMvPoly).natDegree ≤ ggMaxDeg X.card W D :=
    natDegree_substWeights_le_indivDeg hindiv fun i =>
      le_of_lt (ggWeight_lt_two_mul_pow hPh ps hps i)
  -- Step 3: Pull back to a univariate polynomial `q ∈ (MvPolynomial (Fin n) F)[T]`.
  let q : Polynomial (MvPolynomial (Fin n) F) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun v => if hv : v ∈ X then Polynomial.X ^ wt (xEmb.symm ⟨v, hv⟩)
        else Polynomial.C (MvPolynomial.X v)) g
  have hq_map : q.map ιK = substWeights wt R.toMvPoly := by
    rw [hR_eq]
    change (Polynomial.mapRingHom ιK).comp (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) _) g =
      (substWeightsHom wt).comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C)) _) g
    have hcomp : (Polynomial.mapRingHom ιK).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (fun v => if hv : v ∈ X then Polynomial.X ^ wt (xEmb.symm ⟨v, hv⟩)
            else Polynomial.C (MvPolynomial.X v))) =
        (substWeightsHom wt).comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
          (fun v => if hv : v ∈ X then MvPolynomial.X (xEmb.symm ⟨v, hv⟩)
            else MvPolynomial.C (ιK (MvPolynomial.X v)))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substWeightsHom]
      · intro v; by_cases hv : v ∈ X <;> simp [hv, substWeightsHom]
    exact congrFun (congrArg DFunLike.coe hcomp) g
  have hq_nz : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hq_map; exact hsubK_nz hq_map.symm
  have hq_deg : q.natDegree ≤ ggMaxDeg X.card W D := by
    rw [← Polynomial.natDegree_map_eq_of_injective hιK_inj, hq_map]
    exact hdegK_le
  -- Step 4: Count roots of `q` in `EvalPts.image MvPolynomial.C` inside the domain `MvPolynomial (Fin n) F`.
  let Cpts : Finset (MvPolynomial (Fin n) F) := EvalPts.image MvPolynomial.C
  have hCpts_card : Cpts.card = EvalPts.card :=
    Finset.card_image_of_injective EvalPts (MvPolynomial.C_injective (Fin n) F)
  have hroots_lt : (Cpts.filter fun c => q.eval c = 0).card < Cpts.card :=
    lt_of_le_of_lt (card_filter_poly_eval_zero_le q hq_nz Cpts)
      (by rw [hCpts_card]; exact lt_of_le_of_lt hq_deg hEval)
  have hex_c : ∃ c ∈ Cpts, q.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfilt : Cpts.filter (fun c => q.eval c = 0) = Cpts := Finset.filter_true_of_mem hall
    rw [hfilt] at hroots_lt
    exact lt_irrefl _ hroots_lt
  obtain ⟨c, hc_mem, hc_nz⟩ := hex_c
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.mp hc_mem
  have heval_eq : q.eval (MvPolynomial.C r) =
      partialEval X (fun v => if hv : v ∈ X then r ^ wt (xEmb.symm ⟨v, hv⟩) else 0) g := by
    change (Polynomial.evalRingHom (MvPolynomial.C r)).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) _) g = _
    unfold partialEval
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    have hcomp : (Polynomial.evalRingHom (MvPolynomial.C r)).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (fun v => if hv : v ∈ X then Polynomial.X ^ wt (xEmb.symm ⟨v, hv⟩)
            else Polynomial.C (MvPolynomial.X v))) =
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun v => if hv : v ∈ X then MvPolynomial.C (r ^ wt (xEmb.symm ⟨v, hv⟩))
            else MvPolynomial.X v) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro v; by_cases hv : v ∈ X <;> simp [hv, map_pow]
    have hpe : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v => if hv : v ∈ X then MvPolynomial.C (r ^ wt (xEmb.symm ⟨v, hv⟩))
          else MvPolynomial.X v) g =
        MvPolynomial.eval₂ MvPolynomial.C
          (fun v => if v ∈ X then MvPolynomial.C (if hv : v ∈ X then r ^ wt (xEmb.symm ⟨v, hv⟩) else 0)
            else MvPolynomial.X v) g := by
      rw [MvPolynomial.coe_eval₂Hom]
      congr 1; funext v; by_cases hv : v ∈ X <;> simp [hv]
    rw [← hpe]
    exact congrFun (congrArg DFunLike.coe hcomp) g
  exact ⟨fun i => r ^ wt i, mem_ggRoabpHittingSet hps hr_mem, by rwa [← heval_eq]⟩

/-- **AFSSV '16 Corollary 5.1 (`afssv16_corollary_5_1`, Black-Box `k`-Pass OABP PIT):**
Over every field `[Field F]` of arbitrary characteristic, for any `EvalPts : Finset F` with
`ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card`, the explicit order-oblivious hitting set
`ggRoabpHittingSet n (w ^ (2 * k)) (k * d) EvalPts` has quasipolynomial cardinality
`≤ |primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))| ^ (ggDepth n) * |EvalPts|` and hits every
nonzero `k`-pass OABP `B : ReadKOABP F n L w` (`IsKPass B.readSeq k σ` for ANY unknown order `σ`,
layer length `≤ d + 1`). -/
theorem afssv16_corollary_5_1 {F : Type} [Field F] [DecidableEq F]
    {n L w k d : Nat} (EvalPts : Finset F)
    (hEval : ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card) :
    let H := ggRoabpHittingSet n (w ^ (2 * k)) (k * d) EvalPts
    H.card ≤ (Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n * EvalPts.card ∧
    ∀ (B : ReadKOABP F n L w) (σ : VarOrder n),
      IsKPass B.readSeq k σ →
      (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
      B.toMvPoly ≠ 0 →
      ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0 := by
  intro H
  refine ⟨card_ggRoabpHittingSet_le n (w ^ (2 * k)) (k * d) EvalPts,
    fun B σ hkpass hdeg hnz => ?_⟩
  obtain ⟨_, _, R, _, hR_poly, hR_len⟩ := afssv16_lemma_2_6 B σ hkpass hdeg
  obtain ⟨a, ha_mem, ha_nz⟩ := gg20_roabp_hitting_set_spec EvalPts hEval R hR_len (hR_poly.symm ▸ hnz)
  exact ⟨a, ha_mem, hR_poly ▸ ha_nz⟩

end GG20BasisIsolationAndROABPPIT

/-! ## Section 5: Rational Bernoulli Lemma 5.16 & Algorithm 1 Read-`k` PIT (`Thm 5.15`) -/

section Algorithm1AndReadKPIT

-- Helper: elementary Bernoulli inequality `1 + m * a ≤ (1 + a) ^ m` for `0 ≤ a` over any ordered ring.
private theorem bernoulli_one_add_le {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : Nat) {a : K} (ha : 0 ≤ a) : 1 + (m : K) * a ≤ (1 + a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have hm : (0 : K) ≤ (m : K) := Nat.cast_nonneg m
      have hmul : (1 + (m : K) * a) * (1 + a) ≤ (1 + a) ^ m * (1 + a) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hsq : 0 ≤ (m : K) * (a * a) := mul_nonneg hm (mul_nonneg ha ha)
      have hring : (1 + (m : K) * a) * (1 + a) =
          1 + ((m : K) + 1) * a + (m : K) * (a * a) := by ring
      linarith

/-- **Zero-Calculus Bernoulli Kernel for AFSSV '16 Lemma 5.16 (`afssv16_lemma_5_16_bernoulli`):**
Over every strictly ordered field `K` (in particular both `ℚ` and `ℝ`), for every `q ≥ 1` and
`0 ≤ t ≤ 1`, `(1 - t) ^ (q - 1) ≤ (1 - (1 - 1 / q) * t) ^ q`. Proved purely algebraically from
Bernoulli's inequality with zero calculus. -/
theorem afssv16_lemma_5_16_bernoulli {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : Nat} (hq : 1 ≤ q) {t : K} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ (q - 1) ≤ (1 - (1 - 1 / (q : K)) * t) ^ q := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · have hq_pos : (0 : K) < (q : K) := by exact_mod_cast (by omega : 0 < q)
    have hsimp : (1 : K) - (1 - 1 / (q : K)) * 1 = 1 / (q : K) := by ring
    rw [hsimp, sub_self]
    cases q with
    | zero => omega
    | succ q' =>
        cases q' with
        | zero => simp
        | succ q'' =>
            rw [Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero _)]
            positivity
  · have hs_pos : (0 : K) < 1 - t := sub_pos.mpr ht_lt
    have hs_ne : (1 - t) ≠ 0 := ne_of_gt hs_pos
    have hq_pos : (0 : K) < (q : K) := by exact_mod_cast (by omega : 0 < q)
    have hq_ne : (q : K) ≠ 0 := ne_of_gt hq_pos
    let a : K := t / ((q : K) * (1 - t))
    have ha_nonneg : 0 ≤ a := div_nonneg ht0 (mul_nonneg (le_of_lt hq_pos) (le_of_lt hs_pos))
    have hbern : 1 + (q : K) * a ≤ (1 + a) ^ q := bernoulli_one_add_le q ha_nonneg
    have hqa : (q : K) * a = t / (1 - t) := by
      dsimp only [a]
      rw [mul_div_assoc', mul_div_mul_left t (1 - t) hq_ne]
    have hlhs : 1 + (q : K) * a = 1 / (1 - t) := by
      rw [hqa, one_add_div hs_ne]; ring
    have hsa : (1 - t) * a = t / (q : K) := by
      dsimp only [a]
      rw [mul_div_assoc', mul_comm (q : K) (1 - t), mul_div_mul_left t (q : K) hs_ne]
    have hrhs_base : (1 - t) * (1 + a) = 1 - (1 - 1 / (q : K)) * t := by
      rw [mul_add, mul_one, hsa]; ring
    have hsq_pos : 0 < (1 - t) ^ q := pow_pos hs_pos q
    have hmul : (1 - t) ^ q * (1 / (1 - t)) ≤ (1 - t) ^ q * (1 + a) ^ q :=
      mul_le_mul_of_nonneg_left (hlhs ▸ hbern) (le_of_lt hsq_pos)
    have hpow_l : (1 - t) ^ q * (1 / (1 - t)) = (1 - t) ^ (q - 1) := by
      have hq_eq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq_eq, pow_succ]
      rw [mul_one_div, mul_div_cancel_right₀ _ hs_ne]
    rw [hpow_l, ← mul_pow, hrhs_base] at hmul
    exact hmul

/-- Exact rational (`ℚ`) specialization of `afssv16_lemma_5_16_bernoulli`. -/
theorem afssv16_lemma_5_16_bernoulli_rat {q : Nat} (hq : 1 ≤ q) {t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ (q - 1) ≤ (1 - (1 - 1 / (q : ℚ)) * t) ^ q :=
  afssv16_lemma_5_16_bernoulli hq ht0 ht1

/-- **AFSSV '16 Lemma 5.16 (`afssv16_lemma_5_16`, Zero-Calculus Potential Drop):**
For every integer `q ≥ 2` and reals `r ≥ 1`, `x ≥ 1`, setting `p = 1 / q`,
`x ^ (1 - p) - (x - x ^ p / r) ^ (1 - p) ≥ (1 - p) / r`. -/
theorem afssv16_lemma_5_16 {q : Nat} (hq : 2 ≤ q) {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) :
    (1 - 1 / (q : ℝ)) / r ≤
      x ^ (1 - 1 / (q : ℝ)) - (x - x ^ (1 / (q : ℝ)) / r) ^ (1 - 1 / (q : ℝ)) := by
  let p : ℝ := 1 / (q : ℝ)
  let e : ℝ := 1 - p
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp [p]; exact one_div_le_one_div_of_le (by norm_num) hq_ge2
  have he_pos : 0 < e := by dsimp [e]; linarith
  have he_le1 : e ≤ 1 := by dsimp [e]; linarith
  have hx_pos : 0 < x := by linarith
  have hr_pos : 0 < r := by linarith
  have hxe_ge1 : 1 ≤ x ^ e := Real.one_le_rpow hx (le_of_lt he_pos)
  have hxe_pos : 0 < x ^ e := by linarith
  let t : ℝ := 1 / (r * x ^ e)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hxt : x * t = x ^ p / r := by
    have hsub : x / x ^ e = x ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]
      congr 1; dsimp [e]; ring
    dsimp [t]
    rw [← hsub]
    ring
  have hsub_eq : x - x ^ p / r = x * (1 - t) := by rw [← hxt]; ring
  have hpow_le : (1 - t) ^ e ≤ 1 - e * t := by
    have h1 : 0 ≤ (1 - t) ^ e := Real.rpow_nonneg (by linarith) e
    have h2 : 0 ≤ 1 - e * t := by nlinarith
    have hq_ne : q ≠ 0 := by omega
    rw [← pow_le_pow_iff_left₀ h1 h2 hq_ne]
    have hlhs : ((1 - t) ^ e) ^ q = (1 - t) ^ (q - 1) := by
      rw [← Real.rpow_natCast ((1 - t) ^ e) q, ← Real.rpow_mul (by linarith)]
      have heq : e * (q : ℝ) = ((q - 1 : Nat) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        dsimp [e, p]
        rw [sub_mul, one_mul, one_div_mul_cancel (ne_of_gt hq_pos)]
      rw [heq, Real.rpow_natCast]
    rw [hlhs]
    exact afssv16_lemma_5_16_bernoulli (by omega : 1 ≤ q) ht0 ht1
  have hmul : (x - x ^ p / r) ^ e ≤ x ^ e * (1 - e * t) := by
    rw [hsub_eq, Real.mul_rpow (le_of_lt hx_pos) (by linarith)]
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hxe_pos)
  have hxe_t : x ^ e * t = 1 / r := by
    dsimp [t]
    rw [mul_one_div, mul_comm r (x ^ e), div_mul_eq_div_div, div_self (ne_of_gt hxe_pos)]
  have hsimp : x ^ e * (1 - e * t) = x ^ e - e / r := by
    calc x ^ e * (1 - e * t) = x ^ e - e * (x ^ e * t) := by ring
      _ = x ^ e - e * (1 / r) := by rw [hxe_t]
      _ = x ^ e - e / r := by ring
  linarith

/-- **AFSSV '16 Algorithm 1 Partition (`afssv16_algorithm1_partition`):**
Given any exact read-`k` variable schedule `readSeq : Fin L → Fin n` (`1 ≤ k`), letting
`occ := occurOfReadSeq readSeq hExact` and `ord v := occ v ⟨0, hk⟩`, Algorithm 1 partitions
`Finset.univ` into pairwise-disjoint nonempty blocks `Ys : List (Finset (Fin n))`, each
per-read-monotone (w.r.t. `ord`) and `k`-regularly-interleaving, with block count
`(Ys.length : ℝ) ≤ 2 * 3 ^ (k * (k - 1) / 2) * n ^ (1 - 1 / 2 ^ (k - 1))`. -/
theorem afssv16_algorithm1_partition {n L k : Nat} (hk : 1 ≤ k)
    (readSeq : Fin L → Fin n) (hExact : IsExactReadK readSeq k) :
    let occ := occurOfReadSeq readSeq hExact
    let ord : Fin n → Nat := fun v => occ v ⟨0, hk⟩
    ∃ Ys : List (Finset (Fin n)),
      Ys.Pairwise Disjoint ∧
      (∀ v : Fin n, ∃ Y ∈ Ys, v ∈ Y) ∧
      (∀ Y ∈ Ys, Y.Nonempty ∧ IsPerReadMonotone occ Y ord ∧ IsKRegularlyInterleaving occ Y) ∧
      (Ys.length : ℝ) ≤
        2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) := by
  classical
  intro occ ord
  have hval : IsValidOccurMap occ := (occurOfReadSeq_spec readSeq hExact).1
  let q : Nat := 2 ^ (k - 1)
  let r : Nat := 3 ^ (k * (k - 1) / 2)
  have hpart : ∀ (m : Nat) (X : Finset (Fin n)), X.card ≤ m →
      ∃ Ys : List (Finset (Fin n)),
        Ys.Pairwise Disjoint ∧
        (∀ Y ∈ Ys, Y ⊆ X ∧ Y.Nonempty ∧ IsPerReadMonotone occ Y ord ∧
          IsKRegularlyInterleaving occ Y) ∧
        (∀ v ∈ X, ∃ Y ∈ Ys, v ∈ Y) ∧
        (Ys.length : ℝ) ≤ 2 * (r : ℝ) * (X.card : ℝ) ^ (1 - 1 / (q : ℝ)) := by
    intro m
    induction m with
    | zero =>
        intro X hcard
        have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hX
        exact ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), (fun _ h => by simp at h),
          by simp only [List.length_nil, Nat.cast_zero]; positivity⟩
    | succ m ih =>
        intro X hcard
        by_cases hX0 : X = ∅
        · subst hX0
          exact ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), (fun _ h => by simp at h),
            by simp only [List.length_nil, Nat.cast_zero]; positivity⟩
        have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
        have hXpos : 1 ≤ X.card := Finset.one_le_card.mpr hXne
        by_cases hk1 : k = 1
        · subst hk1
          have hord_inj : Set.InjOn ord (X : Set (Fin n)) := fun u _ v _ heq =>
            (hval.2 u v ⟨0, hk⟩ ⟨0, hk⟩ heq).1
          have hmonoX : IsPerReadMonotone occ X ord :=
            ⟨hord_inj, fun c => by
              have hc : c = ⟨0, hk⟩ := Fin.ext (by have := c.isLt; omega)
              subst hc; exact Or.inl fun _ _ _ _ h => h⟩
          have hregX : IsKRegularlyInterleaving occ X := fun c₁ c₂ hlt => by
            have := c₁.isLt; have := c₂.isLt; omega
          refine ⟨X :: [], List.pairwise_singleton _ _, ?_,
            fun v hv => ⟨X, List.mem_singleton_self X, hv⟩, ?_⟩
          · intro Y hY; rw [List.mem_singleton.mp hY]; exact ⟨Finset.Subset.refl X, hXne, hmonoX, hregX⟩
          · simp only [List.length_singleton, Nat.cast_one, r, q]
            norm_num
        · have hk2 : 2 ≤ k := by omega
          have hq2 : 2 ≤ q := by
            have : 1 ≤ k - 1 := by omega
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) this
          have hr1 : 1 ≤ r := Nat.one_le_pow _ 3 (by decide)
          obtain ⟨X₁, hX₁X, hX₁_pow, _, hX₁_mono⟩ := afssv16_lemma_5_5 hk occ hval X
          obtain ⟨Y, hYX₁, hY_card, hY_mono, hY_reg⟩ := afssv16_corollary_5_10 hval hX₁_mono
          have hYX : Y ⊆ X := hYX₁.trans hX₁X
          have hX₁_pos : 1 ≤ X₁.card := by
            by_contra h0
            have hX₁0 : X₁.card = 0 := by omega
            rw [hX₁0, zero_pow (by omega : 2 ^ (k - 1) ≠ 0)] at hX₁_pow
            omega
          have hY_pos : 1 ≤ Y.card := by
            by_contra h0
            have hY0 : Y.card = 0 := by omega
            rw [hY0, mul_zero] at hY_card
            omega
          have hY_ne : Y.Nonempty := Finset.card_pos.mp hY_pos
          have hrem_card : (X \ Y).card = X.card - Y.card := Finset.card_sdiff_of_subset hYX
          have hrem_le : (X \ Y).card ≤ m := by omega
          obtain ⟨Ys', hpw', hprops', hcov', hlen'⟩ := ih (X \ Y) hrem_le
          refine ⟨Y :: Ys', ?_, ?_, ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨fun Z hZ => ?_, hpw'⟩
            exact Finset.disjoint_left.mpr fun v hvY hvZ =>
              (Finset.mem_sdiff.mp ((hprops' Z hZ).1 hvZ)).2 hvY
          · intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ'
            · exact ⟨hYX, hY_ne, hY_mono, hY_reg⟩
            · have hp := hprops' Z hZ'
              exact ⟨hp.1.trans Finset.sdiff_subset, hp.2.1, hp.2.2.1, hp.2.2.2⟩
          · intro v hvX
            by_cases hvY : v ∈ Y
            · exact ⟨Y, List.mem_cons_self, hvY⟩
            · obtain ⟨Z, hZ, hvZ⟩ := hcov' v (Finset.mem_sdiff.mpr ⟨hvX, hvY⟩)
              exact ⟨Z, List.mem_cons_of_mem Y hZ, hvZ⟩
          · -- Potential-drop step via Lemma 5.16.
            let xR : ℝ := (X.card : ℝ)
            let rR : ℝ := (r : ℝ)
            let p : ℝ := 1 / (q : ℝ)
            let e : ℝ := 1 - p
            have hxR1 : 1 ≤ xR := Nat.one_le_cast.mpr hXpos
            have hrR1 : 1 ≤ rR := Nat.one_le_cast.mpr hr1
            have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
            have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            have hp_nonneg : 0 ≤ p := by dsimp only [p]; positivity
            have he_ge_half : (1 / 2 : ℝ) ≤ e := by
              have : p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqR_ge2
              dsimp [e]; linarith
            have he_nonneg : 0 ≤ e := by linarith
            have hY_lb : xR ^ p / rR ≤ (Y.card : ℝ) := by
              have hX_le_pow : xR ≤ (X₁.card : ℝ) ^ q := by
                dsimp only [xR, q]; exact_mod_cast hX₁_pow
              have hroot : xR ^ p ≤ (X₁.card : ℝ) := by
                have h1 := Real.rpow_le_rpow (by linarith) hX_le_pow hp_nonneg
                have h2 : ((X₁.card : ℝ) ^ q) ^ p = (X₁.card : ℝ) := by
                  rw [← Real.rpow_natCast (X₁.card : ℝ) q, ← Real.rpow_mul (Nat.cast_nonneg _)]
                  have hqp : (q : ℝ) * p = 1 := mul_one_div_cancel (ne_of_gt hqR_pos)
                  rw [hqp, Real.rpow_one]
                rwa [h2] at h1
              have hX₁_le_rY : (X₁.card : ℝ) ≤ rR * (Y.card : ℝ) := by
                dsimp only [rR, r]; exact_mod_cast hY_card
              exact (div_le_iff₀ (by linarith)).mpr (by rw [mul_comm]; exact le_trans hroot hX₁_le_rY)
            have hrem_R : ((X \ Y).card : ℝ) ≤ xR - xR ^ p / rR := by
              have hYleX : Y.card ≤ X.card := Finset.card_le_card hYX
              rw [hrem_card, Nat.cast_sub hYleX]
              dsimp [xR]; linarith
            have hrem_pow : ((X \ Y).card : ℝ) ^ e ≤ (xR - xR ^ p / rR) ^ e :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hrem_R he_nonneg
            have hdrop := afssv16_lemma_5_16 hq2 hrR1 hxR1
            have hstep : 1 + 2 * rR * ((X \ Y).card : ℝ) ^ e ≤ 2 * rR * xR ^ e := by
              have h1 : e / rR ≤ xR ^ e - ((X \ Y).card : ℝ) ^ e := by linarith
              have h2 : (1 / 2 : ℝ) / rR ≤ e / rR := div_le_div_of_nonneg_right he_ge_half (by linarith)
              have h3 : (1 / 2 : ℝ) ≤ rR * (xR ^ e - ((X \ Y).card : ℝ) ^ e) := by
                have := (div_le_iff₀ (by linarith : 0 < rR)).mp (le_trans h2 h1)
                linarith
              linarith
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
  obtain ⟨Ys, hpw, hprops, hcov, hlen⟩ := hpart n Finset.univ (by simp)
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcardU] at hlen
  have hlen' : (Ys.length : ℝ) ≤
      2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) := by
    simpa only [r, q, Nat.cast_pow, Nat.cast_ofNat] using hlen
  exact ⟨Ys, hpw, fun v => hcov v (Finset.mem_univ v),
    fun Y hY => (hprops Y hY).2, hlen'⟩

-- Helper: canonical sorted equivalence `Fin X.card ≃ X` from an injective key `ord : Fin n → Nat`.
private noncomputable def ordEquivOfInj {n : Nat} (X : Finset (Fin n)) (ord : Fin n → Nat)
    (hord : Set.InjOn ord (X : Set (Fin n))) : Fin X.card ≃ X :=
  let ordImg : Finset Nat := X.image ord
  let hcard : ordImg.card = X.card := Finset.card_image_of_injOn hord
  let emb : Fin X.card ↪o Nat := ordImg.orderEmbOfFin hcard
  let hex : ∀ j : Fin X.card, ∃ v ∈ X, ord v = emb j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem ordImg hcard j)
  let fn : Fin X.card → X := fun j => ⟨Classical.choose (hex j), (Classical.choose_spec (hex j)).1⟩
  Equiv.ofBijective fn
    ((Fintype.bijective_iff_injective_and_card fn).mpr
      ⟨fun j₁ j₂ h => emb.injective
        ((Classical.choose_spec (hex j₁)).2.symm.trans
          ((congrArg (fun z : X => ord z.val) h).trans (Classical.choose_spec (hex j₂)).2)),
       by simp⟩)

-- Helper: uniqueness of strictly `ord`-increasing bijections `Fin X.card ≃ X`.
private theorem ordEquiv_eq_of_strictMono {n : Nat} (X : Finset (Fin n)) (ord : Fin n → Nat)
    (hord : Set.InjOn ord (X : Set (Fin n))) (e₁ e₂ : Fin X.card ≃ X)
    (h₁ : ∀ j₁ j₂ : Fin X.card, j₁ < j₂ → ord (e₁ j₁).val < ord (e₁ j₂).val)
    (h₂ : ∀ j₁ j₂ : Fin X.card, j₁ < j₂ → ord (e₂ j₁).val < ord (e₂ j₂).val) :
    e₁ = e₂ := by
  classical
  let ordImg : Finset Nat := X.image ord
  have hcard : ordImg.card = X.card := Finset.card_image_of_injOn hord
  have heq_emb : ∀ e : Fin X.card ≃ X,
      (∀ j₁ j₂ : Fin X.card, j₁ < j₂ → ord (e j₁).val < ord (e j₂).val) →
      (fun j => ord (e j).val) = (ordImg.orderEmbOfFin hcard : Fin X.card → Nat) := fun e he =>
    Finset.orderEmbOfFin_unique hcard (fun j => Finset.mem_image_of_mem ord (e j).2) he
  have h12 := (heq_emb e₁ h₁).trans (heq_emb e₂ h₂).symm
  ext j
  exact congrArg Fin.val (hord (e₁ j).2 (e₂ j).2 (congrFun h12 j))

-- Helper: `ordEquivOfInj` is strictly increasing in `ord`.
private theorem ordEquivOfInj_strictMono {n : Nat} (X : Finset (Fin n)) (ord : Fin n → Nat)
    (hord : Set.InjOn ord (X : Set (Fin n))) :
    ∀ j₁ j₂ : Fin X.card, j₁ < j₂ →
      ord (ordEquivOfInj X ord hord j₁).val < ord (ordEquivOfInj X ord hord j₂).val := by
  intro j₁ j₂ hlt
  unfold ordEquivOfInj
  simp only [Equiv.ofBijective_apply]
  rw [(Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (X.image ord)
      (Finset.card_image_of_injOn hord) j₁))).2,
    (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (X.image ord)
      (Finset.card_image_of_injOn hord) j₂))).2]
  exact ((X.image ord).orderEmbOfFin (Finset.card_image_of_injOn hord)).strictMono hlt

-- Helper: monotonicity of `ggPrimeBound`, `ggDepth`, and `ggMaxDeg` in `m ≤ n`.
private theorem ggPrimeBound_mono {m n W D : Nat} (hmn : m ≤ n) :
    ggPrimeBound m W D ≤ ggPrimeBound n W D := by
  unfold ggPrimeBound ks01KroneckerPrimeBound primeSearchBound ks01KroneckerPrimeCount
  have hK : m * (m * W ^ 4) ^ 2 * (Nat.log 2 (D + 1) + 1) + 1 ≤
      n * (n * W ^ 4) ^ 2 * (Nat.log 2 (D + 1) + 1) + 1 := by
    have h1 : m * W ^ 4 ≤ n * W ^ 4 := Nat.mul_le_mul_right _ hmn
    have h2 : (m * W ^ 4) ^ 2 ≤ (n * W ^ 4) ^ 2 := Nat.pow_le_pow_left h1 2
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hmn h2))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK)
    (Nat.add_le_add_right (Nat.log_mono_right hK) 4)

private theorem ggDepth_mono {m n : Nat} (hmn : m ≤ n) : ggDepth m ≤ ggDepth n :=
  Nat.clog_mono_right 2 (max_le_max_right 1 hmn)

private theorem ggMaxDeg_mono {m n W D : Nat} (hmn : m ≤ n) :
    ggMaxDeg m W D ≤ ggMaxDeg n W D := by
  unfold ggMaxDeg ggRadix
  have hP := ggPrimeBound_mono (W := W) (D := D) hmn
  have hu := ggDepth_mono hmn
  have hR : max m 1 * max D 1 * ggPrimeBound m W D + 1 ≤
      max n 1 * max D 1 * ggPrimeBound n W D + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (max_le_max_right 1 hmn)) hP)
  have hpow : (max m 1 * max D 1 * ggPrimeBound m W D + 1) ^ ggDepth m ≤
      (max n 1 * max D 1 * ggPrimeBound n W D + 1) ^ ggDepth n :=
    le_trans (Nat.pow_le_pow_left hR _) (Nat.pow_le_pow_right (Nat.succ_pos _) hu)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right D hmn) (Nat.mul_le_mul_left 2 hpow)

private theorem ggBlockSize_mono {m n W D : Nat} (hmn : m ≤ n) :
    (Nat.primesLE (ggPrimeBound m W D)).card ^ ggDepth m ≤
      (Nat.primesLE (ggPrimeBound n W D)).card ^ ggDepth n := by
  have hP := ggPrimeBound_mono (W := W) (D := D) hmn
  have hsub : Nat.primesLE (ggPrimeBound m W D) ⊆ Nat.primesLE (ggPrimeBound n W D) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_mem_primesLE hp) hP, Nat.prime_of_mem_primesLE hp⟩
  have hcard := Finset.card_le_card hsub
  have hpos : 1 ≤ (Nat.primesLE (ggPrimeBound n W D)).card := by
    have hK1 : 1 ≤ ks01KroneckerPrimeCount n D (n * W ^ 4) := Nat.succ_le_succ (Nat.zero_le _)
    have hgt := card_primesLE_gt hK1
    exact le_of_lt (lt_of_le_of_lt hK1 hgt)
  exact le_trans (Nat.pow_le_pow_left hcard _) (Nat.pow_le_pow_right hpos (ggDepth_mono hmn))

-- Helper: recursive order-aware Cartesian product hitting set over a list of variable blocks.
private noncomputable def cartesianBlockHittingSet {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (ord : Fin n → Nat) (hord_all : Function.Injective ord)
    (W D : Nat) (EvalPts : Finset F) : List (Finset (Fin n)) → Finset (Fin n → F)
  | [] => {fun _ => 0}
  | Y :: rest =>
      let eY : Fin Y.card ≃ Y := ordEquivOfInj Y ord (Set.injOn_of_injective hord_all)
      (ggRoabpHittingSet Y.card W D EvalPts ×ˢ
        cartesianBlockHittingSet ord hord_all W D EvalPts rest).image
        fun pq v => if hv : v ∈ Y then pq.1 (eY.symm ⟨v, hv⟩) else pq.2 v

-- Helper: cardinality upper bound on `cartesianBlockHittingSet`.
private theorem card_cartesianBlockHittingSet_le {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (ord : Fin n → Nat) (hord_all : Function.Injective ord)
    (W D : Nat) (EvalPts : Finset F) :
    ∀ Ys : List (Finset (Fin n)),
      (cartesianBlockHittingSet ord hord_all W D EvalPts Ys).card ≤
        ((Nat.primesLE (ggPrimeBound n W D)).card ^ ggDepth n * EvalPts.card) ^ Ys.length
  | [] => by simp [cartesianBlockHittingSet]
  | Y :: rest => by
      have ih := card_cartesianBlockHittingSet_le ord hord_all W D EvalPts rest
      have hY_le_n : Y.card ≤ n := by
        calc Y.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Y
          _ = n := by simp
      have hblock : (ggRoabpHittingSet Y.card W D EvalPts).card ≤
          (Nat.primesLE (ggPrimeBound n W D)).card ^ ggDepth n * EvalPts.card :=
        le_trans (card_ggRoabpHittingSet_le Y.card W D EvalPts)
          (Nat.mul_le_mul_right _ (ggBlockSize_mono hY_le_n))
      unfold cartesianBlockHittingSet
      simp only [List.length_cons, pow_succ']
      calc ((ggRoabpHittingSet Y.card W D EvalPts ×ˢ
              cartesianBlockHittingSet ord hord_all W D EvalPts rest).image _).card
          ≤ (ggRoabpHittingSet Y.card W D EvalPts ×ˢ
              cartesianBlockHittingSet ord hord_all W D EvalPts rest).card := Finset.card_image_le
        _ = (ggRoabpHittingSet Y.card W D EvalPts).card *
              (cartesianBlockHittingSet ord hord_all W D EvalPts rest).card := Finset.card_product _ _
        _ ≤ ((Nat.primesLE (ggPrimeBound n W D)).card ^ ggDepth n * EvalPts.card) *
              ((Nat.primesLE (ggPrimeBound n W D)).card ^ ggDepth n * EvalPts.card) ^ rest.length :=
            Nat.mul_le_mul hblock ih

-- Helper: composition law `partialEval X valX (partialEval U valU f) = partialEval (U ∪ X) ... f`.
private theorem partialEval_union_disjoint {F : Type} [CommRing F] {n : Nat}
    {U X : Finset (Fin n)} (hdisj : Disjoint U X) (valU valX : Fin n → F)
    (f : MvPolynomial (Fin n) F) :
    partialEval X valX (partialEval U valU f) =
      partialEval (U ∪ X) (fun v => if v ∈ X then valX v else valU v) f := by
  classical
  unfold partialEval
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.algebraMap_eq, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    ← MvPolynomial.coe_eval₂Hom]
  have hcomp : (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v => if v ∈ X then MvPolynomial.C (valX v) else MvPolynomial.X v)).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v => if v ∈ U then MvPolynomial.C (valU v) else MvPolynomial.X v)) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v => if v ∈ U ∪ X then MvPolynomial.C (if v ∈ X then valX v else valU v)
          else MvPolynomial.X v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro v
      by_cases hvU : v ∈ U
      · have hvX : v ∉ X := Finset.disjoint_left.mp hdisj hvU
        simp [hvU, hvX]
      · by_cases hvX : v ∈ X <;> simp [hvU, hvX]
  exact congrFun (congrArg DFunLike.coe hcomp) f

-- Helper: `B.evalHom` with `U`-evaluated and `Y`-symbolic inputs equals `eval₂Hom` on `partialEval U`.
private theorem evalHom_readKOABP_eq_eval₂_partialEval {F K : Type} [CommRing F] [CommRing K]
    {n L w : Nat} (B : ReadKOABP F n L w)
    (ιK : MvPolynomial (Fin n) F →+* K) {U Y : Finset (Fin n)} (hdisj : Disjoint U Y)
    (eY : Fin Y.card ≃ Y) (valU : Fin n → F) :
    B.evalHom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
      (fun v => if hv : v ∈ Y then MvPolynomial.X (eY.symm ⟨v, hv⟩)
        else MvPolynomial.C (if v ∈ U then ιK (MvPolynomial.C (valU v))
          else ιK (MvPolynomial.X v))) =
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
      (fun v => if hv : v ∈ Y then MvPolynomial.X (eY.symm ⟨v, hv⟩)
        else MvPolynomial.C (ιK (MvPolynomial.X v)))
      (partialEval U valU B.toMvPoly) := by
  classical
  rw [← B.eval₂Hom_toMvPoly]
  unfold partialEval
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.coe_eval₂Hom]
  have hcomp : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
      (fun v => if hv : v ∈ Y then MvPolynomial.X (eY.symm ⟨v, hv⟩)
        else MvPolynomial.C (ιK (MvPolynomial.X v)))).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v => if v ∈ U then MvPolynomial.C (valU v) else MvPolynomial.X v)) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ιK.comp MvPolynomial.C))
        (fun v => if hv : v ∈ Y then MvPolynomial.X (eY.symm ⟨v, hv⟩)
          else MvPolynomial.C (if v ∈ U then ιK (MvPolynomial.C (valU v))
            else ιK (MvPolynomial.X v))) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro v
      by_cases hvU : v ∈ U
      · have hvY : v ∉ Y := Finset.disjoint_left.mp hdisj hvU
        simp [hvU, hvY]
      · by_cases hvY : v ∈ Y <;> simp [hvU, hvY]
  exact (congrFun (congrArg DFunLike.coe hcomp) B.toMvPoly).symm

-- Helper: `partialEval Finset.univ` equals `MvPolynomial.C ∘ MvPolynomial.eval`.
private theorem partialEval_univ_eq_C_eval {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) (f : MvPolynomial (Fin n) F) :
    partialEval Finset.univ a f = MvPolynomial.C (MvPolynomial.eval a f) := by
  classical
  unfold partialEval
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
  have hfn : (fun v : Fin n => if v ∈ (Finset.univ : Finset (Fin n)) then MvPolynomial.C (a v)
      else MvPolynomial.X v) = fun v => MvPolynomial.C (a v) := by
    funext v; simp
  rw [hfn, ← MvPolynomial.coe_eval₂Hom]
  have hcomp : MvPolynomial.eval₂Hom (MvPolynomial.C (σ := Fin n))
      (fun v => MvPolynomial.C (a v)) =
      (MvPolynomial.C (σ := Fin n)).comp (MvPolynomial.eval a) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro v; simp
  exact congrFun (congrArg DFunLike.coe hcomp) f

/-- **AFSSV '16 Theorem 5.15 (`afssv16_theorem_5_15`, Order-Aware Subexponential Read-`k` OABP PIT):**
Over EVERY field `[Field F]` of arbitrary characteristic, given ONLY an exact read-`k` variable
schedule `readSeq : Fin L → Fin n` (`1 ≤ k`), width `w`, layer-degree bound `d`, and any finite
evaluation set `EvalPts : Finset F` with `ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card`, there
exists an explicit order-aware hitting set `H : Finset (Fin n → F)` (independent of any ABP's
matrices) and partition count `t : Nat` satisfying:
1. `(t : ℝ) ≤ 2 * 3 ^ (k * (k - 1) / 2) * n ^ (1 - 1 / 2 ^ (k - 1))`,
2. `H.card ≤ (|primesLE (ggPrimeBound n (w^(2*k)) (k*d))| ^ (ggDepth n) * |EvalPts|) ^ t`, and
3. For every `B : ReadKOABP F n L w` with `B.readSeq = readSeq`, `(∀ ℓ, (B.layers ℓ).length ≤ d + 1)`,
   and `B.toMvPoly ≠ 0`, there exists `a ∈ H` with `MvPolynomial.eval a B.toMvPoly ≠ 0`. -/
theorem afssv16_theorem_5_15 {F : Type} [Field F] [DecidableEq F]
    {n L w k d : Nat} (hk : 1 ≤ k)
    (readSeq : Fin L → Fin n) (hExact : IsExactReadK readSeq k)
    (EvalPts : Finset F) (hEval : ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card) :
    ∃ (H : Finset (Fin n → F)) (t : Nat),
      (t : ℝ) ≤ 2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) ∧
      H.card ≤ ((Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n *
        EvalPts.card) ^ t ∧
      ∀ B : ReadKOABP F n L w,
        B.readSeq = readSeq →
        (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
        B.toMvPoly ≠ 0 →
        ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0 := by
  classical
  let occ := occurOfReadSeq readSeq hExact
  have hval : IsValidOccurMap occ := (occurOfReadSeq_spec readSeq hExact).1
  let ord : Fin n → Nat := fun v => occ v ⟨0, hk⟩
  have hord_inj : Function.Injective ord := fun u v heq => (hval.2 u v ⟨0, hk⟩ ⟨0, hk⟩ heq).1
  obtain ⟨Ys, hpw, hcov, hprops, hlen⟩ := afssv16_algorithm1_partition hk readSeq hExact
  let W := w ^ (2 * k)
  let D := k * d
  let H := cartesianBlockHittingSet ord hord_inj W D EvalPts Ys
  refine ⟨H, Ys.length, hlen, card_cartesianBlockHittingSet_le ord hord_inj W D EvalPts Ys, ?_⟩
  intro B hseq hdeg hnz
  -- Rewrite `B.readSeq` to `readSeq` via `hseq`.
  have hBExact : IsExactReadK B.readSeq k := hseq.symm ▸ hExact
  -- Induction over suffixes `Zs` of `Ys`, keeping prefix `U` assigned by `valU`.
  have hind : ∀ (Zs : List (Finset (Fin n))) (U : Finset (Fin n)) (valU : Fin n → F),
      Zs.Pairwise Disjoint →
      (∀ Y ∈ Zs, Disjoint U Y ∧ IsPerReadMonotone (occurOfReadSeq B.readSeq hBExact) Y ord ∧
        IsKRegularlyInterleaving (occurOfReadSeq B.readSeq hBExact) Y) →
      partialEval U valU B.toMvPoly ≠ 0 →
      ∃ q ∈ cartesianBlockHittingSet ord hord_inj W D EvalPts Zs,
        partialEval (U ∪ Zs.foldr (· ∪ ·) ∅)
          (fun v => if v ∈ Zs.foldr (· ∪ ·) ∅ then q v else valU v) B.toMvPoly ≠ 0 := by
    intro Zs
    induction Zs with
    | nil =>
        intro U valU _ _ hne
        refine ⟨fun _ => 0, Finset.mem_singleton_self _, ?_⟩
        simpa using hne
    | cons Y rest ih =>
        intro U valU hpw_cons hZprops hne
        have hYprops := hZprops Y List.mem_cons_self
        have hdisj_UY : Disjoint U Y := hYprops.1
        have hpw_rest : rest.Pairwise Disjoint := (List.pairwise_cons.mp hpw_cons).2
        have hdisj_Y_rest : ∀ Z ∈ rest, Disjoint Y Z := (List.pairwise_cons.mp hpw_cons).1
        -- Compile `B` on block `Y` over `K = FractionRing (MvPolynomial (Fin n) F)`.
        let K := FractionRing (MvPolynomial (Fin n) F)
        let ιK : MvPolynomial (Fin n) F →+* K := algebraMap (MvPolynomial (Fin n) F) K
        let ιF : F →+* K := ιK.comp MvPolynomial.C
        let valOff : Fin n → K := fun v =>
          if v ∈ U then ιF (valU v) else ιK (MvPolynomial.X v)
        obtain ⟨xEmb, R, hxEmb_ord, _, hR_len, hR_poly⟩ :=
          afssv16_corollary_5_14 B hBExact hk hdeg Y ord hYprops.2.1 hYprops.2.2 ιF valOff
        let eY : Fin Y.card ≃ Y := ordEquivOfInj Y ord (Set.injOn_of_injective hord_inj)
        have hxEmb_eq : xEmb = eY :=
          ordEquiv_eq_of_strictMono Y ord (Set.injOn_of_injective hord_inj) xEmb eY
            hxEmb_ord (ordEquivOfInj_strictMono Y ord (Set.injOn_of_injective hord_inj))
        -- Identify `R.toMvPoly` with the `Y`-projected image of `g := partialEval U valU B.toMvPoly`.
        let g : MvPolynomial (Fin n) F := partialEval U valU B.toMvPoly
        have hR_eq_g : R.toMvPoly = MvPolynomial.eval₂Hom (MvPolynomial.C.comp ιF)
            (fun v => if hv : v ∈ Y then MvPolynomial.X (eY.symm ⟨v, hv⟩)
              else MvPolynomial.C (ιK (MvPolynomial.X v))) g := by
          rw [hR_poly, hxEmb_eq]
          exact evalHom_readKOABP_eq_eval₂_partialEval B ιK hdisj_UY eY valU
        have hY_le_n : Y.card ≤ n := by
          calc Y.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Y
            _ = n := by simp
        have hEval_Y : ggMaxDeg Y.card W D < EvalPts.card :=
          lt_of_le_of_lt (ggMaxDeg_mono hY_le_n) hEval
        obtain ⟨p, hp_mem, hp_nz⟩ :=
          gg20_roabp_hitting_set_pullback Y eY g hne R hR_len hR_eq_g EvalPts hEval_Y
        let valUY : Fin n → F := fun v => if hv : v ∈ Y then p (eY.symm ⟨v, hv⟩) else valU v
        have hp_union : partialEval (U ∪ Y) valUY B.toMvPoly ≠ 0 := by
          have heq := partialEval_union_disjoint hdisj_UY valU
            (fun v => if hv : v ∈ Y then p (eY.symm ⟨v, hv⟩) else 0) B.toMvPoly
          have hfn : (fun v => if v ∈ Y then (if hv : v ∈ Y then p (eY.symm ⟨v, hv⟩) else 0)
              else valU v) = valUY := by
            funext v; by_cases hv : v ∈ Y <;> simp [hv, valUY]
          rw [hfn] at heq
          rwa [← heq]
        obtain ⟨q, hq_mem, hq_nz⟩ := ih (U ∪ Y) valUY hpw_rest (fun Z hZ =>
          ⟨Finset.disjoint_union_left.mpr ⟨(hZprops Z (List.mem_cons_of_mem Y hZ)).1,
            hdisj_Y_rest Z hZ⟩,
           (hZprops Z (List.mem_cons_of_mem Y hZ)).2.1,
           (hZprops Z (List.mem_cons_of_mem Y hZ)).2.2⟩) hp_union
        let pqVal : Fin n → F := fun v => if hv : v ∈ Y then p (eY.symm ⟨v, hv⟩) else q v
        have hpq_mem : pqVal ∈ cartesianBlockHittingSet ord hord_inj W D EvalPts (Y :: rest) := by
          unfold cartesianBlockHittingSet
          exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp_mem, hq_mem⟩, rfl⟩
        refine ⟨pqVal, hpq_mem, ?_⟩
        have hU_eq : U ∪ (Y :: rest).foldr (· ∪ ·) ∅ = (U ∪ Y) ∪ rest.foldr (· ∪ ·) ∅ := by
          simp [List.foldr_cons, Finset.union_assoc]
        rw [hU_eq]
        have hdisj_Y_fold : Disjoint Y (rest.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro v hvY hvF
          have hmem_fold : ∀ (ls : List (Finset (Fin n))),
              v ∈ ls.foldr (· ∪ ·) ∅ → ∃ Z ∈ ls, v ∈ Z := by
            intro ls
            induction ls with
            | nil => simp
            | cons Z ls' ihls =>
                intro h
                rcases Finset.mem_union.mp h with hZ | hls'
                · exact ⟨Z, List.mem_cons_self, hZ⟩
                · obtain ⟨Z', hZ', hvZ'⟩ := ihls hls'
                  exact ⟨Z', List.mem_cons_of_mem Z hZ', hvZ'⟩
          obtain ⟨Z, hZ, hvZ⟩ := hmem_fold rest hvF
          exact Finset.disjoint_left.mp (hdisj_Y_rest Z hZ) hvY hvZ
        have hval_agree : (fun v => if v ∈ (Y :: rest).foldr (· ∪ ·) ∅ then pqVal v else valU v) =
            (fun v => if v ∈ rest.foldr (· ∪ ·) ∅ then q v else valUY v) := by
          funext v
          simp only [List.foldr_cons, Finset.mem_union]
          by_cases hvY : v ∈ Y
          · have hvR : v ∉ rest.foldr (· ∪ ·) ∅ := Finset.disjoint_left.mp hdisj_Y_fold hvY
            simp [hvY, hvR, pqVal, valUY]
          · by_cases hvR : v ∈ rest.foldr (· ∪ ·) ∅ <;> simp [hvY, hvR, pqVal, valUY]
        rw [hval_agree]
        exact hq_nz
  have hocc_eq : occurOfReadSeq B.readSeq hBExact = occ := by
    subst hseq; rfl
  obtain ⟨a, ha_mem, ha_pe_nz⟩ := hind Ys ∅ (fun _ => 0) hpw
    (fun Y hY => ⟨Finset.disjoint_empty_left Y, hocc_eq ▸ (hprops Y hY).2.1,
      hocc_eq ▸ (hprops Y hY).2.2⟩)
    (by
      have hpe0 : partialEval ∅ (fun _ => 0) B.toMvPoly = B.toMvPoly := by
        unfold partialEval; rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
        simp
      rwa [hpe0])
  have hfold_univ : Ys.foldr (· ∪ ·) ∅ = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨Y, hY, hvY⟩ := hcov v
    have hsub : ∀ (ls : List (Finset (Fin n))), Y ∈ ls → Y ⊆ ls.foldr (· ∪ ·) ∅ := by
      intro ls
      induction ls with
      | nil => intro h; nomatch h
      | cons Z ls' ihls =>
          intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact Finset.subset_union_left
          · exact (ihls h').trans Finset.subset_union_right
    exact hsub Ys hY hvY
  rw [Finset.empty_union, hfold_univ] at ha_pe_nz
  have hfn_univ : (fun v => if v ∈ (Finset.univ : Finset (Fin n)) then a v else 0) = a := by
    funext v; simp
  rw [hfn_univ, partialEval_univ_eq_C_eval] at ha_pe_nz
  refine ⟨a, ha_mem, fun h0 => ha_pe_nz (by rw [h0, map_zero])⟩

end Algorithm1AndReadKPIT

end PNP.AFSSV16InterleavingAndReadKPIT
