/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore

/-!
# Decomposable Circuits, Balanced Rectangle Covers, & Signed Discrepancy (`dCM20` Core)

This module establishes the self-contained foundation for Alexis de Colnet and Stefan Mengel,
*"Lower Bounds for Approximate Knowledge Compilation"*, *IJCAI* '20, pp. 1824–1830
(`doi:10.24963/ijcai.2020/254`; full version with appendices `arXiv:2011.13721v1`,
`doi:10.48550/arXiv.2011.13721`), directly over the concrete arbitrary-arity `NNF` / `d-DNNF`
DAGs of `PNP.DM02KnowledgeCompilationMapCore` (`doi:10.1613/jair.989`):

1. **Combinatorial Rectangles, Discrepancy, & Approximation (`Definitions 1–2`, `Lemmas 1 & 3`):**
   - Balanced combinatorial rectangles (`CombRect`, `IsBalanced`: `n ≤ 3 * |X₁| ≤ 2 * n`),
     disjoint balanced covers (`IsDisjointBalancedCover`), weak `ε`-approximation (`IsWeakApprox`),
     and strong `ε`-approximation (`IsStrongApprox`) under the uniform distribution on `Fin n → Bool`.
   - Exact signed discrepancy `sDisc` and unsigned discrepancy `Disc`, proving the exact
     disjoint-cover identity `diffCount f f̃ = modelCount f - ∑ r ∈ R, signedDiscInt f r` and both
     signed-discrepancy cover lower bounds (`lemma1_weak_approx_cover_lb` and
     `lemma3_strong_approx_cover_lb`), avoiding the negative-discrepancy pitfall where unsigned
     `Disc` over-counts false-positive-heavy rectangles
     (`dcm20_e3_signed_vs_unsigned_discrepancy_contrast`).
2. **Linear-Size Binarization of Arbitrary-Arity `DM02.IsDDNNF`:**
   - `binarizeDDNNF` converts any arbitrary-arity `DM02.IsDDNNF` DAG `G` into a semantically
     equivalent arity-`≤ 2` `d-DNNF` of vertex count `≤ G.edgeSize` (`binarizeDDNNF_spec`),
     preserving decomposability and determinism across shared vertices.
3. **Self-Contained Heavy-Child Peeling (`Theorem 1`, Bova–Capelli–Mengel–Slivovsky 2016):**
   - By topological induction on the number of heavy vertices (`2 * n < 3 * |vars(u)|`), every
     arity-`≤ 2` `d-DNNF` `G` on `n ≥ 2` variables admits a disjoint balanced rectangle cover of
     size `≤ G.size` (`theorem1_arityLeTwo_ddnnf_rect_cover`). Composing with `binarizeDDNNF`
     yields a disjoint balanced rectangle cover of size `≤ G.edgeSize` for every arbitrary-arity
     `DM02.IsDDNNF` (`theorem1_ddnnf_rect_cover`).

## Scope & Prior Art Credit

Prerequisite `Theorem 1` (exact `d-DNNF` to disjoint balanced rectangle cover, originally due to
Bova, Capelli, Mengel, and Slivovsky, *IJCAI* '16) has independent external mechanizations (such
as `NNF/DeterministicPartition.lean` in `cslib-frontier`). Here we give a completely
self-contained proof directly over `PNP.DM02KnowledgeCompilationMapCore.IsDDNNF` (including
arbitrary-arity binarization and shared-node DAG factorization) to power the approximate
knowledge compilation theory of de Colnet and Mengel (`2020`) in companion modules.
-/

set_option autoImplicit false

namespace PNP.DCM20DDNNFRectangleCoverCore

open PNP.DM02KnowledgeCompilationMapCore

/-! ## Section 1: Models, Combinatorial Rectangles, Discrepancy, & Weak/Strong Approximation -/

/-- Local elementwise congruence for `List.all`. -/
private theorem listAllCongr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Local elementwise congruence for `List.any`. -/
private theorem listAnyCongr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The set of satisfying assignments (models) of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def modelSet {n : Nat} (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => f x = true

/-- Number of models `|f⁻¹(1)|` of a Boolean function `f`. -/
def modelCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (modelSet f).card

/-- Hamming distance `|{x | f x ≠ g x}|` between two Boolean functions on `Fin n → Bool`. -/
def diffCount {n : Nat} (f g : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.filter fun x => f x ≠ g x).card

/-- `modelCount f` is bounded above by `2 ^ n`. -/
theorem modelCount_le_two_pow {n : Nat} (f : (Fin n → Bool) → Bool) :
    modelCount f ≤ 2 ^ n := by
  calc modelCount f ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool]

/-- Semantic locality: `ρ` depends only on coordinates in `S ⊆ Fin n`. -/
def DependsOnlyOn {n : Nat} (ρ : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ x y : Fin n → Bool, (∀ v ∈ S, x v = y v) → ρ x = ρ y

/-- Enlarging the support set preserves `DependsOnlyOn`. -/
theorem DependsOnlyOn.mono {n : Nat} {ρ : (Fin n → Bool) → Bool} {S T : Finset (Fin n)}
    (h : DependsOnlyOn ρ S) (hST : S ⊆ T) : DependsOnlyOn ρ T :=
  fun x y hxy => h x y fun v hv => hxy v (hST hv)

/-- Constant functions depend on any variable set. -/
theorem dependsOnlyOn_const {n : Nat} (b : Bool) (S : Finset (Fin n)) :
    DependsOnlyOn (fun _ => b) S :=
  fun _ _ _ => rfl

/-- Conjunction preserves `DependsOnlyOn`. -/
theorem DependsOnlyOn.and {n : Nat} {ρ₁ ρ₂ : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (h₁ : DependsOnlyOn ρ₁ S) (h₂ : DependsOnlyOn ρ₂ S) :
    DependsOnlyOn (fun x => ρ₁ x && ρ₂ x) S :=
  fun x y hxy => by dsimp only; rw [h₁ x y hxy, h₂ x y hxy]

/-- Disjunction preserves `DependsOnlyOn`. -/
theorem DependsOnlyOn.or {n : Nat} {ρ₁ ρ₂ : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (h₁ : DependsOnlyOn ρ₁ S) (h₂ : DependsOnlyOn ρ₂ S) :
    DependsOnlyOn (fun x => ρ₁ x || ρ₂ x) S :=
  fun x y hxy => by dsimp only; rw [h₁ x y hxy, h₂ x y hxy]

/-- A combinatorial rectangle over `n` Boolean variables: a partition `(X1, X2)` of `Fin n`
together with Boolean factors `rho1` (depending only on `X1`) and `rho2` (depending only on `X2`). -/
structure CombRect (n : Nat) where
  -- First block of the variable partition.
  X1 : Finset (Fin n)
  -- Second block of the variable partition.
  X2 : Finset (Fin n)
  -- Disjointness of the two blocks.
  disj : Disjoint X1 X2
  -- The two blocks cover all `n` variables.
  union_eq : X1 ∪ X2 = Finset.univ
  -- Factor function depending only on `X1`.
  rho1 : (Fin n → Bool) → Bool
  -- Factor function depending only on `X2`.
  rho2 : (Fin n → Bool) → Bool
  -- Locality certificate for `rho1`.
  dep1 : DependsOnlyOn rho1 X1
  -- Locality certificate for `rho2`.
  dep2 : DependsOnlyOn rho2 X2

/-- Boolean evaluation `r(x) = ρ₁(x) ∧ ρ₂(x)` of a combinatorial rectangle. -/
def CombRect.eval {n : Nat} (r : CombRect n) (x : Fin n → Bool) : Bool :=
  r.rho1 x && r.rho2 x

/-- The two partition blocks of a `CombRect n` have cardinalities summing to `n`. -/
theorem CombRect.card_X1_add_X2 {n : Nat} (r : CombRect n) :
    r.X1.card + r.X2.card = n := by
  rw [← Finset.card_union_of_disjoint r.disj, r.union_eq, Finset.card_univ, Fintype.card_fin]

/-- Exact integer balance condition `n / 3 ≤ |X1| ≤ 2n / 3`, encoded without division as
`n ≤ 3 * |X1| ∧ 3 * |X1| ≤ 2 * n`. -/
def CombRect.IsBalanced {n : Nat} (r : CombRect n) : Prop :=
  n ≤ 3 * r.X1.card ∧ 3 * r.X1.card ≤ 2 * n

/-- Balance is symmetric between `X1` and `X2`. -/
theorem CombRect.isBalanced_X2 {n : Nat} {r : CombRect n} (hb : r.IsBalanced) :
    n ≤ 3 * r.X2.card ∧ 3 * r.X2.card ≤ 2 * n := by
  have hsum := r.card_X1_add_X2
  rcases hb with ⟨h1, h2⟩
  omega

/-- A list `R` of combinatorial rectangles is a **disjoint rectangle cover** of `f` if
`f(x) = ⋁_{r ∈ R} r(x)` for all `x` and no two distinct positions in `R` share a model. -/
def IsDisjointCover {n : Nat} (f : (Fin n → Bool) → Bool) (R : List (CombRect n)) : Prop :=
  (∀ x : Fin n → Bool, f x = R.any fun r => r.eval x) ∧
  (∀ i j : Fin R.length, i.val < j.val →
    ∀ x : Fin n → Bool, ¬(R[i].eval x = true ∧ R[j].eval x = true))

/-- A **disjoint balanced rectangle cover** of `f`. -/
def IsDisjointBalancedCover {n : Nat} (f : (Fin n → Bool) → Bool) (R : List (CombRect n)) : Prop :=
  IsDisjointCover f R ∧ ∀ r ∈ R, r.IsBalanced

/-- Number of true positives `|r⁻¹(1) ∩ f⁻¹(1)|` of rectangle `r` on function `f`. -/
def tpCount {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : Nat :=
  (Finset.univ.filter fun x => r.eval x = true ∧ f x = true).card

/-- Number of false positives `|r⁻¹(1) ∩ f⁻¹(0)|` of rectangle `r` on function `f`. -/
def fpCount {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : Nat :=
  (Finset.univ.filter fun x => r.eval x = true ∧ f x = false).card

/-- Unnormalized signed discrepancy `|r⁻¹(1) ∩ f⁻¹(1)| - |r⁻¹(1) ∩ f⁻¹(0)|` in `ℤ`. -/
def signedDiscInt {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : Int :=
  (tpCount f r : Int) - (fpCount f r : Int)

/-- Unnormalized unsigned discrepancy `||r⁻¹(1) ∩ f⁻¹(1)| - |r⁻¹(1) ∩ f⁻¹(0)||` in `ℕ`. -/
def unsignedDiscInt {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : Nat :=
  (signedDiscInt f r).natAbs

/-- Normalized **signed** discrepancy `sDisc(f, r) = (|r⁻¹(1) ∩ f⁻¹(1)| - |r⁻¹(1) ∩ f⁻¹(0)|) / 2ⁿ`. -/
def sDisc {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : ℚ :=
  (signedDiscInt f r : ℚ) / (2 ^ n : ℚ)

/-- Normalized **unsigned** discrepancy `Disc(f, r) = |sDisc(f, r)|`. -/
def Disc {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) : ℚ :=
  (unsignedDiscInt f r : ℚ) / (2 ^ n : ℚ)

/-- Signed discrepancy is always bounded above by unsigned discrepancy: `sDisc f r ≤ Disc f r`. -/
theorem sDisc_le_Disc {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) :
    sDisc f r ≤ Disc f r := by
  unfold sDisc Disc unsignedDiscInt
  apply div_le_div_of_nonneg_right
  · rw [← Int.cast_natCast]
    exact Int.cast_le.2 Int.le_natAbs
  · exact pow_nonneg (by norm_num) n

/-- Unsigned discrepancy is nonnegative. -/
theorem Disc_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) :
    0 ≤ Disc f r :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)

/-- Squared unsigned discrepancy equals squared signed discrepancy. -/
theorem Disc_sq_eq_sDisc_sq {n : Nat} (f : (Fin n → Bool) → Bool) (r : CombRect n) :
    (Disc f r) ^ 2 = (sDisc f r) ^ 2 := by
  unfold Disc sDisc unsignedDiscInt
  have hsq : (((signedDiscInt f r).natAbs : ℚ) ^ 2) = (signedDiscInt f r : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow]
    exact congrArg (Int.cast : Int → ℚ) (Int.natAbs_sq _)
  rw [div_pow, div_pow, hsq]

/-- **Definition 1 (`dCM20` — Weak `ε`-Approximation w.r.t. Uniform Distribution `U`):**
`f̃` weakly `ε`-approximates `f` iff `|{x | f x ≠ f̃ x}| ≤ ε · 2ⁿ`. -/
def IsWeakApprox {n : Nat} (f fTilde : (Fin n → Bool) → Bool) (ε : ℚ) : Prop :=
  (diffCount f fTilde : ℚ) ≤ ε * (2 ^ n : ℚ)

/-- **Definition 2 (`dCM20` — Strong `ε`-Approximation w.r.t. Uniform Distribution `U`):**
`f̃` strongly `ε`-approximates `f` iff `|{x | f x ≠ f̃ x}| ≤ ε · |f⁻¹(1)|`. -/
def IsStrongApprox {n : Nat} (f fTilde : (Fin n → Bool) → Bool) (ε : ℚ) : Prop :=
  (diffCount f fTilde : ℚ) ≤ ε * (modelCount f : ℚ)

/-- Every strong `ε`-approximation (with `0 ≤ ε`) is also a weak `ε`-approximation. -/
theorem IsStrongApprox.toWeakApprox {n : Nat} {f fTilde : (Fin n → Bool) → Bool} {ε : ℚ}
    (hε : 0 ≤ ε) (h : IsStrongApprox f fTilde ε) : IsWeakApprox f fTilde ε := by
  unfold IsWeakApprox
  calc (diffCount f fTilde : ℚ) ≤ ε * (modelCount f : ℚ) := h
    _ ≤ ε * (2 ^ n : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ hε
        exact_mod_cast modelCount_le_two_pow f

/-- Every Boolean function admits a trivial constant weak `(1/2)`-approximation (`false` or `true`). -/
theorem exists_const_weak_half_approx {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ b : Bool, IsWeakApprox f (fun _ => b) (1 / 2) := by
  have hpart :
      diffCount f (fun _ => false) + diffCount f (fun _ => true) = 2 ^ n := by
    unfold diffCount
    rw [← Finset.card_union_of_disjoint]
    · have hun :
          (Finset.univ.filter fun x : Fin n → Bool => f x ≠ false) ∪
          (Finset.univ.filter fun x : Fin n → Bool => f x ≠ true) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases f x <;> simp
      rw [hun, Finset.card_univ, Fintype.card_pi]; simp [Fintype.card_bool]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      cases hfx : f x <;> simp [hfx] at hx1 hx2
  by_cases hle : 2 * diffCount f (fun _ => false) ≤ 2 ^ n
  · refine ⟨false, ?_⟩
    unfold IsWeakApprox
    have hq : (2 : ℚ) * (diffCount f (fun _ => false) : ℚ) ≤ (2 ^ n : ℚ) := by exact_mod_cast hle
    linarith
  · refine ⟨true, ?_⟩
    unfold IsWeakApprox
    have hle' : 2 * diffCount f (fun _ => true) ≤ 2 ^ n := by omega
    have hq : (2 : ℚ) * (diffCount f (fun _ => true) : ℚ) ≤ (2 ^ n : ℚ) := by exact_mod_cast hle'
    linarith

/-- Helper: counting points satisfying `p` and covered by a disjoint rectangle list `R` equals the
sum of counts on each `r ∈ R`. -/
private theorem card_filter_any_eq_sum {n : Nat} (p : (Fin n → Bool) → Prop) [DecidablePred p]
    (R : List (CombRect n))
    (hdisj : ∀ i j : Fin R.length, i.val < j.val →
      ∀ x : Fin n → Bool, ¬(R[i].eval x = true ∧ R[j].eval x = true)) :
    (Finset.univ.filter fun x => (R.any fun r => r.eval x) = true ∧ p x).card =
      (R.map fun r => (Finset.univ.filter fun x => r.eval x = true ∧ p x).card).sum := by
  induction R with
  | nil => simp
  | cons hd tl ih =>
    have htl_disj : ∀ i j : Fin tl.length, i.val < j.val →
        ∀ x : Fin n → Bool, ¬(tl[i].eval x = true ∧ tl[j].eval x = true) := by
      intro i j hij x
      exact hdisj ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ (by simpa using hij) x
    have hsplit :
        (Finset.univ.filter fun x => ((hd :: tl).any fun r => r.eval x) = true ∧ p x) =
        (Finset.univ.filter fun x => hd.eval x = true ∧ p x) ∪
        (Finset.univ.filter fun x => (tl.any fun r => r.eval x) = true ∧ p x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, List.any_cons,
        Bool.or_eq_true]
      tauto
    have hdisj_sets : Disjoint
        (Finset.univ.filter fun x => hd.eval x = true ∧ p x)
        (Finset.univ.filter fun x => (tl.any fun r => r.eval x) = true ∧ p x) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true] at hx1 hx2
      rcases hx2.1 with ⟨r, hrMem, hrx⟩
      rcases List.getElem_of_mem hrMem with ⟨k, hk, rfl⟩
      exact hdisj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) x ⟨hx1.1, hrx⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj_sets, List.map_cons, List.sum_cons,
      ih htl_disj]

/-- Exact disjoint-cover signed-discrepancy identity (`[dCM20-E3]`): for any disjoint rectangle cover
`R` of `f̃`, `diffCount f f̃ = modelCount f - ∑ r ∈ R, signedDiscInt f r`. Works unconditionally
even when individual rectangles have negative signed discrepancy. -/
theorem diffCount_eq_modelCount_sub_sum_signedDiscInt {n : Nat}
    (f : (Fin n → Bool) → Bool) {fTilde : (Fin n → Bool) → Bool} {R : List (CombRect n)}
    (hcov : IsDisjointCover fTilde R) :
    (diffCount f fTilde : Int) =
      (modelCount f : Int) - (R.map (signedDiscInt f)).sum := by
  have hdiff_split :
      diffCount f fTilde =
        (Finset.univ.filter fun x => fTilde x = false ∧ f x = true).card +
        (Finset.univ.filter fun x => fTilde x = true ∧ f x = false).card := by
    unfold diffCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases f x <;> cases fTilde x <;> simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1.1] at hx2; cases hx2.1
  have hmodel_split :
      modelCount f =
        (Finset.univ.filter fun x => fTilde x = false ∧ f x = true).card +
        (Finset.univ.filter fun x => fTilde x = true ∧ f x = true).card := by
    unfold modelCount modelSet
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases f x <;> cases fTilde x <;> simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1.1] at hx2; cases hx2.1
  have htp_sum :
      (Finset.univ.filter fun x => fTilde x = true ∧ f x = true).card =
        (R.map (tpCount f)).sum := by
    have hEq : (Finset.univ.filter fun x => fTilde x = true ∧ f x = true) =
        (Finset.univ.filter fun x => (R.any fun r => r.eval x) = true ∧ f x = true) := by
      ext x; simp [hcov.1 x]
    rw [hEq, card_filter_any_eq_sum (fun x => f x = true) R hcov.2]
    rfl
  have hfp_sum :
      (Finset.univ.filter fun x => fTilde x = true ∧ f x = false).card =
        (R.map (fpCount f)).sum := by
    have hEq : (Finset.univ.filter fun x => fTilde x = true ∧ f x = false) =
        (Finset.univ.filter fun x => (R.any fun r => r.eval x) = true ∧ f x = false) := by
      ext x; simp [hcov.1 x]
    rw [hEq, card_filter_any_eq_sum (fun x => f x = false) R hcov.2]
    rfl
  have hsum_sub : ∀ L : List (CombRect n),
      (L.map (signedDiscInt f)).sum =
        ((L.map (tpCount f)).sum : Int) - ((L.map (fpCount f)).sum : Int) := by
    intro L
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, signedDiscInt]
      ring
  rw [hsum_sub R, ← htp_sum, ← hfp_sum]
  omega

/-- Helper: if every element of `L` maps to `≤ B` in `Int`, then `(L.map g).sum ≤ L.length * B`. -/
private theorem list_sum_le_length_mul_int {α : Type*} (L : List α) (g : α → Int) (B : Int)
    (hB : ∀ a ∈ L, g a ≤ B) : (L.map g).sum ≤ (L.length : Int) * B := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hB hd (List.mem_cons_self ..)
    have h2 := ih fun a ha => hB a (List.mem_cons_of_mem _ ha)
    linarith

/-- Helper: rational version of `list_sum_le_length_mul_int`. -/
private theorem list_sum_le_length_mul_rat {α : Type*} (L : List α) (g : α → ℚ) (B : ℚ)
    (hB : ∀ a ∈ L, g a ≤ B) : (L.map g).sum ≤ (L.length : ℚ) * B := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hB hd (List.mem_cons_self ..)
    have h2 := ih fun a ha => hB a (List.mem_cons_of_mem _ ha)
    linarith

/-- **`Lemma 1` (`dCM20`, Integer Signed-Discrepancy Form, `[dCM20-E3]`):**
if `R` is a disjoint rectangle cover of `f̃` and `signedDiscInt f r ≤ Δ` for all `r ∈ R`, then
`modelCount f - diffCount f f̃ ≤ R.length * Δ`. -/
theorem lemma1_cover_lb_int {n : Nat} {f fTilde : (Fin n → Bool) → Bool} {R : List (CombRect n)}
    (hcov : IsDisjointCover fTilde R) {Δ : Int}
    (hdisc : ∀ r ∈ R, signedDiscInt f r ≤ Δ) :
    (modelCount f : Int) - (diffCount f fTilde : Int) ≤ (R.length : Int) * Δ := by
  have hid := diffCount_eq_modelCount_sub_sum_signedDiscInt f hcov
  have hsum := list_sum_le_length_mul_int R (signedDiscInt f) Δ hdisc
  linarith

/-- **`Lemma 1` (`dCM20`, Rational Weak-Approximation Cover Lower Bound, `[dCM20-E3]`):**
if `f̃` weakly `ε`-approximates `f`, `R` is a disjoint cover of `f̃`, and `sDisc f r ≤ β` for every
`r ∈ R`, then `|f⁻¹(1)| / 2ⁿ - ε ≤ |R| · β`. -/
theorem lemma1_weak_approx_cover_lb {n : Nat} {f fTilde : (Fin n → Bool) → Bool} {ε β : ℚ}
    {R : List (CombRect n)} (hweak : IsWeakApprox f fTilde ε) (hcov : IsDisjointCover fTilde R)
    (hdisc : ∀ r ∈ R, sDisc f r ≤ β) :
    (modelCount f : ℚ) / (2 ^ n : ℚ) - ε ≤ (R.length : ℚ) * β := by
  have hid : (diffCount f fTilde : ℚ) =
      (modelCount f : ℚ) - ((R.map (signedDiscInt f)).sum : ℚ) := by
    exact_mod_cast diffCount_eq_modelCount_sub_sum_signedDiscInt f hcov
  have hsum_q : ∀ L : List (CombRect n),
      ((L.map (signedDiscInt f)).sum : ℚ) / (2 ^ n : ℚ) = (L.map (sDisc f)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, sDisc]
  have h2pos : (0 : ℚ) < (2 ^ n : ℚ) := pow_pos (by norm_num) n
  have hsum_le : (R.map (sDisc f)).sum ≤ (R.length : ℚ) * β :=
    list_sum_le_length_mul_rat R (sDisc f) β hdisc
  have hw' : (diffCount f fTilde : ℚ) / (2 ^ n : ℚ) ≤ ε := by
    rw [div_le_iff₀ h2pos]
    exact hweak
  have hid' : (diffCount f fTilde : ℚ) / (2 ^ n : ℚ) =
      (modelCount f : ℚ) / (2 ^ n : ℚ) - (R.map (sDisc f)).sum := by
    rw [hid, sub_div, hsum_q R]
  linarith

/-- **`Lemma 3` (`dCM20`, Rational Strong-Approximation Cover Lower Bound, `[dCM20-E3]`):**
if `f̃` strongly `ε`-approximates `f`, `R` is a disjoint cover of `f̃`, and `signedDiscInt f r ≤ Δ`
for every `r ∈ R`, then `(1 - ε) · |f⁻¹(1)| ≤ |R| · Δ`. -/
theorem lemma3_strong_approx_cover_lb {n : Nat} {f fTilde : (Fin n → Bool) → Bool} {ε : ℚ}
    {R : List (CombRect n)} (hstrong : IsStrongApprox f fTilde ε) (hcov : IsDisjointCover fTilde R)
    {Δ : Int} (hdisc : ∀ r ∈ R, signedDiscInt f r ≤ Δ) :
    (1 - ε) * (modelCount f : ℚ) ≤ (R.length : ℚ) * (Δ : ℚ) := by
  have hint : (modelCount f : ℚ) - (diffCount f fTilde : ℚ) ≤ (R.length : ℚ) * (Δ : ℚ) := by
    exact_mod_cast lemma1_cover_lb_int hcov hdisc
  unfold IsStrongApprox at hstrong
  linarith

/-- Concrete `n = 2` witness rectangle `x₀ ∧ x₁` used for the `[dCM20-E3]` contrast theorem. -/
def e3WitnessRect : CombRect 2 where
  X1 := ({⟨0, Nat.zero_lt_two⟩} : Finset (Fin 2))
  X2 := ({⟨1, Nat.one_lt_two⟩} : Finset (Fin 2))
  disj := by decide
  union_eq := by decide
  rho1 := fun x => x ⟨0, Nat.zero_lt_two⟩
  rho2 := fun x => x ⟨1, Nat.one_lt_two⟩
  dep1 := fun x y h => h ⟨0, Nat.zero_lt_two⟩ (by simp)
  dep2 := fun x y h => h ⟨1, Nat.one_lt_two⟩ (by simp)

/-- **`[dCM20-E3]` Signed vs. Unsigned Discrepancy Contrast Witness:**
on `n = 2`, let `f(x) = false` and `r = e3WitnessRect` (`x₀ ∧ x₁`). Then `r` has `0` true
positives and `1` false positive, so signed discrepancy satisfies `sDisc f r = -1/4 ≤ 0` while
unsigned discrepancy satisfies `Disc f r = 1/4 > 0` (violating any `≤ |r_core|/2ⁿ = 0` bound). -/
theorem dcm20_e3_signed_vs_unsigned_discrepancy_contrast :
    let f : (Fin 2 → Bool) → Bool := fun _ => false
    tpCount f e3WitnessRect = 0 ∧ fpCount f e3WitnessRect = 1 ∧
      signedDiscInt f e3WitnessRect = -1 ∧ sDisc f e3WitnessRect = -1 / 4 ∧
      Disc f e3WitnessRect = 1 / 4 ∧ sDisc f e3WitnessRect ≤ 0 ∧
      0 < Disc f e3WitnessRect := by
  dsimp only
  have htp : tpCount (fun _ : Fin 2 → Bool => false) e3WitnessRect = 0 := by decide
  have hfp : fpCount (fun _ : Fin 2 → Bool => false) e3WitnessRect = 1 := by decide
  refine ⟨htp, hfp, ?_, ?_, ?_, ?_, ?_⟩
  · unfold signedDiscInt; rw [htp, hfp]; rfl
  · unfold sDisc signedDiscInt; rw [htp, hfp]; norm_num
  · unfold Disc unsignedDiscInt signedDiscInt; rw [htp, hfp]; norm_num
  · unfold sDisc signedDiscInt; rw [htp, hfp]; norm_num
  · unfold Disc unsignedDiscInt signedDiscInt; rw [htp, hfp]; norm_num

/-! ## Section 2: Linear-Size Binarization of Arbitrary-Arity `DM02.IsDDNNF` -/

/-- Every vertex in `G : NNF n` has fan-in (`arity`) at most `2`. -/
def IsArityLeTwo {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, ∀ nd : NNFNode n, G.nodes[i]? = some nd → nd.arity ≤ 2

/-- An arity-`≤ 2` `d-DNNF` DAG over `n` Boolean variables. -/
def IsArityLeTwoDDNNF {n : Nat} (G : NNF n) : Prop :=
  IsDDNNF G ∧ IsArityLeTwo G

/-- Table-level invariant for incremental append-only construction of arity-`≤ 2` `d-DNNF` tables. -/
private structure BinTableInv {n : Nat} (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  dec : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])
  det : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.orNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val →
      ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)
  ar : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → nd.arity ≤ 2

/-- Appending one arity-`≤ 2` node preserves `BinTableInv`. -/
private theorem BinTableInv.push {n : Nat} {nodes : List (NNFNode n)}
    (h : BinTableInv nodes) (nd : NNFNode n)
    (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (har : nd.arity ≤ 2)
    (hdecNew : ∀ ks, nd = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q]))
    (hdetNew : ∀ ks, nd = .orNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)) :
    BinTableInv (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm
    by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst hieq; rw [hgetEnd, Option.some.injEq] at hm
      exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i m hm c hc
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · intro i ks hm p q hpq
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact h.dec i ks hm' p q hpq
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact hdecNew ks hndEq.symm p q hpq
  · intro i ks hm p q hpq x
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt,
        evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact h.det i ks hm' p q hpq x
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt,
        evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact hdetNew ks hndEq.symm p q hpq x
  · intro i m hm
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.ar i m hm'
    · exact har

/-- Left-folds a list of child indices `ks` into binary `andNode` gates starting from `cur`. -/
def foldBinAnd {n : Nat} (nodes : List (NNFNode n)) (cur : Nat) :
    List Nat → List (NNFNode n) × Nat
  | [] => (nodes, cur)
  | c :: rest =>
    let idx := nodes.length
    foldBinAnd (nodes ++ [.andNode [cur, c]]) idx rest

/-- Left-folds a list of child indices `ks` into binary `orNode` gates starting from `cur`. -/
def foldBinOr {n : Nat} (nodes : List (NNFNode n)) (cur : Nat) :
    List Nat → List (NNFNode n) × Nat
  | [] => (nodes, cur)
  | c :: rest =>
    let idx := nodes.length
    foldBinOr (nodes ++ [.orNode [cur, c]]) idx rest

/-- Exact specification of `foldBinAnd`: appends `ks.length` binary `andNode`s, preserves
`BinTableInv`, evaluates to `evalAt nodes x cur && ks.all (evalAt nodes x)`, and takes the union
of variable supports. -/
private theorem foldBinAnd_spec {n : Nat} (nodes : List (NNFNode n)) (cur : Nat) (ks : List Nat)
    (hinv : BinTableInv nodes) (hcur : cur < nodes.length)
    (hks : ∀ c ∈ ks, c < nodes.length)
    (hdisjCur : ∀ c ∈ ks, Disjoint (varsAt nodes cur) (varsAt nodes c))
    (hdisjKs : ∀ p q : Fin ks.length, p.val < q.val →
      Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])) :
    let res := foldBinAnd nodes cur ks
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length = ks.length) ∧
    BinTableInv res.1 ∧
    res.2 < res.1.length ∧
    (∀ x, evalAt res.1 x res.2 = (evalAt nodes x cur && ks.all (evalAt nodes x))) ∧
    varsAt res.1 res.2 = varsAt nodes cur ∪ unionFinsets ks (varsAt nodes) := by
  induction ks generalizing nodes cur with
  | nil =>
    refine ⟨⟨[], by simp [foldBinAnd], rfl⟩, hinv, hcur, fun _ => by simp [foldBinAnd], ?_⟩
    simp [foldBinAnd, unionFinsets]
  | cons c rest ih =>
    let nd : NNFNode n := .andNode [cur, c]
    let nodes1 := nodes ++ [nd]
    let idx := nodes.length
    have hcLt : c < nodes.length := hks c (List.mem_cons_self ..)
    have hchild : ∀ d ∈ nd.children, d < nodes.length := by
      intro d hd; simp only [nd, NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hdecNew : ∀ l, nd = .andNode l →
        ∀ p q : Fin l.length, p.val < q.val → Disjoint (varsAt nodes l[p]) (varsAt nodes l[q]) := by
      intro l hl p q hpq
      dsimp only [nd] at hl
      injection hl with hl'; subst hl'
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1
      exact hdisjCur c (List.mem_cons_self ..)
    have hinv1 : BinTableInv nodes1 :=
      hinv.push nd hchild (by simp [nd, NNFNode.arity]) hdecNew (fun _ h => by simp [nd] at h)
    have hgetIdx : nodes1[idx]? = some (.andNode [cur, c]) := by simp [nodes1, idx, nd]
    have hidxLt : idx < nodes1.length := by simp [nodes1, idx]
    have hevalIdx : ∀ x, evalAt nodes1 x idx = (evalAt nodes x cur && evalAt nodes x c) := by
      intro x
      rw [evalAt_andNode hgetIdx hchild]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      dsimp only [nodes1]
      rw [evalAt_append_prefix nodes [nd] x cur hcur, evalAt_append_prefix nodes [nd] x c hcLt]
    have hvarsIdx : varsAt nodes1 idx = varsAt nodes cur ∪ varsAt nodes c := by
      rw [varsAt_andNode hgetIdx hchild]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      dsimp only [nodes1]
      rw [varsAt_append_prefix nodes [nd] cur hcur, varsAt_append_prefix nodes [nd] c hcLt]
    have hrestLt : ∀ d ∈ rest, d < nodes1.length := fun d hd => by
      have := hks d (List.mem_cons_of_mem _ hd); simp [nodes1]; omega
    have hdisjIdx : ∀ d ∈ rest, Disjoint (varsAt nodes1 idx) (varsAt nodes1 d) := by
      intro d hd
      have hdLt := hks d (List.mem_cons_of_mem _ hd)
      rw [hvarsIdx]
      change Disjoint (varsAt nodes cur ∪ varsAt nodes c) (varsAt (nodes ++ [nd]) d)
      rw [varsAt_append_prefix nodes [nd] d hdLt, Finset.disjoint_union_left]
      refine ⟨hdisjCur d (List.mem_cons_of_mem _ hd), ?_⟩
      rcases List.getElem_of_mem hd with ⟨k, hk, rfl⟩
      exact hdisjKs ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp)
    have hdisjRest : ∀ p q : Fin rest.length, p.val < q.val →
        Disjoint (varsAt nodes1 rest[p]) (varsAt nodes1 rest[q]) := by
      intro p q hpq
      have hpLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem p.isLt))
      have hqLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem q.isLt))
      change Disjoint (varsAt (nodes ++ [nd]) rest[p]) (varsAt (nodes ++ [nd]) rest[q])
      rw [varsAt_append_prefix nodes [nd] rest[p] hpLt, varsAt_append_prefix nodes [nd] rest[q] hqLt]
      exact hdisjKs ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (by simpa using hpq)
    have hrec := ih nodes1 idx hinv1 hidxLt hrestLt hdisjIdx hdisjRest
    rcases hrec with ⟨⟨ext, hextEq, hextLen⟩, hinvRes, hresLt, hevRes, hvarsRes⟩
    refine ⟨⟨nd :: ext, ?_, by simp [hextLen]⟩, hinvRes, hresLt, ?_, ?_⟩
    · simp only [foldBinAnd]; rw [hextEq]; simp [nodes1]
    · intro x
      change evalAt (foldBinAnd nodes1 idx rest).1 x (foldBinAnd nodes1 idx rest).2 = _
      rw [hevRes x, hevalIdx x, List.all_cons, Bool.and_assoc]
      congr 2
      exact listAllCongr fun d hd =>
        evalAt_append_prefix nodes [nd] x d (hks d (List.mem_cons_of_mem _ hd))
    · change varsAt (foldBinAnd nodes1 idx rest).1 (foldBinAnd nodes1 idx rest).2 = _
      rw [hvarsRes, hvarsIdx]
      have hcongr : unionFinsets rest (varsAt nodes1) = unionFinsets rest (varsAt nodes) :=
        unionFinsets_congr fun d hd =>
          varsAt_append_prefix nodes [nd] d (hks d (List.mem_cons_of_mem _ hd))
      rw [hcongr]
      change (varsAt nodes cur ∪ varsAt nodes c) ∪ unionFinsets rest (varsAt nodes) =
        varsAt nodes cur ∪ (varsAt nodes c ∪ unionFinsets rest (varsAt nodes))
      exact Finset.union_assoc _ _ _

/-- Exact specification of `foldBinOr`: appends `ks.length` binary `orNode`s, preserves
`BinTableInv`, evaluates to `evalAt nodes x cur || ks.any (evalAt nodes x)`, and takes the union
of variable supports. -/
private theorem foldBinOr_spec {n : Nat} (nodes : List (NNFNode n)) (cur : Nat) (ks : List Nat)
    (hinv : BinTableInv nodes) (hcur : cur < nodes.length)
    (hks : ∀ c ∈ ks, c < nodes.length)
    (hdetCur : ∀ c ∈ ks, ∀ x, ¬(evalAt nodes x cur = true ∧ evalAt nodes x c = true))
    (hdetKs : ∀ p q : Fin ks.length, p.val < q.val →
      ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)) :
    let res := foldBinOr nodes cur ks
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length = ks.length) ∧
    BinTableInv res.1 ∧
    res.2 < res.1.length ∧
    (∀ x, evalAt res.1 x res.2 = (evalAt nodes x cur || ks.any (evalAt nodes x))) ∧
    varsAt res.1 res.2 = varsAt nodes cur ∪ unionFinsets ks (varsAt nodes) := by
  induction ks generalizing nodes cur with
  | nil =>
    refine ⟨⟨[], by simp [foldBinOr], rfl⟩, hinv, hcur, fun _ => by simp [foldBinOr], ?_⟩
    simp [foldBinOr, unionFinsets]
  | cons c rest ih =>
    let nd : NNFNode n := .orNode [cur, c]
    let nodes1 := nodes ++ [nd]
    let idx := nodes.length
    have hcLt : c < nodes.length := hks c (List.mem_cons_self ..)
    have hchild : ∀ d ∈ nd.children, d < nodes.length := by
      intro d hd; simp only [nd, NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hdetNew : ∀ l, nd = .orNode l →
        ∀ p q : Fin l.length, p.val < q.val →
          ∀ x, ¬(evalAt nodes x l[p] = true ∧ evalAt nodes x l[q] = true) := by
      intro l hl p q hpq x
      dsimp only [nd] at hl
      injection hl with hl'; subst hl'
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1
      exact hdetCur c (List.mem_cons_self ..) x
    have hinv1 : BinTableInv nodes1 :=
      hinv.push nd hchild (by simp [nd, NNFNode.arity]) (fun _ h => by simp [nd] at h) hdetNew
    have hgetIdx : nodes1[idx]? = some (.orNode [cur, c]) := by simp [nodes1, idx, nd]
    have hidxLt : idx < nodes1.length := by simp [nodes1, idx]
    have hevalIdx : ∀ x, evalAt nodes1 x idx = (evalAt nodes x cur || evalAt nodes x c) := by
      intro x
      rw [evalAt_orNode hgetIdx hchild]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      dsimp only [nodes1]
      rw [evalAt_append_prefix nodes [nd] x cur hcur, evalAt_append_prefix nodes [nd] x c hcLt]
    have hvarsIdx : varsAt nodes1 idx = varsAt nodes cur ∪ varsAt nodes c := by
      rw [varsAt_orNode hgetIdx hchild]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      dsimp only [nodes1]
      rw [varsAt_append_prefix nodes [nd] cur hcur, varsAt_append_prefix nodes [nd] c hcLt]
    have hrestLt : ∀ d ∈ rest, d < nodes1.length := fun d hd => by
      have := hks d (List.mem_cons_of_mem _ hd); simp [nodes1]; omega
    have hdetIdx : ∀ d ∈ rest, ∀ x, ¬(evalAt nodes1 x idx = true ∧ evalAt nodes1 x d = true) := by
      intro d hd x hboth
      have hdLt := hks d (List.mem_cons_of_mem _ hd)
      rw [hevalIdx x] at hboth
      change ((evalAt nodes x cur || evalAt nodes x c) = true ∧
        evalAt (nodes ++ [nd]) x d = true) at hboth
      rw [evalAt_append_prefix nodes [nd] x d hdLt, Bool.or_eq_true] at hboth
      rcases hboth with ⟨hcur_or_c, hdT⟩
      rcases hcur_or_c with hcurT | hcT
      · exact hdetCur d (List.mem_cons_of_mem _ hd) x ⟨hcurT, hdT⟩
      · rcases List.getElem_of_mem hd with ⟨k, hk, rfl⟩
        exact hdetKs ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) x ⟨hcT, hdT⟩
    have hdetRest : ∀ p q : Fin rest.length, p.val < q.val →
        ∀ x, ¬(evalAt nodes1 x rest[p] = true ∧ evalAt nodes1 x rest[q] = true) := by
      intro p q hpq x
      have hpLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem p.isLt))
      have hqLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem q.isLt))
      change ¬(evalAt (nodes ++ [nd]) x rest[p] = true ∧ evalAt (nodes ++ [nd]) x rest[q] = true)
      rw [evalAt_append_prefix nodes [nd] x rest[p] hpLt,
        evalAt_append_prefix nodes [nd] x rest[q] hqLt]
      exact hdetKs ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (by simpa using hpq) x
    have hrec := ih nodes1 idx hinv1 hidxLt hrestLt hdetIdx hdetRest
    rcases hrec with ⟨⟨ext, hextEq, hextLen⟩, hinvRes, hresLt, hevRes, hvarsRes⟩
    refine ⟨⟨nd :: ext, ?_, by simp [hextLen]⟩, hinvRes, hresLt, ?_, ?_⟩
    · simp only [foldBinOr]; rw [hextEq]; simp [nodes1]
    · intro x
      change evalAt (foldBinOr nodes1 idx rest).1 x (foldBinOr nodes1 idx rest).2 = _
      rw [hevRes x, hevalIdx x, List.any_cons, Bool.or_assoc]
      congr 2
      exact listAnyCongr fun d hd =>
        evalAt_append_prefix nodes [nd] x d (hks d (List.mem_cons_of_mem _ hd))
    · change varsAt (foldBinOr nodes1 idx rest).1 (foldBinOr nodes1 idx rest).2 = _
      rw [hvarsRes, hvarsIdx]
      have hcongr : unionFinsets rest (varsAt nodes1) = unionFinsets rest (varsAt nodes) :=
        unionFinsets_congr fun d hd =>
          varsAt_append_prefix nodes [nd] d (hks d (List.mem_cons_of_mem _ hd))
      rw [hcongr]
      change (varsAt nodes cur ∪ varsAt nodes c) ∪ unionFinsets rest (varsAt nodes) =
        varsAt nodes cur ∪ (varsAt nodes c ∪ unionFinsets rest (varsAt nodes))
      exact Finset.union_assoc _ _ _

/-- Processes one original node `nd` during binarization, returning the updated binary node table
and the new root index representing `nd`. -/
def binarizeOneNode {n : Nat} (acc : List (NNFNode n)) (idxMap : List Nat) (nd : NNFNode n) :
    List (NNFNode n) × Nat :=
  match nd with
  | .const b => (acc ++ [.const b], acc.length)
  | .lit v pos => (acc ++ [.lit v pos], acc.length)
  | .andNode kids =>
    let mkids := kids.map fun c => idxMap.getD c 0
    match mkids with
    | [] => (acc ++ [.const true], acc.length)
    | [a] => (acc, a)
    | a :: rest => foldBinAnd acc a rest
  | .orNode kids =>
    let mkids := kids.map fun c => idxMap.getD c 0
    match mkids with
    | [] => (acc ++ [.const false], acc.length)
    | [a] => (acc, a)
    | a :: rest => foldBinOr acc a rest

/-- Iteratively binarizes the first `k` vertices of `nodes`, returning `(binNodes, idxMap)`. -/
def binarizePrefix {n : Nat} (nodes : List (NNFNode n)) : Nat → List (NNFNode n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
    let (acc, idxMap) := binarizePrefix nodes k
    match nodes[k]? with
    | none => (acc, idxMap)
    | some nd =>
      let (acc', idx') := binarizeOneNode acc idxMap nd
      (acc', idxMap ++ [idx'])

/-- Linear-size binarization of an arbitrary-arity `DM02.NNF` DAG into an arity-`≤ 2` `NNF`. -/
def binarizeDDNNF {n : Nat} (G : NNF n) : NNF n :=
  let (binNodes, idxMap) := binarizePrefix G.nodes G.nodes.length
  ⟨binNodes, idxMap.getD G.root 0⟩

/-- Helper: `(l ++ [a]).getD i 0` splits cleanly at `i < l.length` vs `i = l.length`. -/
private theorem getD_append_singleton_lt (l : List Nat) (a : Nat) {i : Nat} (hi : i < l.length) :
    (l ++ [a]).getD i 0 = l.getD i 0 := by
  simp [List.getD, List.getElem?_append_left hi]

/-- Helper: `(l ++ [a]).getD l.length 0 = a`. -/
private theorem getD_append_singleton_eq (l : List Nat) (a : Nat) :
    (l ++ [a]).getD l.length 0 = a := by
  simp [List.getD]

/-- Prefix invariant for `binarizePrefix` (using `getD` to avoid dependent indexing). -/
private theorem binarizePrefix_spec {n : Nat} {G : NNF n} (hG : IsDDNNF G) :
    ∀ k ≤ G.nodes.length,
      let st := binarizePrefix G.nodes k
      BinTableInv st.1 ∧
      st.2.length = k ∧
      st.1.length ≤ k + ((G.nodes.take k).map NNFNode.arity).sum ∧
      ∀ i < k,
        st.2.getD i 0 < st.1.length ∧
        (∀ x, evalAt st.1 x (st.2.getD i 0) = evalAt G.nodes x i) ∧
        varsAt st.1 (st.2.getD i 0) = varsAt G.nodes i := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨fun i _ h => by simp [binarizePrefix] at h,
      fun i _ h => by simp [binarizePrefix] at h,
      fun i _ h => by simp [binarizePrefix] at h,
      fun i _ h => by simp [binarizePrefix] at h⟩,
      rfl, by simp [binarizePrefix], fun i hi => by omega⟩
  | succ k ih =>
    have hkLt : k < G.nodes.length := by omega
    have hprev := ih (by omega)
    rcases hprev with ⟨hinv, hmapLen, hsz, hmapSpec⟩
    set st := binarizePrefix G.nodes k
    have hndSome : G.nodes[k]? = some (G.nodes[k]'hkLt) := List.getElem?_eq_getElem hkLt
    set nd := G.nodes[k]'hkLt
    have hwfK : ∀ c ∈ nd.children, c < k := hG.1.2 k nd hndSome
    have htake : G.nodes.take (k + 1) = G.nodes.take k ++ [nd] := by
      rw [List.take_add_one, hndSome, Option.toList_some]
    have hsumTake : ((G.nodes.take (k + 1)).map NNFNode.arity).sum =
        ((G.nodes.take k).map NNFNode.arity).sum + nd.arity := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hstep : binarizePrefix G.nodes (k + 1) =
        let p := binarizeOneNode st.1 st.2 nd
        (p.1, st.2 ++ [p.2]) := by
      simp [binarizePrefix, st, hndSome]
    have hcore :
        let p := binarizeOneNode st.1 st.2 nd
        (∃ ext, p.1 = st.1 ++ ext ∧ ext.length ≤ 1 + nd.arity) ∧
        BinTableInv p.1 ∧
        p.2 < p.1.length ∧
        (∀ x, evalAt p.1 x p.2 = evalAt G.nodes x k) ∧
        varsAt p.1 p.2 = varsAt G.nodes k := by
      cases hndEq : nd with
      | const b =>
        have hndK : G.nodes[k]? = some (.const b) := by rwa [hndEq] at hndSome
        have hinv' : BinTableInv (st.1 ++ [.const b]) :=
          hinv.push (.const b) (fun _ h => by simp [NNFNode.children] at h)
            (by simp [NNFNode.arity]) (fun _ h => by cases h) (fun _ h => by cases h)
        have hgetEnd : (st.1 ++ [.const b])[st.1.length]? = some (.const b) := by simp
        refine ⟨⟨[.const b], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode], ?_, ?_⟩
        · intro x; dsimp only [binarizeOneNode]
          rw [evalAt_const _ _ hgetEnd, evalAt_const _ _ hndK]
        · dsimp only [binarizeOneNode]
          rw [varsAt_const _ hgetEnd, varsAt_const _ hndK]
      | lit v pos =>
        have hndK : G.nodes[k]? = some (.lit v pos) := by rwa [hndEq] at hndSome
        have hinv' : BinTableInv (st.1 ++ [.lit v pos]) :=
          hinv.push (.lit v pos) (fun _ h => by simp [NNFNode.children] at h)
            (by simp [NNFNode.arity]) (fun _ h => by cases h) (fun _ h => by cases h)
        have hgetEnd : (st.1 ++ [.lit v pos])[st.1.length]? = some (.lit v pos) := by simp
        refine ⟨⟨[.lit v pos], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode], ?_, ?_⟩
        · intro x; dsimp only [binarizeOneNode]
          rw [evalAt_lit _ _ hgetEnd, evalAt_lit _ _ hndK]
        · dsimp only [binarizeOneNode]
          rw [varsAt_lit _ hgetEnd, varsAt_lit _ hndK]
      | andNode kids =>
        have hndK : G.nodes[k]? = some (.andNode kids) := by rwa [hndEq] at hndSome
        have hkidsLt : ∀ c ∈ kids, c < k := by rw [hndEq] at hwfK; exact hwfK
        have hdecK : ∀ p q : Fin kids.length, p.val < q.val →
            Disjoint (varsAt G.nodes kids[p]) (varsAt G.nodes kids[q]) :=
          hG.2.1 k kids hndK
        cases kids with
        | nil =>
          have hinv' : BinTableInv (st.1 ++ [.const true]) :=
            hinv.push (.const true) (fun _ h => by simp [NNFNode.children] at h)
              (by simp [NNFNode.arity]) (fun _ h => by cases h) (fun _ h => by cases h)
          have hgetEnd : (st.1 ++ [.const true])[st.1.length]? = some (.const true) := by simp
          refine ⟨⟨[.const true], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode],
            ?_, ?_⟩
          · intro x; simp only [binarizeOneNode, List.map_nil]
            rw [evalAt_const _ _ hgetEnd, evalAt_andNode hndK hkidsLt]; rfl
          · simp only [binarizeOneNode, List.map_nil]
            rw [varsAt_const _ hgetEnd, varsAt_andNode hndK hkidsLt]; rfl
        | cons c0 rest =>
          have hc0Lt : c0 < k := hkidsLt c0 (List.mem_cons_self ..)
          have hsp0 := hmapSpec c0 hc0Lt
          cases rest with
          | nil =>
            refine ⟨⟨[], by simp [binarizeOneNode], by simp [NNFNode.arity]⟩, hinv, ?_, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]; exact hsp0.1
            · intro x; simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.1 x, evalAt_andNode hndK hkidsLt]; simp
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.2, varsAt_andNode hndK hkidsLt]; simp [unionFinsets]
          | cons c1 tail =>
            set mrest := (c1 :: tail).map fun c => st.2.getD c 0
            have hmrestLt : ∀ d ∈ mrest, d < st.1.length := by
              intro d hd
              rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              exact (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hcMem))).1
            have hdisj0 : ∀ d ∈ mrest, Disjoint (varsAt st.1 (st.2.getD c0 0)) (varsAt st.1 d) := by
              intro d hd
              rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              rcases List.getElem_of_mem hcMem with ⟨j, hj, rfl⟩
              have hcK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
              rw [hsp0.2.2, (hmapSpec _ hcK).2.2]
              exact hdecK ⟨0, by simp⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ (by simp)
            have hdisjRest : ∀ p q : Fin mrest.length, p.val < q.val →
                Disjoint (varsAt st.1 mrest[p]) (varsAt st.1 mrest[q]) := by
              intro p q hpq
              have hpLen : p.val < (c1 :: tail).length := by simpa [mrest] using p.isLt
              have hqLen : q.val < (c1 :: tail).length := by simpa [mrest] using q.isLt
              have hpK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hpLen))
              have hqK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hqLen))
              have hmp : mrest[p] = st.2.getD ((c1 :: tail)[p.val]'hpLen) 0 := by
                change ((c1 :: tail).map fun c => st.2.getD c 0)[p.val]'p.isLt = _
                exact List.getElem_map _
              have hmq : mrest[q] = st.2.getD ((c1 :: tail)[q.val]'hqLen) 0 := by
                change ((c1 :: tail).map fun c => st.2.getD c 0)[q.val]'q.isLt = _
                exact List.getElem_map _
              rw [hmp, hmq, (hmapSpec _ hpK).2.2, (hmapSpec _ hqK).2.2]
              exact hdecK ⟨p.val + 1, Nat.succ_lt_succ hpLen⟩ ⟨q.val + 1, Nat.succ_lt_succ hqLen⟩
                (by simpa using hpq)
            have hfold := foldBinAnd_spec st.1 (st.2.getD c0 0) mrest hinv
              hsp0.1 hmrestLt hdisj0 hdisjRest
            rcases hfold with ⟨⟨ext, hextEq, hextLen⟩, hinvF, hresLt, hevF, hvarsF⟩
            refine ⟨⟨ext, ?_, by simp [hextLen, mrest, NNFNode.arity]; omega⟩, hinvF, hresLt, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons]; exact hextEq
            · intro x
              change evalAt (foldBinAnd st.1 (st.2.getD c0 0) mrest).1 x
                (foldBinAnd st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hevF x, hsp0.2.1 x, evalAt_andNode hndK hkidsLt, List.all_cons]
              congr 1
              simp only [mrest, List.all_map]
              exact listAllCongr fun c hc =>
                (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.1 x
            · change varsAt (foldBinAnd st.1 (st.2.getD c0 0) mrest).1
                (foldBinAnd st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hvarsF, hsp0.2.2, varsAt_andNode hndK hkidsLt]
              change varsAt G.nodes c0 ∪ unionFinsets mrest (varsAt st.1) =
                varsAt G.nodes c0 ∪ unionFinsets (c1 :: tail) (varsAt G.nodes)
              congr 1
              ext v; simp only [mem_unionFinsets, mrest, List.mem_map]
              constructor
              · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2] at hv
                exact ⟨c, hc, hv⟩
              · rintro ⟨c, hc, hv⟩
                refine ⟨st.2.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2]; exact hv
      | orNode kids =>
        have hndK : G.nodes[k]? = some (.orNode kids) := by rwa [hndEq] at hndSome
        have hkidsLt : ∀ c ∈ kids, c < k := by rw [hndEq] at hwfK; exact hwfK
        have hdetK : ∀ p q : Fin kids.length, p.val < q.val →
            ∀ x, ¬(evalAt G.nodes x kids[p] = true ∧ evalAt G.nodes x kids[q] = true) :=
          hG.2.2 k kids hndK
        cases kids with
        | nil =>
          have hinv' : BinTableInv (st.1 ++ [.const false]) :=
            hinv.push (.const false) (fun _ h => by simp [NNFNode.children] at h)
              (by simp [NNFNode.arity]) (fun _ h => by cases h) (fun _ h => by cases h)
          have hgetEnd : (st.1 ++ [.const false])[st.1.length]? = some (.const false) := by simp
          refine ⟨⟨[.const false], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode],
            ?_, ?_⟩
          · intro x; simp only [binarizeOneNode, List.map_nil]
            rw [evalAt_const _ _ hgetEnd, evalAt_orNode hndK hkidsLt]; rfl
          · simp only [binarizeOneNode, List.map_nil]
            rw [varsAt_const _ hgetEnd, varsAt_orNode hndK hkidsLt]; rfl
        | cons c0 rest =>
          have hc0Lt : c0 < k := hkidsLt c0 (List.mem_cons_self ..)
          have hsp0 := hmapSpec c0 hc0Lt
          cases rest with
          | nil =>
            refine ⟨⟨[], by simp [binarizeOneNode], by simp [NNFNode.arity]⟩, hinv, ?_, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]; exact hsp0.1
            · intro x; simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.1 x, evalAt_orNode hndK hkidsLt]; simp
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.2, varsAt_orNode hndK hkidsLt]; simp [unionFinsets]
          | cons c1 tail =>
            set mrest := (c1 :: tail).map fun c => st.2.getD c 0
            have hmrestLt : ∀ d ∈ mrest, d < st.1.length := by
              intro d hd
              rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              exact (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hcMem))).1
            have hdet0 : ∀ d ∈ mrest, ∀ x,
                ¬(evalAt st.1 x (st.2.getD c0 0) = true ∧ evalAt st.1 x d = true) := by
              intro d hd x
              rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              rcases List.getElem_of_mem hcMem with ⟨j, hj, rfl⟩
              have hcK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
              rw [hsp0.2.1 x, (hmapSpec _ hcK).2.1 x]
              exact hdetK ⟨0, by simp⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ (by simp) x
            have hdetRest : ∀ p q : Fin mrest.length, p.val < q.val →
                ∀ x, ¬(evalAt st.1 x mrest[p] = true ∧ evalAt st.1 x mrest[q] = true) := by
              intro p q hpq x
              have hpLen : p.val < (c1 :: tail).length := by simpa [mrest] using p.isLt
              have hqLen : q.val < (c1 :: tail).length := by simpa [mrest] using q.isLt
              have hpK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hpLen))
              have hqK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hqLen))
              have hmp : mrest[p] = st.2.getD ((c1 :: tail)[p.val]'hpLen) 0 := by
                change ((c1 :: tail).map fun c => st.2.getD c 0)[p.val]'p.isLt = _
                exact List.getElem_map _
              have hmq : mrest[q] = st.2.getD ((c1 :: tail)[q.val]'hqLen) 0 := by
                change ((c1 :: tail).map fun c => st.2.getD c 0)[q.val]'q.isLt = _
                exact List.getElem_map _
              rw [hmp, hmq, (hmapSpec _ hpK).2.1 x, (hmapSpec _ hqK).2.1 x]
              exact hdetK ⟨p.val + 1, Nat.succ_lt_succ hpLen⟩ ⟨q.val + 1, Nat.succ_lt_succ hqLen⟩
                (by simpa using hpq) x
            have hfold := foldBinOr_spec st.1 (st.2.getD c0 0) mrest hinv
              hsp0.1 hmrestLt hdet0 hdetRest
            rcases hfold with ⟨⟨ext, hextEq, hextLen⟩, hinvF, hresLt, hevF, hvarsF⟩
            refine ⟨⟨ext, ?_, by simp [hextLen, mrest, NNFNode.arity]; omega⟩, hinvF, hresLt, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons]; exact hextEq
            · intro x
              change evalAt (foldBinOr st.1 (st.2.getD c0 0) mrest).1 x
                (foldBinOr st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hevF x, hsp0.2.1 x, evalAt_orNode hndK hkidsLt, List.any_cons]
              congr 1
              simp only [mrest, List.any_map]
              exact listAnyCongr fun c hc =>
                (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.1 x
            · change varsAt (foldBinOr st.1 (st.2.getD c0 0) mrest).1
                (foldBinOr st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hvarsF, hsp0.2.2, varsAt_orNode hndK hkidsLt]
              change varsAt G.nodes c0 ∪ unionFinsets mrest (varsAt st.1) =
                varsAt G.nodes c0 ∪ unionFinsets (c1 :: tail) (varsAt G.nodes)
              congr 1
              ext v; simp only [mem_unionFinsets, mrest, List.mem_map]
              constructor
              · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2] at hv
                exact ⟨c, hc, hv⟩
              · rintro ⟨c, hc, hv⟩
                refine ⟨st.2.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2]; exact hv
    rcases hcore with ⟨⟨ext, hextEq, hextLen⟩, hinvP, hidxP, hevP, hvarsP⟩
    rw [hstep]
    refine ⟨hinvP, by simp [hmapLen], ?_, ?_⟩
    · rw [hextEq, List.length_append, hsumTake]; omega
    · intro i hi
      by_cases hik : i < k
      · have hgi : (st.2 ++ [(binarizeOneNode st.1 st.2 nd).2]).getD i 0 = st.2.getD i 0 :=
          getD_append_singleton_lt st.2 _ (by omega)
        have hsp := hmapSpec i hik
        rw [hgi, hextEq]
        refine ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix st.1 ext x _ hsp.1]; exact hsp.2.1 x,
          by rw [varsAt_append_prefix st.1 ext _ hsp.1]; exact hsp.2.2⟩
      · have hieq : i = k := by omega
        subst i
        have hgi : (st.2 ++ [(binarizeOneNode st.1 st.2 nd).2]).getD k 0 =
            (binarizeOneNode st.1 st.2 nd).2 := by
          rw [← hmapLen]; exact getD_append_singleton_eq st.2 _
        rw [hgi]
        exact ⟨hidxP, hevP, hvarsP⟩

/-- **Linear-Size Binarization Specification:** every arbitrary-arity `DM02.IsDDNNF` DAG `G`
binarizes to an arity-`≤ 2` `d-DNNF` of size `≤ G.edgeSize` with identical semantics. -/
theorem binarizeDDNNF_spec {n : Nat} {G : NNF n} (hG : IsDDNNF G) :
    IsArityLeTwoDDNNF (binarizeDDNNF G) ∧
    (binarizeDDNNF G).size ≤ G.edgeSize ∧
    ∀ x : Fin n → Bool, evalNNF (binarizeDDNNF G) x = evalNNF G x := by
  have hpref := binarizePrefix_spec hG G.nodes.length (Nat.le_refl _)
  rcases hpref with ⟨hinv, _, hsz, hmapSpec⟩
  have hspR := hmapSpec G.root hG.1.1
  refine ⟨⟨⟨⟨hspR.1, hinv.wf⟩, hinv.dec, hinv.det⟩, hinv.ar⟩, ?_, hspR.2.1⟩
  change (binarizePrefix G.nodes G.nodes.length).1.length ≤
    G.nodes.length + (G.nodes.map NNFNode.arity).sum
  simpa [List.take_length] using hsz

/-! ## Section 3: Self-Contained Heavy-Child Peeling (`Theorem 1`, Bova et al. 2016 / `dCM20`) -/

/-- Any light subset `S ⊆ U` (`3 * |S| ≤ 2 * n`) inside a set `U` with `(n + 2) / 3 ≤ |U|`
(for `2 ≤ n`) extends to a balanced subset `S ⊆ X1 ⊆ U` (`n ≤ 3 * |X1| ≤ 2 * n`). -/
theorem exists_balanced_superset {n : Nat} (hn : 2 ≤ n) {S U : Finset (Fin n)}
    (hSU : S ⊆ U) (hS : 3 * S.card ≤ 2 * n) (hU : (n + 2) / 3 ≤ U.card) :
    ∃ X1 : Finset (Fin n), S ⊆ X1 ∧ X1 ⊆ U ∧ n ≤ 3 * X1.card ∧ 3 * X1.card ≤ 2 * n := by
  by_cases hge : n ≤ 3 * S.card
  · exact ⟨S, Finset.Subset.refl _, hSU, hge, hS⟩
  · set k := (n + 2) / 3
    have hkBounds : n ≤ 3 * k ∧ 3 * k ≤ 2 * n := by omega
    have hSk : S.card < k := by omega
    have hrem : k - S.card ≤ (U \ S).card := by
      rw [Finset.card_sdiff_of_subset hSU]; omega
    rcases Finset.exists_subset_card_eq hrem with ⟨T, hTU, hTcard⟩
    have hdisj : Disjoint S T := Finset.disjoint_sdiff.mono_right hTU
    refine ⟨S ∪ T, Finset.subset_union_left,
      Finset.union_subset hSU (hTU.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega

/-- Any Boolean function depending only on a light variable set `S` (`3 * |S| ≤ 2 * n`, `n ≥ 2`)
is represented by a single balanced combinatorial rectangle. -/
theorem light_fn_is_balanced_rect {n : Nat} (hn : 2 ≤ n) (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hS : 3 * S.card ≤ 2 * n) (hdep : DependsOnlyOn f S) :
    ∃ r : CombRect n, r.IsBalanced ∧ ∀ x, r.eval x = f x := by
  have hU : (n + 2) / 3 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rcases exists_balanced_superset hn (Finset.subset_univ S) hS hU with ⟨X1, hSX1, _, h1, h2⟩
  refine ⟨{
    X1 := X1
    X2 := Finset.univ \ X1
    disj := Finset.disjoint_sdiff
    union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ X1)
    rho1 := f
    rho2 := fun _ => true
    dep1 := hdep.mono hSX1
    dep2 := dependsOnlyOn_const true _ }, ⟨h1, h2⟩, fun x => by simp [CombRect.eval]⟩

/-- Reachability from vertex `w` down to target vertex `u` in an `NNF` table. -/
def reaches {n : Nat} (nodes : List (NNFNode n)) (u : Nat) (w : Nat) : Bool :=
  if w = u then true
  else match nodes[w]? with
    | some (.andNode kids) => kids.any fun c => if _h : c < w then reaches nodes u c else false
    | some (.orNode kids) => kids.any fun c => if _h : c < w then reaches nodes u c else false
    | _ => false
termination_by w

/-- If vertex `w` cannot reach `u`, replacing vertex `u` does not change `evalAt` at `w`. -/
private theorem evalAt_eq_of_reaches_false {n : Nat} {nodes nodes' : List (NNFNode n)}
    (hwf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i)
    {u : Nat} (hagree : ∀ v, v ≠ u → nodes'[v]? = nodes[v]?)
    (x : Fin n → Bool) :
    ∀ w, reaches nodes u w = false → evalAt nodes' x w = evalAt nodes x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hnr
    have hwu : w ≠ u := by
      intro heq; subst heq; rw [reaches] at hnr; simp at hnr
    rw [reaches] at hnr; simp only [hwu, ↓reduceIte] at hnr
    rw [evalAt, evalAt, hagree w hwu]
    cases hnd : nodes[w]? with
    | none => rfl
    | some nd =>
      rw [hnd] at hnr
      cases nd with
      | const _ | lit _ _ => rfl
      | andNode kids =>
        dsimp only at hnr
        have hlt := hwf w (NNFNode.andNode kids) hnd
        refine listAllCongr fun c hc => ?_
        have hcw : c < w := hlt c hc
        simp only [hcw, ↓reduceDIte]
        have hnrc : reaches nodes u c = false := by
          cases hrc : reaches nodes u c
          · rfl
          · exfalso
            have : (kids.any fun d => if _h : d < w then reaches nodes u d else false) = true :=
              List.any_eq_true.2 ⟨c, hc, by simp [hcw, hrc]⟩
            rw [this] at hnr; cases hnr
        exact ih c hcw hnrc
      | orNode kids =>
        dsimp only at hnr
        have hlt := hwf w (NNFNode.orNode kids) hnd
        refine listAnyCongr fun c hc => ?_
        have hcw : c < w := hlt c hc
        simp only [hcw, ↓reduceDIte]
        have hnrc : reaches nodes u c = false := by
          cases hrc : reaches nodes u c
          · rfl
          · exfalso
            have : (kids.any fun d => if _h : d < w then reaches nodes u d else false) = true :=
              List.any_eq_true.2 ⟨c, hc, by simp [hcw, hrc]⟩
            rw [this] at hnr; cases hnr
        exact ih c hcw hnrc

/-- If `w` reaches `u`, then `varsAt nodes u ⊆ varsAt nodes w`. -/
private theorem varsAt_subset_of_reaches_true {n : Nat} {G : NNF n} (hwf : WellFormed G)
    {u : Nat} : ∀ w, reaches G.nodes u w = true → varsAt G.nodes u ⊆ varsAt G.nodes w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hr
    by_cases hwu : w = u
    · subst hwu; exact Finset.Subset.refl _
    · rw [reaches] at hr; simp only [hwu, ↓reduceIte] at hr
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hr; cases hr
      | some nd =>
        rw [hnd] at hr
        cases nd with
        | const _ | lit _ _ => cases hr
        | andNode kids =>
          rcases List.any_eq_true.1 hr with ⟨c, hc, hrc⟩
          have hcw : c < w := hwf.2 w (.andNode kids) hnd c hc
          simp only [hcw, ↓reduceDIte] at hrc
          exact (ih c hcw hrc).trans (varsAt_child_subset hwf hnd hc)
        | orNode kids =>
          rcases List.any_eq_true.1 hr with ⟨c, hc, hrc⟩
          have hcw : c < w := hwf.2 w (.orNode kids) hnd c hc
          simp only [hcw, ↓reduceDIte] at hrc
          exact (ih c hcw hrc).trans (varsAt_child_subset hwf hnd hc)

/-- Replaces node `u` in `G` with `nd'` (preserving `nodes.length` and `root`). -/
def replaceNode {n : Nat} (G : NNF n) (u : Nat) (nd' : NNFNode n) : NNF n :=
  ⟨G.nodes.set u nd', G.root⟩

/-- Replacing vertex `u` leaves `evalAt` and `varsAt` unchanged at all vertices `v < u`. -/
private theorem replaceNode_agree_lt {n : Nat} (G : NNF n) (u : Nat) (nd' : NNFNode n) :
    ∀ v < u, (∀ x, evalAt (replaceNode G u nd').nodes x v = evalAt G.nodes x v) ∧
      varsAt (replaceNode G u nd').nodes v = varsAt G.nodes v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hvu
    have hgv : (replaceNode G u nd').nodes[v]? = G.nodes[v]? :=
      List.getElem?_set_ne (by omega)
    constructor
    · intro x; rw [evalAt, evalAt, hgv]
      cases G.nodes[v]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids =>
          refine listAllCongr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).1 x
          · simp [hcv]
        | orNode kids =>
          refine listAnyCongr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).1 x
          · simp [hcv]
    · rw [varsAt, varsAt, hgv]
      cases G.nodes[v]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids | orNode kids =>
          refine unionFinsets_congr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).2
          · simp [hcv]

/-- The finite set of heavy vertex indices (`2 * n < 3 * |varsAt G.nodes i|`) in `G`. -/
def heavySet {n : Nat} (G : NNF n) : Finset Nat :=
  (Finset.range G.nodes.length).filter fun i => 2 * n < 3 * (varsAt G.nodes i).card

/-- Vertex `0` in any well-formed `NNF` on `n ≥ 2` variables has no children, hence at most `1`
variable, and is therefore never heavy. -/
theorem zero_not_mem_heavySet {n : Nat} (hn : 2 ≤ n) {G : NNF n} (hwf : WellFormed G) :
    0 ∉ heavySet G := by
  intro h0
  simp only [heavySet, Finset.mem_filter, Finset.mem_range] at h0
  rcases h0 with ⟨hpos, hheavy⟩
  cases hnd : G.nodes[0]? with
  | none =>
    have hsome := List.getElem?_eq_getElem hpos
    rw [hnd] at hsome; cases hsome
  | some nd =>
    have hnoChild : nd.children = [] := by
      cases hch : nd.children with
      | nil => rfl
      | cons c _ =>
        have hlt := hwf.2 0 nd hnd c (by simp [hch])
        omega
    cases nd with
    | const b => rw [varsAt_const G.nodes hnd] at hheavy; simp at hheavy
    | lit v pos => rw [varsAt_lit G.nodes hnd] at hheavy; simp at hheavy; omega
    | andNode kids =>
      simp [NNFNode.children] at hnoChild; subst hnoChild
      rw [varsAt_andNode hnd (fun _ h => by simp at h)] at hheavy
      simp [unionFinsets] at hheavy
    | orNode kids =>
      simp [NNFNode.children] at hnoChild; subst hnoChild
      rw [varsAt_orNode hnd (fun _ h => by simp at h)] at hheavy
      simp [unionFinsets] at hheavy

/-- For `n ≥ 2` and any well-formed `NNF` `G`, `1 + (heavySet G).card ≤ G.size`. -/
theorem heavySet_card_add_one_le_size {n : Nat} (hn : 2 ≤ n) {G : NNF n} (hwf : WellFormed G) :
    1 + (heavySet G).card ≤ G.size := by
  have hpos : 0 < G.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1
  have hsub : heavySet G ⊆ (Finset.range G.nodes.length).erase 0 := by
    intro i hi
    refine Finset.mem_erase.2 ⟨?_, (Finset.mem_filter.1 hi).1⟩
    intro h0; subst h0; exact zero_not_mem_heavySet hn hwf hi
  have hcard : (heavySet G).card ≤ ((Finset.range G.nodes.length).erase 0).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 hpos), Finset.card_range] at hcard
  change 1 + (heavySet G).card ≤ G.nodes.length
  omega

/-- Monotonicity of `evalAt` and `varsAt` under replacing vertex `u` with a strictly smaller node
`nd'` whose evaluation implies `evalAt G.nodes · u` and whose variables lie in `varsAt G.nodes u`. -/
private theorem replaceNode_monotone {n : Nat} {G : NNF n} (hG : IsArityLeTwoDDNNF G)
    {u : Nat} (hu : u < G.nodes.length) {nd' : NNFNode n}
    (hchild' : ∀ c ∈ nd'.children, c < u)
    (har' : nd'.arity ≤ 2)
    (hdec' : ∀ ks, nd' = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        Disjoint (varsAt G.nodes ks[p]) (varsAt G.nodes ks[q]))
    (hdet' : ∀ ks, nd' = .orNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        ∀ x, ¬(evalAt G.nodes x ks[p] = true ∧ evalAt G.nodes x ks[q] = true))
    (hevalU : ∀ x, evalAt (replaceNode G u nd').nodes x u = true → evalAt G.nodes x u = true)
    (hvarsU : varsAt (replaceNode G u nd').nodes u ⊆ varsAt G.nodes u) :
    let G' := replaceNode G u nd'
    (∀ w x, evalAt G'.nodes x w = true → evalAt G.nodes x w = true) ∧
    (∀ w, varsAt G'.nodes w ⊆ varsAt G.nodes w) ∧
    IsArityLeTwoDDNNF G' := by
  set G' := replaceNode G u nd'
  have hlen : G'.nodes.length = G.nodes.length := List.length_set ..
  have hgetNe : ∀ v, v ≠ u → G'.nodes[v]? = G.nodes[v]? := fun v hv =>
    List.getElem?_set_ne hv.symm
  have hgetEq : G'.nodes[u]? = some nd' := List.getElem?_set_self hu
  have hltU := replaceNode_agree_lt G u nd'
  have hwf' : WellFormed G' := by
    refine ⟨by rw [hlen]; exact hG.1.1.1, fun i nd hnd c hc => ?_⟩
    by_cases hiu : i = u
    · rcases hiu with rfl; rw [hgetEq, Option.some.injEq] at hnd; subst hnd; exact hchild' c hc
    · rw [hgetNe i hiu] at hnd; exact hG.1.1.2 i nd hnd c hc
  have hmonoEval : ∀ w x, evalAt G'.nodes x w = true → evalAt G.nodes x w = true := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x hw'
      by_cases hwu : w = u
      · rcases hwu with rfl; exact hevalU x hw'
      · rw [evalAt, hgetNe w hwu] at hw'
        rw [evalAt]
        cases hnd : G.nodes[w]? with
        | none => rw [hnd] at hw'; cases hw'
        | some nd =>
          rw [hnd] at hw'
          cases nd with
          | const _ | lit _ _ => exact hw'
          | andNode kids =>
            rw [List.all_eq_true] at hw' ⊢
            intro c hc
            have hcw := hG.1.1.2 w (.andNode kids) hnd c hc
            have hc' := hw' c hc
            simp only [hcw, ↓reduceDIte] at hc' ⊢
            exact ih c hcw x hc'
          | orNode kids =>
            rw [List.any_eq_true] at hw' ⊢
            rcases hw' with ⟨c, hc, hc'⟩
            have hcw := hG.1.1.2 w (.orNode kids) hnd c hc
            simp only [hcw, ↓reduceDIte] at hc'
            exact ⟨c, hc, by simp only [hcw, ↓reduceDIte]; exact ih c hcw x hc'⟩
  have hmonoVars : ∀ w, varsAt G'.nodes w ⊆ varsAt G.nodes w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      by_cases hwu : w = u
      · rcases hwu with rfl; exact hvarsU
      · rw [varsAt, varsAt, hgetNe w hwu]
        cases hnd : G.nodes[w]? with
        | none => exact Finset.Subset.refl _
        | some nd =>
          cases nd with
          | const _ | lit _ _ => exact Finset.Subset.refl _
          | andNode kids | orNode kids =>
            intro v hv
            rw [mem_unionFinsets] at hv ⊢
            rcases hv with ⟨c, hc, hvc⟩
            refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hvc ⊢; exact ih c hcw hvc
            · simp [hcw] at hvc
  have hdecG' : IsDecomposable G' := by
    intro i ks hnd p q hpq
    by_cases hiu : i = u
    · subst i; rw [hgetEq, Option.some.injEq] at hnd
      have hpLt : ks[p] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem p.isLt)
      have hqLt : ks[q] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem q.isLt)
      rw [(hltU _ hpLt).2, (hltU _ hqLt).2]
      exact hdec' ks hnd p q hpq
    · rw [hgetNe i hiu] at hnd
      exact (hG.1.2.1 i ks hnd p q hpq).mono (hmonoVars _) (hmonoVars _)
  have hdetG' : IsDeterministic G' := by
    intro i ks hnd p q hpq x hboth
    by_cases hiu : i = u
    · subst i; rw [hgetEq, Option.some.injEq] at hnd
      have hpLt : ks[p] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem p.isLt)
      have hqLt : ks[q] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem q.isLt)
      rw [(hltU _ hpLt).1 x, (hltU _ hqLt).1 x] at hboth
      exact hdet' ks hnd p q hpq x hboth
    · rw [hgetNe i hiu] at hnd
      exact hG.1.2.2 i ks hnd p q hpq x ⟨hmonoEval _ x hboth.1, hmonoEval _ x hboth.2⟩
  have harG' : IsArityLeTwo G' := by
    intro i nd hnd
    by_cases hiu : i = u
    · rcases hiu with rfl; rw [hgetEq, Option.some.injEq] at hnd; subst hnd; exact har'
    · rw [hgetNe i hiu] at hnd; exact hG.2 i nd hnd
  exact ⟨hmonoEval, hmonoVars, ⟨⟨hwf', hdecG', hdetG'⟩, harG'⟩⟩

/-- **BCMS16 Shared-Node DAG Difference Factorization Lemma:**
if `G'` replaces a vertex `u` (having nonempty variable set `U = varsAt G.nodes u`) in a `d-DNNF`
`G` monotonically (`evalAt G' ≤ evalAt G`), then for every vertex `w`, there exists a Boolean
context function `C_w` depending ONLY on `Finset.univ \ U` such that for all `x`,
`(evalAt G.nodes x w && !(evalAt G'.nodes x w)) =
  ((evalAt G.nodes x u && !(evalAt G'.nodes x u)) && C_w x)`. -/
private theorem factorization_diffAt {n : Nat} {G G' : NNF n} (hG : IsDDNNF G)
    {u : Nat} (hUne : (varsAt G.nodes u).Nonempty)
    (hagree : ∀ v, v ≠ u → G'.nodes[v]? = G.nodes[v]?)
    (hmono : ∀ w x, evalAt G'.nodes x w = true → evalAt G.nodes x w = true) :
    ∀ w, ∃ C : (Fin n → Bool) → Bool,
      DependsOnlyOn C (Finset.univ \ varsAt G.nodes u) ∧
      ∀ x, (evalAt G.nodes x w && !(evalAt G'.nodes x w)) =
        ((evalAt G.nodes x u && !(evalAt G'.nodes x u)) && C x) := by
  set U := varsAt G.nodes u
  set P : (Fin n → Bool) → Bool := fun x => evalAt G.nodes x u && !(evalAt G'.nodes x u)
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hnr : reaches G.nodes u w = false
    · refine ⟨fun _ => false, dependsOnlyOn_const false _, fun x => ?_⟩
      rw [evalAt_eq_of_reaches_false hG.1.2 hagree x w hnr]
      cases evalAt G.nodes x w <;> simp
    · have hreach : reaches G.nodes u w = true := by
        cases h : reaches G.nodes u w
        · exact absurd h hnr
        · rfl
      by_cases hwu : w = u
      · subst hwu
        exact ⟨fun _ => true, dependsOnlyOn_const true _, fun x => by simp⟩
      · rw [reaches] at hreach; simp only [hwu, ↓reduceIte] at hreach
        cases hnd : G.nodes[w]? with
        | none => rw [hnd] at hreach; cases hreach
        | some nd =>
          rw [hnd] at hreach
          have hnd' : G'.nodes[w]? = some nd := (hagree w hwu).trans hnd
          cases nd with
          | const _ | lit _ _ => cases hreach
          | orNode kids =>
            have hlt : ∀ c ∈ kids, c < w := hG.1.2 w (.orNode kids) hnd
            have hCex : ∀ c ∈ kids, ∃ C : (Fin n → Bool) → Bool,
                DependsOnlyOn C (Finset.univ \ U) ∧
                ∀ x, (evalAt G.nodes x c && !(evalAt G'.nodes x c)) = (P x && C x) :=
              fun c hc => ih c (hlt c hc)
            choose Cfn hCdep hCeq using hCex
            let Cw : (Fin n → Bool) → Bool := fun x =>
              kids.attach.any fun c => Cfn c.1 c.2 x
            have hCwDep : DependsOnlyOn Cw (Finset.univ \ U) := by
              intro x y hxy
              refine listAnyCongr fun c _ => hCdep c.1 c.2 x y hxy
            refine ⟨Cw, hCwDep, fun x => ?_⟩
            rw [evalAt_orNode hnd hlt, evalAt_orNode hnd' hlt]
            apply Bool.eq_iff_iff.2
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.any_eq_false,
              Cw, List.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨⟨c, hc, hce⟩, hnone'⟩
              have hce' : evalAt G'.nodes x c = false := Bool.eq_false_iff.2 (hnone' c hc)
              have hboth : (evalAt G.nodes x c && !(evalAt G'.nodes x c)) = true := by
                simp [hce, hce']
              rw [hCeq c hc x] at hboth
              simp only [P, Bool.and_eq_true, Bool.not_eq_true'] at hboth
              exact ⟨hboth.1, ⟨c, hc, hboth.2⟩⟩
            · rintro ⟨hPx, ⟨c, hc, hCx⟩⟩
              have hPtrue : P x = true := by simp [P, hPx.1, hPx.2]
              have hboth : (evalAt G.nodes x c && !(evalAt G'.nodes x c)) = true := by
                rw [hCeq c hc x, hPtrue, hCx]; rfl
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
              refine ⟨⟨c, hc, hboth.1⟩, fun d hd => ?_⟩
              cases hd' : evalAt G'.nodes x d
              · simp
              · exfalso
                have hdG := hmono d x hd'
                rcases List.getElem_of_mem hc with ⟨p, hp, rfl⟩
                rcases List.getElem_of_mem hd with ⟨q, hq, rfl⟩
                by_cases hpq : p = q
                · subst hpq; rw [hboth.2] at hd'; cases hd'
                · rcases Nat.lt_or_gt_of_ne hpq with hltpq | hgtpq
                  · exact hG.2.2 w kids hnd ⟨p, hp⟩ ⟨q, hq⟩ hltpq x ⟨hboth.1, hdG⟩
                  · exact hG.2.2 w kids hnd ⟨q, hq⟩ ⟨p, hp⟩ hgtpq x ⟨hdG, hboth.1⟩
          | andNode kids =>
            have hlt : ∀ c ∈ kids, c < w := hG.1.2 w (.andNode kids) hnd
            rcases List.any_eq_true.1 hreach with ⟨c0, hc0Mem, hc0Reach⟩
            have hc0Lt : c0 < w := hlt c0 hc0Mem
            simp only [hc0Lt, ↓reduceDIte] at hc0Reach
            rcases List.getElem_of_mem hc0Mem with ⟨p0, hp0, rfl⟩
            have hUsub0 : U ⊆ varsAt G.nodes kids[p0] :=
              varsAt_subset_of_reaches_true hG.1 kids[p0] hc0Reach
            have hother_disj : ∀ q : Fin kids.length, q.val ≠ p0 →
                Disjoint U (varsAt G.nodes kids[q]) := by
              intro q hqne
              rcases Nat.lt_or_gt_of_ne hqne with hltq | hgtq
              · exact (hG.2.1 w kids hnd q ⟨p0, hp0⟩ hltq).symm.mono_left hUsub0
              · exact (hG.2.1 w kids hnd ⟨p0, hp0⟩ q hgtq).mono_left hUsub0
            have hother_nr : ∀ q : Fin kids.length, q.val ≠ p0 →
                reaches G.nodes u kids[q] = false := by
              intro q hqne
              cases hrq : reaches G.nodes u kids[q]
              · rfl
              · exfalso
                have hUsubQ := varsAt_subset_of_reaches_true hG.1 kids[q] hrq
                rcases hUne with ⟨v, hv⟩
                exact Finset.disjoint_left.1 (hother_disj q hqne) hv (hUsubQ hv)
            rcases ih kids[p0] hc0Lt with ⟨C0, hC0dep, hC0eq⟩
            let rest : (Fin n → Bool) → Bool := fun x =>
              (List.finRange kids.length).all fun q =>
                if q.val = p0 then true else evalAt G.nodes x kids[q]
            have hrestDep : DependsOnlyOn rest (Finset.univ \ U) := by
              intro x y hxy
              refine listAllCongr fun q _ => ?_
              by_cases hqp : q.val = p0
              · simp [hqp]
              · simp only [hqp, ↓reduceIte]
                apply evalAt_eq_of_agree_on_varsAt
                intro v hv
                apply hxy v
                exact Finset.mem_sdiff.2 ⟨Finset.mem_univ v,
                  Finset.disjoint_right.1 (hother_disj q hqp) hv⟩
            have hevalAndG : ∀ x, evalAt G.nodes x w = (evalAt G.nodes x kids[p0] && rest x) := by
              intro x
              rw [evalAt_andNode hnd hlt]
              apply Bool.eq_iff_iff.2
              simp only [Bool.and_eq_true, List.all_eq_true, rest, List.mem_finRange, true_implies]
              constructor
              · intro hall
                refine ⟨hall kids[p0] (List.getElem_mem hp0), fun q => ?_⟩
                by_cases hqp : q.val = p0
                · simp [hqp]
                · simp only [hqp, ↓reduceIte]; exact hall kids[q] (List.getElem_mem q.isLt)
              · rintro ⟨h0, hrest⟩ c hc
                rcases List.getElem_of_mem hc with ⟨q, hq, rfl⟩
                by_cases hqp : q = p0
                · subst hqp; exact h0
                · have := hrest ⟨q, hq⟩; simpa [hqp] using this
            have hevalAndG' : ∀ x, evalAt G'.nodes x w =
                (evalAt G'.nodes x kids[p0] && rest x) := by
              intro x
              rw [evalAt_andNode hnd' hlt]
              apply Bool.eq_iff_iff.2
              simp only [Bool.and_eq_true, List.all_eq_true, rest, List.mem_finRange, true_implies]
              constructor
              · intro hall
                refine ⟨hall kids[p0] (List.getElem_mem hp0), fun q => ?_⟩
                by_cases hqp : q.val = p0
                · simp [hqp]
                · simp only [hqp, ↓reduceIte]
                  rw [← evalAt_eq_of_reaches_false hG.1.2 hagree x kids[q] (hother_nr q hqp)]
                  exact hall kids[q] (List.getElem_mem q.isLt)
              · rintro ⟨h0, hrest⟩ c hc
                rcases List.getElem_of_mem hc with ⟨q, hq, rfl⟩
                by_cases hqp : q = p0
                · subst hqp; exact h0
                · have := hrest ⟨q, hq⟩; simp only [hqp, ↓reduceIte] at this
                  rwa [evalAt_eq_of_reaches_false hG.1.2 hagree x kids[q] (hother_nr ⟨q, hq⟩ hqp)]
            refine ⟨fun x => C0 x && rest x, hC0dep.and hrestDep, fun x => ?_⟩
            rw [hevalAndG x, hevalAndG' x]
            have hbool : ∀ a a' b : Bool,
                ((a && b) && !(a' && b)) = ((a && !a') && b) := by
              intro a a' b; cases a <;> cases a' <;> cases b <;> rfl
            rw [hbool, hC0eq x, Bool.and_assoc]

/-- **Theorem 1 (`dCM20` / Bova–Capelli–Mengel–Slivovsky 2016 — Arity-`≤ 2` `d-DNNF` Induction):**
for every `n ≥ 2` and every arity-`≤ 2` `d-DNNF` `G`, `evalNNF G` has a disjoint balanced rectangle
cover of size `≤ 1 + (heavySet G).card`. -/
theorem theorem1_arityLeTwo_ddnnf_rect_cover_aux {n : Nat} (hn : 2 ≤ n) :
    ∀ k : Nat, ∀ G : NNF n, IsArityLeTwoDDNNF G → (heavySet G).card ≤ k →
      ∃ R : List (CombRect n), IsDisjointBalancedCover (evalNNF G) R ∧
        R.length ≤ 1 + (heavySet G).card := by
  intro k
  induction k with
  | zero =>
    intro G hG hcard0
    have hempty : heavySet G = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard0)
    have hrootLight : 3 * (varsAt G.nodes G.root).card ≤ 2 * n := by
      by_contra hgt
      have hmem : G.root ∈ heavySet G :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hG.1.1.1, by omega⟩
      rw [hempty] at hmem; simp at hmem
    have hdep : DependsOnlyOn (evalNNF G) (varsAt G.nodes G.root) :=
      fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes G.root x y hxy
    rcases light_fn_is_balanced_rect hn (evalNNF G) hrootLight hdep with ⟨r, hbal, hev⟩
    refine ⟨[r], ⟨⟨fun x => by simp [hev x], fun i j hij => by
        have := i.isLt; have := j.isLt; simp only [List.length_singleton] at *; omega⟩,
      fun r' hr' => by simp at hr'; rwa [hr']⟩, by simp⟩
  | succ k ih =>
    intro G hG hcard
    by_cases hHempty : (heavySet G).Nonempty
    · let u := (heavySet G).min' hHempty
      have huMem : u ∈ heavySet G := Finset.min'_mem (heavySet G) hHempty
      have huLt : u < G.nodes.length := (Finset.mem_range.1 (Finset.mem_filter.1 huMem).1)
      have huHeavy : 2 * n < 3 * (varsAt G.nodes u).card := (Finset.mem_filter.1 huMem).2
      have hUpos : 0 < (varsAt G.nodes u).card := by omega
      have hUne : (varsAt G.nodes u).Nonempty := Finset.card_pos.1 hUpos
      have hltLight : ∀ c < u, 3 * (varsAt G.nodes c).card ≤ 2 * n := by
        intro c hcu
        by_contra hgt
        have hcMem : c ∈ heavySet G :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_trans hcu huLt), by omega⟩
        have hle := Finset.min'_le (heavySet G) c hcMem
        omega
      have hndSome : G.nodes[u]? = some (G.nodes[u]'huLt) := List.getElem?_eq_getElem huLt
      set nd := G.nodes[u]'huLt
      have harU : nd.arity ≤ 2 := hG.2 u nd hndSome
      have hstep : ∃ (nd' : NNFNode n) (r : CombRect n),
          (∀ c ∈ nd'.children, c < u) ∧
          nd'.arity ≤ 2 ∧
          (∀ ks, nd' = .andNode ks →
            ∀ p q : Fin ks.length, p.val < q.val →
              Disjoint (varsAt G.nodes ks[p]) (varsAt G.nodes ks[q])) ∧
          (∀ ks, nd' = .orNode ks →
            ∀ p q : Fin ks.length, p.val < q.val →
              ∀ x, ¬(evalAt G.nodes x ks[p] = true ∧ evalAt G.nodes x ks[q] = true)) ∧
          (∀ x, evalAt (replaceNode G u nd').nodes x u = true → evalAt G.nodes x u = true) ∧
          varsAt (replaceNode G u nd').nodes u ⊆ varsAt G.nodes u ∧
          3 * (varsAt (replaceNode G u nd').nodes u).card ≤ 2 * n ∧
          r.IsBalanced ∧
          ∀ x, r.eval x = (evalNNF G x && !(evalNNF (replaceNode G u nd') x)) := by
        cases hndEq : nd with
        | const b =>
          have hndU : G.nodes[u]? = some (.const b) := by rwa [hndEq] at hndSome
          rw [varsAt_const G.nodes hndU] at huHeavy; simp at huHeavy
        | lit v pos =>
          have hndU : G.nodes[u]? = some (.lit v pos) := by rwa [hndEq] at hndSome
          rw [varsAt_lit G.nodes hndU] at huHeavy; simp at huHeavy; omega
        | andNode kids =>
          have hndU : G.nodes[u]? = some (.andNode kids) := by rwa [hndEq] at hndSome
          have hkidsLt : ∀ c ∈ kids, c < u := hG.1.1.2 u (.andNode kids) hndU
          have hlenLe : kids.length ≤ 2 := by simpa [hndEq, NNFNode.arity] using harU
          cases kids with
          | nil =>
            rw [varsAt_andNode hndU hkidsLt] at huHeavy; simp [unionFinsets] at huHeavy
          | cons a rest =>
            cases rest with
            | nil =>
              have haLt : a < u := hkidsLt a (List.mem_cons_self ..)
              have hvarsU : varsAt G.nodes u = varsAt G.nodes a := by
                rw [varsAt_andNode hndU hkidsLt]; simp [unionFinsets]
              have haLight := hltLight a haLt
              rw [hvarsU] at huHeavy; omega
            | cons b tail =>
              have htail : tail = [] := by cases tail with | nil => rfl | cons _ _ => simp at hlenLe
              subst htail
              have haLt : a < u := hkidsLt a (by simp)
              have hbLt : b < u := hkidsLt b (by simp)
              have hdisjAB : Disjoint (varsAt G.nodes a) (varsAt G.nodes b) :=
                hG.1.2.1 u [a, b] hndU ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
              have hvarsU : varsAt G.nodes u = varsAt G.nodes a ∪ varsAt G.nodes b := by
                rw [varsAt_andNode hndU hkidsLt]; simp [unionFinsets]
              have hcardU : (varsAt G.nodes u).card =
                  (varsAt G.nodes a).card + (varsAt G.nodes b).card := by
                rw [hvarsU, Finset.card_union_of_disjoint hdisjAB]
              have haLight := hltLight a haLt
              have hbLight := hltLight b hbLt
              set G' := replaceNode G u (.const false)
              have hgetU' : G'.nodes[u]? = some (.const false) := List.getElem?_set_self huLt
              have hevU' : ∀ x, evalAt G'.nodes x u = false := fun x => evalAt_const _ _ hgetU'
              have hvarsU' : varsAt G'.nodes u = ∅ := varsAt_const _ hgetU'
              have hmono := replaceNode_monotone hG huLt (nd' := .const false)
                (fun _ h => by simp [NNFNode.children] at h) (by simp [NNFNode.arity])
                (fun _ h => by cases h) (fun _ h => by cases h)
                (fun x hx => by rw [hevU' x] at hx; cases hx)
                (by rw [hvarsU']; exact Finset.empty_subset _)
              rcases factorization_diffAt hG.1 hUne
                (fun v hv => List.getElem?_set_ne hv.symm) hmono.1 G.root with ⟨Croot, hCdep, hCeq⟩
              have hPeval : ∀ x, (evalAt G.nodes x u && !(evalAt G'.nodes x u)) =
                  (evalAt G.nodes x a && evalAt G.nodes x b) := by
                intro x; rw [hevU' x, evalAt_andNode hndU hkidsLt]; simp
              have hdiffEq : ∀ x, (evalNNF G x && !(evalNNF G' x)) =
                  (evalAt G.nodes x a && evalAt G.nodes x b && Croot x) := by
                intro x
                change (evalAt G.nodes x G.root && !(evalAt G'.nodes x G.root)) = _
                rw [hCeq x, hPeval x]
              by_cases haGe : n ≤ 3 * (varsAt G.nodes a).card
              · let r : CombRect n :=
                  { X1 := varsAt G.nodes a
                    X2 := Finset.univ \ varsAt G.nodes a
                    disj := Finset.disjoint_sdiff
                    union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ _)
                    rho1 := fun x => evalAt G.nodes x a
                    rho2 := fun x => evalAt G.nodes x b && Croot x
                    dep1 := fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h
                    dep2 :=
                      DependsOnlyOn.and
                        (DependsOnlyOn.mono
                          (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes b x y h)
                          (Finset.subset_sdiff.2 ⟨Finset.subset_univ _, hdisjAB.symm⟩))
                        (hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                          (by rw [hvarsU]; exact Finset.subset_union_left))) }
                refine ⟨.const false, r, (fun _ h => by simp [NNFNode.children] at h),
                  (by simp [NNFNode.arity]), (fun _ h => by cases h),
                  (fun _ h => by cases h),
                  (fun x hx => by rw [hevU' x] at hx; cases hx),
                  (by rw [hvarsU']; exact Finset.empty_subset _),
                  (by rw [hvarsU']; simp), ⟨haGe, haLight⟩, fun x => ?_⟩
                rw [hdiffEq x]; simp [r, CombRect.eval, Bool.and_assoc]
              · have hbGe : n ≤ 3 * (varsAt G.nodes b).card := by omega
                let r : CombRect n :=
                  { X1 := varsAt G.nodes b
                    X2 := Finset.univ \ varsAt G.nodes b
                    disj := Finset.disjoint_sdiff
                    union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ _)
                    rho1 := fun x => evalAt G.nodes x b
                    rho2 := fun x => evalAt G.nodes x a && Croot x
                    dep1 := fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes b x y h
                    dep2 :=
                      DependsOnlyOn.and
                        (DependsOnlyOn.mono
                          (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h)
                          (Finset.subset_sdiff.2 ⟨Finset.subset_univ _, hdisjAB⟩))
                        (hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                          (by rw [hvarsU]; exact Finset.subset_union_right))) }
                refine ⟨.const false, r, (fun _ h => by simp [NNFNode.children] at h),
                  (by simp [NNFNode.arity]), (fun _ h => by cases h),
                  (fun _ h => by cases h),
                  (fun x hx => by rw [hevU' x] at hx; cases hx),
                  (by rw [hvarsU']; exact Finset.empty_subset _),
                  (by rw [hvarsU']; simp), ⟨hbGe, hbLight⟩, fun x => ?_⟩
                rw [hdiffEq x]; simp only [r, CombRect.eval]
                cases evalAt G.nodes x a <;> cases evalAt G.nodes x b <;> cases Croot x <;> rfl
        | orNode kids =>
          have hndU : G.nodes[u]? = some (.orNode kids) := by rwa [hndEq] at hndSome
          have hkidsLt : ∀ c ∈ kids, c < u := hG.1.1.2 u (.orNode kids) hndU
          have hlenLe : kids.length ≤ 2 := by simpa [hndEq, NNFNode.arity] using harU
          cases kids with
          | nil =>
            rw [varsAt_orNode hndU hkidsLt] at huHeavy; simp [unionFinsets] at huHeavy
          | cons a rest =>
            cases rest with
            | nil =>
              have haLt : a < u := hkidsLt a (List.mem_cons_self ..)
              have hvarsU : varsAt G.nodes u = varsAt G.nodes a := by
                rw [varsAt_orNode hndU hkidsLt]; simp [unionFinsets]
              have haLight := hltLight a haLt
              rw [hvarsU] at huHeavy; omega
            | cons b tail =>
              have htail : tail = [] := by cases tail with | nil => rfl | cons _ _ => simp at hlenLe
              subst htail
              have haLt : a < u := hkidsLt a (by simp)
              have hbLt : b < u := hkidsLt b (by simp)
              have hdetAB : ∀ x, ¬(evalAt G.nodes x a = true ∧ evalAt G.nodes x b = true) :=
                hG.1.2.2 u [a, b] hndU ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
              have hvarsU : varsAt G.nodes u = varsAt G.nodes a ∪ varsAt G.nodes b := by
                rw [varsAt_orNode hndU hkidsLt]; simp [unionFinsets]
              have haLight := hltLight a haLt
              have hbLight := hltLight b hbLt
              let nd' : NNFNode n := .orNode [b]
              set G' := replaceNode G u nd'
              have hgetU' : G'.nodes[u]? = some (.orNode [b]) := List.getElem?_set_self huLt
              have hchild' : ∀ c ∈ nd'.children, c < u := by
                intro c hc; simp [nd', NNFNode.children] at hc; subst hc; exact hbLt
              have hagreeB := replaceNode_agree_lt G u nd' b hbLt
              have hevU' : ∀ x, evalAt G'.nodes x u = evalAt G.nodes x b := by
                intro x
                rw [evalAt_orNode hgetU' (fun c hc => by simp at hc; subst hc; exact hbLt)]
                simp only [List.any_cons, List.any_nil, Bool.or_false]
                exact hagreeB.1 x
              have hvarsU' : varsAt G'.nodes u = varsAt G.nodes b := by
                rw [varsAt_orNode hgetU' (fun c hc => by simp at hc; subst hc; exact hbLt)]
                simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
                exact hagreeB.2
              have hmono := replaceNode_monotone hG huLt hchild' (by simp [nd', NNFNode.arity])
                (fun _ h => by simp [nd'] at h)
                (fun ks hks p q hpq => by
                  dsimp only [nd'] at hks; injection hks with hk'; subst hk'
                  have := p.isLt; have := q.isLt; simp only [List.length_singleton] at *; omega)
                (fun x hx => by
                  rw [hevU' x] at hx; rw [evalAt_orNode hndU hkidsLt]; simp [hx])
                (by rw [hvarsU', hvarsU]; exact Finset.subset_union_right)
              rcases factorization_diffAt hG.1 hUne
                (fun v hv => List.getElem?_set_ne hv.symm) hmono.1 G.root with ⟨Croot, hCdep, hCeq⟩
              have hPeval : ∀ x, (evalAt G.nodes x u && !(evalAt G'.nodes x u)) =
                  evalAt G.nodes x a := by
                intro x
                rw [evalAt_orNode hndU hkidsLt, hevU' x]
                simp only [List.any_cons, List.any_nil, Bool.or_false]
                cases ha : evalAt G.nodes x a <;> cases hb : evalAt G.nodes x b
                · rfl
                · rfl
                · rfl
                · exact absurd ⟨ha, hb⟩ (hdetAB x)
              have hUk : (n + 2) / 3 ≤ (varsAt G.nodes u).card := by omega
              rcases exists_balanced_superset hn
                (by rw [hvarsU]; exact Finset.subset_union_left) haLight hUk
                with ⟨X1, haX1, hX1U, hb1, hb2⟩
              let r : CombRect n :=
                { X1 := X1
                  X2 := Finset.univ \ X1
                  disj := Finset.disjoint_sdiff
                  union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ X1)
                  rho1 := fun x => evalAt G.nodes x a
                  rho2 := Croot
                  dep1 := DependsOnlyOn.mono
                    (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h) haX1
                  dep2 := hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hX1U) }
              refine ⟨nd', r, hchild', (by simp [nd', NNFNode.arity]),
                (fun _ h => by simp [nd'] at h),
                (fun ks hks p q hpq => by
                  dsimp only [nd'] at hks; injection hks with hk'; subst hk'
                  have := p.isLt; have := q.isLt; simp only [List.length_singleton] at *; omega),
                (fun x hx => by rw [hevU' x] at hx; rw [evalAt_orNode hndU hkidsLt]; simp [hx]),
                (by rw [hvarsU', hvarsU]; exact Finset.subset_union_right),
                (by rw [hvarsU']; exact hbLight), ⟨hb1, hb2⟩, fun x => ?_⟩
              change r.eval x = (evalAt G.nodes x G.root && !(evalAt G'.nodes x G.root))
              rw [hCeq x, hPeval x]; rfl
      rcases hstep with ⟨nd', r, hch', har', hdec', hdet', hevU', hvarsU', huLight', hrBal, hrEv⟩
      set G' := replaceNode G u nd'
      have hmono := replaceNode_monotone hG huLt hch' har' hdec' hdet' hevU' hvarsU'
      have hHsub : heavySet G' ⊆ (heavySet G).erase u := by
        intro i hi
        simp only [heavySet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hi ⊢
        have hlen' : G'.nodes.length = G.nodes.length := List.length_set ..
        refine ⟨?_, by omega,
          lt_of_lt_of_le hi.2 (Nat.mul_le_mul_left 3 (Finset.card_le_card (hmono.2.1 i)))⟩
        intro hiu; subst hiu; omega
      have hHcardLt : (heavySet G').card + 1 ≤ (heavySet G).card := by
        have h1 := Finset.card_le_card hHsub
        rw [Finset.card_erase_of_mem huMem] at h1
        have hposH : 0 < (heavySet G).card := Finset.card_pos.2 hHempty
        omega
      rcases ih G' hmono.2.2 (by omega) with ⟨R', hR'cov, hR'len⟩
      refine ⟨r :: R', ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro x
        simp only [List.any_cons, hrEv x, ← hR'cov.1.1 x]
        cases hgx : evalNNF G x <;> cases hgx' : evalNNF G' x
        · rfl
        · exfalso
          have hT := hmono.1 G.root x hgx'
          change evalAt G.nodes x G.root = false at hgx
          rw [hgx] at hT; cases hT
        · rfl
        · rfl
      · intro i j hij x hboth
        cases hi0 : i.val with
        | zero =>
          cases hjv : j.val with
          | zero => omega
          | succ m =>
            have hmLt : m < R'.length := by
              have := j.isLt; simp only [List.length_cons, hjv] at this; omega
            have hjEq : (r :: R')[j] = R'[m]'hmLt := by simp [hjv]
            have hiEq : (r :: R')[i] = r := by simp [hi0]
            rw [hiEq, hjEq] at hboth
            have hR'x : evalNNF G' x = true := by
              rw [hR'cov.1.1 x, List.any_eq_true]
              exact ⟨R'[m]'hmLt, List.getElem_mem hmLt, hboth.2⟩
            rw [hrEv x, hR'x] at hboth; simp at hboth
        | succ m =>
          cases hjv : j.val with
          | zero => omega
          | succ m' =>
            have hmLt : m < R'.length := by
              have := i.isLt; simp only [List.length_cons, hi0] at this; omega
            have hm'Lt : m' < R'.length := by
              have := j.isLt; simp only [List.length_cons, hjv] at this; omega
            have hiEq : (r :: R')[i] = R'[m]'hmLt := by simp [hi0]
            have hjEq : (r :: R')[j] = R'[m']'hm'Lt := by simp [hjv]
            rw [hiEq, hjEq] at hboth
            exact hR'cov.1.2 ⟨m, hmLt⟩ ⟨m', hm'Lt⟩ (by dsimp only; omega) x hboth
      · intro r0 hr0
        rcases List.mem_cons.1 hr0 with rfl | hr0'
        · exact hrBal
        · exact hR'cov.2 r0 hr0'
      · simp only [List.length_cons]; omega
    · have hempty : heavySet G = ∅ := Finset.not_nonempty_iff_eq_empty.1 hHempty
      have hrootLight : 3 * (varsAt G.nodes G.root).card ≤ 2 * n := by
        by_contra hgt
        have hmem : G.root ∈ heavySet G :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hG.1.1.1, by omega⟩
        rw [hempty] at hmem; simp at hmem
      have hdep : DependsOnlyOn (evalNNF G) (varsAt G.nodes G.root) :=
        fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes G.root x y hxy
      rcases light_fn_is_balanced_rect hn (evalNNF G) hrootLight hdep with ⟨r, hbal, hev⟩
      refine ⟨[r], ⟨⟨fun x => by simp [hev x], fun i j hij => by
          have := i.isLt; have := j.isLt; simp only [List.length_singleton] at *; omega⟩,
        fun r' hr' => by simp at hr'; rwa [hr']⟩, by simp⟩

/-- **Theorem 1 (`dCM20` / Bova et al. 2016 — Arity-`≤ 2` `d-DNNF` Disjoint Balanced Cover):**
every arity-`≤ 2` `d-DNNF` `G` on `n ≥ 2` variables admits a disjoint balanced rectangle cover
of size `≤ G.size`. -/
theorem theorem1_arityLeTwo_ddnnf_rect_cover {n : Nat} (hn : 2 ≤ n) {G : NNF n}
    (hG : IsArityLeTwoDDNNF G) :
    ∃ R : List (CombRect n), IsDisjointBalancedCover (evalNNF G) R ∧ R.length ≤ G.size := by
  rcases theorem1_arityLeTwo_ddnnf_rect_cover_aux hn (heavySet G).card G hG (Nat.le_refl _) with
    ⟨R, hcov, hlen⟩
  exact ⟨R, hcov, hlen.trans (heavySet_card_add_one_le_size hn hG.1.1)⟩

/-- **Theorem 1 (`dCM20` — Arbitrary-Arity `DM02.IsDDNNF` Disjoint Balanced Cover):**
every `DM02.IsDDNNF` DAG `G` on `n ≥ 2` variables admits a disjoint balanced rectangle cover of
size `≤ G.edgeSize`. -/
theorem theorem1_ddnnf_rect_cover {n : Nat} (hn : 2 ≤ n) {G : NNF n} (hG : IsDDNNF G) :
    ∃ R : List (CombRect n), IsDisjointBalancedCover (evalNNF G) R ∧ R.length ≤ G.edgeSize := by
  rcases binarizeDDNNF_spec hG with ⟨hBin, hSz, hEv⟩
  rcases theorem1_arityLeTwo_ddnnf_rect_cover hn hBin with ⟨R, hcov, hlen⟩
  refine ⟨R, ⟨⟨fun x => (hEv x).symm.trans (hcov.1.1 x), hcov.1.2⟩, hcov.2⟩, hlen.trans hSz⟩

/-- **Combined Weak-Approximation `d-DNNF` Lower Bound (`Theorem 1` + `Lemma 1`):**
if every balanced rectangle `r` satisfies `sDisc f r ≤ β` (with `0 ≤ β`), then every `DM02.IsDDNNF`
`D` weakly `ε`-approximating `f` (`n ≥ 2`) satisfies `|f⁻¹(1)| / 2ⁿ - ε ≤ D.edgeSize · β`. -/
theorem ddnnf_weak_approx_lb_of_sDisc {n : Nat} (hn : 2 ≤ n)
    {f : (Fin n → Bool) → Bool} {D : NNF n} (hD : IsDDNNF D) {ε β : ℚ}
    (hβ : 0 ≤ β) (hweak : IsWeakApprox f (evalNNF D) ε)
    (hdisc : ∀ r : CombRect n, r.IsBalanced → sDisc f r ≤ β) :
    (modelCount f : ℚ) / (2 ^ n : ℚ) - ε ≤ (D.edgeSize : ℚ) * β := by
  rcases theorem1_ddnnf_rect_cover hn hD with ⟨R, hcov, hlen⟩
  have h1 := lemma1_weak_approx_cover_lb hweak hcov.1 fun r hr => hdisc r (hcov.2 r hr)
  calc (modelCount f : ℚ) / (2 ^ n : ℚ) - ε ≤ (R.length : ℚ) * β := h1
    _ ≤ (D.edgeSize : ℚ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hβ

/-- **Combined Strong-Approximation `d-DNNF` Lower Bound (`Theorem 1` + `Lemma 3`):**
if every balanced rectangle `r` satisfies `signedDiscInt f r ≤ Δ` (with `0 ≤ Δ`), then every
`DM02.IsDDNNF` `D` strongly `ε`-approximating `f` (`n ≥ 2`) satisfies
`(1 - ε) · |f⁻¹(1)| ≤ D.edgeSize · Δ`. -/
theorem ddnnf_strong_approx_lb_of_signedDiscInt {n : Nat} (hn : 2 ≤ n)
    {f : (Fin n → Bool) → Bool} {D : NNF n} (hD : IsDDNNF D) {ε : ℚ} {Δ : Int}
    (hΔ : 0 ≤ Δ) (hstrong : IsStrongApprox f (evalNNF D) ε)
    (hdisc : ∀ r : CombRect n, r.IsBalanced → signedDiscInt f r ≤ Δ) :
    (1 - ε) * (modelCount f : ℚ) ≤ (D.edgeSize : ℚ) * (Δ : ℚ) := by
  rcases theorem1_ddnnf_rect_cover hn hD with ⟨R, hcov, hlen⟩
  have h3 := lemma3_strong_approx_cover_lb hstrong hcov.1 fun r hr => hdisc r (hcov.2 r hr)
  calc (1 - ε) * (modelCount f : ℚ) ≤ (R.length : ℚ) * (Δ : ℚ) := h3
    _ ≤ (D.edgeSize : ℚ) * (Δ : ℚ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by exact_mod_cast hΔ)

/-! ## Section 4: Concrete Shared-Node `d-DNNF` Peeling Witness (`n = 3`) -/

/-- Shared-node `d-DNNF` DAG on `n = 3` variables computing `(x₀ ∧ x₁ ∧ x₂) ∨ (¬x₀ ∧ x₁)`:
vertex `2` (`x₁`) is shared across both `andNode` branches, vertex `4` is `3`-ary, and the root
depends on all `3` variables (`3 * 3 = 9 > 6 = 2 * 3`, heavy). -/
def sharedWitnessDDNNF3 : NNF 3 :=
  ⟨[.lit ⟨0, by omega⟩ true, .lit ⟨0, by omega⟩ false, .lit ⟨1, by omega⟩ true,
    .lit ⟨2, by omega⟩ true, .andNode [0, 2, 3], .andNode [1, 2], .orNode [4, 5]], 6⟩

/-- Kernel-checked verification that `sharedWitnessDDNNF3` is a valid `DM02.IsDDNNF` on `n = 3`
variables with `3` models, binarizes to `≤ edgeSize`, and admits a disjoint balanced rectangle
cover of size `≤ edgeSize`. -/
theorem witness_shared_ddnnf3_peeling :
    IsDDNNF sharedWitnessDDNNF3 ∧
    sharedWitnessDDNNF3.size = 7 ∧
    sharedWitnessDDNNF3.edgeSize = 14 ∧
    modelCount (evalNNF sharedWitnessDDNNF3) = 3 ∧
    ∃ R : List (CombRect 3),
      IsDisjointBalancedCover (evalNNF sharedWitnessDDNNF3) R ∧
      R.length ≤ sharedWitnessDDNNF3.edgeSize := by
  have hwf : WellFormed sharedWitnessDDNNF3 := by
    refine ⟨by decide, fun i nd hnd c hc => ?_⟩
    match i with
    | 0 | 1 | 2 | 3 => simp [sharedWitnessDDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc
    | 4 => simp [sharedWitnessDDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc; omega
    | 5 => simp [sharedWitnessDDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc; omega
    | 6 => simp [sharedWitnessDDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc; omega
    | k + 7 => simp [sharedWitnessDDNNF3] at hnd
  have hdec : IsDecomposable sharedWitnessDDNNF3 := by
    intro i ks hnd p q hpq
    match i with
    | 0 | 1 | 2 | 3 | 6 => simp [sharedWitnessDDNNF3] at hnd
    | k + 7 => simp [sharedWitnessDDNNF3] at hnd
    | 4 =>
      simp [sharedWitnessDDNNF3] at hnd; subst hnd
      rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
      match pv, qv with
      | 0, 1 =>
        change Disjoint (varsAt sharedWitnessDDNNF3.nodes 0) (varsAt sharedWitnessDDNNF3.nodes 2)
        rw [varsAt_lit _ (by rfl), varsAt_lit _ (by rfl)]; decide
      | 0, 2 =>
        change Disjoint (varsAt sharedWitnessDDNNF3.nodes 0) (varsAt sharedWitnessDDNNF3.nodes 3)
        rw [varsAt_lit _ (by rfl), varsAt_lit _ (by rfl)]; decide
      | 1, 2 =>
        change Disjoint (varsAt sharedWitnessDDNNF3.nodes 2) (varsAt sharedWitnessDDNNF3.nodes 3)
        rw [varsAt_lit _ (by rfl), varsAt_lit _ (by rfl)]; decide
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => simp at hpq
    | 5 =>
      simp [sharedWitnessDDNNF3] at hnd; subst hnd
      rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
      match pv, qv with
      | 0, 1 =>
        change Disjoint (varsAt sharedWitnessDDNNF3.nodes 1) (varsAt sharedWitnessDDNNF3.nodes 2)
        rw [varsAt_lit _ (by rfl), varsAt_lit _ (by rfl)]; decide
      | 0, 0 | 1, 0 | 1, 1 => simp at hpq
  have h4 : ∀ x, evalAt sharedWitnessDDNNF3.nodes x 4 =
      (x ⟨0, by omega⟩ && x ⟨1, by omega⟩ && x ⟨2, by omega⟩) := by
    intro x
    rw [evalAt_andNode (by rfl) (by decide)]
    simp [evalAt, sharedWitnessDDNNF3, Bool.and_assoc]
  have h5 : ∀ x, evalAt sharedWitnessDDNNF3.nodes x 5 =
      (!x ⟨0, by omega⟩ && x ⟨1, by omega⟩) := by
    intro x
    rw [evalAt_andNode (by rfl) (by decide)]
    simp [evalAt, sharedWitnessDDNNF3]
  have hdet : IsDeterministic sharedWitnessDDNNF3 := by
    intro i ks hnd p q hpq x
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [sharedWitnessDDNNF3] at hnd
    | k + 7 => simp [sharedWitnessDDNNF3] at hnd
    | 6 =>
      simp [sharedWitnessDDNNF3] at hnd; subst hnd
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1
      change ¬(evalAt sharedWitnessDDNNF3.nodes x 4 = true ∧
        evalAt sharedWitnessDDNNF3.nodes x 5 = true)
      rw [h4 x, h5 x]
      cases x ⟨0, by omega⟩ <;> simp
  have hD : IsDDNNF sharedWitnessDDNNF3 := ⟨hwf, hdec, hdet⟩
  have heval6 : ∀ x, evalNNF sharedWitnessDDNNF3 x =
      ((x ⟨0, by omega⟩ && x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
        (!x ⟨0, by omega⟩ && x ⟨1, by omega⟩)) := by
    intro x
    change evalAt sharedWitnessDDNNF3.nodes x 6 = _
    rw [evalAt_orNode (by rfl) (by decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false, h4 x, h5 x]
  have hcnt : modelCount (evalNNF sharedWitnessDDNNF3) = 3 := by
    have heq : modelSet (evalNNF sharedWitnessDDNNF3) =
        modelSet (fun x : Fin 3 → Bool =>
          (x ⟨0, by omega⟩ && x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
            (!x ⟨0, by omega⟩ && x ⟨1, by omega⟩)) := by
      ext x; simp [modelSet, heval6 x]
    unfold modelCount; rw [heq]; decide
  exact ⟨hD, rfl, rfl, hcnt, theorem1_ddnnf_rect_cover (by omega) hD⟩

end PNP.DCM20DDNNFRectangleCoverCore
