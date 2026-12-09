/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CdRNPRSparseGraphClosureCore
import PNP.AlgebraicGraphColoringEncodingCore
import PNP.IPSPCSizeDegreeTradeoff

/-!
# Colouring Support Pseudo-Reduction and Deterministic `PC`/`NS` Degree Lower Bound

Formalizes the algebraic pseudo-reduction framework and main deterministic degree lower bound of
Conneryd, de Rezende, Nordström, Pang, and Risse (*FOCS 2023*,
`doi:10.1109/FOCS57990.2023.00007`) over an arbitrary field `[Field F]` (including characteristic
`3`):

1. **Admissible Monomial Orders, Ideal Reduction, & Boolean Ideal Completeness (`Section 1`):**
   - Defines `AdmissibleOrder N` on `Fin N →₀ Nat` and constructs the concrete graded-lexicographic
     order `degLexOrder rank` for any variable ranking `rank : Fin N ≃ Fin N`.
   - Constructs the unique `F`-linear ideal reduction operator `idealReduce O I` modulo any ideal
     `I` of `MvPolynomial (Fin N) F` and proves Observation 2.3 (`obs2_3_idealReduce_mul_idealReduce`).
   - Proves the Boolean-cube Nullstellensatz (`lemma2_4_boolean_ideal_mem_subset` and
     `lemma2_4_boolean_ideal_mem`, Lemma 2.4 / Appendix A) over any variable subset `S ⊆ Fin N`.

2. **Razborov Pseudo-Reduction & Alekhnovich–Razborov Support Framework (`Section 2`):**
   - Defines `PseudoReduction F D axioms` (Definition 2.1) and proves Lemma 2.2
     (`lemma2_2_pseudoReduction_pc_deg_lb`): every `PCProof F axioms` requires degree `> D`.
   - Defines `AxiomSupport` (Definition 4.1) and proves Claims 4.2–4.5 and Lemma 4.6
     (`lemma4_6_support_pc_deg_lb`): satisfiability plus reducibility of a support yields a
     degree-`D` pseudo-reduction and hence a `PC` degree lower bound `> D`.

3. **Colouring Reducibility, Satisfiability, & Main Deterministic Theorem 6.1 (`Section 3`):**
   - Proves the Reducibility Lemma (`lemma6_5_reducibility`, Lemma 6.5) via the structured
     3-colouring substitution `ρ` constructed from Lemma 5.3.
   - Proves the Satisfiability Lemma (`lemma6_7_monomialClosure_card_le`, Lemma 6.7) with explicit
     `2 ≤ Δ` guard: `|Cl_Δ(m)| ≤ 50 * Δ ^ (a - 1) * (Deg(m) + |T_Δ|)`.
   - Proves Main Theorem 6.1 (`cdrnpr_thm6_1_pc_degree_lb`) over **every field `[Field F]`**
     (including `ZMod 3`), together with Nullstellensatz (`AlgNSRefutation`), functional-CNF,
     Bayer–De Loera root-of-unity (`kColorRootPoly`), and Impagliazzo–Pudlák–Sgall exponential
     monomial-size lower bounds.

## References

- Jonas Conneryd, Susanna F. de Rezende, Jakob Nordström, Shuo Pang, and Kilian Risse (2023),
  *Graph Colouring Is Hard on Average for Polynomial Calculus and Nullstellensatz*,
  *FOCS 2023*, `doi:10.1109/FOCS57990.2023.00007`.
- Alexander A. Razborov (1998), *Lower Bounds for the Polynomial Calculus*,
  *Comput. Complex.* **7**(4):291–324.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower Bounds for the Polynomial
  Calculus and the Gröbner Basis Algorithm*, *Comput. Complex.* **8**(2):127–144
  (`doi:10.1007/s000370050024`).
-/

set_option autoImplicit false

namespace PNP.CdRNPRColouringSupportPseudoReduction

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.IPSPCSizeDegreeTradeoff
open PNP.CdRNPRSparseGraphClosureCore

/-! ## Section 1: Admissible Monomial Orders, Ideal Reduction `R_I`, & Lemma 2.4 -/

/-- Total degree of a monomial exponent vector `m : Fin N →₀ Nat`. -/
def monoDeg {N : Nat} (m : Fin N →₀ Nat) : Nat :=
  m.sum fun _ e => e

/-- `monoDeg` is additive on monomial multiplication (`m₁ + m₂`). -/
theorem monoDeg_add {N : Nat} (m₁ m₂ : Fin N →₀ Nat) :
    monoDeg (m₁ + m₂) = monoDeg m₁ + monoDeg m₂ :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- `monoDeg` of the constant monomial `0` is `0`. -/
@[simp] theorem monoDeg_zero {N : Nat} : monoDeg (0 : Fin N →₀ Nat) = 0 := by
  simp [monoDeg]

/-- `monoDeg` of a single variable `Finsupp.single i 1` is `1`. -/
@[simp] theorem monoDeg_single_one {N : Nat} (i : Fin N) :
    monoDeg (Finsupp.single i 1) = 1 := by
  simp [monoDeg]

/-- A monomial has total degree `0` if and only if it is `0`. -/
theorem monoDeg_eq_zero_iff {N : Nat} (m : Fin N →₀ Nat) :
    monoDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hle : m i ≤ monoDeg m := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · rintro rfl; simp

/-- Every coordinate `m i` is bounded above by `monoDeg m`. -/
theorem apply_le_monoDeg {N : Nat} (m : Fin N →₀ Nat) (i : Fin N) :
    m i ≤ monoDeg m := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

/-- An admissible monomial order on `Fin N →₀ Nat`: a total well-order with `0` minimal and
respecting monomial multiplication (`m₁ ≺ m₂ → m + m₁ ≺ m + m₂`). -/
structure AdmissibleOrder (N : Nat) where
  lt : (Fin N →₀ Nat) → (Fin N →₀ Nat) → Prop
  irrefl : ∀ m, ¬ lt m m
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, a ≠ b → lt a b ∨ lt b a
  wf : WellFounded lt
  zero_lt : ∀ m, m ≠ 0 → lt 0 m
  add_lt_add_left : ∀ m {a b}, lt a b → lt (m + a) (m + b)

/-- Non-strict comparison `a ⪯ b` for an `AdmissibleOrder`. -/
def AdmissibleOrder.le {N : Nat} (O : AdmissibleOrder N) (a b : Fin N →₀ Nat) : Prop :=
  a = b ∨ O.lt a b

/-- Asymmetry of an `AdmissibleOrder`. -/
theorem AdmissibleOrder.asymm {N : Nat} (O : AdmissibleOrder N) {a b : Fin N →₀ Nat}
    (h : O.lt a b) : ¬ O.lt b a :=
  fun hba => O.irrefl a (O.trans h hba)

/-- Reflexivity of `O.le`. -/
theorem AdmissibleOrder.le_refl {N : Nat} (O : AdmissibleOrder N) (a : Fin N →₀ Nat) :
    O.le a a := Or.inl rfl

/-- Transitivity of `O.le`. -/
theorem AdmissibleOrder.le_trans {N : Nat} (O : AdmissibleOrder N) {a b c : Fin N →₀ Nat}
    (hab : O.le a b) (hbc : O.le b c) : O.le a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (O.trans hab hbc)

/-- Transitivity of `O.le` followed by `O.lt`. -/
theorem AdmissibleOrder.lt_of_le_of_lt {N : Nat} (O : AdmissibleOrder N) {a b c : Fin N →₀ Nat}
    (hab : O.le a b) (hbc : O.lt b c) : O.lt a c := by
  rcases hab with rfl | hab
  · exact hbc
  · exact O.trans hab hbc

/-- Transitivity of `O.lt` followed by `O.le`. -/
theorem AdmissibleOrder.lt_of_lt_of_le {N : Nat} (O : AdmissibleOrder N) {a b c : Fin N →₀ Nat}
    (hab : O.lt a b) (hbc : O.le b c) : O.lt a c := by
  rcases hbc with rfl | hbc
  · exact hab
  · exact O.trans hab hbc

/-- `O.le` respects monomial addition on both sides. -/
theorem AdmissibleOrder.add_le_add {N : Nat} (O : AdmissibleOrder N) {a₁ b₁ a₂ b₂ : Fin N →₀ Nat}
    (h1 : O.le a₁ b₁) (h2 : O.le a₂ b₂) : O.le (a₁ + a₂) (b₁ + b₂) := by
  have hL : O.le (a₁ + a₂) (b₁ + a₂) := by
    rcases h1 with rfl | h1lt
    · exact O.le_refl _
    · rw [add_comm a₁ a₂, add_comm b₁ a₂]
      exact Or.inr (O.add_lt_add_left a₂ h1lt)
  have hR : O.le (b₁ + a₂) (b₁ + b₂) := by
    rcases h2 with rfl | h2lt
    · exact O.le_refl _
    · exact Or.inr (O.add_lt_add_left b₁ h2lt)
  exact O.le_trans hL hR

/-- `O.le 0 m` for every monomial `m`. -/
theorem AdmissibleOrder.zero_le {N : Nat} (O : AdmissibleOrder N) (m : Fin N →₀ Nat) :
    O.le 0 m := by
  by_cases hm : m = 0
  · exact Or.inl hm.symm
  · exact Or.inr (O.zero_lt m hm)

/-- Graded lexicographic strict order induced by a variable bijection `rank : Fin N ≃ Fin N`. -/
def degLexLt {N : Nat} (rank : Fin N ≃ Fin N) (m₁ m₂ : Fin N →₀ Nat) : Prop :=
  monoDeg m₁ < monoDeg m₂ ∨
    (monoDeg m₁ = monoDeg m₂ ∧
      ∃ i : Fin N, (∀ j : Fin N, (rank i).val < (rank j).val → m₁ j = m₂ j) ∧ m₁ i < m₂ i)

/-- Base-`(b + 1)` integer weight used to certify well-foundedness of `degLexLt`. -/
private def degLexWeight {N : Nat} (rank : Fin N ≃ Fin N) (b : Nat) (m : Fin N →₀ Nat) : Nat :=
  ∑ k : Fin N, m (rank.symm k) * (b + 1) ^ k.val

/-- Helper: partial geometric sum `∑_{k < k₀} b * (b + 1)^k < (b + 1)^{k₀}`. -/
private theorem sum_base_lt_pow (b k₀ : Nat) :
    (∑ k ∈ Finset.range k₀, b * (b + 1) ^ k) < (b + 1) ^ k₀ := by
  induction k₀ with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : (b + 1) ^ r + b * (b + 1) ^ r = (b + 1) ^ r * (b + 1) := by ring
      omega

/-- Concrete graded-lexicographic `AdmissibleOrder N` determined by `rank : Fin N ≃ Fin N`. -/
def degLexOrder {N : Nat} (rank : Fin N ≃ Fin N) : AdmissibleOrder N where
  lt := degLexLt rank
  irrefl := fun m h => by
    rcases h with hlt | ⟨_, i, _, hi⟩
    · exact Nat.lt_irrefl _ hlt
    · exact Nat.lt_irrefl _ hi
  trans := fun {a b c} hab hbc => by
    rcases hab with hda | ⟨hda, i₁, hall₁, hi₁⟩
    · rcases hbc with hdb | ⟨hdb, _⟩
      · exact Or.inl (lt_trans hda hdb)
      · exact Or.inl (hdb ▸ hda)
    · rcases hbc with hdb | ⟨hdb, i₂, hall₂, hi₂⟩
      · exact Or.inl (hda.symm ▸ hdb)
      · refine Or.inr ⟨hda.trans hdb, ?_⟩
        rcases Nat.lt_trichotomy (rank i₁).val (rank i₂).val with hlt | heq | hgt
        · refine ⟨i₂, fun j hj => ?_, ?_⟩
          · exact (hall₁ j (lt_trans hlt hj)).trans (hall₂ j hj)
          · rw [hall₁ i₂ hlt]; exact hi₂
        · have hi_eq : i₁ = i₂ := rank.injective (Fin.ext heq)
          subst hi_eq
          exact ⟨i₁, fun j hj => (hall₁ j hj).trans (hall₂ j hj), lt_trans hi₁ hi₂⟩
        · refine ⟨i₁, fun j hj => ?_, ?_⟩
          · exact (hall₁ j hj).trans (hall₂ j (lt_trans hgt hj))
          · rw [← hall₂ i₁ hgt]; exact hi₁
  total := fun a b hne => by
    classical
    rcases Nat.lt_trichotomy (monoDeg a) (monoDeg b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · let S : Finset (Fin N) := Finset.univ.filter fun i => a i ≠ b i
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne
        ext i
        by_contra hdi
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
        rw [hemp] at hiS
        exact Finset.notMem_empty i hiS
      obtain ⟨i, hiS, hmax⟩ := Finset.exists_max_image S (fun j => (rank j).val) hSne
      have hall : ∀ j : Fin N, (rank i).val < (rank j).val → a j = b j := by
        intro j hj
        by_contra hdj
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
        have hle := hmax j hjS
        omega
      have hdi : a i ≠ b i := (Finset.mem_filter.mp hiS).2
      rcases Nat.lt_or_gt_of_ne hdi with hlt | hgt
      · exact Or.inl (Or.inr ⟨heq, i, hall, hlt⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, i, fun j hj => (hall j hj).symm, hgt⟩)
    · exact Or.inr (Or.inl hgt)
  wf := by
    have hkey : ∀ m₁ m₂ : Fin N →₀ Nat, degLexLt rank m₁ m₂ →
        Prod.Lex (· < ·) (· < ·) (monoDeg m₁, degLexWeight rank (monoDeg m₁) m₁)
          (monoDeg m₂, degLexWeight rank (monoDeg m₂) m₂) := by
      intro m₁ m₂ hlt
      rcases hlt with hd | ⟨hd, i, hall, hi⟩
      · exact Prod.Lex.left _ _ hd
      · rw [hd]
        apply Prod.Lex.right
        set d := monoDeg m₂
        let k₀ : Fin N := rank i
        -- Split `Fin N` into `k < k₀`, `k = k₀`, and `k > k₀`.
        let lo : Finset (Fin N) := Finset.univ.filter fun k => k.val < k₀.val
        let hiSet : Finset (Fin N) := Finset.univ.filter fun k => k₀.val < k.val
        have hsplit : ∀ f : Fin N → Nat,
            ∑ k : Fin N, f k = (∑ k ∈ lo, f k) + f k₀ + (∑ k ∈ hiSet, f k) := by
          intro f
          have huniv : (Finset.univ : Finset (Fin N)) = insert k₀ (lo ∪ hiSet) := by
            ext k
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, lo, hiSet,
              Finset.mem_filter, true_and, true_iff]
            rcases Nat.lt_trichotomy k.val k₀.val with h1 | h2 | h3
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Fin.ext h2)
            · exact Or.inr (Or.inr h3)
          have hnot : k₀ ∉ lo ∪ hiSet := by simp [lo, hiSet]
          have hdisj : Disjoint lo hiSet := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [lo, hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
            omega
          rw [huniv, Finset.sum_insert hnot, Finset.sum_union hdisj]
          omega
        have hhi_eq : ∑ k ∈ hiSet, m₁ (rank.symm k) * (d + 1) ^ k.val =
            ∑ k ∈ hiSet, m₂ (rank.symm k) * (d + 1) ^ k.val := by
          apply Finset.sum_congr rfl
          intro k hk
          have hlt_k : (rank i).val < (rank (rank.symm k)).val := by
            simpa [k₀] using (Finset.mem_filter.mp hk).2
          rw [hall (rank.symm k) hlt_k]
        have hlo_lt : ∑ k ∈ lo, m₁ (rank.symm k) * (d + 1) ^ k.val < (d + 1) ^ k₀.val := by
          have hle1 : ∑ k ∈ lo, m₁ (rank.symm k) * (d + 1) ^ k.val ≤
              ∑ k ∈ lo, d * (d + 1) ^ k.val := by
            apply Finset.sum_le_sum
            intro k _
            have hmk : m₁ (rank.symm k) ≤ d := by
              rw [← hd]; exact apply_le_monoDeg m₁ (rank.symm k)
            exact Nat.mul_le_mul_right _ hmk
          have himg : (lo.image Fin.val) = Finset.range k₀.val := by
            ext x
            simp only [Finset.mem_image, lo, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · intro hx; exact ⟨⟨x, lt_trans hx k₀.isLt⟩, hx, rfl⟩
          have hsum_eq : ∑ k ∈ lo, d * (d + 1) ^ k.val =
              ∑ x ∈ Finset.range k₀.val, d * (d + 1) ^ x := by
            rw [← himg, Finset.sum_image]
            intro a _ b _ hab
            exact Fin.ext hab
          rw [hsum_eq] at hle1
          exact lt_of_le_of_lt hle1 (sum_base_lt_pow d k₀.val)
        have hmid_step : m₁ (rank.symm k₀) * (d + 1) ^ k₀.val + (d + 1) ^ k₀.val ≤
            m₂ (rank.symm k₀) * (d + 1) ^ k₀.val := by
          have hsym : rank.symm k₀ = i := by simp [k₀]
          rw [hsym]
          have h1 : (m₁ i + 1) * (d + 1) ^ k₀.val ≤ m₂ i * (d + 1) ^ k₀.val :=
            Nat.mul_le_mul_right _ hi
          linarith
        dsimp only [degLexWeight]
        rw [hsplit (fun k => m₁ (rank.symm k) * (d + 1) ^ k.val),
            hsplit (fun k => m₂ (rank.symm k) * (d + 1) ^ k.val), hhi_eq]
        omega
    exact Subrelation.wf (fun {m₁ m₂} h => hkey m₁ m₂ h)
      (InvImage.wf (fun m => (monoDeg m, degLexWeight rank (monoDeg m) m))
        (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  zero_lt := fun m hm => by
    left
    have hne : monoDeg m ≠ 0 := fun h => hm ((monoDeg_eq_zero_iff m).mp h)
    simp only [monoDeg_zero]
    omega
  add_lt_add_left := fun m {a b} hab => by
    rcases hab with hd | ⟨hd, i, hall, hi⟩
    · left; rw [monoDeg_add, monoDeg_add]; omega
    · right
      refine ⟨by rw [monoDeg_add, monoDeg_add, hd], i, fun j hj => ?_, ?_⟩
      · simp only [Finsupp.add_apply, hall j hj]
      · simp only [Finsupp.add_apply]; omega

/-- `degLexOrder rank` orders degree-1 variables strictly according to `rank`. -/
theorem degLexOrder_single_lt {N : Nat} (rank : Fin N ≃ Fin N) (u v : Fin N) :
    (degLexOrder rank).lt (Finsupp.single u 1) (Finsupp.single v 1) ↔
      (rank u).val < (rank v).val := by
  dsimp only [degLexOrder, degLexLt]
  simp only [monoDeg_single_one, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro ⟨i, hall, hi⟩
    have hiv : i = v := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hi
      omega
    subst hiv
    by_contra hge
    have hne : u ≠ i := fun h => by subst h; omega
    have hlt : (rank i).val < (rank u).val := by
      have hval_ne : (rank u).val ≠ (rank i).val := fun h => hne (rank.injective (Fin.ext h))
      omega
    have heq := hall u hlt
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at heq
    omega
  · intro hlt
    have hne : u ≠ v := fun h => by subst h; omega
    refine ⟨v, fun j hj => ?_, ?_⟩
    · have hju : j ≠ u := fun h => by subst h; omega
      have hjv : j ≠ v := fun h => by subst h; omega
      rw [Finsupp.single_eq_of_ne hju, Finsupp.single_eq_of_ne hjv]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
      omega

/-- Every nonempty finite set of monomials has a unique maximum under `O`. -/
theorem AdmissibleOrder.exists_max {N : Nat} (O : AdmissibleOrder N)
    (S : Finset (Fin N →₀ Nat)) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ m' ∈ S, O.le m' m := by
  induction S using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | @insert a S' _ ih =>
      by_cases hS' : S'.Nonempty
      · obtain ⟨m, hmS', hmax⟩ := ih hS'
        by_cases ham : a = m
        · subst ham
          refine ⟨a, Finset.mem_insert_self a S', fun m' hm' => ?_⟩
          rcases Finset.mem_insert.mp hm' with rfl | hm'S'
          · exact O.le_refl m'
          · exact hmax m' hm'S'
        · rcases O.total a m ham with halt | hmlt
          · refine ⟨m, Finset.mem_insert_of_mem hmS', fun m' hm' => ?_⟩
            rcases Finset.mem_insert.mp hm' with rfl | hm'S'
            · exact Or.inr halt
            · exact hmax m' hm'S'
          · refine ⟨a, Finset.mem_insert_self a S', fun m' hm' => ?_⟩
            rcases Finset.mem_insert.mp hm' with rfl | hm'S'
            · exact O.le_refl m'
            · exact O.le_trans (hmax m' hm'S') (Or.inr hmlt)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        subst hS'
        exact ⟨a, Finset.mem_singleton_self a, fun m' hm' =>
          Or.inl (Finset.mem_singleton.mp hm')⟩

/-- Leading monomial of a nonzero multivariate polynomial `p` under `O`. -/
noncomputable def AdmissibleOrder.lm {F : Type} [CommRing F] {N : Nat} (O : AdmissibleOrder N)
    (p : MvPolynomial (Fin N) F) (hp : p ≠ 0) : Fin N →₀ Nat :=
  Classical.choose (O.exists_max p.support (MvPolynomial.support_nonempty.mpr hp))

/-- The leading monomial belongs to `p.support`. -/
theorem AdmissibleOrder.lm_mem_support {F : Type} [CommRing F] {N : Nat} (O : AdmissibleOrder N)
    {p : MvPolynomial (Fin N) F} (hp : p ≠ 0) :
    O.lm p hp ∈ p.support :=
  (Classical.choose_spec (O.exists_max p.support (MvPolynomial.support_nonempty.mpr hp))).1

/-- Every monomial in `p.support` is `≤ O.lm p hp`. -/
theorem AdmissibleOrder.le_lm_of_mem_support {F : Type} [CommRing F] {N : Nat}
    (O : AdmissibleOrder N) {p : MvPolynomial (Fin N) F} (hp : p ≠ 0)
    {m : Fin N →₀ Nat} (hm : m ∈ p.support) : O.le m (O.lm p hp) :=
  (Classical.choose_spec (O.exists_max p.support (MvPolynomial.support_nonempty.mpr hp))).2 m hm

/-- Characterization of `O.lm p hp` as the unique maximal monomial of `p.support`. -/
theorem AdmissibleOrder.lm_eq_of_mem_of_max {F : Type} [CommRing F] {N : Nat}
    (O : AdmissibleOrder N) {p : MvPolynomial (Fin N) F} (hp : p ≠ 0)
    {m : Fin N →₀ Nat} (hm : m ∈ p.support) (hmax : ∀ m' ∈ p.support, O.le m' m) :
    O.lm p hp = m := by
  have h1 := hmax (O.lm p hp) (O.lm_mem_support hp)
  have h2 := O.le_lm_of_mem_support hp hm
  rcases h1 with heq | hlt1
  · exact heq
  · rcases h2 with heq | hlt2
    · exact heq.symm
    · exact absurd hlt2 (O.asymm hlt1)

/-- A monomial `m` is reducible modulo an ideal `I` under `O` when it is the leading monomial of
some nonzero polynomial in `I`. -/
def IsReducible {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (m : Fin N →₀ Nat) : Prop :=
  ∃ q ∈ I, ∃ hq : q ≠ 0, O.lm q hq = m

/-- Monotonicity of reducibility with respect to ideal inclusion. -/
theorem isReducible_mono {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I₁ I₂ : Ideal (MvPolynomial (Fin N) F)} (hle : I₁ ≤ I₂) {m : Fin N →₀ Nat}
    (h : IsReducible O I₁ m) : IsReducible O I₂ m := by
  rcases h with ⟨q, hqI, hq0, hlm⟩
  exact ⟨q, hle hqI, hq0, hlm⟩

/-- A polynomial `r` is reduced modulo `I` under `O` when every monomial in its support is
irreducible modulo `I`. -/
def IsReduced {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (r : MvPolynomial (Fin N) F) : Prop :=
  ∀ m ∈ r.support, ¬ IsReducible O I m

/-- Zero is reduced modulo any ideal. -/
theorem isReduced_zero {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) : IsReduced O I 0 := by
  intro m hm; simp at hm

/-- `IsReduced` is closed under addition, negation, subtraction, and scalar multiplication. -/
theorem isReduced_add {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} {r₁ r₂ : MvPolynomial (Fin N) F}
    (h1 : IsReduced O I r₁) (h2 : IsReduced O I r₂) : IsReduced O I (r₁ + r₂) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
  · exact h1 m hm1
  · exact h2 m hm2

/-- `IsReduced` is closed under scalar multiplication. -/
theorem isReduced_smul {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} (a : F) {r : MvPolynomial (Fin N) F}
    (hr : IsReduced O I r) : IsReduced O I (a • r) :=
  fun m hm => hr m (MvPolynomial.support_smul hm)

/-- `IsReduced` is closed under finite sums. -/
theorem isReduced_sum {F : Type} [Field F] {N : Nat} {ι : Type*} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} (s : Finset ι) (f : ι → MvPolynomial (Fin N) F)
    (hf : ∀ i ∈ s, IsReduced O I (f i)) : IsReduced O I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isReduced_zero O I
  | @insert a s' hnot ih =>
      rw [Finset.sum_insert hnot]
      exact isReduced_add O (hf a (Finset.mem_insert_self a s'))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Uniqueness of reduced representatives modulo `I`. -/
theorem idealReduce_unique {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} {p r₁ r₂ : MvPolynomial (Fin N) F}
    (h1 : p - r₁ ∈ I) (hr₁ : IsReduced O I r₁)
    (h2 : p - r₂ ∈ I) (hr₂ : IsReduced O I r₂) : r₁ = r₂ := by
  by_contra hne
  have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_mem : r₁ - r₂ ∈ I := by
    have heq : r₁ - r₂ = (p - r₂) - (p - r₁) := by ring
    rw [heq]
    exact I.sub_mem h2 h1
  have hlm_red : IsReducible O I (O.lm (r₁ - r₂) hsub_ne) := ⟨r₁ - r₂, hsub_mem, hsub_ne, rfl⟩
  have hlm_supp : O.lm (r₁ - r₂) hsub_ne ∈ (r₁ + -r₂).support := by
    have h := O.lm_mem_support hsub_ne
    rwa [← sub_eq_add_neg]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hlm_supp) with hmem1 | hmem2
  · exact hr₁ _ hmem1 hlm_red
  · have hmem2' : O.lm (r₁ - r₂) hsub_ne ∈ r₂.support := by
      simpa [MvPolynomial.mem_support_iff] using hmem2
    exact hr₂ _ hmem2' hlm_red

/-- Existence of a reduced representative `r` for any single monomial `m` modulo `I`, with every
monomial in `r.support` bounded by `m` under `O.le`. -/
theorem exists_idealReduce_monomial {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (m : Fin N →₀ Nat) :
    ∃ r : MvPolynomial (Fin N) F,
      MvPolynomial.monomial m (1 : F) - r ∈ I ∧
      IsReduced O I r ∧
      ∀ m' ∈ r.support, O.le m' m := by
  induction m using O.wf.induction with
  | h m ih =>
      by_cases hred : IsReducible O I m
      · rcases hred with ⟨g, hgI, hg0, hglm⟩
        have hc_ne : g.coeff m ≠ 0 := by
          rw [← hglm]
          exact MvPolynomial.mem_support_iff.mp (O.lm_mem_support hg0)
        let g' : MvPolynomial (Fin N) F := MvPolynomial.C (g.coeff m)⁻¹ * g
        have hg'I : g' ∈ I := I.mul_mem_left _ hgI
        let p' : MvPolynomial (Fin N) F := MvPolynomial.monomial m (1 : F) - g'
        have hp'_lt : ∀ m' ∈ p'.support, O.lt m' m := by
          intro m' hm'
          have hcoeff_ne : p'.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
          by_cases heq : m' = m
          · subst heq
            exfalso
            apply hcoeff_ne
            simp [p', g', MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc_ne]
          · have hg_ne : g.coeff m' ≠ 0 := by
              intro hg0'
              apply hcoeff_ne
              simp [p', g', MvPolynomial.coeff_monomial,
                MvPolynomial.coeff_C_mul, Ne.symm heq, hg0']
            have hm'g : m' ∈ g.support := MvPolynomial.mem_support_iff.mpr hg_ne
            have hle := O.le_lm_of_mem_support hg0 hm'g
            rw [hglm] at hle
            rcases hle with rfl | hlt
            · exact absurd rfl heq
            · exact hlt
        let redM : (m' : Fin N →₀ Nat) → O.lt m' m → MvPolynomial (Fin N) F :=
          fun m' hlt => Classical.choose (ih m' hlt)
        let r : MvPolynomial (Fin N) F :=
          ∑ m' ∈ p'.support.attach, MvPolynomial.C (p'.coeff m'.1) * redM m'.1 (hp'_lt m'.1 m'.2)
        refine ⟨r, ?_, ?_, ?_⟩
        · have hp'_sum : p' = ∑ m' ∈ p'.support.attach,
              MvPolynomial.C (p'.coeff m'.1) * MvPolynomial.monomial m'.1 (1 : F) := by
            conv_lhs => rw [p'.as_sum]
            rw [← Finset.sum_attach p'.support]
            apply Finset.sum_congr rfl
            intro m' _
            rw [MvPolynomial.C_mul_monomial, mul_one]
          have hdiff : MvPolynomial.monomial m (1 : F) - r = g' + (p' - r) := by
            dsimp only [p']; ring
          rw [hdiff]
          refine I.add_mem hg'I ?_
          rw [hp'_sum]
          dsimp only [r]
          rw [← Finset.sum_sub_distrib]
          refine I.sum_mem fun m' _ => ?_
          rw [← mul_sub]
          exact I.mul_mem_left _ (Classical.choose_spec (ih m'.1 (hp'_lt m'.1 m'.2))).1
        · apply isReduced_sum O
          intro m' _
          rw [← MvPolynomial.smul_eq_C_mul]
          exact isReduced_smul O _ (Classical.choose_spec (ih m'.1 (hp'_lt m'.1 m'.2))).2.1
        · intro m'' hm''
          have hex : ∃ m' ∈ p'.support.attach,
              m'' ∈ (MvPolynomial.C (p'.coeff m'.1) * redM m'.1 (hp'_lt m'.1 m'.2)).support := by
            by_contra hno
            push Not at hno
            have hc0 : r.coeff m'' = 0 := by
              dsimp only [r]
              rw [MvPolynomial.coeff_sum]
              apply Finset.sum_eq_zero
              intro m' hm'
              exact MvPolynomial.notMem_support_iff.mp (hno m' hm')
            exact MvPolynomial.mem_support_iff.mp hm'' hc0
          rcases hex with ⟨m', _, hm''_mem⟩
          rw [← MvPolynomial.smul_eq_C_mul] at hm''_mem
          have hm''_red := MvPolynomial.support_smul hm''_mem
          have hle1 := (Classical.choose_spec (ih m'.1 (hp'_lt m'.1 m'.2))).2.2 m'' hm''_red
          exact Or.inr (O.lt_of_le_of_lt hle1 (hp'_lt m'.1 m'.2))
      · refine ⟨MvPolynomial.monomial m (1 : F), by simp, ?_, ?_⟩
        · intro m' hm'
          have h1 : m' = m := by
            have hc := MvPolynomial.mem_support_iff.mp hm'
            simp [MvPolynomial.coeff_monomial] at hc
            exact hc.symm
          exact h1 ▸ hred
        · intro m' hm'
          have h1 : m' = m := by
            have hc := MvPolynomial.mem_support_iff.mp hm'
            simp [MvPolynomial.coeff_monomial] at hc
            exact hc.symm
          exact Or.inl h1

/-- Existence of a unique reduced representative for every polynomial `p` modulo `I`. -/
theorem exists_idealReduce {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (p : MvPolynomial (Fin N) F) :
    ∃ r : MvPolynomial (Fin N) F, p - r ∈ I ∧ IsReduced O I r := by
  let redM : (Fin N →₀ Nat) → MvPolynomial (Fin N) F :=
    fun m => Classical.choose (exists_idealReduce_monomial O I m)
  let r : MvPolynomial (Fin N) F :=
    ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * redM m
  refine ⟨r, ?_, ?_⟩
  · have hp_sum : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : F) := by
      conv_lhs => rw [p.as_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hsub_eq : p - r =
        ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * (MvPolynomial.monomial m (1 : F) - redM m) := by
      conv_lhs => rw [hp_sum]
      dsimp only [r]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_sub]
    rw [hsub_eq]
    refine I.sum_mem fun m _ =>
      I.mul_mem_left _ (Classical.choose_spec (exists_idealReduce_monomial O I m)).1
  · apply isReduced_sum O
    intro m _
    rw [← MvPolynomial.smul_eq_C_mul]
    exact isReduced_smul O _ (Classical.choose_spec (exists_idealReduce_monomial O I m)).2.1

/-- The unique `F`-linear ideal reduction operator `R_I : F[X] →ₗ[F] F[X]` under `O`. -/
noncomputable def idealReduce {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) :
    MvPolynomial (Fin N) F →ₗ[F] MvPolynomial (Fin N) F where
  toFun := fun p => Classical.choose (exists_idealReduce O I p)
  map_add' := fun p q => by
    have hp := Classical.choose_spec (exists_idealReduce O I p)
    have hq := Classical.choose_spec (exists_idealReduce O I q)
    have hpq := Classical.choose_spec (exists_idealReduce O I (p + q))
    apply idealReduce_unique O (p := p + q) hpq.1 hpq.2
    · have heq : p + q - (Classical.choose (exists_idealReduce O I p) +
          Classical.choose (exists_idealReduce O I q)) =
          (p - Classical.choose (exists_idealReduce O I p)) +
          (q - Classical.choose (exists_idealReduce O I q)) := by ring
      rw [heq]
      exact I.add_mem hp.1 hq.1
    · exact isReduced_add O hp.2 hq.2
  map_smul' := fun a p => by
    have hp := Classical.choose_spec (exists_idealReduce O I p)
    have hap := Classical.choose_spec (exists_idealReduce O I (a • p))
    dsimp only [RingHom.id_apply]
    apply idealReduce_unique O (p := a • p) hap.1 hap.2
    · rw [← smul_sub, MvPolynomial.smul_eq_C_mul]
      exact I.mul_mem_left _ hp.1
    · exact isReduced_smul O a hp.2

/-- `p - R_I(p) ∈ I`. -/
theorem sub_idealReduce_mem {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (p : MvPolynomial (Fin N) F) :
    p - idealReduce O I p ∈ I :=
  (Classical.choose_spec (exists_idealReduce O I p)).1

/-- `R_I(p)` is reduced modulo `I`. -/
theorem isReduced_idealReduce {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (p : MvPolynomial (Fin N) F) :
    IsReduced O I (idealReduce O I p) :=
  (Classical.choose_spec (exists_idealReduce O I p)).2

/-- Characterization of `idealReduce O I p`: any reduced `r` with `p - r ∈ I` equals `R_I(p)`. -/
theorem idealReduce_eq_of_mem {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} {p r : MvPolynomial (Fin N) F}
    (hmem : p - r ∈ I) (hred : IsReduced O I r) :
    idealReduce O I p = r :=
  idealReduce_unique O (sub_idealReduce_mem O I p) (isReduced_idealReduce O I p) hmem hred

/-- `R_I(p) = 0` if and only if `p ∈ I`. -/
theorem idealReduce_eq_zero_iff {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (p : MvPolynomial (Fin N) F) :
    idealReduce O I p = 0 ↔ p ∈ I := by
  constructor
  · intro h0
    have h := sub_idealReduce_mem O I p
    rwa [h0, sub_zero] at h
  · intro hpI
    exact idealReduce_eq_of_mem O (by simpa using hpI) (isReduced_zero O I)

/-- `R_I` fixes every reduced polynomial. -/
theorem idealReduce_of_isReduced {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I : Ideal (MvPolynomial (Fin N) F)} {r : MvPolynomial (Fin N) F}
    (hred : IsReduced O I r) : idealReduce O I r = r :=
  idealReduce_eq_of_mem O (by simp) hred

/-- Every monomial appearing in `R_I(m)` satisfies `m' ⪯ m`. -/
theorem idealReduce_monomial_le {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    (I : Ideal (MvPolynomial (Fin N) F)) (m : Fin N →₀ Nat) :
    ∀ m' ∈ (idealReduce O I (MvPolynomial.monomial m (1 : F))).support, O.le m' m := by
  obtain ⟨r, hmem, hred, hle⟩ := exists_idealReduce_monomial O I m
  rw [idealReduce_eq_of_mem O hmem hred]
  exact hle

/-- **Observation 2.3:** If `I₁ ≤ I₂`, then `R_{I₂}(p * R_{I₁}(q)) = R_{I₂}(p * q)`. -/
theorem obs2_3_idealReduce_mul_idealReduce {F : Type} [Field F] {N : Nat} (O : AdmissibleOrder N)
    {I₁ I₂ : Ideal (MvPolynomial (Fin N) F)} (hle : I₁ ≤ I₂)
    (p q : MvPolynomial (Fin N) F) :
    idealReduce O I₂ (p * idealReduce O I₁ q) = idealReduce O I₂ (p * q) := by
  apply idealReduce_eq_of_mem O _ (isReduced_idealReduce O I₂ (p * q))
  have h1 : p * (q - idealReduce O I₁ q) ∈ I₂ :=
    I₂.mul_mem_left p (hle (sub_idealReduce_mem O I₁ q))
  have h2 : p * q - idealReduce O I₂ (p * q) ∈ I₂ := sub_idealReduce_mem O I₂ (p * q)
  have heq : p * idealReduce O I₁ q - idealReduce O I₂ (p * q) =
      (p * q - idealReduce O I₂ (p * q)) - p * (q - idealReduce O I₁ q) := by ring
  rw [heq]
  exact I₂.sub_mem h2 h1

/-- Boolean value embedded into a field `F`. -/
def boolToField (F : Type) [CommRing F] (b : Bool) : F :=
  if b then 1 else 0

/-- Multilinear Boolean indicator polynomial `1_ξ` restricted to variable subset `S ⊆ Fin N`. -/
noncomputable def subsetBoolInd (F : Type) [CommRing F] {N : Nat} (S : Finset (Fin N))
    (ξ : Fin N → Bool) : MvPolynomial (Fin N) F :=
  ∏ i ∈ S, if ξ i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Subset Boolean indicators sum to `1` over all `ξ : S → Bool` (represented via `S → Bool`
extended by `false` outside `S`). -/
private theorem sum_subsetBoolInd_eq_one (F : Type) [CommRing F] {N : Nat} (S : Finset (Fin N)) :
    (∑ ξ : S → Bool, subsetBoolInd F S (fun i => if h : i ∈ S then ξ ⟨i, h⟩ else false)) = 1 := by
  classical
  have hprod : (∏ i ∈ S, ((MvPolynomial.X i : MvPolynomial (Fin N) F) +
      (1 - MvPolynomial.X i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    ring
  rw [← hprod, Finset.prod_add]
  -- Reindex `T ∈ S.powerset` by indicator `ξ : S → Bool` (`ξ ⟨i, hi⟩ = decide (i ∈ T)`).
  refine Finset.sum_bij
    (fun (ξ : S → Bool) _ => S.filter fun i => if h : i ∈ S then ξ ⟨i, h⟩ = true else false)
    (fun ξ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ S))
    (fun ξ₁ _ ξ₂ _ heq => by
      funext ⟨i, hi⟩
      have hmem : i ∈ S.filter (fun j => if h : j ∈ S then ξ₁ ⟨j, h⟩ = true else false) ↔
          i ∈ S.filter (fun j => if h : j ∈ S then ξ₂ ⟨j, h⟩ = true else false) := by rw [heq]
      simp only [Finset.mem_filter, hi, ↓reduceDIte, true_and] at hmem
      cases h1 : ξ₁ ⟨i, hi⟩ <;> cases h2 : ξ₂ ⟨i, hi⟩ <;> simp_all)
    (fun T hT => by
      refine ⟨fun ⟨i, _⟩ => decide (i ∈ T), Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiS, h⟩
        simp only [hiS, ↓reduceDIte, decide_eq_true_eq] at h
        exact h
      · intro hiT
        have hiS : i ∈ S := Finset.mem_powerset.mp hT hiT
        simp [hiS, hiT])
    (fun ξ _ => by
      dsimp only [subsetBoolInd]
      let T := S.filter fun i => if h : i ∈ S then ξ ⟨i, h⟩ = true else false
      have hpart : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ S)
      have hdisj : Disjoint T (S \ T) := Finset.disjoint_sdiff
      let f : Fin N → MvPolynomial (Fin N) F := fun i =>
        if (if h : i ∈ S then ξ ⟨i, h⟩ else false) = true then MvPolynomial.X i else 1 - MvPolynomial.X i
      have hsplit : ∏ i ∈ S, f i = (∏ i ∈ T, f i) * (∏ i ∈ S \ T, f i) := by
        conv_lhs => rw [← hpart]
        exact Finset.prod_union hdisj
      change ∏ i ∈ S, f i = _
      rw [hsplit]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hiT
        have hi' := Finset.mem_filter.mp hiT
        have htrue : ξ ⟨i, hi'.1⟩ = true := by simpa [hi'.1] using hi'.2
        simp [f, hi'.1, htrue]
      · apply Finset.prod_congr rfl
        intro i hiST
        rcases Finset.mem_sdiff.mp hiST with ⟨hiS, hiNT⟩
        have hfalse : ξ ⟨i, hiS⟩ = false := by
          cases hb : ξ ⟨i, hiS⟩
          · rfl
          · exfalso
            apply hiNT
            exact Finset.mem_filter.mpr ⟨hiS, by simp [hiS, hb]⟩
        simp [f, hiS, hfalse])

/-- Variable support of a polynomial `p`: all variables occurring in some monomial of `p`. -/
noncomputable def polyVars {F : Type} [CommRing F] {N : Nat} (p : MvPolynomial (Fin N) F) :
    Finset (Fin N) :=
  p.support.biUnion Finsupp.support

/-- Every variable in `polyVars (p + q)` lies in `polyVars p ∪ polyVars q`. -/
theorem polyVars_add_subset {F : Type} [CommRing F] {N : Nat}
    (p q : MvPolynomial (Fin N) F) : polyVars (p + q) ⊆ polyVars p ∪ polyVars q := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨m, hm, him⟩
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmp | hmq
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, hmp, him⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hmq, him⟩)

/-- **Lemma 2.4 (Boolean Implication Equals Ideal Membership, Subset-Scoped):**
Let `S ⊆ Fin N` be a set of variables and `Q ⊆ F[X]` be a set of polynomials containing all
Boolean axioms `X i ^ 2 - X i` for `i ∈ S`. If `polyVars g ⊆ S` and every `q ∈ Q` has
`polyVars q ⊆ S`, then `g ∈ Ideal.span Q` if and only if `g` vanishes on every Boolean assignment
`ξ : Fin N → Bool` that annihilates `Q`. -/
theorem lemma2_4_boolean_ideal_mem_subset {F : Type} [Field F] {N : Nat}
    (S : Finset (Fin N)) (Q : Set (MvPolynomial (Fin N) F)) (g : MvPolynomial (Fin N) F)
    (hbool : ∀ i ∈ S, (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin N) F) ∈ Q)
    (hQVars : ∀ q ∈ Q, polyVars q ⊆ S) (hgVars : polyVars g ⊆ S) :
    g ∈ Ideal.span Q ↔
      ∀ ξ : Fin N → Bool, (∀ q ∈ Q, MvPolynomial.eval (fun i => boolToField F (ξ i)) q = 0) →
        MvPolynomial.eval (fun i => boolToField F (ξ i)) g = 0 := by
  classical
  constructor
  · intro hgI ξ hQξ
    refine Submodule.span_induction (p := fun p _ => MvPolynomial.eval (fun i => boolToField F (ξ i)) p = 0)
      (fun q hq => hQξ q hq) (by simp)
      (fun p₁ p₂ _ _ h1 h2 => by simp [h1, h2])
      (fun r p _ hp => by simp [hp]) hgI
  · intro hvanish
    let B : Set (MvPolynomial (Fin N) F) :=
      { p | ∃ i ∈ S, p = MvPolynomial.X i ^ 2 - MvPolynomial.X i }
    have hBQ : Ideal.span B ≤ Ideal.span Q := Ideal.span_mono (by
      rintro p ⟨i, hiS, rfl⟩; exact hbool i hiS)
    -- Key identity: for every polynomial `p` with `polyVars p ⊆ S` and every `ξ : Fin N → Bool`,
    -- `(p - C (eval ξ p)) * subsetBoolInd F S ξ ∈ Ideal.span B`.
    have hmul_ind : ∀ (ξ : Fin N → Bool) (p : MvPolynomial (Fin N) F), polyVars p ⊆ S →
        (p - MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i)) p)) *
          subsetBoolInd F S ξ ∈ Ideal.span B := by
      intro ξ p hpVars
      -- First prove for single monomials `m` with `m.support ⊆ S`.
      have hvar : ∀ i ∈ S,
          (MvPolynomial.X i - MvPolynomial.C (boolToField F (ξ i))) *
            subsetBoolInd F S ξ ∈ Ideal.span B := by
        intro i hiS
        dsimp only [subsetBoolInd]
        rw [← Finset.mul_prod_erase S _ hiS, ← mul_assoc]
        apply (Ideal.span B).mul_mem_right
        have hbi : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin N) F) ∈
            Ideal.span B := Ideal.subset_span ⟨i, hiS, rfl⟩
        cases hξi : ξ i
        · simp only [boolToField, Bool.false_eq_true, ↓reduceIte, map_zero, sub_zero]
          have heq : (MvPolynomial.X i : MvPolynomial (Fin N) F) * (1 - MvPolynomial.X i) =
              -(MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by ring
          rw [heq]
          exact (Ideal.span B).neg_mem hbi
        · simp only [boolToField, ↓reduceIte, map_one]
          have heq : ((MvPolynomial.X i : MvPolynomial (Fin N) F) - 1) * MvPolynomial.X i =
              MvPolynomial.X i ^ 2 - MvPolynomial.X i := by ring
          rw [heq]
          exact hbi
      have hmono : ∀ m : Fin N →₀ Nat, m.support ⊆ S →
          (MvPolynomial.monomial m (1 : F) -
            MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i))
              (MvPolynomial.monomial m (1 : F)))) *
            subsetBoolInd F S ξ ∈ Ideal.span B := by
        intro m
        induction m using Finsupp.induction with
        | zero =>
            intro _
            have h0 : MvPolynomial.monomial (0 : Fin N →₀ Nat) (1 : F) = 1 := rfl
            rw [h0, map_one, map_one, sub_self, zero_mul]
            exact (Ideal.span B).zero_mem
        | @single_add i e m' hi he ih =>
            intro hsupp
            have hiS : i ∈ S := hsupp (by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hi, add_zero]
              exact he)
            have hm'S : m'.support ⊆ S := by
              intro j hj
              apply hsupp
              rw [Finsupp.mem_support_iff, Finsupp.add_apply]
              have hne : j ≠ i := fun h => hi (h ▸ hj)
              rw [Finsupp.single_eq_of_ne hne, zero_add]
              exact Finsupp.mem_support_iff.mp hj
            have hprod_split : MvPolynomial.monomial (Finsupp.single i e + m') (1 : F) =
                MvPolynomial.X i ^ e * MvPolynomial.monomial m' (1 : F) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            -- Prove for `X i ^ e` by induction on `e`.
            have hpow_mem : ∀ k : Nat,
                (MvPolynomial.X i ^ k - MvPolynomial.C (boolToField F (ξ i) ^ k)) *
                  subsetBoolInd F S ξ ∈ Ideal.span B := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk =>
                  have hsplit : (MvPolynomial.X i ^ (k + 1) -
                      MvPolynomial.C (boolToField F (ξ i) ^ (k + 1))) * subsetBoolInd F S ξ =
                      MvPolynomial.X i * ((MvPolynomial.X i ^ k -
                        MvPolynomial.C (boolToField F (ξ i) ^ k)) * subsetBoolInd F S ξ) +
                      MvPolynomial.C (boolToField F (ξ i) ^ k) *
                        ((MvPolynomial.X i - MvPolynomial.C (boolToField F (ξ i))) *
                          subsetBoolInd F S ξ) := by
                    simp only [pow_succ, map_mul]; ring
                  rw [hsplit]
                  exact (Ideal.span B).add_mem
                    ((Ideal.span B).mul_mem_left _ ihk)
                    ((Ideal.span B).mul_mem_left _ (hvar i hiS))
            rw [hprod_split, map_mul, map_pow, MvPolynomial.eval_X, map_mul]
            have hcombine : (MvPolynomial.X i ^ e * MvPolynomial.monomial m' (1 : F) -
                MvPolynomial.C (boolToField F (ξ i) ^ e) *
                MvPolynomial.C (MvPolynomial.eval (fun j => boolToField F (ξ j))
                  (MvPolynomial.monomial m' (1 : F)))) * subsetBoolInd F S ξ =
                MvPolynomial.X i ^ e * ((MvPolynomial.monomial m' (1 : F) -
                  MvPolynomial.C (MvPolynomial.eval (fun j => boolToField F (ξ j))
                    (MvPolynomial.monomial m' (1 : F)))) * subsetBoolInd F S ξ) +
                MvPolynomial.C (MvPolynomial.eval (fun j => boolToField F (ξ j))
                  (MvPolynomial.monomial m' (1 : F))) *
                  ((MvPolynomial.X i ^ e - MvPolynomial.C (boolToField F (ξ i) ^ e)) *
                    subsetBoolInd F S ξ) := by ring
            rw [hcombine]
            exact (Ideal.span B).add_mem
              ((Ideal.span B).mul_mem_left _ (ih hm'S))
              ((Ideal.span B).mul_mem_left _ (hpow_mem e))
      have hp_sum : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : F) := by
        conv_lhs => rw [p.as_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have heval_sum : (MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i)) p) :
            MvPolynomial (Fin N) F) =
          ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
            MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i))
              (MvPolynomial.monomial m (1 : F))) := by
        conv_lhs => rw [hp_sum]
        simp only [map_sum, map_mul, MvPolynomial.eval_C]
      have hsub_eq : (p - MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i)) p)) *
          subsetBoolInd F S ξ =
          ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
            ((MvPolynomial.monomial m (1 : F) -
              MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (ξ i))
                (MvPolynomial.monomial m (1 : F)))) * subsetBoolInd F S ξ) := by
        conv_lhs => arg 1; arg 1; rw [hp_sum]
        rw [heval_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        ring
      rw [hsub_eq]
      refine (Ideal.span B).sum_mem fun m hm => ?_
      refine (Ideal.span B).mul_mem_left _ (hmono m ?_)
      intro i hi
      exact hpVars (Finset.mem_biUnion.mpr ⟨m, hm, hi⟩)
    -- Step 2: `g - ∑ ξ, C(eval ξ g) * subsetBoolInd F S ξ ∈ Ideal.span B ≤ Ideal.span Q`.
    let extξ : (S → Bool) → Fin N → Bool := fun ξ i => if h : i ∈ S then ξ ⟨i, h⟩ else false
    have hdecomp : g - ∑ ξ : S → Bool,
        MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g) *
          subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q := by
      apply hBQ
      have h1 : g - ∑ ξ : S → Bool,
          MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g) *
            subsetBoolInd F S (extξ ξ) =
          ∑ ξ : S → Bool, (g - MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g)) *
            subsetBoolInd F S (extξ ξ) := by
        rw [Finset.sum_congr rfl (fun ξ _ => sub_mul g _ _), Finset.sum_sub_distrib,
          ← Finset.mul_sum, sum_subsetBoolInd_eq_one, mul_one]
      rw [h1]
      exact (Ideal.span B).sum_mem fun ξ _ => hmul_ind (extξ ξ) g hgVars
    -- Step 3: Whenever `eval (extξ ξ) g ≠ 0`, some `q ∈ Q` does not vanish on `extξ ξ`, whence
    -- `subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q`.
    have hterm : ∀ ξ : S → Bool,
        MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g) *
          subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q := by
      intro ξ
      by_cases h0 : MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g = 0
      · rw [h0, map_zero, zero_mul]; exact (Ideal.span Q).zero_mem
      · have hex : ∃ q ∈ Q, MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) q ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h0 (hvanish (extξ ξ) hall)
        rcases hex with ⟨q, hqQ, hqne⟩
        set c : F := MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) q
        have hq_ind : (q - MvPolynomial.C c) * subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q :=
          hBQ (hmul_ind (extξ ξ) q (hQVars q hqQ))
        have hq_mul : q * subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q :=
          (Ideal.span Q).mul_mem_right _ (Ideal.subset_span hqQ)
        have hc_ind : MvPolynomial.C c * subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q := by
          have heq : MvPolynomial.C c * subsetBoolInd F S (extξ ξ) =
              q * subsetBoolInd F S (extξ ξ) - (q - MvPolynomial.C c) * subsetBoolInd F S (extξ ξ) := by
            ring
          rw [heq]
          exact (Ideal.span Q).sub_mem hq_mul hq_ind
        have hind_mem : subsetBoolInd F S (extξ ξ) ∈ Ideal.span Q := by
          have h1 : subsetBoolInd F S (extξ ξ) =
              MvPolynomial.C c⁻¹ * (MvPolynomial.C c * subsetBoolInd F S (extξ ξ)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hqne, map_one, one_mul]
          rw [h1]
          exact (Ideal.span Q).mul_mem_left _ hc_ind
        exact (Ideal.span Q).mul_mem_left _ hind_mem
    have heq : g = (g - ∑ ξ : S → Bool,
        MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g) *
          subsetBoolInd F S (extξ ξ)) +
        ∑ ξ : S → Bool,
          MvPolynomial.C (MvPolynomial.eval (fun i => boolToField F (extξ ξ i)) g) *
            subsetBoolInd F S (extξ ξ) := by ring
    rw [heq]
    exact (Ideal.span Q).add_mem hdecomp ((Ideal.span Q).sum_mem fun ξ _ => hterm ξ)

/-- **Lemma 2.4 (Full Boolean-Cube Ideal Membership):** specialization of
`lemma2_4_boolean_ideal_mem_subset` to `S = Finset.univ`. -/
theorem lemma2_4_boolean_ideal_mem {F : Type} [Field F] {N : Nat}
    (Q : Set (MvPolynomial (Fin N) F)) (g : MvPolynomial (Fin N) F)
    (hbool : ∀ i : Fin N, (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin N) F) ∈ Q) :
    g ∈ Ideal.span Q ↔
      ∀ ξ : Fin N → Bool, (∀ q ∈ Q, MvPolynomial.eval (fun i => boolToField F (ξ i)) q = 0) →
        MvPolynomial.eval (fun i => boolToField F (ξ i)) g = 0 :=
  lemma2_4_boolean_ideal_mem_subset Finset.univ Q g (fun i _ => hbool i)
    (fun _ _ => Finset.subset_univ _) (Finset.subset_univ _)

/-! ## Section 2: Razborov Pseudo-Reduction (Lemma 2.2) & Support Framework (Lemma 4.6) -/

/-- **Definition 2.1 (Degree-`D` Pseudo-Reduction):** an `F`-linear operator `R` on
`MvPolynomial (Fin N) F` fixing `1`, annihilating every axiom in `axioms` and every Boolean axiom
`X i ^ 2 - X i`, and satisfying `R(X v * m) = R(X v * R(m))` for every monomial `m` of degree
strictly less than `D`. -/
structure PseudoReduction (F : Type) [Field F] {N : Nat} (D : Nat)
    (axioms : List (MvPolynomial (Fin N) F)) where
  R : MvPolynomial (Fin N) F →ₗ[F] MvPolynomial (Fin N) F
  map_one : R 1 = 1
  map_axiom : ∀ p ∈ axioms, R p = 0
  map_bool : ∀ i : Fin N, R (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0
  map_mul_var : ∀ (m : Fin N →₀ Nat) (v : Fin N), monoDeg m < D →
    R (MvPolynomial.X v * MvPolynomial.monomial m 1) =
      R (MvPolynomial.X v * R (MvPolynomial.monomial m 1))

/-- Multiplying a polynomial `q` of total degree strictly less than `D` by a variable `X v`
commutes with a degree-`D` pseudo-reduction `R`: `R(X v * q) = R(X v * R(q))`. -/
theorem PseudoReduction.map_mul_var_poly {F : Type} [Field F] {N D : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (PR : PseudoReduction F D axioms)
    (v : Fin N) {q : MvPolynomial (Fin N) F} (hq : polyDeg q < D) :
    PR.R (MvPolynomial.X v * q) = PR.R (MvPolynomial.X v * PR.R q) := by
  have hq_sum : q = ∑ m ∈ q.support, q.coeff m • MvPolynomial.monomial m (1 : F) := by
    conv_lhs => rw [q.as_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hq_sum, Finset.mul_sum, map_sum]
  conv_rhs => rw [hq_sum, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_deg : monoDeg m < D := by
    have hle : monoDeg m ≤ polyDeg q :=
      Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hm
    exact lt_of_le_of_lt hle hq
  rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, map_smul, PR.map_mul_var m v hm_deg]

/-- Over any `[Field F]`, multiplying a nonzero polynomial `q` by `X v` increases `polyDeg` by
exactly `1`. -/
private theorem polyDeg_X_mul_of_ne_zero {F : Type} [Field F] {N : Nat} (v : Fin N)
    {q : MvPolynomial (Fin N) F} (hq : q ≠ 0) :
    polyDeg (MvPolynomial.X v * q) = polyDeg q + 1 := by
  have hsupp : (MvPolynomial.X v * q).support = q.support.image (fun m => Finsupp.single v 1 + m) := by
    ext t
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      have hX : (MvPolynomial.X v : MvPolynomial (Fin N) F) = MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
      rw [hX] at hne
      by_cases hv : 1 ≤ t v
      · let m := t - Finsupp.single v 1
        have htm : Finsupp.single v 1 + m = t := by
          ext i
          by_cases hi : i = v
          · subst hi; simp [m]; omega
          · simp [m, Finsupp.single_eq_of_ne hi]
        refine ⟨m, ?_, htm⟩
        intro hm0
        rw [← htm, MvPolynomial.coeff_monomial_mul, one_mul, hm0] at hne
        exact hne rfl
      · exfalso
        have hle : ¬ Finsupp.single v 1 ≤ t := by
          intro h; have := h v; simp at this; omega
        rw [MvPolynomial.coeff_monomial_mul'] at hne
        simp [hle] at hne
    · rintro ⟨m, hm, rfl⟩
      have hX : (MvPolynomial.X v : MvPolynomial (Fin N) F) = MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
      rw [hX, MvPolynomial.coeff_monomial_mul, one_mul]
      exact hm
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  rw [hsupp, Finset.sup_image]
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    dsimp only [Function.comp_apply]
    have hadd : (Finsupp.single v 1 + m).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      have := monoDeg_add (Finsupp.single v 1) m
      dsimp only [monoDeg] at this
      rw [this, show (Finsupp.single v 1).sum (fun _ e => e) = 1 by simp]
      omega
    rw [hadd]
    exact Nat.add_le_add_right (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hm) 1
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image q.support (fun s => s.sum fun _ e => e) hne
    have hsup_eq : q.support.sup (fun s => s.sum fun _ e => e) = m.sum fun _ e => e :=
      le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hm)
    rw [hsup_eq]
    have hle := Finset.le_sup (f := (fun s : Fin N →₀ Nat => s.sum fun _ e => e) ∘
      fun s => Finsupp.single v 1 + s) hm
    dsimp only [Function.comp_apply] at hle
    have hadd : (Finsupp.single v 1 + m).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      have := monoDeg_add (Finsupp.single v 1) m
      dsimp only [monoDeg] at this
      rw [this, show (Finsupp.single v 1).sum (fun _ e => e) = 1 by simp]
      omega
    omega

/-- **Lemma 2.2 (Razborov 1998):** If there exists a degree-`D` pseudo-reduction for `axioms` over
`F`, then every Polynomial Calculus refutation `π : PCProof F axioms` has degree strictly greater
than `D`. -/
theorem lemma2_2_pseudoReduction_pc_deg_lb {F : Type} [Field F] {N D : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (PR : PseudoReduction F D axioms)
    (π : PCProof F axioms) : D < π.deg := by
  by_contra hle
  have hdeg_le : π.deg ≤ D := Nat.le_of_not_lt hle
  -- Every line `p ∈ pcLines axioms π.steps` has `polyDeg p ≤ D`.
  have hfold_le : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl max acc ≤ D → acc ≤ D ∧ ∀ x ∈ ls, x ≤ D := by
    intro ls
    induction ls with
    | nil => intro acc h; exact ⟨h, fun _ hx => absurd hx List.not_mem_nil⟩
    | cons a rest ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        obtain ⟨hm, hrest⟩ := ih (max acc a) h
        exact ⟨le_trans (le_max_left _ _) hm, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (le_max_right _ _) hm
          · exact hrest x hx'⟩
  have hall_deg : ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ D := by
    intro p hp
    have h := (hfold_le ((pcLines axioms π.steps).map polyDeg) 0 hdeg_le).2
    exact h (polyDeg p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  -- Auxiliary invariance: if all lines in `acc` satisfy `PR.R p = 0`, and all lines in
  -- `pcLinesAux axioms acc steps` have degree `≤ D`, then all lines in `pcLinesAux` satisfy `PR.R p = 0`.
  have haux : ∀ (steps : List (PCStep F N)) (acc : List (MvPolynomial (Fin N) F)),
      (∀ p ∈ acc, PR.R p = 0) →
      (∀ p ∈ pcLinesAux axioms acc steps, polyDeg p ≤ D) →
      ∀ p ∈ pcLinesAux axioms acc steps, PR.R p = 0 := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s ss ih =>
        intro acc hacc hdeg_all p hp
        have hstep_mem : pcEvalStep axioms acc s ∈ pcLinesAux axioms (acc ++ [pcEvalStep axioms acc s]) ss := by
          have hsub : ∀ (ss' : List (PCStep F N)) (acc' : List (MvPolynomial (Fin N) F)),
              ∀ q ∈ acc', q ∈ pcLinesAux axioms acc' ss' := by
            intro ss'
            induction ss' with
            | nil => intro acc' q hq; exact hq
            | cons s' ss'' ih' =>
                intro acc' q hq
                exact ih' (acc' ++ [pcEvalStep axioms acc' s']) q (List.mem_append_left _ hq)
          exact hsub ss (acc ++ [pcEvalStep axioms acc s]) _ (List.mem_append_right _ (List.mem_singleton_self _))
        have hstep_deg : polyDeg (pcEvalStep axioms acc s) ≤ D := hdeg_all _ hstep_mem
        have hstep_zero : PR.R (pcEvalStep axioms acc s) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem axioms 0 hj]
                exact PR.map_axiom _ (List.getElem_mem hj)
              · rw [List.getD_eq_default axioms 0 (Nat.le_of_not_lt hj)]
                exact map_zero PR.R
          | boolStep i =>
              exact PR.map_bool i
          | lincomb a idx₁ b idx₂ =>
              dsimp only [pcEvalStep]
              have h1 : PR.R (acc.getD idx₁ 0) = 0 := by
                by_cases h : idx₁ < acc.length
                · rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; exact map_zero PR.R
              have h2 : PR.R (acc.getD idx₂ 0) = 0 := by
                by_cases h : idx₂ < acc.length
                · rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; exact map_zero PR.R
              rw [map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [pcEvalStep] at hstep_deg ⊢
              set q := acc.getD idx 0
              have hq0 : PR.R q = 0 := by
                by_cases h : idx < acc.length
                · dsimp only [q]; rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · dsimp only [q]; rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; exact map_zero PR.R
              by_cases hqz : q = 0
              · rw [hqz, mul_zero, map_zero]
              · have hqdeg : polyDeg q < D := by
                  have hmul_deg := polyDeg_X_mul_of_ne_zero v hqz
                  omega
                rw [PR.map_mul_var_poly v hqdeg, hq0, mul_zero, map_zero]
        apply ih (acc ++ [pcEvalStep axioms acc s]) _ hdeg_all p hp
        intro q hq
        rcases List.mem_append.mp hq with hq_acc | hq_last
        · exact hacc q hq_acc
        · rw [List.mem_singleton.mp hq_last]; exact hstep_zero
  have hone_mem : (1 : MvPolynomial (Fin N) F) ∈ pcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have hone_zero : PR.R 1 = 0 :=
    haux π.steps [] (fun _ h => absurd h List.not_mem_nil) hall_deg 1 hone_mem
  rw [PR.map_one] at hone_zero
  exact one_ne_zero hone_zero

/-- Set of all variables occurring in at least one polynomial of `Q`. -/
def polySetVars {F : Type} [CommRing F] {N : Nat} (Q : Set (MvPolynomial (Fin N) F)) :
    Set (Fin N) :=
  { i | ∃ p ∈ Q, i ∈ polyVars p }

/-- **Definition 4.1 (`𝒫`-Support):** a function `S` assigning to each variable subset `Y ⊆ Fin N`
a subset `S Y ⊆ P` of axioms such that:
1. Multiplication monotonicity: `m' ≺ m` and `S(m') ⊆ S(m)` implies `S(x * m') ⊆ S(x * m)`.
2. Variable closure: `m' ≺ m` and `Vars(m') ⊆ Vars(S(m))` implies `S(m') ⊆ S(m)`.
3. Leading-monomial containment: every nonzero `p ∈ P` belongs to `S(lm(p))`. -/
structure AxiomSupport (F : Type) [Field F] {N : Nat} (O : AdmissibleOrder N)
    (P : Set (MvPolynomial (Fin N) F)) where
  S : Finset (Fin N) → Set (MvPolynomial (Fin N) F)
  subset_P : ∀ Y : Finset (Fin N), S Y ⊆ P
  mono_mul : ∀ (v : Fin N) (m m' : Fin N →₀ Nat), O.lt m' m →
    S m'.support ⊆ S m.support →
    S (Finsupp.single v 1 + m').support ⊆ S (Finsupp.single v 1 + m).support
  closed_vars : ∀ (m m' : Fin N →₀ Nat), O.lt m' m →
    (∀ i ∈ m'.support, i ∈ polySetVars (S m.support)) →
    S m'.support ⊆ S m.support
  axiom_mem_lm : ∀ p ∈ P, ∀ (hp : p ≠ 0), p ∈ S (O.lm p hp).support

/-- **Claim 4.2:** For any nonzero `p ∈ P` with leading monomial `m₁`, `p ∈ S(m₁)` and
`S(m) ⊆ S(m₁)` for every monomial `m ∈ p.support`. -/
theorem claim4_2_axiom_support {F : Type} [Field F] {N : Nat} {O : AdmissibleOrder N}
    {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P)
    {p : MvPolynomial (Fin N) F} (hpP : p ∈ P) (hp0 : p ≠ 0) :
    p ∈ sup.S (O.lm p hp0).support ∧
      ∀ m ∈ p.support, sup.S m.support ⊆ sup.S (O.lm p hp0).support := by
  have hpS : p ∈ sup.S (O.lm p hp0).support := sup.axiom_mem_lm p hpP hp0
  refine ⟨hpS, fun m hm => ?_⟩
  rcases O.le_lm_of_mem_support hp0 hm with heq | hlt
  · rw [heq]
  · refine sup.closed_vars (O.lm p hp0) m hlt fun i hi => ?_
    exact ⟨p, hpS, Finset.mem_biUnion.mpr ⟨m, hm, hi⟩⟩

/-- Helper: adding a variable `v` to a monomial's support yields `insert v m.support`. -/
private theorem support_single_one_add {N : Nat} (v : Fin N) (m : Fin N →₀ Nat) :
    (Finsupp.single v 1 + m).support = insert v m.support := by
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
  by_cases hiv : i = v
  · subst hiv; simp
  · simp [Finsupp.single_eq_of_ne hiv, hiv]

/-- Helper: `S(m₁ + m₂) ⊆ S(m₁ + m₃)` when `m₂ ≺ m₃` and `S(m₂) ⊆ S(m₃)` (iterated Property 1). -/
private theorem AxiomSupport.mono_mul_monomial {F : Type} [Field F] {N : Nat}
    {O : AdmissibleOrder N} {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P) :
    ∀ (t m m' : Fin N →₀ Nat), O.lt m' m → sup.S m'.support ⊆ sup.S m.support →
      sup.S (t + m').support ⊆ sup.S (t + m).support := by
  intro t
  induction t using Finsupp.induction with
  | zero => intro m m' _ hsub; simpa using hsub
  | @single_add v e t' _ _ ih =>
      intro m m' hlt hsub
      have h1 : sup.S (t' + m').support ⊆ sup.S (t' + m).support := ih m m' hlt hsub
      have hlt1 : O.lt (t' + m') (t' + m) := O.add_lt_add_left t' hlt
      -- Multiply by `X v` `e` times.
      have hpow : ∀ k : Nat, ∀ a b : Fin N →₀ Nat, O.lt a b → sup.S a.support ⊆ sup.S b.support →
          sup.S (Finsupp.single v k + a).support ⊆ sup.S (Finsupp.single v k + b).support := by
        intro k
        induction k with
        | zero => intro a b _ h; simpa using h
        | succ k ihk =>
            intro a b hab hsub'
            have hstep : Finsupp.single v (k + 1) = Finsupp.single v 1 + Finsupp.single v k := by
              rw [← Finsupp.single_add, add_comm]
            rw [hstep, add_assoc, add_assoc]
            exact sup.mono_mul v (Finsupp.single v k + b) (Finsupp.single v k + a)
              (O.add_lt_add_left _ hab) (ihk a b hab hsub')
      have heq1 : Finsupp.single v e + t' + m' = Finsupp.single v e + (t' + m') := add_assoc _ _ _
      have heq2 : Finsupp.single v e + t' + m = Finsupp.single v e + (t' + m) := add_assoc _ _ _
      rw [heq1, heq2]
      exact hpow e (t' + m') (t' + m) hlt1 h1

/-- **Claim 4.3:** If `m'.support ⊆ m.support`, then `S(m') ⊆ S(m)`. -/
theorem claim4_3_support_mono_vars {F : Type} [Field F] {N : Nat} {O : AdmissibleOrder N}
    {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P)
    {m m' : Fin N →₀ Nat} (hsub : m'.support ⊆ m.support) :
    sup.S m'.support ⊆ sup.S m.support := by
  by_cases hm0 : m = 0
  · subst hm0
    have hm'0 : m' = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ m'.support := Finsupp.mem_support_iff.mpr hne
      have := hsub hi
      simp at this
    rw [hm'0]
  · have h0lt : O.lt 0 m := O.zero_lt m hm0
    have h0sub : sup.S (0 : Fin N →₀ Nat).support ⊆ sup.S m.support :=
      sup.closed_vars m 0 h0lt (fun i hi => by simp at hi)
    have hmul := sup.mono_mul_monomial m' m 0 h0lt h0sub
    rw [add_zero] at hmul
    have hsupp_eq : (m' + m).support = m.support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
      constructor
      · intro h
        by_contra hm_i
        have hm'_i : m' i = 0 := by
          by_contra hne
          have hmem : i ∈ m.support := hsub (Finsupp.mem_support_iff.mpr hne)
          exact Finsupp.mem_support_iff.mp hmem hm_i
        omega
      · intro h; omega
    rwa [hsupp_eq] at hmul

/-- **Claim 4.4:** Every monomial `m'` appearing in the reduction `R_{⟨S(m)⟩}(m)` satisfies
`S(m') ⊆ S(m)` and `S(x * m') ⊆ S(x * m)` for every variable `x`. -/
theorem claim4_4_reduced_monomial_support {F : Type} [Field F] {N : Nat} {O : AdmissibleOrder N}
    {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P)
    (m m' : Fin N →₀ Nat)
    (hm' : m' ∈ (idealReduce O (Ideal.span (sup.S m.support))
      (MvPolynomial.monomial m (1 : F))).support) :
    sup.S m'.support ⊆ sup.S m.support ∧
      ∀ v : Fin N, sup.S (Finsupp.single v 1 + m').support ⊆
        sup.S (Finsupp.single v 1 + m).support := by
  classical
  have hle : O.le m' m := idealReduce_monomial_le O _ m m' hm'
  rcases hle with rfl | hlt
  · exact ⟨Set.Subset.refl _, fun _ => Set.Subset.refl _⟩
  · -- First show `m'.support ⊆ m.support ∪ Vars(S(m))` via zero-substitution outside that set.
    have hvars : ∀ i ∈ m'.support, i ∈ m.support ∨ i ∈ polySetVars (sup.S m.support) := by
      let allowed : Fin N → Prop := fun i => i ∈ m.support ∨ i ∈ polySetVars (sup.S m.support)
      let ρ : Fin N → MvPolynomial (Fin N) F := fun i => if allowed i then MvPolynomial.X i else 0
      let φ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F := MvPolynomial.aeval ρ
      have hφ_mono : ∀ t : Fin N →₀ Nat,
          φ (MvPolynomial.monomial t (1 : F)) =
            if ∀ i ∈ t.support, allowed i then MvPolynomial.monomial t (1 : F) else 0 := by
        intro t
        induction t using Finsupp.induction with
        | zero =>
            have h0 : MvPolynomial.monomial (0 : Fin N →₀ Nat) (1 : F) = 1 := rfl
            rw [h0, map_one]
            simp
        | @single_add i e t' hi he ih =>
            have hsplit : MvPolynomial.monomial (Finsupp.single i e + t') (1 : F) =
                MvPolynomial.X i ^ e * MvPolynomial.monomial t' (1 : F) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            have hsupp_eq : (Finsupp.single i e + t').support = insert i t'.support := by
              ext j
              simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
              by_cases hj : j = i
              · subst hj; simp [he]
              · simp [Finsupp.single_eq_of_ne hj, hj]
            rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X, ih, hsupp_eq]
            dsimp only [ρ]
            have hite_t : ∀ {P : Prop} [Decidable P] {a b : MvPolynomial (Fin N) F},
                P → (if P then a else b) = a := fun h => by split_ifs; rfl
            have hite_f : ∀ {P : Prop} [Decidable P] {a b : MvPolynomial (Fin N) F},
                ¬ P → (if P then a else b) = b := fun h => by split_ifs; rfl
            by_cases h1 : allowed i
            · by_cases h2 : ∀ j ∈ t'.support, allowed j
              · have h3 : ∀ j ∈ insert i t'.support, allowed j := fun j hj =>
                  (Finset.mem_insert.mp hj).elim (fun h => h ▸ h1) (h2 j)
                rw [hite_t h1, hite_t h2, hite_t h3, ← hsplit]
              · have h3 : ¬ ∀ j ∈ insert i t'.support, allowed j := fun h =>
                  h2 (fun j hj => h j (Finset.mem_insert_of_mem hj))
                rw [hite_t h1, hite_f h2, hite_f h3, mul_zero]
            · have h3 : ¬ ∀ j ∈ insert i t'.support, allowed j := fun h =>
                h1 (h i (Finset.mem_insert_self i _))
              rw [hite_f h1, hite_f h3, zero_pow he, zero_mul]
      have hφ_fix : ∀ p : MvPolynomial (Fin N) F, (∀ i ∈ polyVars p, allowed i) → φ p = p := by
        intro p hp
        conv_lhs => rw [p.as_sum]
        conv_rhs => rw [p.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have h1 : MvPolynomial.monomial t (p.coeff t) =
            MvPolynomial.C (p.coeff t) * MvPolynomial.monomial t (1 : F) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_mono t]
        have hall_t : ∀ i ∈ t.support, allowed i := fun i hi =>
          hp i (Finset.mem_biUnion.mpr ⟨t, ht, hi⟩)
        have hite_t : ∀ {P : Prop} [Decidable P] {a b : MvPolynomial (Fin N) F},
            P → (if P then a else b) = a := fun h => by split_ifs; rfl
        rw [hite_t hall_t]
      have hφ_ideal : ∀ q ∈ Ideal.span (sup.S m.support), φ q ∈ Ideal.span (sup.S m.support) := by
        intro q hq
        refine Submodule.span_induction (p := fun x _ => φ x ∈ Ideal.span (sup.S m.support))
          (fun p hp => by
            have hfix : φ p = p := hφ_fix p (fun i hi => Or.inr ⟨p, hp, hi⟩)
            rw [hfix]; exact Ideal.subset_span hp)
          (by rw [map_zero]; exact (Ideal.span _).zero_mem)
          (fun x y _ _ hx hy => by rw [map_add]; exact (Ideal.span _).add_mem hx hy)
          (fun r x _ hx => by rw [smul_eq_mul, map_mul]; exact (Ideal.span _).mul_mem_left _ hx) hq
      let r := idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F))
      have hφr_sum : φ r = ∑ t ∈ r.support,
          if ∀ i ∈ t.support, allowed i then MvPolynomial.monomial t (r.coeff t) else 0 := by
        conv_lhs => rw [r.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t _
        have h1 : MvPolynomial.monomial t (r.coeff t) =
            MvPolynomial.C (r.coeff t) * MvPolynomial.monomial t (1 : F) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_mono t]
        split_ifs
        · rw [MvPolynomial.C_mul_monomial, mul_one]
        · simp
      have hφr_red : IsReduced O (Ideal.span (sup.S m.support)) (φ r) := by
        rw [hφr_sum]
        apply isReduced_sum O
        intro t ht
        split_ifs
        · intro t' ht'
          have heq : t' = t := by
            have hc := MvPolynomial.mem_support_iff.mp ht'
            simp [MvPolynomial.coeff_monomial] at hc
            exact hc.1.symm
          exact heq ▸ isReduced_idealReduce O _ _ t ht
        · exact isReduced_zero O _
      have hφm : φ (MvPolynomial.monomial m (1 : F)) = MvPolynomial.monomial m (1 : F) := by
        rw [hφ_mono m]
        split_ifs with h
        · rfl
        · exact absurd (fun _ hi => Or.inl hi) h
      have hφr_eq : φ r = r := by
        have hmem : MvPolynomial.monomial m (1 : F) - φ r ∈ Ideal.span (sup.S m.support) := by
          have hsub := sub_idealReduce_mem O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F))
          have h2 := hφ_ideal _ hsub
          rwa [map_sub, hφm] at h2
        exact (idealReduce_eq_of_mem O hmem hφr_red).symm
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨i, hi_m', hnot_m, hnot_S⟩
      have hcoeff_zero : (φ r).coeff m' = 0 := by
        rw [hφr_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro t _
        split_ifs with ht
        · by_cases htm : t = m'
          · subst htm
            exact absurd (ht i hi_m') (fun h => h.elim hnot_m hnot_S)
          · simp [MvPolynomial.coeff_monomial, htm]
        · simp
      rw [hφr_eq] at hcoeff_zero
      exact MvPolynomial.mem_support_iff.mp hm' hcoeff_zero
    -- Split `m' = m₁' + m₂'` where `m₁'.support ⊆ m.support` and `m₂'.support ⊆ Vars(S(m))`.
    let m₁' : Fin N →₀ Nat := Finsupp.onFinset m'.support
      (fun i => if i ∈ m.support then m' i else 0)
      (fun i hi => by
        by_contra hni; simp [Finsupp.notMem_support_iff.mp hni] at hi)
    let m₂' : Fin N →₀ Nat := Finsupp.onFinset m'.support
      (fun i => if i ∈ m.support then 0 else m' i)
      (fun i hi => by
        by_contra hni; simp [Finsupp.notMem_support_iff.mp hni] at hi)
    have hsplit : m₁' + m₂' = m' := by
      ext i
      simp only [Finsupp.add_apply, m₁', m₂', Finsupp.onFinset_apply]
      split_ifs <;> omega
    have hm₂'_le : O.le m₂' m' := by
      rw [← hsplit]
      have h0 := O.zero_le m₁'
      have hadd := O.add_le_add h0 (O.le_refl m₂')
      simpa using hadd
    have hm₂'_lt : O.lt m₂' m := O.lt_of_le_of_lt hm₂'_le hlt
    have hm₂'_vars : ∀ i ∈ m₂'.support, i ∈ polySetVars (sup.S m.support) := by
      intro i hi
      have hne : m₂' i ≠ 0 := Finsupp.mem_support_iff.mp hi
      simp only [m₂', Finsupp.onFinset_apply] at hne
      split_ifs at hne with him
      · exact absurd rfl hne
      · have hi' : i ∈ m'.support := Finsupp.mem_support_iff.mpr hne
        exact (hvars i hi').resolve_left him
    have hS_m₂' : sup.S m₂'.support ⊆ sup.S m.support :=
      sup.closed_vars m m₂' hm₂'_lt hm₂'_vars
    have hS_m' : sup.S m'.support ⊆ sup.S m.support := by
      have hmul := sup.mono_mul_monomial m₁' m m₂' hm₂'_lt hS_m₂'
      rw [hsplit] at hmul
      have hsupp_eq : (m₁' + m).support = m.support := by
        ext i
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, m₁', Finsupp.onFinset_apply]
        split_ifs <;> omega
      rwa [hsupp_eq] at hmul
    exact ⟨hS_m', fun v => sup.mono_mul v m m' hlt hS_m'⟩

/-- **Claim 4.5:** If every monomial `m` with `S(m) ⊆ Q` that is irreducible modulo `⟨S(m)⟩`
remains irreducible modulo `⟨Q⟩`, then `R_{⟨Q⟩}(m') = R_{⟨S(m')⟩}(m')` for every `m'` with
`S(m') ⊆ Q`. -/
theorem claim4_5_idealReduce_eq_of_irred_preserved {F : Type} [Field F] {N : Nat}
    {O : AdmissibleOrder N} {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P)
    (Q : Set (MvPolynomial (Fin N) F))
    (hirred : ∀ m : Fin N →₀ Nat, sup.S m.support ⊆ Q →
      ¬ IsReducible O (Ideal.span (sup.S m.support)) m → ¬ IsReducible O (Ideal.span Q) m)
    {m' : Fin N →₀ Nat} (hm'Q : sup.S m'.support ⊆ Q) :
    idealReduce O (Ideal.span Q) (MvPolynomial.monomial m' (1 : F)) =
      idealReduce O (Ideal.span (sup.S m'.support)) (MvPolynomial.monomial m' (1 : F)) := by
  let r := idealReduce O (Ideal.span (sup.S m'.support)) (MvPolynomial.monomial m' (1 : F))
  have hr_mem : MvPolynomial.monomial m' (1 : F) - r ∈ Ideal.span Q :=
    Ideal.span_mono hm'Q (sub_idealReduce_mem O _ _)
  have hr_redQ : IsReduced O (Ideal.span Q) r := by
    intro t ht
    have ht_irred_m' : ¬ IsReducible O (Ideal.span (sup.S m'.support)) t :=
      isReduced_idealReduce O _ _ t ht
    have hSt_sub : sup.S t.support ⊆ sup.S m'.support :=
      (claim4_4_reduced_monomial_support sup m' t ht).1
    have ht_irred_t : ¬ IsReducible O (Ideal.span (sup.S t.support)) t := fun hred =>
      ht_irred_m' (isReducible_mono O (Ideal.span_mono hSt_sub) hred)
    exact hirred t (hSt_sub.trans hm'Q) ht_irred_t
  exact idealReduce_eq_of_mem O hr_mem hr_redQ

/-- **Lemma 4.6 (Support Pseudo-Reduction Implies PC Degree Lower Bound):**
Let `O` be an admissible order, `axioms` a list of polynomials of degree at most `D`, `P` a set
containing all of `axioms` and all Boolean axioms `X i ^ 2 - X i`, and `sup` a `P`-support.
If for every monomial `m` with `monoDeg m ≤ D`:
1. (Satisfiability) `sup.S m.support` has a common root `α : Fin N → F`, and
2. (Reducibility) for every monomial `m'` with `sup.S m'.support ⊆ sup.S m.support`,
   `m'` is reducible modulo `⟨S(m')⟩` iff `m'` is reducible modulo `⟨S(m)⟩`,
then there exists a degree-`D` pseudo-reduction for `axioms`, and every `PCProof F axioms` has
degree strictly greater than `D`. -/
theorem lemma4_6_support_pc_deg_lb {F : Type} [Field F] {N D : Nat}
    {O : AdmissibleOrder N} {axioms : List (MvPolynomial (Fin N) F)}
    {P : Set (MvPolynomial (Fin N) F)} (sup : AxiomSupport F O P)
    (haxP : ∀ p ∈ axioms, p ∈ P)
    (hboolP : ∀ i : Fin N, (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin N) F) ∈ P)
    (hdegP : ∀ p ∈ P, polyDeg p ≤ D)
    (hsat : ∀ m : Fin N →₀ Nat, monoDeg m ≤ D →
      ∃ α : Fin N → F, ∀ p ∈ sup.S m.support, MvPolynomial.eval α p = 0)
    (hred : ∀ m : Fin N →₀ Nat, monoDeg m ≤ D → ∀ m' : Fin N →₀ Nat,
      sup.S m'.support ⊆ sup.S m.support →
      (IsReducible O (Ideal.span (sup.S m'.support)) m' ↔
        IsReducible O (Ideal.span (sup.S m.support)) m')) :
    Nonempty (PseudoReduction F D axioms) ∧ ∀ π : PCProof F axioms, D < π.deg := by
  -- Define `R̃` on monomials `m ↦ R_{⟨S(m)⟩}(m)` and extend linearly.
  let Rfun : MvPolynomial (Fin N) F → MvPolynomial (Fin N) F := fun p =>
    ∑ m ∈ p.support, p.coeff m •
      idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F))
  have hRfun_sum : ∀ (s : Finset (Fin N →₀ Nat)) (c : (Fin N →₀ Nat) → F),
      Rfun (∑ m ∈ s, c m • MvPolynomial.monomial m (1 : F)) =
        ∑ m ∈ s, c m • idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F)) := by
    intro s c
    set p := ∑ m ∈ s, c m • MvPolynomial.monomial m (1 : F)
    have hcoeff : ∀ m : Fin N →₀ Nat, p.coeff m = if m ∈ s then c m else 0 := by
      intro m
      dsimp only [p]
      rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ s
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single m]
        · simp [MvPolynomial.coeff_monomial]
        · intro t _ htm
          simp [MvPolynomial.coeff_monomial, htm]
        · intro hnm; exact absurd hm hnm
      · simp only [hm, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro t ht
        have htm : t ≠ m := fun h => hm (h ▸ ht)
        simp [MvPolynomial.coeff_monomial, htm]
    have hsub : p.support ⊆ s := by
      intro m hm
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [hcoeff m] at hne
      by_contra hns
      simp [hns] at hne
    dsimp only [Rfun]
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m hm
      simp [hcoeff m, hm]
    · intro m _ hmns
      have hc0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmns
      rw [hc0, zero_smul]
  have hRfun_mono : ∀ m : Fin N →₀ Nat,
      Rfun (MvPolynomial.monomial m (1 : F)) =
        idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F)) := by
    intro m
    have h := hRfun_sum {m} (fun _ => (1 : F))
    simpa using h
  let Rlin : MvPolynomial (Fin N) F →ₗ[F] MvPolynomial (Fin N) F :=
    { toFun := Rfun
      map_add' := fun p q => by
        let s := p.support ∪ q.support
        have hp : p = ∑ m ∈ s, p.coeff m • MvPolynomial.monomial m (1 : F) := by
          conv_lhs => rw [p.as_sum]
          rw [Finset.sum_subset Finset.subset_union_left]
          · apply Finset.sum_congr rfl; intro m _; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          · intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
        have hq : q = ∑ m ∈ s, q.coeff m • MvPolynomial.monomial m (1 : F) := by
          conv_lhs => rw [q.as_sum]
          rw [Finset.sum_subset Finset.subset_union_right]
          · apply Finset.sum_congr rfl; intro m _; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          · intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
        have hpq : p + q = ∑ m ∈ s, (p.coeff m + q.coeff m) • MvPolynomial.monomial m (1 : F) := by
          conv_lhs => rw [hp, hq, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; rw [add_smul]
        rw [hpq, hRfun_sum]
        conv_rhs => rw [hp, hq, hRfun_sum, hRfun_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; rw [add_smul]
      map_smul' := fun a p => by
        have hp : p = ∑ m ∈ p.support, p.coeff m • MvPolynomial.monomial m (1 : F) := by
          conv_lhs => rw [p.as_sum]
          apply Finset.sum_congr rfl; intro m _; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        have hap : a • p = ∑ m ∈ p.support, (a * p.coeff m) • MvPolynomial.monomial m (1 : F) := by
          conv_lhs => rw [hp, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro m _; rw [smul_smul]
        dsimp only [RingHom.id_apply]
        rw [hap, hRfun_sum]
        conv_rhs => rw [hp, hRfun_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro m _; rw [smul_smul] }
  -- Property 1: `R̃(1) = 1` from satisfiability of `S(0)`.
  have hmap_one : Rlin 1 = 1 := by
    have h1eq : (1 : MvPolynomial (Fin N) F) = MvPolynomial.monomial (0 : Fin N →₀ Nat) 1 := rfl
    change Rfun 1 = 1
    rw [h1eq, hRfun_mono 0]
    apply idealReduce_of_isReduced O
    intro t ht
    have ht0 : t = 0 := by
      have h1' : t ∈ (1 : MvPolynomial (Fin N) F).support := ht
      rw [MvPolynomial.support_one, Finset.mem_singleton] at h1'
      exact h1'
    subst ht0
    rintro ⟨q, hqI, hq0, hqlm⟩
    obtain ⟨α, hα⟩ := hsat 0 (by simp)
    have hq_ev : MvPolynomial.eval α q = 0 := by
      refine Submodule.span_induction (p := fun x _ => MvPolynomial.eval α x = 0)
        (fun f hf => hα f hf) (by simp)
        (fun x y _ _ hx hy => by simp [hx, hy])
        (fun r x _ hx => by simp [hx]) hqI
    -- Since `O.lm q hq0 = 0`, `q` is a nonzero constant `C (q.coeff 0)`.
    have hq_const : q = MvPolynomial.C (q.coeff 0) := by
      ext t
      by_cases ht0 : t = 0
      · subst ht0; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, show (if 0 = t then q.coeff 0 else 0) = 0 from by simp [Ne.symm ht0]]
        by_contra hne
        have ht_supp : t ∈ q.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := O.le_lm_of_mem_support hq0 ht_supp
        rw [hqlm] at hle
        rcases hle with rfl | hlt
        · exact ht0 rfl
        · exact O.asymm (O.zero_lt t ht0) hlt
    have hc0_ne : q.coeff 0 ≠ 0 := by
      rw [← hqlm]
      exact MvPolynomial.mem_support_iff.mp (O.lm_mem_support hq0)
    rw [hq_const, MvPolynomial.eval_C] at hq_ev
    exact hc0_ne hq_ev
  -- Property 2: `R̃(p) = 0` for every `p ∈ P`.
  have hmap_P : ∀ p ∈ P, Rlin p = 0 := by
    intro p hpP
    by_cases hp0 : p = 0
    · rw [hp0, map_zero]
    · set m₁ := O.lm p hp0
      have hm₁_deg : monoDeg m₁ ≤ D := by
        have hle : monoDeg m₁ ≤ polyDeg p :=
          Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) (O.lm_mem_support hp0)
        exact le_trans hle (hdegP p hpP)
      obtain ⟨hpSm₁, hall_sub⟩ := claim4_2_axiom_support sup hpP hp0
      have hirred_m₁ : ∀ t : Fin N →₀ Nat, sup.S t.support ⊆ sup.S m₁.support →
          ¬ IsReducible O (Ideal.span (sup.S t.support)) t →
          ¬ IsReducible O (Ideal.span (sup.S m₁.support)) t := fun t ht hnt => by
        rwa [← hred m₁ hm₁_deg t ht]
      change Rfun p = 0
      dsimp only [Rfun]
      have hcongr : ∑ m ∈ p.support, p.coeff m •
          idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F)) =
          ∑ m ∈ p.support, p.coeff m •
            idealReduce O (Ideal.span (sup.S m₁.support)) (MvPolynomial.monomial m (1 : F)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [claim4_5_idealReduce_eq_of_irred_preserved sup (sup.S m₁.support) hirred_m₁ (hall_sub m hm)]
      rw [hcongr]
      have hlin : ∑ m ∈ p.support, p.coeff m •
          idealReduce O (Ideal.span (sup.S m₁.support)) (MvPolynomial.monomial m (1 : F)) =
          idealReduce O (Ideal.span (sup.S m₁.support)) p := by
        conv_rhs => rw [p.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hlin, idealReduce_eq_zero_iff]
      exact Ideal.subset_span hpSm₁
  -- Property 3: `R̃(X v * m) = R̃(X v * R̃(m))` for `monoDeg m < D`.
  have hmap_mul : ∀ (m : Fin N →₀ Nat) (v : Fin N), monoDeg m < D →
      Rlin (MvPolynomial.X v * MvPolynomial.monomial m 1) =
        Rlin (MvPolynomial.X v * Rlin (MvPolynomial.monomial m 1)) := by
    intro m v hm_lt
    set xm := Finsupp.single v 1 + m
    have hxm_deg : monoDeg xm ≤ D := by
      dsimp only [xm]; rw [monoDeg_add, monoDeg_single_one]; omega
    have hX_mono : ∀ t : Fin N →₀ Nat,
        (MvPolynomial.X v : MvPolynomial (Fin N) F) * MvPolynomial.monomial t (1 : F) =
          MvPolynomial.monomial (Finsupp.single v 1 + t) 1 := fun t => by
      have hX : (MvPolynomial.X v : MvPolynomial (Fin N) F) = MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one]
    have hirred_xm : ∀ t : Fin N →₀ Nat, sup.S t.support ⊆ sup.S xm.support →
        ¬ IsReducible O (Ideal.span (sup.S t.support)) t →
        ¬ IsReducible O (Ideal.span (sup.S xm.support)) t := fun t ht hnt => by
      rwa [← hred xm hxm_deg t ht]
    set rm := idealReduce O (Ideal.span (sup.S m.support)) (MvPolynomial.monomial m (1 : F))
    have hRlin_m : Rlin (MvPolynomial.monomial m 1) = rm := hRfun_mono m
    have hRlin_xm : Rlin (MvPolynomial.X v * MvPolynomial.monomial m 1) =
        idealReduce O (Ideal.span (sup.S xm.support)) (MvPolynomial.X v * MvPolynomial.monomial m 1) := by
      rw [hX_mono m]
      exact hRfun_mono xm
    rw [hRlin_m, hRlin_xm]
    have hrm_sum : MvPolynomial.X v * rm =
        ∑ t ∈ rm.support, rm.coeff t • MvPolynomial.monomial (Finsupp.single v 1 + t) (1 : F) := by
      conv_lhs => rw [rm.as_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have h1 : MvPolynomial.monomial t (rm.coeff t) =
          rm.coeff t • MvPolynomial.monomial t (1 : F) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, mul_smul_comm, hX_mono t]
    rw [hrm_sum, map_sum]
    have hcongr : ∑ t ∈ rm.support, Rlin (rm.coeff t • MvPolynomial.monomial (Finsupp.single v 1 + t) 1) =
        ∑ t ∈ rm.support, rm.coeff t •
          idealReduce O (Ideal.span (sup.S xm.support)) (MvPolynomial.monomial (Finsupp.single v 1 + t) 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [map_smul]
      change rm.coeff t • Rfun (MvPolynomial.monomial (Finsupp.single v 1 + t) 1) = _
      rw [hRfun_mono]
      have hsub_xt : sup.S (Finsupp.single v 1 + t).support ⊆ sup.S xm.support :=
        (claim4_4_reduced_monomial_support sup m t ht).2 v
      rw [claim4_5_idealReduce_eq_of_irred_preserved sup (sup.S xm.support) hirred_xm hsub_xt]
    rw [hcongr]
    have hback : ∑ t ∈ rm.support, rm.coeff t •
        idealReduce O (Ideal.span (sup.S xm.support)) (MvPolynomial.monomial (Finsupp.single v 1 + t) 1) =
        idealReduce O (Ideal.span (sup.S xm.support)) (MvPolynomial.X v * rm) := by
      rw [hrm_sum, map_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_smul]
    rw [hback]
    have hSm_sub_Sxm : sup.S m.support ⊆ sup.S xm.support := by
      apply claim4_3_support_mono_vars sup
      rw [show xm = Finsupp.single v 1 + m from rfl, support_single_one_add]
      exact Finset.subset_insert v m.support
    exact (obs2_3_idealReduce_mul_idealReduce O (Ideal.span_mono hSm_sub_Sxm)
      (MvPolynomial.X v) (MvPolynomial.monomial m 1)).symm
  let PR : PseudoReduction F D axioms :=
    { R := Rlin
      map_one := hmap_one
      map_axiom := fun p hp => hmap_P p (haxP p hp)
      map_bool := fun i => hmap_P _ (hboolP i)
      map_mul_var := hmap_mul }
  exact ⟨⟨PR⟩, fun π => lemma2_2_pseudoReduction_pc_deg_lb PR π⟩

/-! ## Section 3: Colouring Reducibility (Lemma 6.5), Satisfiability (Lemma 6.7), & Theorem 6.1 -/

/-- Set of variable indices `x_{v, c}` belonging to vertices `v ∈ U`. -/
def vertVars {n : Nat} (k : Nat) (U : Finset (Fin n)) : Finset (Fin (n * k)) :=
  Finset.univ.filter fun x => (decodeColorVar x).1 ∈ U

/-- Membership characterization for `vertVars k U`. -/
theorem mem_vertVars_iff {n k : Nat} (U : Finset (Fin n)) (x : Fin (n * k)) :
    x ∈ vertVars k U ↔ (decodeColorVar x).1 ∈ U := by
  simp [vertVars]

/-- `colorVar k v c ∈ vertVars k U` iff `v ∈ U`. -/
theorem colorVar_mem_vertVars_iff {n k : Nat} (U : Finset (Fin n)) (v : Fin n) (c : Fin k) :
    colorVar k v c ∈ vertVars k U ↔ v ∈ U := by
  simp [vertVars, decodeColorVar_colorVar]

/-- The set of vertices `V(m)` mentioned by variables in the support of monomial `m`. -/
def monomialVerts {n : Nat} (k : Nat) (m : Fin (n * k) →₀ Nat) : Finset (Fin n) :=
  m.support.image fun x => (decodeColorVar x).1

/-- `|V(m)| ≤ Deg(m)` for every monomial `m`. -/
theorem card_monomialVerts_le_monoDeg {n k : Nat} (m : Fin (n * k) →₀ Nat) :
    (monomialVerts k m).card ≤ monoDeg m := by
  calc (monomialVerts k m).card
      ≤ m.support.card := Finset.card_image_le
    _ = ∑ _x ∈ m.support, (1 : Nat) := by simp
    _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum fun x hx =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
    _ = monoDeg m := rfl

/-- The induced colouring polynomial system `Col(G[U], k)` inside `MvPolynomial (Fin (n * k)) F`. -/
def colSubgraphPolys (F : Type) [CommRing F] {n : Nat} (G : SimpleGraphSpec n) (k : Nat)
    (U : Finset (Fin n)) : Set (MvPolynomial (Fin (n * k)) F) :=
  { p | (∃ v ∈ U, ∃ c : Fin k, p = MvPolynomial.X (colorVar k v c) ^ 2 -
          MvPolynomial.X (colorVar k v c)) ∨
        (∃ v ∈ U, p = (∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1) ∨
        (∃ v ∈ U, ∃ c₁ c₂ : Fin k, c₁.val < c₂.val ∧
          p = MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂)) ∨
        (∃ u ∈ U, ∃ v ∈ U, u.val < v.val ∧ G.adj u v = true ∧ ∃ c : Fin k,
          p = MvPolynomial.X (colorVar k u c) * MvPolynomial.X (colorVar k v c)) }

/-- Monotonicity of `colSubgraphPolys` with respect to vertex-set inclusion. -/
theorem colSubgraphPolys_mono (F : Type) [CommRing F] {n : Nat} (G : SimpleGraphSpec n) (k : Nat)
    {U₁ U₂ : Finset (Fin n)} (h : U₁ ⊆ U₂) :
    colSubgraphPolys F G k U₁ ⊆ colSubgraphPolys F G k U₂ := by
  intro p hp
  rcases hp with ⟨v, hv, c, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, c₁, c₂, hlt, rfl⟩ |
    ⟨u, hu, v, hv, hlt, hadj, c, rfl⟩
  · exact Or.inl ⟨v, h hv, c, rfl⟩
  · exact Or.inr (Or.inl ⟨v, h hv, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v, h hv, c₁, c₂, hlt, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, h hu, v, h hv, hlt, hadj, c, rfl⟩))

/-- Every polynomial in `colSubgraphPolys F G k U` belongs to `kColorBoolPoly F G k`. -/
theorem colSubgraphPolys_subset_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (U : Finset (Fin n)) :
    colSubgraphPolys F G k U ⊆ { p | p ∈ kColorBoolPoly F G k } := by
  intro p hp
  rcases hp with ⟨v, _, c, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, c₁, c₂, hlt, rfl⟩ |
    ⟨u, _, v, _, hlt, hadj, c, rfl⟩
  · obtain ⟨j, hj⟩ := kColorBoolPoly_has_bool_axioms F G k (colorVar k v c)
    rw [← hj]; exact List.get_mem _ j
  · exact totalityPoly_mem_kColorBoolPoly F G k v
  · exact uniquePoly_mem_kColorBoolPoly F G k v hlt
  · exact edgePoly_mem_kColorBoolPoly F G k hlt hadj c

/-- Every polynomial in `kColorBoolPoly F G k` belongs to `colSubgraphPolys F G k Finset.univ`. -/
theorem mem_kColorBoolPoly_imp_mem_colSubgraphPolys_univ (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) {p : MvPolynomial (Fin (n * k)) F}
    (hp : p ∈ kColorBoolPoly F G k) :
    p ∈ colSubgraphPolys F G k Finset.univ := by
  dsimp only [kColorBoolPoly, kColorBoolAxioms, kColorTotalityPolys, kColorUniquePolys,
    kColorEdgePolys] at hp
  rcases List.mem_append.mp hp with hp1 | hpEdge
  · rcases List.mem_append.mp hp1 with hp2 | hpUniq
    · rcases List.mem_append.mp hp2 with hpBool | hpTot
      · rcases List.mem_map.mp hpBool with ⟨x, _, rfl⟩
        refine Or.inl ⟨(decodeColorVar x).1, Finset.mem_univ _, (decodeColorVar x).2, ?_⟩
        rw [colorVar_decodeColorVar]
      · rcases List.mem_map.mp hpTot with ⟨v, _, rfl⟩
        exact Or.inr (Or.inl ⟨v, Finset.mem_univ v, rfl⟩)
    · rcases List.mem_flatMap.mp hpUniq with ⟨v, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
      have hlt : c₁.val < c₂.val := of_decide_eq_true (List.mem_filter.mp hc₂).2
      exact Or.inr (Or.inr (Or.inl ⟨v, Finset.mem_univ v, c₁, c₂, hlt, rfl⟩))
  · rcases List.mem_flatMap.mp hpEdge with ⟨e, he, h1⟩
    rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
    obtain ⟨hlt, hadj⟩ := (mem_orderedEdges_iff G e.1 e.2).mp he
    exact Or.inr (Or.inr (Or.inr ⟨e.1, Finset.mem_univ _, e.2, Finset.mem_univ _, hlt, hadj, c, rfl⟩))

/-- Helper: `polyVars (X x) ⊆ {x}`. -/
private theorem polyVars_X_subset {F : Type} [CommRing F] {N : Nat} (x : Fin N) :
    polyVars (MvPolynomial.X x : MvPolynomial (Fin N) F) ⊆ {x} := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨m, hm, him⟩
  have hmc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hmc
  have hm_eq : m = Finsupp.single x 1 := by
    by_contra hne
    simp [Ne.symm hne] at hmc
  subst hm_eq
  rw [Finset.mem_singleton]
  by_contra hne
  exact Finsupp.mem_support_iff.mp him (Finsupp.single_eq_of_ne hne)

/-- Helper: `polyVars (p - q) ⊆ polyVars p ∪ polyVars q`. -/
private theorem polyVars_sub_subset {F : Type} [CommRing F] {N : Nat}
    (p q : MvPolynomial (Fin N) F) : polyVars (p - q) ⊆ polyVars p ∪ polyVars q := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨m, hm, him⟩
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmp | hmq
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, hmp, him⟩)
  · have hmq' : m ∈ q.support := by simpa [MvPolynomial.mem_support_iff] using hmq
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hmq', him⟩)

/-- Helper: `polyVars (p * q) ⊆ polyVars p ∪ polyVars q`. -/
private theorem polyVars_mul_subset {F : Type} [CommRing F] {N : Nat}
    (p q : MvPolynomial (Fin N) F) : polyVars (p * q) ⊆ polyVars p ∪ polyVars q := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨m, hm, him⟩
  have hmul := MvPolynomial.support_mul p q hm
  rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rcases Finset.mem_union.mp (Finsupp.support_add him) with hi1 | hi2
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m₁, hm₁, hi1⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m₂, hm₂, hi2⟩)

/-- Helper: `polyVars (C a) = ∅`. -/
private theorem polyVars_C_empty {F : Type} [CommRing F] {N : Nat} (a : F) :
    polyVars (MvPolynomial.C a : MvPolynomial (Fin N) F) = ∅ := by
  ext i
  simp only [polyVars, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro m hm him
  have hmc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_C] at hmc
  have hm0 : m = 0 := by
    by_contra hne
    simp [Ne.symm hne] at hmc
  subst hm0
  simp at him

/-- Helper: `polyVars (∑ j ∈ s, f j) ⊆ s.biUnion (fun j => polyVars (f j))`. -/
private theorem polyVars_sum_subset {F : Type} [CommRing F] {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) F) :
    polyVars (∑ j ∈ s, f j) ⊆ s.biUnion (fun j => polyVars (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [polyVars]
  | @insert a s' hnot ih =>
      rw [Finset.sum_insert hnot, Finset.biUnion_insert]
      exact (polyVars_add_subset _ _).trans (Finset.union_subset_union (Finset.Subset.refl _) ih)

/-- Every polynomial in `colSubgraphPolys F G k U` mentions only variables in `vertVars k U`. -/
theorem polyVars_subset_vertVars_of_mem_colSubgraphPolys (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (U : Finset (Fin n)) {p : MvPolynomial (Fin (n * k)) F}
    (hp : p ∈ colSubgraphPolys F G k U) : polyVars p ⊆ vertVars k U := by
  rcases hp with ⟨v, hv, c, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, c₁, c₂, _, rfl⟩ |
    ⟨u, hu, v, hv, _, _, c, rfl⟩
  · have hx : polyVars (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) ⊆
        vertVars k U := (polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U v c).mpr hv))
    rw [pow_two]
    exact (polyVars_sub_subset _ _).trans (Finset.union_subset
      ((polyVars_mul_subset _ _).trans (Finset.union_subset hx hx)) hx)
  · have h1 : polyVars (1 : MvPolynomial (Fin (n * k)) F) = ∅ := polyVars_C_empty 1
    refine (polyVars_sub_subset _ _).trans (Finset.union_subset ?_ (by rw [h1]; exact Finset.empty_subset _))
    refine (polyVars_sum_subset _ _).trans ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, _, hxc⟩
    exact ((polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U v c).mpr hv))) hxc
  · have hx₁ : polyVars (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) ⊆
        vertVars k U := (polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U v c₁).mpr hv))
    have hx₂ : polyVars (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F) ⊆
        vertVars k U := (polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U v c₂).mpr hv))
    exact (polyVars_mul_subset _ _).trans (Finset.union_subset hx₁ hx₂)
  · have hxu : polyVars (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) ⊆
        vertVars k U := (polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U u c).mpr hu))
    have hxv : polyVars (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) ⊆
        vertVars k U := (polyVars_X_subset _).trans
      (Finset.singleton_subset_iff.mpr ((colorVar_mem_vertVars_iff U v c).mpr hv))
    exact (polyVars_mul_subset _ _).trans (Finset.union_subset hxu hxv)

/-- Every polynomial in `colSubgraphPolys F G k U` has total degree at most `2`. -/
theorem polyDeg_le_two_of_mem_colSubgraphPolys (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (U : Finset (Fin n)) {p : MvPolynomial (Fin (n * k)) F}
    (hp : p ∈ colSubgraphPolys F G k U) : polyDeg p ≤ 2 := by
  rcases hp with ⟨v, _, c, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, c₁, c₂, _, rfl⟩ |
    ⟨u, _, v, _, _, _, c, rfl⟩
  · have h1 := MvPolynomial.totalDegree_sub (MvPolynomial.X (colorVar k v c) ^ 2 : MvPolynomial (Fin (n * k)) F)
      (MvPolynomial.X (colorVar k v c))
    have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) 2
    have h3 : (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F).totalDegree ≤ 1 := polyDeg_X_le _
    dsimp only [polyDeg]; omega
  · have h1 := MvPolynomial.totalDegree_sub
      (∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) 1
    have h2 : (∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun c _ => polyDeg_X_le _)
    have h3 : (1 : MvPolynomial (Fin (n * k)) F).totalDegree = 0 := by simp
    dsimp only [polyDeg]; omega
  · have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) (MvPolynomial.X (colorVar k v c₂))
    have hx₁ : (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F).totalDegree ≤ 1 := polyDeg_X_le _
    have hx₂ : (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F).totalDegree ≤ 1 := polyDeg_X_le _
    dsimp only [polyDeg]; omega
  · have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) (MvPolynomial.X (colorVar k v c))
    have hxu : (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F).totalDegree ≤ 1 := polyDeg_X_le _
    have hxv : (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F).totalDegree ≤ 1 := polyDeg_X_le _
    dsimp only [polyDeg]; omega

/-- Field assignment associated to a vertex colouring `χ : Fin n → Fin k`. -/
def colorAssign (F : Type) [CommRing F] {n k : Nat} (χ : Fin n → Fin k) : Fin (n * k) → F :=
  fun x => if χ (decodeColorVar x).1 = (decodeColorVar x).2 then 1 else 0

/-- A proper `k`-colouring of `G[U]` yields a common root of `colSubgraphPolys F G k U`. -/
theorem eval_colSubgraphPolys_eq_zero_of_isProperOn (F : Type) [CommRing F] {n k : Nat}
    {G : SimpleGraphSpec n} {U : Finset (Fin n)} {χ : Fin n → Fin k}
    (hχ : IsProperOn G U χ) :
    ∀ p ∈ colSubgraphPolys F G k U, MvPolynomial.eval (colorAssign F χ) p = 0 := by
  intro p hp
  rcases hp with ⟨v, _, c, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, c₁, c₂, hlt, rfl⟩ |
    ⟨u, hu, v, hv, _, hadj, c, rfl⟩
  · simp only [map_sub, map_pow, MvPolynomial.eval_X, colorAssign, decodeColorVar_colorVar]
    split_ifs <;> ring
  · simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, colorAssign, decodeColorVar_colorVar]
    rw [Finset.sum_eq_single (χ v)]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [map_mul, MvPolynomial.eval_X, colorAssign, decodeColorVar_colorVar]
    by_cases h1 : χ v = c₁
    · have h12 : c₁ ≠ c₂ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      simp [h1, h12]
    · simp [h1]
  · simp only [map_mul, MvPolynomial.eval_X, colorAssign, decodeColorVar_colorVar]
    by_cases h1 : χ u = c
    · have h2 : χ v ≠ c := fun h2 => hχ u hu v hv hadj (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

/-- Helper: substituting polynomials `ρ` with `polyVars (ρ x) ⊆ S` for all `x ∈ polyVars p` maps
`polyVars (aeval ρ p) ⊆ S`. -/
private theorem polyVars_aeval_subset {F : Type} [CommRing F] {N : Nat}
    (S : Finset (Fin N)) (ρ : Fin N → MvPolynomial (Fin N) F) (p : MvPolynomial (Fin N) F)
    (hρ : ∀ x ∈ polyVars p, polyVars (ρ x) ⊆ S) :
    polyVars (MvPolynomial.aeval ρ p) ⊆ S := by
  have hmono : ∀ m : Fin N →₀ Nat, (∀ x ∈ m.support, polyVars (ρ x) ⊆ S) →
      polyVars (MvPolynomial.aeval ρ (MvPolynomial.monomial m (1 : F))) ⊆ S := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
        intro _
        have h0 : MvPolynomial.monomial (0 : Fin N →₀ Nat) (1 : F) = 1 := rfl
        rw [h0, map_one, show (1 : MvPolynomial (Fin N) F) = MvPolynomial.C 1 from rfl,
          polyVars_C_empty]
        exact Finset.empty_subset _
    | @single_add i e m' hi he ih =>
        intro hall
        have hsplit : MvPolynomial.monomial (Finsupp.single i e + m') (1 : F) =
            MvPolynomial.X i ^ e * MvPolynomial.monomial m' (1 : F) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        have hi_sub : polyVars (ρ i) ⊆ S := hall i (by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.notMem_support_iff.mp hi, add_zero]
          exact he)
        have hm'_sub : ∀ x ∈ m'.support, polyVars (ρ x) ⊆ S := fun x hx => hall x (by
          have hne : x ≠ i := fun h => hi (h ▸ hx)
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
          exact Finsupp.mem_support_iff.mp hx)
        have hpow_sub : ∀ k : Nat, polyVars (ρ i ^ k) ⊆ S := by
          intro k
          induction k with
          | zero =>
              rw [pow_zero, show (1 : MvPolynomial (Fin N) F) = MvPolynomial.C 1 from rfl,
                polyVars_C_empty]
              exact Finset.empty_subset _
          | succ k ihk =>
              rw [pow_succ]
              exact (polyVars_mul_subset _ _).trans (Finset.union_subset ihk hi_sub)
        rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X]
        exact (polyVars_mul_subset _ _).trans (Finset.union_subset (hpow_sub e) (ih hm'_sub))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (polyVars_sum_subset _ _).trans ?_
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
  have h1 : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : F) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hxm
  have h2 := polyVars_mul_subset _ _ hxm
  rw [polyVars_C_empty, Finset.empty_union] at h2
  exact hmono m (fun y hy => hρ y (Finset.mem_biUnion.mpr ⟨m, hm, hy⟩)) h2

/-- Helper: if every monomial in `(ρ x).support` is `⪯ single x 1`, then every monomial in
`(aeval ρ (monomial m 1)).support` is `⪯ m`. -/
private theorem aeval_monomial_support_le {F : Type} [Field F] {N : Nat}
    (O : AdmissibleOrder N) (ρ : Fin N → MvPolynomial (Fin N) F)
    (hρ : ∀ x : Fin N, ∀ t ∈ (ρ x).support, O.le t (Finsupp.single x 1)) :
    ∀ m : Fin N →₀ Nat, ∀ t ∈ (MvPolynomial.aeval ρ (MvPolynomial.monomial m (1 : F))).support,
      O.le t m := by
  intro m
  induction m using Finsupp.induction with
  | zero =>
      intro t ht
      have h0 : MvPolynomial.monomial (0 : Fin N →₀ Nat) (1 : F) = 1 := rfl
      rw [h0, map_one, MvPolynomial.support_one, Finset.mem_singleton] at ht
      subst ht; exact O.le_refl 0
  | @single_add i e m' _ _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single i e + m') (1 : F) =
          MvPolynomial.X i ^ e * MvPolynomial.monomial m' (1 : F) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hpow : ∀ k : Nat, ∀ s ∈ (ρ i ^ k).support, O.le s (Finsupp.single i k) := by
        intro k
        induction k with
        | zero =>
            intro s hs
            rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hs
            subst hs; simp; exact O.le_refl 0
        | succ k ihk =>
            intro s hs
            rw [pow_succ] at hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
            have hadd := O.add_le_add (ihk s₁ hs₁) (hρ i s₂ hs₂)
            rwa [← Finsupp.single_add] at hadd
      intro t ht
      rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X] at ht
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      exact O.add_le_add (hpow e t₁ ht₁) (ih t₂ ht₂)

/-- An admissible monomial order `O` on `Fin (n * k)` respects a vertex order `ord` on `Fin n`
when `u ≺_v v` implies `x_{u, i} ≺ x_{v, j}` for all colours `i, j : Fin k`. -/
def RespectsVertexOrder {n : Nat} (k : Nat) (ord : VertexOrder n)
    (O : AdmissibleOrder (n * k)) : Prop :=
  ∀ (u v : Fin n) (i j : Fin k), ord.lt u v →
    O.lt (Finsupp.single (colorVar k u i) 1) (Finsupp.single (colorVar k v j) 1)

/-- **Lemma 6.5 (Reducibility Lemma):**
Let `3 ≤ k`, let `G` be `(ℓ, 1 / (3 * Δ))`-sparse with vertex order `ord` and respecting admissible
order `O`, and let `W ⊆ U ⊆ Fin n` with `W` closed, `|U| ≤ ℓ`, and the degree bound on
`N_{U \ W}(W)` from Lemma 5.3. Then for every monomial `m` with `V(m) ⊆ W`, `m` is reducible
modulo `⟨Col(G[U], k)⟩` if and only if `m` is reducible modulo `⟨Col(G[W], k)⟩`. -/
theorem lemma6_5_reducibility (F : Type) [Field F] {n ℓ Δ k : Nat} (G : SimpleGraphSpec n)
    (ord : VertexOrder n) (O : AdmissibleOrder (n * k)) (hk : 3 ≤ k)
    (hresp : RespectsVertexOrder k ord O)
    (hsparse : IsEdgeSparse G ℓ 1 (3 * Δ)) {W U : Finset (Fin n)} (hWU : W ⊆ U)
    (hU : U.card ≤ ℓ) (hW : IsClosed G ord W)
    (hdeg_guard : (3 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ) ∨
      (1 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ - 1))
    (m : Fin (n * k) →₀ Nat) (hmW : monomialVerts k m ⊆ W) :
    IsReducible O (Ideal.span (colSubgraphPolys F G k U)) m ↔
      IsReducible O (Ideal.span (colSubgraphPolys F G k W)) m := by
  classical
  constructor
  · rintro ⟨q, hqU, hq0, hqlm⟩
    -- Obtain structured 3-colouring `χ` of `G[(U \ W) \ N_{U \ W}(W)]` from Lemma 5.3.
    obtain ⟨χ, hχ_prop, hχ_mono⟩ :=
      lemma5_3_structured_threeColoring G ord U W hsparse hU hW hdeg_guard
    -- For each `u ∈ extNbrs G U W`, choose its unique neighbour `nbrW u ∈ W` and two free colours
    -- `c1 u ≠ c2 u` avoiding the monochromatic colour `c0 u` of `starLeaves G U W u`.
    let nbrW : (u : Fin n) → u ∈ extNbrs G U W → Fin n := fun u hu =>
      Classical.choose ((mem_extNbrs_iff G U W u).mp hu).2.2
    have hnbrW_spec : ∀ u (hu : u ∈ extNbrs G U W),
        nbrW u hu ∈ W ∧ G.adj (nbrW u hu) u = true := fun u hu =>
      Classical.choose_spec ((mem_extNbrs_iff G U W u).mp hu).2.2
    have hnbrW_lt : ∀ u (hu : u ∈ extNbrs G U W), ord.lt (nbrW u hu) u := fun u hu => by
      obtain ⟨hvW, hvadj⟩ := hnbrW_spec u hu
      have huW : u ∉ W := ((mem_extNbrs_iff G U W u).mp hu).2.1
      have hne : nbrW u hu ≠ u := fun h => huW (h ▸ hvW)
      rcases ord.total (nbrW u hu) u hne with hlt | hgt
      · exact hlt
      · exact absurd (hW.descClosed (nbrW u hu) hvW u hvadj hgt) huW
    let c0Of : (u : Fin n) → u ∈ extNbrs G U W → Fin 3 := fun u hu =>
      Classical.choose (hχ_mono u hu)
    have hc0_spec : ∀ u (hu : u ∈ extNbrs G U W),
        ∀ x ∈ starLeaves G U W u, χ x = c0Of u hu := fun u hu =>
      Classical.choose_spec (hχ_mono u hu)
    let c1Of : (u : Fin n) → u ∈ extNbrs G U W → Fin k := fun u hu =>
      Fin.castLE hk ⟨((c0Of u hu).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let c2Of : (u : Fin n) → u ∈ extNbrs G U W → Fin k := fun u hu =>
      Fin.castLE hk ⟨((c0Of u hu).val + 2) % 3, Nat.mod_lt _ (by decide)⟩
    have hc_disj : ∀ u (hu : u ∈ extNbrs G U W),
        c1Of u hu ≠ c2Of u hu ∧
        c1Of u hu ≠ Fin.castLE hk (c0Of u hu) ∧
        c2Of u hu ≠ Fin.castLE hk (c0Of u hu) := fun u hu => by
      have hlt3 : (c0Of u hu).val < 3 := (c0Of u hu).isLt
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        · have hv := congrArg Fin.val h
          simp only [c1Of, c2Of, Fin.val_castLE] at hv
          omega
    -- Define the substitution `ρ : Fin (n * k) → F[X]` from Eq. (6.6).
    let ρ : Fin (n * k) → MvPolynomial (Fin (n * k)) F := fun x =>
      let u := (decodeColorVar x).1
      let c := (decodeColorVar x).2
      if huU : u ∈ U then
        if huW : u ∈ W then MvPolynomial.X x
        else if huS : u ∈ extNbrs G U W then
          if c = c1Of u huS then MvPolynomial.X (colorVar k (nbrW u huS) (c2Of u huS))
          else if c = c2Of u huS then
            ∑ i ∈ Finset.univ.erase (c2Of u huS), MvPolynomial.X (colorVar k (nbrW u huS) i)
          else 0
        else if c = Fin.castLE hk (χ u) then 1 else 0
      else MvPolynomial.X x
    let φ : MvPolynomial (Fin (n * k)) F →ₐ[F] MvPolynomial (Fin (n * k)) F := MvPolynomial.aeval ρ
    -- Property 1: Every `p ∈ colSubgraphPolys F G k U` satisfies `φ p ∈ Ideal.span (colSubgraphPolys F G k W)`.
    have hρ_vars_W : ∀ x ∈ vertVars k U, polyVars (ρ x) ⊆ vertVars k W := by
      intro x hxU
      have huU : (decodeColorVar x).1 ∈ U := (mem_vertVars_iff U x).mp hxU
      dsimp only [ρ]
      simp only [huU, ↓reduceDIte]
      split_ifs with huW huS hc1 hc2 hχu
      · exact (polyVars_X_subset x).trans (Finset.singleton_subset_iff.mpr ((mem_vertVars_iff W x).mpr huW))
      · exact (polyVars_X_subset _).trans (Finset.singleton_subset_iff.mpr
          ((colorVar_mem_vertVars_iff W _ _).mpr (hnbrW_spec _ huS).1))
      · refine (polyVars_sum_subset _ _).trans ?_
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
        exact ((polyVars_X_subset _).trans (Finset.singleton_subset_iff.mpr
          ((colorVar_mem_vertVars_iff W _ _).mpr (hnbrW_spec _ huS).1))) hyi
      · rw [MvPolynomial.C_0.symm, polyVars_C_empty]
        exact Finset.empty_subset _
      · rw [show (1 : MvPolynomial (Fin (n * k)) F) = MvPolynomial.C 1 from rfl, polyVars_C_empty]
        exact Finset.empty_subset _
      · rw [MvPolynomial.C_0.symm, polyVars_C_empty]
        exact Finset.empty_subset _
    have hφ_gen : ∀ p ∈ colSubgraphPolys F G k U, φ p ∈ Ideal.span (colSubgraphPolys F G k W) := by
      intro p hpU
      have hφp_vars : polyVars (φ p) ⊆ vertVars k W :=
        polyVars_aeval_subset (vertVars k W) ρ p (fun x hx =>
          hρ_vars_W x (polyVars_subset_vertVars_of_mem_colSubgraphPolys F G k U hpU hx))
      rw [lemma2_4_boolean_ideal_mem_subset (vertVars k W) (colSubgraphPolys F G k W) (φ p)
        (fun x hx => by
          refine Or.inl ⟨(decodeColorVar x).1, (mem_vertVars_iff W x).mp hx, (decodeColorVar x).2, ?_⟩
          rw [colorVar_decodeColorVar])
        (fun f hf => polyVars_subset_vertVars_of_mem_colSubgraphPolys F G k W hf) hφp_vars]
      intro ξ hξW
      -- Extract the proper `k`-colouring `χ_W` of `G[W]` encoded by `ξ`.
      have hW_has_col : ∀ v ∈ W, ∃ c : Fin k, ξ (colorVar k v c) = true := by
        intro v hvW
        by_contra hno
        push Not at hno
        have htot := hξW ((∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1)
          (Or.inr (Or.inl ⟨v, hvW, rfl⟩))
        simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one] at htot
        have hsum0 : (∑ c : Fin k, boolToField F (ξ (colorVar k v c))) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          have hf : ξ (colorVar k v c) = false := Bool.eq_false_iff.mpr (hno c)
          simp [boolToField, hf]
        rw [hsum0, zero_sub] at htot
        exact one_ne_zero (neg_eq_zero.mp htot)
      have hW_uniq : ∀ v ∈ W, ∀ c₁ c₂ : Fin k,
          ξ (colorVar k v c₁) = true → ξ (colorVar k v c₂) = true → c₁ = c₂ := by
        intro v hvW c₁ c₂ h1 h2
        by_contra hne
        have hne' : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · have hu := hξW (MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂))
            (Or.inr (Or.inr (Or.inl ⟨v, hvW, c₁, c₂, hlt, rfl⟩)))
          simp [boolToField, h1, h2] at hu
        · have hu := hξW (MvPolynomial.X (colorVar k v c₂) * MvPolynomial.X (colorVar k v c₁))
            (Or.inr (Or.inr (Or.inl ⟨v, hvW, c₂, c₁, hgt, rfl⟩)))
          simp [boolToField, h1, h2] at hu
      let χW : Fin n → Fin k := fun v =>
        if hv : v ∈ W then Classical.choose (hW_has_col v hv) else ⟨0, by omega⟩
      have hχW_true : ∀ v ∈ W, ξ (colorVar k v (χW v)) = true := fun v hv => by
        simp only [χW, hv, ↓reduceDIte]
        exact Classical.choose_spec (hW_has_col v hv)
      have hχW_iff : ∀ v ∈ W, ∀ c : Fin k, ξ (colorVar k v c) = true ↔ χW v = c := fun v hv c =>
        ⟨fun hc => hW_uniq v hv (χW v) c (hχW_true v hv) hc, fun heq => heq ▸ hχW_true v hv⟩
      have hχW_prop : IsProperOn G W χW := by
        intro u hu v hv hadj heq
        have hne : u ≠ v := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
        have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · have he := hξW (MvPolynomial.X (colorVar k u (χW u)) * MvPolynomial.X (colorVar k v (χW u)))
            (Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, hlt, hadj, χW u, rfl⟩)))
          simp [boolToField, hχW_true u hu, heq ▸ hχW_true v hv] at he
        · have he := hξW (MvPolynomial.X (colorVar k v (χW u)) * MvPolynomial.X (colorVar k u (χW u)))
            (Or.inr (Or.inr (Or.inr ⟨v, hv, u, hu, hgt, by rw [G.symm]; exact hadj, χW u, rfl⟩)))
          simp [boolToField, hχW_true u hu, heq ▸ hχW_true v hv] at he
      -- Extend `χW` to a proper `k`-colouring `χU` of `G[U]`.
      let χU : Fin n → Fin k := fun u =>
        if _huW : u ∈ W then χW u
        else if huS : u ∈ extNbrs G U W then
          if χW (nbrW u huS) = c2Of u huS then c1Of u huS else c2Of u huS
        else Fin.castLE hk (χ u)
      have hχU_prop : IsProperOn G U χU := by
        intro a ha b hb hadj heq
        have hab_ne : a ≠ b := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
        by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
        · simp only [χU, haW, hbW, ↓reduceDIte] at heq
          exact hχW_prop a haW b hbW hadj heq
        · have hbS : b ∈ extNbrs G U W := (mem_extNbrs_iff G U W b).mpr ⟨hb, hbW, a, haW, hadj⟩
          have ha_eq : nbrW b hbS = a :=
            extNbrs_unique_nbr_in_W hW hbS (hnbrW_spec b hbS).1 haW (hnbrW_spec b hbS).2 hadj
          simp only [χU, haW, hbW, hbS, ↓reduceDIte, ha_eq] at heq
          split_ifs at heq with h2
          · exact (hc_disj b hbS).1 (heq.symm.trans h2)
          · exact h2 heq
        · have haS : a ∈ extNbrs G U W :=
            (mem_extNbrs_iff G U W a).mpr ⟨ha, haW, b, hbW, by rw [G.symm]; exact hadj⟩
          have hb_eq : nbrW a haS = b :=
            extNbrs_unique_nbr_in_W hW haS (hnbrW_spec a haS).1 hbW (hnbrW_spec a haS).2
              (by rw [G.symm]; exact hadj)
          simp only [χU, haW, hbW, haS, ↓reduceDIte, hb_eq] at heq
          split_ifs at heq with h2
          · exact (hc_disj a haS).1 (heq.trans h2)
          · exact h2 heq.symm
        · by_cases haS : a ∈ extNbrs G U W <;> by_cases hbS : b ∈ extNbrs G U W
          · rw [extNbrs_indep hW haS hbS] at hadj; cases hadj
          · have hbL : b ∈ starLeaves G U W a := (mem_starLeaves_iff G U W a b).mpr ⟨hb, hbW, hadj⟩
            have hχb : χ b = c0Of a haS := hc0_spec a haS b hbL
            simp only [χU, haW, hbW, haS, hbS, ↓reduceDIte, hχb] at heq
            split_ifs at heq
            · exact (hc_disj a haS).2.1 heq
            · exact (hc_disj a haS).2.2 heq
          · have haL : a ∈ starLeaves G U W b :=
              (mem_starLeaves_iff G U W b a).mpr ⟨ha, haW, by rw [G.symm]; exact hadj⟩
            have hχa : χ a = c0Of b hbS := hc0_spec b hbS a haL
            simp only [χU, haW, hbW, haS, hbS, ↓reduceDIte, hχa] at heq
            split_ifs at heq
            · exact (hc_disj b hbS).2.1 heq.symm
            · exact (hc_disj b hbS).2.2 heq.symm
          · simp only [χU, haW, hbW, haS, hbS, ↓reduceDIte] at heq
            exact hχ_prop a (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haW⟩, haS⟩)
              b (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbW⟩, hbS⟩) hadj
              (Fin.ext (by simpa using congrArg Fin.val heq))
      -- Show `eval (boolToField F ∘ ξ) (ρ x) = colorAssign F χU x` for all `x ∈ vertVars k U`.
      have heval_agree : ∀ x ∈ vertVars k U,
          MvPolynomial.eval (fun i => boolToField F (ξ i)) (ρ x) = colorAssign F χU x := by
        intro x hxU
        dsimp only [ρ, colorAssign]
        set u := (decodeColorVar x).1
        set c := (decodeColorVar x).2
        have huU : u ∈ U := (mem_vertVars_iff U x).mp hxU
        simp only [huU, ↓reduceDIte]
        by_cases huW : u ∈ W
        · simp only [huW, ↓reduceDIte, MvPolynomial.eval_X, χU]
          have hxc : x = colorVar k u c := (colorVar_decodeColorVar x).symm
          rw [hxc]
          by_cases heq : χW u = c
          · simp [boolToField, (hχW_iff u huW c).mpr heq, heq]
          · have hfalse : ξ (colorVar k u c) = false :=
              Bool.eq_false_iff.mpr (fun ht => heq ((hχW_iff u huW c).mp ht))
            simp [boolToField, hfalse, heq]
        · by_cases huS : u ∈ extNbrs G U W
          · simp only [huW, huS, ↓reduceDIte, χU]
            have hvW : nbrW u huS ∈ W := (hnbrW_spec u huS).1
            by_cases hc1 : c = c1Of u huS
            · simp only [hc1, ↓reduceIte, MvPolynomial.eval_X]
              by_cases h2 : χW (nbrW u huS) = c2Of u huS
              · simp [boolToField, (hχW_iff _ hvW _).mpr h2, h2]
              · have hf : ξ (colorVar k (nbrW u huS) (c2Of u huS)) = false :=
                  Bool.eq_false_iff.mpr (fun ht => h2 ((hχW_iff _ hvW _).mp ht))
                simp [boolToField, hf, h2, (hc_disj u huS).1.symm]
            · by_cases hc2 : c = c2Of u huS
              · simp only [hc1, ↓reduceIte]
                simp only [hc2, ↓reduceIte, map_sum, MvPolynomial.eval_X]
                by_cases h2 : χW (nbrW u huS) = c2Of u huS
                · simp only [h2, ↓reduceIte, (hc_disj u huS).1]
                  apply Finset.sum_eq_zero
                  intro i hi
                  have hne : i ≠ c2Of u huS := (Finset.mem_erase.mp hi).1
                  have hf : ξ (colorVar k (nbrW u huS) i) = false :=
                    Bool.eq_false_iff.mpr (fun ht => hne (((hχW_iff _ hvW i).mp ht).symm.trans h2))
                  simp [boolToField, hf]
                · simp only [h2, ↓reduceIte]
                  rw [Finset.sum_eq_single (χW (nbrW u huS))]
                  · simp [boolToField, hχW_true _ hvW]
                  · intro i _ hne
                    have hf : ξ (colorVar k (nbrW u huS) i) = false :=
                      Bool.eq_false_iff.mpr (fun ht => hne ((hχW_iff _ hvW i).mp ht).symm)
                    simp [boolToField, hf]
                  · intro hnot
                    exact absurd (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) hnot
              · simp only [hc1, hc2, ↓reduceIte, map_zero]
                by_cases h2 : χW (nbrW u huS) = c2Of u huS
                · simp [h2, Ne.symm hc1]
                · simp [h2, Ne.symm hc2]
          · simp only [huW, huS, ↓reduceDIte, χU]
            by_cases hc : c = Fin.castLE hk (χ u)
            · simp [hc]
            · simp [hc, Ne.symm hc]
      -- Now evaluate `φ p`: since `polyVars p ⊆ vertVars k U`, `eval ξ (φ p) = eval (colorAssign χU) p = 0`.
      have hφ_eval : MvPolynomial.eval (fun i => boolToField F (ξ i)) (φ p) =
          MvPolynomial.eval (colorAssign F χU) p := by
        dsimp only [φ]
        conv_lhs => rw [p.as_sum]
        conv_rhs => rw [p.as_sum]
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have h1 : MvPolynomial.monomial t (p.coeff t) =
            MvPolynomial.C (p.coeff t) * MvPolynomial.monomial t (1 : F) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.eval_C, MvPolynomial.eval_C]
        congr 1
        have hmono_eq : ∀ m' : Fin (n * k) →₀ Nat, (∀ x ∈ m'.support, x ∈ vertVars k U) →
            MvPolynomial.eval (fun i => boolToField F (ξ i))
              (MvPolynomial.aeval ρ (MvPolynomial.monomial m' (1 : F))) =
            MvPolynomial.eval (colorAssign F χU) (MvPolynomial.monomial m' (1 : F)) := by
          intro m'
          induction m' using Finsupp.induction with
          | zero =>
              intro _
              have h0 : MvPolynomial.monomial (0 : Fin (n * k) →₀ Nat) (1 : F) = 1 := rfl
              rw [h0, map_one, map_one, map_one]
          | @single_add x e m'' hx he ih =>
              intro hall
              have hxU : x ∈ vertVars k U := hall x (by
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.notMem_support_iff.mp hx, add_zero]
                exact he)
              have hm''U : ∀ y ∈ m''.support, y ∈ vertVars k U := fun y hy => hall y (by
                have hne : y ≠ x := fun h => hx (h ▸ hy)
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne,
                  zero_add]
                exact Finsupp.mem_support_iff.mp hy)
              have hsplit : MvPolynomial.monomial (Finsupp.single x e + m'') (1 : F) =
                  MvPolynomial.X x ^ e * MvPolynomial.monomial m'' (1 : F) := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
              rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X, map_mul, map_pow,
                map_mul, map_pow, MvPolynomial.eval_X, heval_agree x hxU, ih hm''U]
        exact hmono_eq t (fun x hx =>
          polyVars_subset_vertVars_of_mem_colSubgraphPolys F G k U hpU
            (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩))
      rw [hφ_eval]
      exact eval_colSubgraphPolys_eq_zero_of_isProperOn F hχU_prop p hpU
    have hφ_ideal : φ q ∈ Ideal.span (colSubgraphPolys F G k W) := by
      refine Submodule.span_induction (p := fun x _ => φ x ∈ Ideal.span (colSubgraphPolys F G k W))
        (fun p hp => hφ_gen p hp) (by rw [map_zero]; exact (Ideal.span _).zero_mem)
        (fun x y _ _ hx hy => by rw [map_add]; exact (Ideal.span _).add_mem hx hy)
        (fun r x _ hx => by rw [smul_eq_mul, map_mul]; exact (Ideal.span _).mul_mem_left _ hx) hqU
    -- Property 2: `t ∈ (ρ x).support → O.le t (single x 1)`.
    have hρ_le : ∀ x : Fin (n * k), ∀ t ∈ (ρ x).support, O.le t (Finsupp.single x 1) := by
      intro x t ht
      dsimp only [ρ] at ht
      split_ifs at ht with huU huW huS hc1 hc2 hχu
      · have h1 := MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_X] at h1
        have hteq : t = Finsupp.single x 1 := by by_contra hne; simp [Ne.symm hne] at h1
        exact Or.inl hteq
      · have h1 := MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_X] at h1
        have hteq : t = Finsupp.single (colorVar k (nbrW _ huS) (c2Of _ huS)) 1 := by
          by_contra hne; simp [Ne.symm hne] at h1
        have hlt_x := hresp (nbrW _ huS) (decodeColorVar x).1 (c2Of _ huS) (decodeColorVar x).2
          (hnbrW_lt _ huS)
        rw [colorVar_decodeColorVar x] at hlt_x
        rw [hteq]
        exact Or.inr hlt_x
      · have hex : ∃ i ∈ Finset.univ.erase (c2Of _ huS),
            t ∈ (MvPolynomial.X (colorVar k (nbrW _ huS) i) : MvPolynomial (Fin (n * k)) F).support := by
          by_contra hno
          push Not at hno
          apply MvPolynomial.mem_support_iff.mp ht
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun i hi => MvPolynomial.notMem_support_iff.mp (hno i hi)
        rcases hex with ⟨i, _, hti⟩
        have h1 := MvPolynomial.mem_support_iff.mp hti
        rw [MvPolynomial.coeff_X] at h1
        have hteq : t = Finsupp.single (colorVar k (nbrW _ huS) i) 1 := by
          by_contra hne; simp [Ne.symm hne] at h1
        have hlt_x := hresp (nbrW _ huS) (decodeColorVar x).1 i (decodeColorVar x).2
          (hnbrW_lt _ huS)
        rw [colorVar_decodeColorVar x] at hlt_x
        rw [hteq]
        exact Or.inr hlt_x
      · simp at ht
      · rw [MvPolynomial.support_one, Finset.mem_singleton] at ht
        subst ht; exact O.zero_le _
      · simp at ht
      · have h1 := MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_X] at h1
        have hteq : t = Finsupp.single x 1 := by by_contra hne; simp [Ne.symm hne] at h1
        exact Or.inl hteq
    -- Property 3: `φ (monomial m 1) = monomial m 1` since `V(m) ⊆ W`.
    have hφ_m : φ (MvPolynomial.monomial m (1 : F)) = MvPolynomial.monomial m (1 : F) := by
      have hfix : ∀ t : Fin (n * k) →₀ Nat, (∀ x ∈ t.support, (decodeColorVar x).1 ∈ W) →
          φ (MvPolynomial.monomial t (1 : F)) = MvPolynomial.monomial t (1 : F) := by
        intro t
        induction t using Finsupp.induction with
        | zero =>
            intro _
            have h0 : MvPolynomial.monomial (0 : Fin (n * k) →₀ Nat) (1 : F) = 1 := rfl
            rw [h0, map_one]
        | @single_add x e t' hx he ih =>
            intro hall
            have hxW : (decodeColorVar x).1 ∈ W := hall x (by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hx, add_zero]
              exact he)
            have ht'W : ∀ y ∈ t'.support, (decodeColorVar y).1 ∈ W := fun y hy => hall y (by
              have hne : y ≠ x := fun h => hx (h ▸ hy)
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
              exact Finsupp.mem_support_iff.mp hy)
            have hsplit : MvPolynomial.monomial (Finsupp.single x e + t') (1 : F) =
                MvPolynomial.X x ^ e * MvPolynomial.monomial t' (1 : F) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            have hρx : ρ x = MvPolynomial.X x := by
              dsimp only [ρ]
              simp [hWU hxW, hxW]
            rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X, hρx, ih ht'W]
      exact hfix m (fun x hx => hmW (Finset.mem_image_of_mem _ hx))
    -- Conclude `(φ q).coeff m = q.coeff m ≠ 0` and `O.lm (φ q) _ = m`.
    have hφq_sum : φ q = ∑ m' ∈ q.support,
        MvPolynomial.C (q.coeff m') * φ (MvPolynomial.monomial m' (1 : F)) := by
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m' _
      have h1 : MvPolynomial.monomial m' (q.coeff m') =
          MvPolynomial.C (q.coeff m') * MvPolynomial.monomial m' (1 : F) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hm_in_q : m ∈ q.support := hqlm ▸ O.lm_mem_support hq0
    have hcoeff_m : (φ q).coeff m = q.coeff m := by
      rw [hφq_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [hφ_m, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]; simp
      · intro m' hm' hne
        rw [MvPolynomial.coeff_C_mul]
        have hlt : O.lt m' m := by
          rcases (hqlm ▸ O.le_lm_of_mem_support hq0 hm') with rfl | hlt
          · exact absurd rfl hne
          · exact hlt
        have h0 : (φ (MvPolynomial.monomial m' (1 : F))).coeff m = 0 := by
          by_contra hcne
          have hle := aeval_monomial_support_le O ρ hρ_le m' m (MvPolynomial.mem_support_iff.mpr hcne)
          exact O.irrefl m (O.lt_of_le_of_lt hle hlt)
        rw [h0, mul_zero]
      · intro hnm; exact absurd hm_in_q hnm
    have hφq_ne : φ q ≠ 0 := fun h0 => by
      have hq_m : q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_in_q
      have h0c : (0 : MvPolynomial (Fin (n * k)) F).coeff m = 0 := rfl
      rw [h0, h0c] at hcoeff_m
      exact hq_m hcoeff_m.symm
    have hφq_max : ∀ t ∈ (φ q).support, O.le t m := by
      intro t ht
      have hex : ∃ m' ∈ q.support,
          t ∈ (MvPolynomial.C (q.coeff m') * φ (MvPolynomial.monomial m' (1 : F))).support := by
        by_contra hno
        push Not at hno
        apply MvPolynomial.mem_support_iff.mp ht
        rw [hφq_sum, MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun m' hm' => MvPolynomial.notMem_support_iff.mp (hno m' hm')
      rcases hex with ⟨m', hm', htm'⟩
      rw [← MvPolynomial.smul_eq_C_mul] at htm'
      have h1 := aeval_monomial_support_le O ρ hρ_le m' t (MvPolynomial.support_smul htm')
      have h2 : O.le m' m := hqlm ▸ O.le_lm_of_mem_support hq0 hm'
      exact O.le_trans h1 h2
    have hφq_lm : O.lm (φ q) hφq_ne = m :=
      O.lm_eq_of_mem_of_max hφq_ne
        (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_m]; exact MvPolynomial.mem_support_iff.mp hm_in_q))
        hφq_max
    exact ⟨φ q, hφ_ideal, hφq_ne, hφq_lm⟩
  · exact isReducible_mono O (Ideal.span_mono (colSubgraphPolys_mono F G k hWU))

/-- **Definition 6.6 (Monomial Closure):** `Cl_Δ(m) := Cl(V(m) ∪ T_Δ)`. -/
noncomputable def monomialClosure {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (k : Nat) (T_Δ : Finset (Fin n)) (m : Fin (n * k) →₀ Nat) : Finset (Fin n) :=
  closure G ord (monomialVerts k m ∪ T_Δ)

/-- **Lemma 6.7 (Satisfiability Lemma, with explicit `2 ≤ Δ` guard):**
Let `2 ≤ a`, `2 ≤ Δ`, and let `G` be `(ℓ, 1 / (3 * a))`-sparse with vertex order `ord`. Let `T_Δ`
satisfy `Desc(T_Δ) ⊆ T_Δ`, maximum degree `≤ Δ` in `G[V \ T_Δ]`, and every decreasing path in
`G[V \ T_Δ]` having at most `a` vertices. Then for any monomial `m` with
`25 * a * (Deg(m) + |T_Δ|) ≤ ℓ`, `|Cl_Δ(m)| ≤ 50 * Δ ^ (a - 1) * (Deg(m) + |T_Δ|)`. -/
theorem lemma6_7_monomialClosure_card_le {n ℓ a Δ k : Nat} (G : SimpleGraphSpec n)
    (ord : VertexOrder n) (T_Δ : Finset (Fin n)) (ha : 2 ≤ a) (hΔ : 2 ≤ Δ)
    (hsparse : IsEdgeSparse G ℓ 1 (3 * a))
    (hTdesc : ∀ u ∈ T_Δ, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T_Δ)
    (hmaxDeg : ∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ)
    (hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T_Δ) → P.length ≤ a)
    (m : Fin (n * k) →₀ Nat) (hm : 25 * a * (monoDeg m + T_Δ.card) ≤ ℓ) :
    (monomialClosure G ord k T_Δ m).card ≤ 50 * Δ ^ (a - 1) * (monoDeg m + T_Δ.card) := by
  let U := monomialVerts k m ∪ T_Δ
  have hUcard_le : U.card ≤ monoDeg m + T_Δ.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (card_monomialVerts_le_monoDeg m) _)
  have hU_ell : 25 * a * U.card ≤ ℓ := le_trans (Nat.mul_le_mul_left _ hUcard_le) hm
  obtain ⟨Z, hUZ, hZcard, hClEq⟩ :=
    lemma5_4_closure_eq_desc_small G ord T_Δ U ha hsparse Finset.subset_union_right
      hTdesc hpathLen hU_ell
  have hdescCard := descSet_card_le_of_maxDeg G ord T_Δ Z hΔ (by omega)
    (Finset.subset_union_right.trans hUZ) hTdesc hmaxDeg hpathLen
  dsimp only [monomialClosure]
  rw [hClEq]
  calc (descSet G ord Z).card
      ≤ 2 * Δ ^ (a - 1) * Z.card := hdescCard
    _ ≤ 2 * Δ ^ (a - 1) * (25 * U.card) := Nat.mul_le_mul_left _ hZcard
    _ ≤ 2 * Δ ^ (a - 1) * (25 * (monoDeg m + T_Δ.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 25 hUcard_le)
    _ = 50 * Δ ^ (a - 1) * (monoDeg m + T_Δ.card) := by ring

/-- Vertex order placing `T_Δ` strictly below `V \ T_Δ` and ordering `V \ T_Δ` by a proper
`c`-colouring `χ_c`, breaking ties by `Fin.val`. -/
def colorVertexOrder {n c : Nat} (T_Δ : Finset (Fin n)) (χ_c : Fin n → Fin c) : VertexOrder n where
  lt := fun u v =>
    (u ∈ T_Δ ∧ v ∉ T_Δ) ∨
    (u ∈ T_Δ ∧ v ∈ T_Δ ∧ u.val < v.val) ∨
    (u ∉ T_Δ ∧ v ∉ T_Δ ∧
      ((χ_c u).val < (χ_c v).val ∨ ((χ_c u).val = (χ_c v).val ∧ u.val < v.val)))
  irrefl := fun v h => by
    rcases h with ⟨h1, h2⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hlt | ⟨_, hlt⟩⟩
    · exact h2 h1
    · exact Nat.lt_irrefl _ hlt
    · exact Nat.lt_irrefl _ hlt
    · exact Nat.lt_irrefl _ hlt
  trans := fun {a b c'} hab hbc => by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
    · rcases hbc with ⟨hb', _⟩ | ⟨hb', _, _⟩ | ⟨_, hc', _⟩
      · exact absurd hb' hb
      · exact absurd hb' hb
      · exact Or.inl ⟨ha, hc'⟩
    · rcases hbc with ⟨_, hc'⟩ | ⟨_, hc', h2⟩ | ⟨hb', _, _⟩
      · exact Or.inl ⟨ha, hc'⟩
      · exact Or.inr (Or.inl ⟨ha, hc', lt_trans h1 h2⟩)
      · exact absurd hb hb'
    · rcases hbc with ⟨hb', _⟩ | ⟨hb', _, _⟩ | ⟨_, hc', h2⟩
      · exact absurd hb' hb
      · exact absurd hb' hb
      · refine Or.inr (Or.inr ⟨ha, hc', ?_⟩)
        rcases h1 with h1lt | ⟨h1eq, h1v⟩ <;> rcases h2 with h2lt | ⟨h2eq, h2v⟩
        · exact Or.inl (lt_trans h1lt h2lt)
        · exact Or.inl (h2eq ▸ h1lt)
        · exact Or.inl (h1eq.symm ▸ h2lt)
        · exact Or.inr ⟨h1eq.trans h2eq, lt_trans h1v h2v⟩
  total := fun a b hne => by
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases ha : a ∈ T_Δ <;> by_cases hb : b ∈ T_Δ
    · rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Or.inl (Or.inr (Or.inl ⟨ha, hb, hlt⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hgt⟩))
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · rcases Nat.lt_trichotomy (χ_c a).val (χ_c b).val with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, Or.inl hlt⟩))
      · rcases Nat.lt_or_gt_of_ne hval_ne with hv | hv
        · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, Or.inr ⟨heq, hv⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, Or.inr ⟨heq.symm, hv⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, Or.inl hgt⟩))

/-- Every decreasing path in `G[V \ T_Δ]` under `colorVertexOrder T_Δ χ_c` has length at most `c`
when `χ_c` is proper on `V \ T_Δ`. -/
theorem colorVertexOrder_decPath_length_le {n c : Nat} {G : SimpleGraphSpec n}
    {T_Δ : Finset (Fin n)} {χ_c : Fin n → Fin c}
    (hχ : IsProperOn G (Finset.univ \ T_Δ) χ_c) :
    ∀ P : List (Fin n), IsDecPath G (colorVertexOrder T_Δ χ_c) P →
      (∀ v ∈ P, v ∉ T_Δ) → P.length ≤ c := by
  have haux : ∀ P : List (Fin n), IsDecPath G (colorVertexOrder T_Δ χ_c) P →
      (∀ v ∈ P, v ∉ T_Δ) → ∀ u, P.head? = some u → P.length ≤ (χ_c u).val + 1 := by
    intro P hP
    induction hP with
    | single v =>
        intro _ u hu
        simp only [List.head?_cons, Option.some.injEq] at hu
        subst hu; simp
    | @cons a b rest hadj hlt hrest ih =>
        intro hnotT u hu
        simp only [List.head?_cons, Option.some.injEq] at hu
        subst hu
        have haT : a ∉ T_Δ := hnotT a (List.mem_cons_self ..)
        have hbT : b ∉ T_Δ := hnotT b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        have hcol_ne : χ_c a ≠ χ_c b :=
          hχ a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haT⟩)
            b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbT⟩) hadj
        have hcol_lt : (χ_c b).val < (χ_c a).val := by
          rcases hlt with ⟨hb', _⟩ | ⟨hb', _, _⟩ | ⟨_, _, h1 | ⟨heq, _⟩⟩
          · exact absurd hb' hbT
          · exact absurd hb' hbT
          · exact h1
          · exact absurd (Fin.ext heq.symm) hcol_ne
        have hih := ih (fun v hv => hnotT v (List.mem_cons_of_mem a hv)) b rfl
        simp only [List.length_cons] at hih ⊢
        omega
  intro P hP hnotT
  cases P with
  | nil => exact absurd rfl hP.ne_nil
  | cons u tl =>
      have h1 := haux (u :: tl) hP hnotT u rfl
      have h2 := (χ_c u).isLt
      omega

/-- Rank bijection `Fin n ≃ Fin n` strictly representing any `VertexOrder n`. -/
noncomputable def vertexOrderRank {n : Nat} (ord : VertexOrder n) : Fin n ≃ Fin n := by
  classical
  let f : Fin n → Fin n := fun v =>
    ⟨(Finset.univ.filter fun u => ord.lt u v).card, by
      have hsub : Finset.univ.filter (fun u => ord.lt u v) ⊆ Finset.univ.erase v := by
        intro u hu
        have hlt := (Finset.mem_filter.mp hu).2
        exact Finset.mem_erase.mpr ⟨ord.ne_of_lt hlt, Finset.mem_univ u⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
      have hv_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
      omega⟩
  have hmono : ∀ u v : Fin n, ord.lt u v → (f u).val < (f v).val := by
    intro u v hlt
    dsimp only [f]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        ord.trans (Finset.mem_filter.mp hw).2 hlt⟩, ?_⟩
    intro heq
    have hu_in : u ∈ Finset.univ.filter fun w => ord.lt w v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩
    rw [← heq] at hu_in
    exact ord.irrefl u (Finset.mem_filter.mp hu_in).2
  have hinj : Function.Injective f := by
    intro u v heq
    by_contra hne
    rcases ord.total u v hne with hlt | hgt
    · have := hmono u v hlt; rw [heq] at this; exact Nat.lt_irrefl _ this
    · have := hmono v u hgt; rw [heq] at this; exact Nat.lt_irrefl _ this
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- `vertexOrderRank ord` is strictly order-preserving. -/
theorem vertexOrderRank_lt {n : Nat} (ord : VertexOrder n) {u v : Fin n} (h : ord.lt u v) :
    (vertexOrderRank ord u).val < (vertexOrderRank ord v).val := by
  classical
  simp only [vertexOrderRank, Equiv.ofBijective_apply]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      ord.trans (Finset.mem_filter.mp hw).2 h⟩, ?_⟩
  intro heq
  have hu_in : u ∈ Finset.univ.filter fun w => ord.lt w v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩
  rw [← heq] at hu_in
  exact ord.irrefl u (Finset.mem_filter.mp hu_in).2

/-- Every `PCProof F (kColorBoolPoly F G k)` with `1 ≤ k` has degree at least `2`. -/
theorem two_le_pcProof_deg_kColorBoolPoly (F : Type) [Field F] {n k : Nat} (hk : 1 ≤ k)
    (G : SimpleGraphSpec n) (π : PCProof F (kColorBoolPoly F G k)) : 2 ≤ π.deg := by
  by_contra hlt2
  have hdeg1 : π.deg ≤ 1 := by omega
  -- Evaluate every line at `α(x_{v, 0}) = 1`, `α(x_{v, c}) = 0` (`c > 0`), which annihilates all
  -- totality axioms (the only axioms of degree ≤ 1).
  let α : Fin (n * k) → F := fun x => if (decodeColorVar x).2.val = 0 then 1 else 0
  have hfold_le : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl max acc ≤ 1 → acc ≤ 1 ∧ ∀ x ∈ ls, x ≤ 1 := by
    intro ls
    induction ls with
    | nil => intro acc h; exact ⟨h, fun _ hx => absurd hx List.not_mem_nil⟩
    | cons a rest ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        obtain ⟨hm, hrest⟩ := ih (max acc a) h
        exact ⟨le_trans (le_max_left _ _) hm, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (le_max_right _ _) hm
          · exact hrest x hx'⟩
  have hall_deg1 : ∀ p ∈ pcLines (kColorBoolPoly F G k) π.steps, polyDeg p ≤ 1 := fun p hp =>
    (hfold_le _ 0 hdeg1).2 (polyDeg p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  -- Check that every polynomial in `kColorBoolPoly` of degree `≤ 1` vanishes on `α`.
  have hdeg1_ax : ∀ p ∈ kColorBoolPoly F G k, polyDeg p ≤ 1 → MvPolynomial.eval α p = 0 := by
    intro p hp hdp
    have hmem := mem_kColorBoolPoly_imp_mem_colSubgraphPolys_univ F G k hp
    rcases hmem with ⟨v, _, c, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, c₁, c₂, hlt, rfl⟩ |
      ⟨u, _, v, _, hlt, _, c, rfl⟩
    · -- `X^2 - X` has degree `2`, contradicting `hdp ≤ 1`.
      exfalso
      have h2 : 2 ≤ polyDeg (MvPolynomial.X (colorVar k v c) ^ 2 -
          MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) := by
        have hsupp : Finsupp.single (colorVar k v c) 2 ∈
            (MvPolynomial.X (colorVar k v c) ^ 2 -
              MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_X]
          have hne : Finsupp.single (colorVar k v c) 1 ≠ Finsupp.single (colorVar k v c) 2 := by
            intro heq
            have hv := congrArg (fun f => f (colorVar k v c)) heq
            simp at hv
          simp [hne]
        have hle := Finset.le_sup (f := fun s : Fin (n * k) →₀ Nat => s.sum fun _ e => e) hsupp
        simpa [polyDeg, MvPolynomial.totalDegree] using hle
      omega
    · simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, α, decodeColorVar_colorVar]
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp
      · intro c _ hne
        have hc : c.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exfalso
      have h2 : 2 ≤ polyDeg ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
          MvPolynomial.X (colorVar k v c₂)) := by
        have hsupp : Finsupp.single (colorVar k v c₁) 1 + Finsupp.single (colorVar k v c₂) 1 ∈
            ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
              MvPolynomial.X (colorVar k v c₂)).support := by
          have hX1 : (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) =
              MvPolynomial.monomial (Finsupp.single (colorVar k v c₁) 1) 1 := rfl
          have hX2 : (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F) =
              MvPolynomial.monomial (Finsupp.single (colorVar k v c₂) 1) 1 := rfl
          rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial]
          simp
        have hle := Finset.le_sup (f := fun s : Fin (n * k) →₀ Nat => s.sum fun _ e => e) hsupp
        have hsum : (Finsupp.single (colorVar k v c₁) 1 + Finsupp.single (colorVar k v c₂) 1).sum
            (fun _ e => e) = 2 := by
          have := monoDeg_add (Finsupp.single (colorVar k v c₁) 1) (Finsupp.single (colorVar k v c₂) 1)
          simpa [monoDeg] using this
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        omega
      omega
    · exfalso
      have h2 : 2 ≤ polyDeg ((MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
          MvPolynomial.X (colorVar k v c)) := by
        have hsupp : Finsupp.single (colorVar k u c) 1 + Finsupp.single (colorVar k v c) 1 ∈
            ((MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
              MvPolynomial.X (colorVar k v c)).support := by
          have hX1 : (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) =
              MvPolynomial.monomial (Finsupp.single (colorVar k u c) 1) 1 := rfl
          have hX2 : (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) =
              MvPolynomial.monomial (Finsupp.single (colorVar k v c) 1) 1 := rfl
          rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_monomial]
          simp
        have hle := Finset.le_sup (f := fun s : Fin (n * k) →₀ Nat => s.sum fun _ e => e) hsupp
        have hsum : (Finsupp.single (colorVar k u c) 1 + Finsupp.single (colorVar k v c) 1).sum
            (fun _ e => e) = 2 := by
          have := monoDeg_add (Finsupp.single (colorVar k u c) 1) (Finsupp.single (colorVar k v c) 1)
          simpa [monoDeg] using this
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        omega
      omega
  have haux : ∀ (steps : List (PCStep F (n * k))) (acc : List (MvPolynomial (Fin (n * k)) F)),
      (∀ p ∈ acc, MvPolynomial.eval α p = 0) →
      (∀ p ∈ pcLinesAux (kColorBoolPoly F G k) acc steps, polyDeg p ≤ 1) →
      ∀ p ∈ pcLinesAux (kColorBoolPoly F G k) acc steps, MvPolynomial.eval α p = 0 := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s ss ih =>
        intro acc hacc hdeg_all p hp
        have hstep_mem : pcEvalStep (kColorBoolPoly F G k) acc s ∈
            pcLinesAux (kColorBoolPoly F G k) (acc ++ [pcEvalStep (kColorBoolPoly F G k) acc s]) ss := by
          have hsub : ∀ (ss' : List (PCStep F (n * k))) (acc' : List (MvPolynomial (Fin (n * k)) F)),
              ∀ q ∈ acc', q ∈ pcLinesAux (kColorBoolPoly F G k) acc' ss' := by
            intro ss'
            induction ss' with
            | nil => intro acc' q hq; exact hq
            | cons s' ss'' ih' =>
                intro acc' q hq
                exact ih' (acc' ++ [pcEvalStep (kColorBoolPoly F G k) acc' s']) q (List.mem_append_left _ hq)
          exact hsub ss _ _ (List.mem_append_right _ (List.mem_singleton_self _))
        have hstep_deg := hdeg_all _ hstep_mem
        have hstep_zero : MvPolynomial.eval α (pcEvalStep (kColorBoolPoly F G k) acc s) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [pcEvalStep] at hstep_deg ⊢
              by_cases hj : j < (kColorBoolPoly F G k).length
              · rw [List.getD_eq_getElem _ 0 hj] at hstep_deg ⊢
                exact hdeg1_ax _ (List.getElem_mem hj) hstep_deg
              · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hj)]; simp
          | boolStep i =>
              dsimp only [pcEvalStep]
              simp only [map_sub, map_pow, MvPolynomial.eval_X, α]
              split_ifs <;> ring
          | lincomb a idx₁ b idx₂ =>
              dsimp only [pcEvalStep]
              have h1 : MvPolynomial.eval α (acc.getD idx₁ 0) = 0 := by
                by_cases h : idx₁ < acc.length
                · rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; simp
              have h2 : MvPolynomial.eval α (acc.getD idx₂ 0) = 0 := by
                by_cases h : idx₂ < acc.length
                · rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; simp
              rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
                map_mul, map_mul, h1, h2, mul_zero, mul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [pcEvalStep]
              have h1 : MvPolynomial.eval α (acc.getD idx 0) = 0 := by
                by_cases h : idx < acc.length
                · rw [List.getD_eq_getElem acc 0 h]; exact hacc _ (List.getElem_mem h)
                · rw [List.getD_eq_default acc 0 (Nat.le_of_not_lt h)]; simp
              rw [map_mul, h1, mul_zero]
        apply ih (acc ++ [pcEvalStep (kColorBoolPoly F G k) acc s]) _ hdeg_all p hp
        intro q hq
        rcases List.mem_append.mp hq with hq_acc | hq_last
        · exact hacc q hq_acc
        · rw [List.mem_singleton.mp hq_last]; exact hstep_zero
  have hone_mem : (1 : MvPolynomial (Fin (n * k)) F) ∈ pcLines (kColorBoolPoly F G k) π.steps :=
    List.mem_of_getLast? π.last_one
  have hone_zero := haux π.steps [] (fun _ h => absurd h List.not_mem_nil) hall_deg1 1 hone_mem
  simp at hone_zero

/-- **Main Theorem 6.1 (Deterministic All-Field PC & NS Degree Lower Bound for `Col(G, k)`):**
Let `F` be ANY field (including characteristic `3`), `3 ≤ k < c ≤ Δ`, and let `G` be a simple graph
on `n` vertices that is `(ℓ, 1 / (3 * Δ))`-sparse. Suppose `T_Δ ⊆ Fin n` is such that `G[V \ T_Δ]`
is properly `c`-colourable and has maximum degree at most `Δ`. Then:
1. Every Polynomial Calculus refutation `π : PCProof F (kColorBoolPoly F G k)` has degree strictly
   greater than `ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card`.
2. Every Nullstellensatz refutation `π : AlgNSRefutation F (kColorBoolPoly F G k)` has degree
   strictly greater than `ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card`. -/
theorem cdrnpr_thm6_1_pc_and_ns_degree_lb (F : Type) [Field F] {n ℓ Δ c k : Nat}
    (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n))
    (hk : 3 ≤ k) (hkc : k < c) (hcΔ : c ≤ Δ)
    (hsparse : IsEdgeSparse G ℓ 1 (3 * Δ))
    (hcol : ∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c)
    (hmaxDeg : ∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) :
    (∀ π : PCProof F (kColorBoolPoly F G k), ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card < π.deg) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k), ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card < π.deg) := by
  have hpc : ∀ π : PCProof F (kColorBoolPoly F G k), ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card < π.deg := by
    intro π
    let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
    by_cases hD2 : D < 2
    · exact lt_of_lt_of_le hD2 (two_le_pcProof_deg_kColorBoolPoly F (by omega) G π)
    · have hD_ge2 : 2 ≤ D := by omega
      have hc2 : 2 ≤ c := by omega
      have hΔ3 : 3 ≤ Δ := by omega
      have hΔ2 : 2 ≤ Δ := by omega
      obtain ⟨χ_c, hχ_c⟩ := hcol
      let ord : VertexOrder n := colorVertexOrder T_Δ χ_c
      have hTdesc : ∀ u ∈ T_Δ, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T_Δ := by
        intro u hu v _ hlt
        rcases hlt with ⟨hv, _⟩ | ⟨hv, _, _⟩ | ⟨_, hu', _⟩
        · exact hv
        · exact hv
        · exact absurd hu hu'
      have hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T_Δ) → P.length ≤ c :=
        colorVertexOrder_decPath_length_le hχ_c
      -- Build the variable bijection `varRank : Fin (n * k) ≃ Fin (n * k)` respecting `ord`.
      let vRank := vertexOrderRank ord
      let varRank : Fin (n * k) ≃ Fin (n * k) :=
        { toFun := fun x => colorVar k (vRank (decodeColorVar x).1) (decodeColorVar x).2
          invFun := fun y => colorVar k (vRank.symm (decodeColorVar y).1) (decodeColorVar y).2
          left_inv := fun x => by simp [decodeColorVar_colorVar, colorVar_decodeColorVar]
          right_inv := fun y => by simp [decodeColorVar_colorVar, colorVar_decodeColorVar] }
      let O : AdmissibleOrder (n * k) := degLexOrder varRank
      have hresp : RespectsVertexOrder k ord O := by
        intro u v i j hlt
        rw [degLexOrder_single_lt]
        simp only [varRank, Equiv.coe_fn_mk, decodeColorVar_colorVar]
        dsimp only [colorVar]
        have hvr : (vRank u).val < (vRank v).val := vertexOrderRank_lt ord hlt
        have hi_lt : i.val < k := i.isLt
        have hmul : ((vRank u).val + 1) * k ≤ (vRank v).val * k := Nat.mul_le_mul_right k hvr
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      -- Construct the `Col(G, k)`-support `sup : Y ↦ Col(G[Cl(V(Y) ∪ T_Δ)], k)`.
      let Pset : Set (MvPolynomial (Fin (n * k)) F) := { p | p ∈ kColorBoolPoly F G k }
      let vertsOf : Finset (Fin (n * k)) → Finset (Fin n) :=
        fun Y => Y.image fun x => (decodeColorVar x).1
      let clOf : Finset (Fin (n * k)) → Finset (Fin n) :=
        fun Y => closure G ord (vertsOf Y ∪ T_Δ)
      have hS_sub_iff : ∀ Y₁ Y₂ : Finset (Fin (n * k)),
          colSubgraphPolys F G k (clOf Y₁) ⊆ colSubgraphPolys F G k (clOf Y₂) ↔
            clOf Y₁ ⊆ clOf Y₂ := by
        intro Y₁ Y₂
        constructor
        · intro hsub v hv
          have htot_mem : ((∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1 :
              MvPolynomial (Fin (n * k)) F) ∈ colSubgraphPolys F G k (clOf Y₂) :=
            hsub (Or.inr (Or.inl ⟨v, hv, rfl⟩))
          have hvars := polyVars_subset_vertVars_of_mem_colSubgraphPolys F G k (clOf Y₂) htot_mem
          have hc0 : (⟨0, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
          have hvar_in : colorVar k v ⟨0, by omega⟩ ∈
              polyVars ((∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) - 1) := by
            refine Finset.mem_biUnion.mpr ⟨Finsupp.single (colorVar k v ⟨0, by omega⟩) 1, ?_, by simp⟩
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
            have h1 : (1 : MvPolynomial (Fin (n * k)) F).coeff (Finsupp.single (colorVar k v ⟨0, by omega⟩) 1) = 0 := by
              rw [MvPolynomial.coeff_one]
              have hne : (0 : Fin (n * k) →₀ Nat) ≠ Finsupp.single (colorVar k v ⟨0, by omega⟩) 1 := by
                intro h; have := congrArg (fun f => f (colorVar k v ⟨0, by omega⟩)) h; simp at this
              simp [hne]
            rw [h1, sub_zero, Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
            · rw [MvPolynomial.coeff_X]; simp
            · intro c _ hne
              rw [MvPolynomial.coeff_X]
              have hne' : Finsupp.single (colorVar k v c) 1 ≠ Finsupp.single (colorVar k v ⟨0, by omega⟩) 1 := by
                intro h
                have hv' := congrArg (fun f => f (colorVar k v c)) h
                have hcv : colorVar k v c ≠ colorVar k v ⟨0, by omega⟩ := fun hcv =>
                  hne (colorVar_inj hcv).2
                simp [Finsupp.single_eq_of_ne hcv] at hv'
              simp [hne']
            · intro h; exact absurd hc0 h
          exact (colorVar_mem_vertVars_iff (clOf Y₂) v ⟨0, by omega⟩).mp (hvars hvar_in)
        · exact colSubgraphPolys_mono F G k
      let sup : AxiomSupport F O Pset :=
        { S := fun Y => colSubgraphPolys F G k (clOf Y)
          subset_P := fun Y => colSubgraphPolys_subset_kColorBoolPoly F G k (clOf Y)
          mono_mul := fun v m m' _ hsub => by
            rw [hS_sub_iff] at hsub ⊢
            dsimp only [clOf]
            have hsub1 : vertsOf (Finsupp.single v 1 + m').support ∪ T_Δ ⊆
                closure G ord (vertsOf (Finsupp.single v 1 + m).support ∪ T_Δ) := by
              intro u hu
              rcases Finset.mem_union.mp hu with huV | huT
              · rcases Finset.mem_image.mp huV with ⟨x, hx, rfl⟩
                rw [support_single_one_add] at hx
                rcases Finset.mem_insert.mp hx with rfl | hxm'
                · apply subset_closure
                  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
                  rw [support_single_one_add]; exact Finset.mem_insert_self x _
                · have h1 : (decodeColorVar x).1 ∈ clOf m'.support :=
                    subset_closure G ord _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxm'))
                  have h2 : (decodeColorVar x).1 ∈ clOf m.support := hsub h1
                  refine closure_mono G ord ?_ h2
                  refine Finset.union_subset_union ?_ (Finset.Subset.refl T_Δ)
                  refine Finset.image_subset_image ?_
                  rw [support_single_one_add]; exact Finset.subset_insert v _
              · exact subset_closure G ord _ (Finset.mem_union_right _ huT)
            have h2 := closure_mono G ord hsub1
            rwa [closure_idem] at h2
          closed_vars := fun m m' _ hvars => by
            rw [hS_sub_iff]
            dsimp only [clOf]
            have hsub1 : vertsOf m'.support ∪ T_Δ ⊆ clOf m.support := by
              intro u hu
              rcases Finset.mem_union.mp hu with huV | huT
              · rcases Finset.mem_image.mp huV with ⟨x, hx, rfl⟩
                rcases hvars x hx with ⟨p, hpS, hxp⟩
                have hxW := polyVars_subset_vertVars_of_mem_colSubgraphPolys F G k (clOf m.support) hpS hxp
                exact (mem_vertVars_iff _ x).mp hxW
              · exact subset_closure G ord _ (Finset.mem_union_right _ huT)
            have h2 := closure_mono G ord hsub1
            rwa [closure_idem] at h2
          axiom_mem_lm := fun p hpP hp0 => by
            have hmem := mem_kColorBoolPoly_imp_mem_colSubgraphPolys_univ F G k hpP
            -- Show every vertex mentioned in `p` appears in `O.lm p hp0` (so in `clOf (O.lm p hp0).support`).
            rcases hmem with ⟨v, _, c, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, c₁, c₂, hlt, rfl⟩ |
              ⟨u, _, v, _, hlt, hadj, c, rfl⟩
            · -- `X^2 - X`: leading monomial is `single (colorVar k v c) 2`, whose vertex is `v`.
              have hlm_eq : O.lm _ hp0 = Finsupp.single (colorVar k v c) 2 := by
                apply O.lm_eq_of_mem_of_max hp0
                · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X]
                  have hne : Finsupp.single (colorVar k v c) 1 ≠ Finsupp.single (colorVar k v c) 2 := by
                    intro h; have := congrArg (fun f => f (colorVar k v c)) h; simp at this
                  simp [hne]
                · intro t ht
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X] at ht
                  by_cases h1 : Finsupp.single (colorVar k v c) 2 = t
                  · exact Or.inl h1.symm
                  · by_cases h2 : Finsupp.single (colorVar k v c) 1 = t
                    · rw [← h2]
                      have hadd : Finsupp.single (colorVar k v c) 1 + Finsupp.single (colorVar k v c) 1 =
                          Finsupp.single (colorVar k v c) 2 := by rw [← Finsupp.single_add]
                      rw [← hadd]
                      have h0lt : O.lt 0 (Finsupp.single (colorVar k v c) 1) :=
                        O.zero_lt _ (by intro h; have := congrArg (fun f => f (colorVar k v c)) h; simp at this)
                      have hlt := O.add_lt_add_left (Finsupp.single (colorVar k v c) 1) h0lt
                      rw [add_zero] at hlt
                      exact Or.inr hlt
                    · simp [h1, h2] at ht
              have hv_in : v ∈ clOf (O.lm _ hp0).support := by
                rw [hlm_eq]
                apply subset_closure
                refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colorVar k v c, by simp,
                  by simp [decodeColorVar_colorVar]⟩)
              exact Or.inl ⟨v, hv_in, c, rfl⟩
            · -- `(∑_c X_{v, c}) - 1`: leading monomial is one of `single (colorVar k v c) 1`, vertex `v`.
              have hlm_mem := O.lm_mem_support hp0
              have hne0 : O.lm _ hp0 ≠ 0 := by
                intro h0
                have hc0_in : (Finsupp.single (colorVar k v ⟨0, by omega⟩) 1) ∈
                    ((∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) - 1).support := by
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
                  have h1 : (1 : MvPolynomial (Fin (n * k)) F).coeff
                      (Finsupp.single (colorVar k v ⟨0, by omega⟩) 1) = 0 := by
                    rw [MvPolynomial.coeff_one]
                    have hne : (0 : Fin (n * k) →₀ Nat) ≠ Finsupp.single (colorVar k v ⟨0, by omega⟩) 1 := by
                      intro h; have := congrArg (fun f => f (colorVar k v ⟨0, by omega⟩)) h; simp at this
                    simp [hne]
                  rw [h1, sub_zero, Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
                  · rw [MvPolynomial.coeff_X]; simp
                  · intro c _ hne
                    rw [MvPolynomial.coeff_X]
                    have hne' : Finsupp.single (colorVar k v c) 1 ≠ Finsupp.single (colorVar k v ⟨0, by omega⟩) 1 := by
                      intro h; have hv' := congrArg (fun f => f (colorVar k v c)) h
                      have hcv : colorVar k v c ≠ colorVar k v ⟨0, by omega⟩ := fun hcv => hne (colorVar_inj hcv).2
                      simp [Finsupp.single_eq_of_ne hcv] at hv'
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hle := O.le_lm_of_mem_support hp0 hc0_in
                rw [h0] at hle
                have h0lt : O.lt 0 (Finsupp.single (colorVar k v ⟨0, by omega⟩) 1) :=
                  O.zero_lt _ (by intro h; have := congrArg (fun f => f (colorVar k v ⟨0, by omega⟩)) h; simp at this)
                rcases hle with heq | hlt
                · exact O.irrefl 0 (heq ▸ h0lt)
                · exact O.asymm h0lt hlt
              have hex_c : ∃ c : Fin k, O.lm _ hp0 = Finsupp.single (colorVar k v c) 1 := by
                by_contra hno
                push Not at hno
                apply MvPolynomial.mem_support_iff.mp hlm_mem
                rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_one]
                have hsum0 : ∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F).coeff
                    (O.lm _ hp0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro c _
                  rw [MvPolynomial.coeff_X]
                  simp [Ne.symm (hno c)]
                rw [hsum0]
                simp [Ne.symm hne0]
              rcases hex_c with ⟨c, hlm_eq⟩
              have hv_in : v ∈ clOf (O.lm _ hp0).support := by
                rw [hlm_eq]
                apply subset_closure
                refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colorVar k v c, by simp,
                  by simp [decodeColorVar_colorVar]⟩)
              exact Or.inr (Or.inl ⟨v, hv_in, rfl⟩)
            · -- `X_{v, c₁} * X_{v, c₂}`: single monomial, vertex `v`.
              have hmon : (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
                  MvPolynomial.X (colorVar k v c₂) =
                  MvPolynomial.monomial (Finsupp.single (colorVar k v c₁) 1 +
                    Finsupp.single (colorVar k v c₂) 1) 1 := by
                have hX1 : (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) =
                    MvPolynomial.monomial (Finsupp.single (colorVar k v c₁) 1) 1 := rfl
                have hX2 : (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F) =
                    MvPolynomial.monomial (Finsupp.single (colorVar k v c₂) 1) 1 := rfl
                rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one]
              have hlm_eq : O.lm _ hp0 =
                  Finsupp.single (colorVar k v c₁) 1 + Finsupp.single (colorVar k v c₂) 1 := by
                have hmem' : (MvPolynomial.monomial
                    (Finsupp.single (colorVar k v c₁) 1 + Finsupp.single (colorVar k v c₂) 1)
                    (1 : F)).coeff (O.lm _ hp0) ≠ 0 := by
                  rw [← hmon]; exact MvPolynomial.mem_support_iff.mp (O.lm_mem_support hp0)
                rw [MvPolynomial.coeff_monomial] at hmem'
                by_contra hne; simp [Ne.symm hne] at hmem'
              have hv_in : v ∈ clOf (O.lm _ hp0).support := by
                rw [hlm_eq]
                apply subset_closure
                refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colorVar k v c₁, ?_,
                  by simp [decodeColorVar_colorVar]⟩)
                rw [support_single_one_add]; exact Finset.mem_insert_self _ _
              exact Or.inr (Or.inr (Or.inl ⟨v, hv_in, c₁, c₂, hlt, rfl⟩))
            · -- `X_{u, c} * X_{v, c}`: single monomial, vertices `u` and `v`.
              have hmon : (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
                  MvPolynomial.X (colorVar k v c) =
                  MvPolynomial.monomial (Finsupp.single (colorVar k u c) 1 +
                    Finsupp.single (colorVar k v c) 1) 1 := by
                have hX1 : (MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) =
                    MvPolynomial.monomial (Finsupp.single (colorVar k u c) 1) 1 := rfl
                have hX2 : (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) =
                    MvPolynomial.monomial (Finsupp.single (colorVar k v c) 1) 1 := rfl
                rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one]
              have hlm_eq : O.lm _ hp0 =
                  Finsupp.single (colorVar k u c) 1 + Finsupp.single (colorVar k v c) 1 := by
                have hmem' : (MvPolynomial.monomial
                    (Finsupp.single (colorVar k u c) 1 + Finsupp.single (colorVar k v c) 1)
                    (1 : F)).coeff (O.lm _ hp0) ≠ 0 := by
                  rw [← hmon]; exact MvPolynomial.mem_support_iff.mp (O.lm_mem_support hp0)
                rw [MvPolynomial.coeff_monomial] at hmem'
                by_contra hne; simp [Ne.symm hne] at hmem'
              have hu_in : u ∈ clOf (O.lm _ hp0).support := by
                rw [hlm_eq]
                apply subset_closure
                refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colorVar k u c, ?_,
                  by simp [decodeColorVar_colorVar]⟩)
                rw [support_single_one_add]; exact Finset.mem_insert_self _ _
              have hv_in : v ∈ clOf (O.lm _ hp0).support := by
                rw [hlm_eq]
                apply subset_closure
                refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colorVar k v c, ?_,
                  by simp [decodeColorVar_colorVar]⟩)
                rw [add_comm, support_single_one_add]; exact Finset.mem_insert_self _ _
              exact Or.inr (Or.inr (Or.inr ⟨u, hu_in, v, hv_in, hlt, hadj, c, rfl⟩)) }
      -- Verify `|Cl_Δ(m)| ≤ ℓ` for every `m` with `monoDeg m ≤ D` via Lemma 6.7.
      have hsparse_c : IsEdgeSparse G ℓ 1 (3 * c) :=
        isEdgeSparse_mono hsparse le_rfl (by omega) (by omega)
      have hcl_le_ell : ∀ m : Fin (n * k) →₀ Nat, monoDeg m ≤ D →
          (clOf m.support).card ≤ ℓ := by
        intro m hmD
        have hmT_le : monoDeg m + T_Δ.card ≤ ℓ / (50 * Δ ^ (c - 1)) := by
          dsimp only [D] at hmD hD_ge2; omega
        have h2pow : c ≤ 2 * Δ ^ (c - 1) := by
          have h1 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
          have h2 : 2 ^ c = 2 * 2 ^ (c - 1) := by
            have hc1 : c = (c - 1) + 1 := by omega
            conv_lhs => rw [hc1, pow_succ, mul_comm]
          have h3 : 2 ^ (c - 1) ≤ Δ ^ (c - 1) := Nat.pow_le_pow_left hΔ2 _
          omega
        have h25_le_50 : 25 * c ≤ 50 * Δ ^ (c - 1) := by omega
        have hm25 : 25 * c * (monoDeg m + T_Δ.card) ≤ ℓ := by
          calc 25 * c * (monoDeg m + T_Δ.card)
              ≤ (50 * Δ ^ (c - 1)) * (monoDeg m + T_Δ.card) := Nat.mul_le_mul_right _ h25_le_50
            _ ≤ (50 * Δ ^ (c - 1)) * (ℓ / (50 * Δ ^ (c - 1))) := Nat.mul_le_mul_left _ hmT_le
            _ ≤ ℓ := Nat.mul_div_le ℓ (50 * Δ ^ (c - 1))
        have hlem67 := lemma6_7_monomialClosure_card_le G ord T_Δ hc2 hΔ2 hsparse_c
          hTdesc hmaxDeg hpathLen m hm25
        exact le_trans hlem67 (le_trans (Nat.mul_le_mul_left _ hmT_le) (Nat.mul_div_le _ _))
      -- Invoke Lemma 4.6!
      have h46 := lemma4_6_support_pc_deg_lb (axioms := kColorBoolPoly F G k) (D := D) sup
        (fun _ hp => hp)
        (fun i => by
          obtain ⟨j, hj⟩ := kColorBoolPoly_has_bool_axioms F G k i
          rw [← hj]; exact List.get_mem _ j)
        (fun p hp => le_trans (polyDeg_le_two_of_mem_colSubgraphPolys F G k Finset.univ
          (mem_kColorBoolPoly_imp_mem_colSubgraphPolys_univ F G k hp)) hD_ge2)
        (fun m hmD => by
          obtain ⟨χ, hχ⟩ := isEdgeSparse_local_kColorable G hsparse (by omega) hk
            (clOf m.support) (hcl_le_ell m hmD)
          exact ⟨colorAssign F χ, eval_colSubgraphPolys_eq_zero_of_isProperOn F hχ⟩)
        (fun m hmD m' hsub => by
          have hWU : clOf m'.support ⊆ clOf m.support := (hS_sub_iff m'.support m.support).mp hsub
          have hm'_in_W : monomialVerts k m' ⊆ clOf m'.support :=
            Finset.subset_union_left.trans (subset_closure G ord _)
          have hdeg_ext : ∀ u ∈ extNbrs G (clOf m.support) (clOf m'.support),
              inducedDeg G (clOf m.support \ clOf m'.support) u ≤ Δ := by
            intro u hu
            have hu_not_T : u ∉ T_Δ := fun huT =>
              ((mem_extNbrs_iff G _ _ u).mp hu).2.1
                (subset_closure G ord _ (Finset.mem_union_right _ huT))
            have hsub_sdiff : clOf m.support \ clOf m'.support ⊆ Finset.univ \ T_Δ := by
              intro v hv
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT => ?_⟩
              exact (Finset.mem_sdiff.mp hv).2 (subset_closure G ord _ (Finset.mem_union_right _ hvT))
            have hfilt : (clOf m.support \ clOf m'.support).filter (fun v => G.adj u v = true) ⊆
                (Finset.univ \ T_Δ).filter (fun v => G.adj u v = true) :=
              Finset.filter_subset_filter _ hsub_sdiff
            exact le_trans (Finset.card_le_card hfilt) (hmaxDeg u hu_not_T)
          exact (lemma6_5_reducibility F G ord O hk hresp hsparse hWU (hcl_le_ell m hmD)
            (isClosed_closure G ord _) (Or.inl ⟨hΔ3, hdeg_ext⟩) m' hm'_in_W).symm)
      exact h46.2 π
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg'⟩ := algNS_to_pc_deg π
  exact lt_of_lt_of_le (hpc π') hdeg'

/-- `axiomsMaxDeg (kColorBoolPoly F G k) ≤ 2` over any field `F`. -/
theorem axiomsMaxDeg_kColorBoolPoly_le_two (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) :
    axiomsMaxDeg (kColorBoolPoly F G k) ≤ 2 := by
  apply axiomsMaxDeg_le_of_all
  intro p hp
  exact polyDeg_le_two_of_mem_colSubgraphPolys F G k Finset.univ
    (mem_kColorBoolPoly_imp_mem_colSubgraphPolys_univ F G k hp)

/-- **Deterministic All-Field Corollary (PC Degree, NS Degree, FuncCNF, Bayer Root-of-Unity, &
IPS Exponential PC Size):** combines Main Theorem 6.1 with `kColorBoolPoly_pc_equiv_kColorFuncCNF`,
`kColorBool_pc_equiv_kColorRoot`, and `ips_pc_size_degree_tradeoff` over every field `F`
(including characteristic `3`). -/
theorem cdrnpr_thm6_1_all_encodings_and_size_lb (F : Type) [Field F] {n ℓ Δ c k : Nat}
    (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n))
    (hk : 3 ≤ k) (hkc : k < c) (hcΔ : c ≤ Δ)
    (hsparse : IsEdgeSparse G ℓ 1 (3 * Δ))
    (hcol : ∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c)
    (hmaxDeg : ∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) :
    let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
    (∀ π : PCProof F (kColorBoolPoly F G k),
      D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * k))) ≤ π.size) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k), D < π.deg) ∧
    (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
      D < max (max 2 k) (π.deg + 1)) ∧
    (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
      D < π.deg + max 2 k) ∧
    (∀ {ω : F}, IsPrimKthRoot ω k →
      (∀ π : PurePCProof F (kColorRootPoly F G k ω), D < max (max 2 k) (π.deg + 1)) ∧
      (∀ π : PureNSRefutation F (kColorRootPoly F G k ω), D < π.deg + max 2 k)) := by
  intro D
  obtain ⟨hpc, hns⟩ := cdrnpr_thm6_1_pc_and_ns_degree_lb F G T_Δ hk hkc hcΔ hsparse hcol hmaxDeg
  have hmax : axiomsMaxDeg (kColorBoolPoly F G k) ≤ 2 := axiomsMaxDeg_kColorBoolPoly_le_two F G k
  have hpc_full : ∀ π : PCProof F (kColorBoolPoly F G k),
      D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * k))) ≤ π.size := by
    intro π
    refine ⟨hpc π, ?_⟩
    have hips := ips_pc_size_degree_tradeoff (w := D + 1) (fun π' => hpc π') π
    have hmon : (D - 2) ^ 2 / (4 * (n * k)) ≤
        (D + 1 - (axiomsMaxDeg (kColorBoolPoly F G k) + 1)) ^ 2 / (4 * (n * k)) := by
      apply Nat.div_le_div_right
      apply Nat.pow_le_pow_left
      omega
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hmon) hips
  have heq_func := kColorBoolPoly_pc_equiv_kColorFuncCNF F G k
  refine ⟨hpc_full, hns, ?_, ?_, ?_⟩
  · intro π
    obtain ⟨π', hdeg'⟩ := heq_func.1 π
    exact lt_of_lt_of_le (hpc π') hdeg'
  · intro π
    obtain ⟨π', hdeg'⟩ := heq_func.2.2.1 π
    exact lt_of_lt_of_le (hns π') hdeg'
  · intro ω hω
    have heq_root := kColorBool_pc_equiv_kColorRoot G hω
    refine ⟨fun π => ?_, fun π => ?_⟩
    · obtain ⟨π', hdeg'⟩ := heq_root.1 π
      exact lt_of_lt_of_le (hpc π') hdeg'
    · obtain ⟨π', hdeg'⟩ := heq_root.2.1 π
      exact lt_of_lt_of_le (hns π') hdeg'

/-- Explicit characteristic-3 (`ZMod 3`) specialization of Main Theorem 6.1, covering the field
characteristic where the Bayer 3rd-root-of-unity encoding does not exist (`char = 3`). -/
theorem cdrnpr_thm6_1_char3_pc_and_ns_lb {n ℓ Δ c : Nat}
    (G : SimpleGraphSpec n) (T_Δ : Finset (Fin n))
    (hc : 3 < c) (hcΔ : c ≤ Δ)
    (hsparse : IsEdgeSparse G ℓ 1 (3 * Δ))
    (hcol : ∃ χ_c : Fin n → Fin c, IsProperOn G (Finset.univ \ T_Δ) χ_c)
    (hmaxDeg : ∀ v : Fin n, v ∉ T_Δ → inducedDeg G (Finset.univ \ T_Δ) v ≤ Δ) :
    let D := ℓ / (50 * Δ ^ (c - 1)) - T_Δ.card
    (∀ π : PCProof (ZMod 3) (kColorBoolPoly (ZMod 3) G 3),
      D < π.deg ∧ 2 ^ ((D - 2) ^ 2 / (4 * (n * 3))) ≤ π.size) ∧
    (∀ π : AlgNSRefutation (ZMod 3) (kColorBoolPoly (ZMod 3) G 3), D < π.deg) := by
  have h := cdrnpr_thm6_1_all_encodings_and_size_lb (ZMod 3) G T_Δ le_rfl hc hcΔ hsparse hcol hmaxDeg
  exact ⟨h.1, h.2.1⟩

end PNP.CdRNPRColouringSupportPseudoReduction
