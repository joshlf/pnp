/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS21SymbolicQBFProofCore
import PNP.OBDDReorderExpanderTseitinLB
import PNP.BPSNOFDiscrepancyAndGIPBounds

/-!
# Rectangle Lower Bounds, Expander Induced Matchings, & Exponential `OBDD(|=, ∀)` Lower Bounds

Formalizes Mengel & Slivovsky, *"Proof Complexity of Symbolic QBF Reasoning"* (*SAT 2021*,
LNCS vol. 12831, pp. 402–419, DOI `10.1007/978-3-030-80223-3_28`, arXiv:2104.02563), §4.4–4.5:

1. **Monochromatic Rectangle Extraction `[MS21-E1]` & `NC-26`:**
   - `rectDecisionList_large_monochromatic_rect`: every `RectDecisionList α β` of length `s ≥ 1`
     over finite domains `X × Y` contains a monochromatic rectangle `A × B ⊆ X × Y`
     satisfying `X.card * Y.card ≤ s ^ 2 * (A.card * B.card)`.
   - `ms21_e1_printed_thm7_refutation` (`NC-26`): refutes linear-in-`s` monochromatic rectangle
     density bounds on `(Fin 3072 → Fin 256) × (Fin 3072 → Fin 256)` (`s = 3073`) via a pure-`Int`
     orthogonal Fourier analysis of `disjZeroFn` (`1`-rectangles) and coordinate-splitting
     (`0`-rectangles).
2. **Lindsey's Lemma (`Lem 8`) & Inner-Product Rectangle Bound (`Prop 6`):**
   - `lindsey_lemma_weighted` and `lindsey_lemma`: orthogonal Hadamard discrepancy bound
     `(∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)) ^ 2 ≤ (2 ^ m : Int) * A.card * B.card`.
   - `shiftedIPBool_mono_rect_le` and `ip_rectDecisionList_length_lb`: every `RectDecisionList`
     computing `ipBool` (or `ipBool a b ^^ h₁ a ^^ h₂ b`) has length `s` with `2 ^ m ≤ s ^ 2`.
3. **Expander Cut Induced Matchings `[MS21-E2]` & `NC-27`, `NC-28`, `NC-29`:**
   - `greedyInducedMatching_of_cutEdges`: greedy bipartite induced matching extraction yielding
     `E.card ≤ 2 * Δ ^ 2 * M.length` whenever `HasMaxDeg G Δ`, and instantiation on
     `explicitMixExpanderGraph n` (`expanderCutInducedMatching`).
   - Explicit counterexamples `ms21_e2_nc27_asymptotic_and_witness` (`NC-27`),
     `ms21_e2_nc28_non_hereditary_expansion` (`NC-28`), and `ms21_e2_nc29_c4_matching_not_induced`
     (`NC-29`).
4. **Lemma 9 & Theorem 9 (`2^{Ω(n)}` Lower Bound for `OBDD(|=, ∀)` on `Tseitin_¬IP_{G_n}`):**
   - Constructive Tseitin QBF family `ipExpanderQBF n` encoding `∃ x, ∀ z, ∃ t, ... ∧ (z ↔ IP_{G_n}(x))`,
     whose unique universal countermodel strategy evaluates `!(ipGraph (explicitMixExpanderGraph n) x)`.
   - `ms21_theorem9_qobdd_exp_lower_bound`: every fixed-order `QOBDDProof (ipExpanderQBF n) m hm π`
     (`n ≥ 144`) satisfies `2 ^ (n / (8 * 286 ^ 2)) ≤ (P.totalSize ^ 2 + 1) ^ 2`.
-/

namespace PNP.MS21RectangleAndExpanderIPLB

open PNP.FiniteSearch
open PNP.OBDDProofSystemCore
open PNP.QBFProofComplexityCore
open PNP.QBFFregeStrategyCore
open PNP.MS21SymbolicQBFProofCore
open PNP.GraphOrderingPrincipleCore
open PNP.OBDDReorderExpanderTseitinLB
open PNP.BPSNOFDiscrepancyAndGIPBounds

/-! ## Section 1: Monochromatic Rectangle Extraction `[MS21-E1]` & `NC-26` -/

private theorem rectDL_eval_cons {α β : Type} (r : RectDLRule α β) (rs : List (RectDLRule α β))
    (dv : Bool) (a : α) (b : β) :
    (RectDecisionList.mk (r :: rs) dv).eval a b =
      if r.leftPred a && r.rightPred b then r.val else (RectDecisionList.mk rs dv).eval a b := by
  dsimp only [RectDecisionList.eval, List.find?_cons]
  cases r.leftPred a && r.rightPred b <;> rfl

private theorem card_filter_add_not {γ : Type} [DecidableEq γ] (S : Finset γ) (p : γ → Bool) :
    (S.filter (fun x => p x = true)).card + (S.filter (fun x => !(p x))).card = S.card := by
  have hdisj : Disjoint (S.filter (fun x => p x = true)) (S.filter (fun x => !(p x))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Bool.not_eq_true'] at hx1 hx2
    rw [hx1.2] at hx2
    cases hx2.2
  have hunion : S.filter (fun x => p x = true) ∪ S.filter (fun x => !(p x)) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
    cases p x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem rectDL_extract_aux {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Nat) (hs : 1 ≤ s) (X : Finset α) (Y : Finset β) (dv : Bool) :
    ∀ (rs : List (RectDLRule α β)) (a b : Nat) (X' : Finset α) (Y' : Finset β),
      a + b + rs.length = s - 1 →
      X' ⊆ X → Y' ⊆ Y →
      (s - a) * X.card ≤ s * X'.card →
      (s - b) * Y.card ≤ s * Y'.card →
      ∃ (A : Finset α) (B : Finset β) (c : Bool),
        A ⊆ X' ∧ B ⊆ Y' ∧
        (∀ x ∈ A, ∀ y ∈ B, (RectDecisionList.mk rs dv).eval x y = c) ∧
        X.card * Y.card ≤ s ^ 2 * (A.card * B.card) := by
  intro rs
  induction rs with
  | nil =>
      intro a b X' Y' hab _hX' _hY' hXc hYc
      refine ⟨X', Y', dv, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_⟩
      · intro x _ y _; rfl
      · dsimp only [List.length_nil] at hab
        have hleft : (s - a) * (s - b) = (b + 1) * (a + 1) := by
          have hsa : s - a = b + 1 := by omega
          have hsb : s - b = a + 1 := by omega
          rw [hsa, hsb]
        have hsl : s ≤ (s - a) * (s - b) := by
          rw [hleft]
          have h1 : (b + 1) * (a + 1) = a * b + (a + b + 1) := by ring
          omega
        have hstep : s * (X.card * Y.card) ≤ (s - a) * (s - b) * (X.card * Y.card) :=
          Nat.mul_le_mul_right _ hsl
        have hre : (s - a) * (s - b) * (X.card * Y.card) =
            ((s - a) * X.card) * ((s - b) * Y.card) := by ring
        have hre2 : (s * X'.card) * (s * Y'.card) = s * (s * (X'.card * Y'.card)) := by ring
        rw [hre] at hstep
        have hcomb := Nat.le_trans hstep (Nat.mul_le_mul hXc hYc)
        rw [hre2] at hcomb
        have hdiv := Nat.le_of_mul_le_mul_left hcomb hs
        have hsq : s * (X'.card * Y'.card) ≤ s ^ 2 * (X'.card * Y'.card) := by
          have hssq : s ≤ s ^ 2 := by
            rw [Nat.pow_two]
            exact Nat.le_mul_of_pos_left s hs
          exact Nat.mul_le_mul_right _ hssq
        exact Nat.le_trans hdiv hsq
  | cons r rest ih =>
      intro a b X' Y' hab hX' hY' hXc hYc
      let Ar := X'.filter (fun x => r.leftPred x = true)
      let Br := Y'.filter (fun y => r.rightPred y = true)
      by_cases hA : X.card ≤ s * Ar.card
      · by_cases hB : Y.card ≤ s * Br.card
        · refine ⟨Ar, Br, r.val, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_⟩
          · intro x hx y hy
            rw [rectDL_eval_cons]
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            simp [hx', hy']
          · have hmul := Nat.mul_le_mul hA hB
            have hre : (s * Ar.card) * (s * Br.card) = s ^ 2 * (Ar.card * Br.card) := by ring
            exact hre ▸ hmul
        · have hBlt : s * Br.card < Y.card := Nat.lt_of_not_ge hB
          let Y'' := Y'.filter (fun y => !(r.rightPred y))
          have hsplit := card_filter_add_not Y' r.rightPred
          have hY'' : (s - (b + 1)) * Y.card ≤ s * Y''.card := by
            have hsum : s * Br.card + s * Y''.card = s * Y'.card := by
              rw [← Nat.mul_add, hsplit]
            have h1 : (s - b) * Y.card ≤ s * Br.card + s * Y''.card := hsum ▸ hYc
            by_cases hsb : b + 1 ≤ s
            · have hseq : s - b = (s - (b + 1)) + 1 := by omega
              rw [hseq, Nat.add_mul, Nat.one_mul] at h1
              omega
            · have hz : s - (b + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [hz, Nat.zero_mul]
              exact Nat.zero_le _
          obtain ⟨A, B, c, hAX, hBY, hev, hsz⟩ :=
            ih a (b + 1) X' Y'' (by simp only [List.length_cons] at hab; omega)
              hX' (Finset.Subset.trans (Finset.filter_subset _ _) hY') hXc hY''
          refine ⟨A, B, c, hAX, Finset.Subset.trans hBY (Finset.filter_subset _ _), ?_, hsz⟩
          intro x hx y hy
          rw [rectDL_eval_cons]
          have hy'' := (Finset.mem_filter.mp (hBY hy)).2
          simp only [Bool.not_eq_true'] at hy''
          rw [hy'']
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact hev x hx y hy
      · have hAlt : s * Ar.card < X.card := Nat.lt_of_not_ge hA
        let X'' := X'.filter (fun x => !(r.leftPred x))
        have hsplit := card_filter_add_not X' r.leftPred
        have hX'' : (s - (a + 1)) * X.card ≤ s * X''.card := by
          have hsum : s * Ar.card + s * X''.card = s * X'.card := by
            rw [← Nat.mul_add, hsplit]
          have h1 : (s - a) * X.card ≤ s * Ar.card + s * X''.card := hsum ▸ hXc
          by_cases hsa : a + 1 ≤ s
          · have hseq : s - a = (s - (a + 1)) + 1 := by omega
            rw [hseq, Nat.add_mul, Nat.one_mul] at h1
            omega
          · have hz : s - (a + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hz, Nat.zero_mul]
            exact Nat.zero_le _
        obtain ⟨A, B, c, hAX, hBY, hev, hsz⟩ :=
          ih (a + 1) b X'' Y' (by simp only [List.length_cons] at hab; omega)
            (Finset.Subset.trans (Finset.filter_subset _ _) hX') hY' hX'' hYc
        refine ⟨A, B, c, Finset.Subset.trans hAX (Finset.filter_subset _ _), hBY, ?_, hsz⟩
        intro x hx y hy
        rw [rectDL_eval_cons]
        have hx'' := (Finset.mem_filter.mp (hAX hx)).2
        simp only [Bool.not_eq_true'] at hx''
        rw [hx'']
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hev x hx y hy

/-- **`[MS21-E1]` (Monochromatic Rectangle Extraction from a Rectangle Decision List):**
Every `RectDecisionList α β` of length `s := rdl.length ≥ 1` over finite subsets `X ⊆ α` and
`Y ⊆ β` contains a monochromatic rectangle `A × B ⊆ X × Y` (`rdl.eval a b = c` for all
`a ∈ A, b ∈ B`) satisfying `X.card * Y.card ≤ rdl.length ^ 2 * (A.card * B.card)`. -/
theorem rectDecisionList_large_monochromatic_rect {α β : Type}
    [DecidableEq α] [DecidableEq β] (rdl : RectDecisionList α β) (X : Finset α) (Y : Finset β) :
    ∃ (A : Finset α) (B : Finset β) (c : Bool),
      A ⊆ X ∧ B ⊆ Y ∧ (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) ∧
      X.card * Y.card ≤ rdl.length ^ 2 * (A.card * B.card) := by
  rcases rdl with ⟨rules, dv⟩
  dsimp only [RectDecisionList.length]
  exact rectDL_extract_aux (rules.length + 1) (Nat.succ_pos _) X Y dv rules 0 0 X Y
    (by omega) (Finset.Subset.refl _) (Finset.Subset.refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ### `NC-26`: Counterexample Refuting Linear-in-`s` Density on `(Fin 3072 → Fin 256)` -/

/-- Set-disjointness witness predicate over `[q]^k × [q]^k`: `true` iff some coordinate
satisfies `a i = 0 ∧ b i = 0`. -/
def disjZeroFn {k q : Nat} [NeZero q] (a b : Fin k → Fin q) : Bool :=
  decide (∃ i : Fin k, a i = 0 ∧ b i = 0)

/-- Rectangle decision list of `k` rules (`length = k + 1`) computing `disjZeroFn` on
`(Fin k → Fin q) × (Fin k → Fin q)`. -/
def disjZeroRDL (k q : Nat) [NeZero q] :
    RectDecisionList (Fin k → Fin q) (Fin k → Fin q) where
  rules := (List.finRange k).map fun i =>
    { leftPred := fun a => decide (a i = 0)
      rightPred := fun b => decide (b i = 0)
      val := true }
  defaultVal := false

/-- `disjZeroRDL k q` has exact length `k + 1`. -/
@[simp] theorem disjZeroRDL_length (k q : Nat) [NeZero q] :
    (disjZeroRDL k q).length = k + 1 := by
  simp [disjZeroRDL, RectDecisionList.length]

private theorem find?_rect_const_true {α β ι : Type}
    (lp : ι → α → Bool) (rp : ι → β → Bool) (ls : List ι) (a : α) (b : β) :
    (RectDecisionList.mk (ls.map (fun i => RectDLRule.mk (lp i) (rp i) true)) false).eval a b =
      ls.any (fun i => lp i a && rp i b) := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
      simp only [List.map_cons, rectDL_eval_cons, List.any_cons]
      cases h : (lp i a && rp i b)
      · simp [ih]
      · simp

/-- `disjZeroRDL k q` computes `disjZeroFn` everywhere. -/
theorem disjZeroRDL_eval (k q : Nat) [NeZero q] (a b : Fin k → Fin q) :
    (disjZeroRDL k q).eval a b = disjZeroFn a b := by
  have hev : (disjZeroRDL k q).eval a b =
      (List.finRange k).any (fun i => decide (a i = 0) && decide (b i = 0)) :=
    find?_rect_const_true (fun i (x : Fin k → Fin q) => decide (x i = 0))
      (fun i (y : Fin k → Fin q) => decide (y i = 0)) (List.finRange k) a b
  rw [hev]
  dsimp only [disjZeroFn]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]

private noncomputable def slice0 {k q : Nat} (c : Fin q)
    (S : Finset (Fin (k + 1) → Fin q)) : Finset (Fin k → Fin q) :=
  Finset.univ.filter (fun u => Fin.cons c u ∈ S)

private theorem mem_slice0_iff {k q : Nat} (c : Fin q)
    (S : Finset (Fin (k + 1) → Fin q)) (u : Fin k → Fin q) :
    u ∈ slice0 c S ↔ Fin.cons c u ∈ S := by
  simp [slice0]

private theorem sum_card_slice0 {k q : Nat} (S : Finset (Fin (k + 1) → Fin q)) :
    (∑ c : Fin q, (slice0 c S).card) = S.card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ _ : Fin q, Fin k → Fin q) _ => Fin.cons p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact (mem_slice0_iff p.1 S p.2).mp (Finset.mem_sigma.mp hp).2
  · intro p₁ _ p₂ _ heq
    have hc : p₁.1 = p₂.1 := by simpa using congrFun heq 0
    rcases p₁ with ⟨c₁, u₁⟩
    rcases p₂ with ⟨c₂, u₂⟩
    dsimp only at hc
    subst hc
    have hu : u₁ = u₂ := funext fun i => by simpa using congrFun heq i.succ
    subst hu
    rfl
  · intro v hv
    refine ⟨⟨v 0, Fin.tail v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_slice0_iff]
      convert hv using 1
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    · funext i
      exact Fin.cases rfl (fun j => rfl) i

/-- Every `0`-monochromatic rectangle of `disjZeroFn` in `[q]^k × [q]^k` satisfies
`A.card * B.card ≤ (q * (q - 1)) ^ k`. -/
theorem rectDisjZero_card_mul_le (q : Nat) [NeZero q] :
    ∀ (k : Nat) (A B : Finset (Fin k → Fin q)),
      (∀ a ∈ A, ∀ b ∈ B, ∀ i : Fin k, ¬ (a i = 0 ∧ b i = 0)) →
      A.card * B.card ≤ (q * (q - 1)) ^ k
  | 0, A, B, _ => by
      have hcard : Fintype.card (Fin 0 → Fin q) = 1 := by simp
      have hA : A.card ≤ 1 := hcard ▸ Finset.card_le_univ A
      have hB : B.card ≤ 1 := hcard ▸ Finset.card_le_univ B
      simpa using Nat.mul_le_mul hA hB
  | k + 1, A, B, hdisj => by
      classical
      have hpair : ∀ c d : Fin q, c = 0 → d = 0 →
          slice0 c A = ∅ ∨ slice0 d B = ∅ := by
        intro c d hc hd
        subst hc; subst hd
        by_contra hne
        push Not at hne
        obtain ⟨hA0, hB0⟩ := hne
        obtain ⟨u, hu⟩ := hA0
        obtain ⟨v, hv⟩ := hB0
        rw [mem_slice0_iff 0 A u] at hu
        rw [mem_slice0_iff 0 B v] at hv
        exact hdisj _ hu _ hv 0 ⟨rfl, rfl⟩
      have hsub : ∀ c d : Fin q,
          (slice0 c A).card * (slice0 d B).card ≤ (q * (q - 1)) ^ k := by
        intro c d
        refine rectDisjZero_card_mul_le q k (slice0 c A) (slice0 d B) fun u hu v hv i => ?_
        rw [mem_slice0_iff] at hu hv
        intro hi
        exact hdisj _ hu _ hv i.succ (by simpa using hi)
      rw [← sum_card_slice0 A, ← sum_card_slice0 B]
      rcases hpair 0 0 rfl rfl with hA0 | hB0
      · have hAsum : (∑ c : Fin q, (slice0 c A).card) =
            ∑ c ∈ Finset.univ.erase (0 : Fin q), (slice0 c A).card := by
          rw [← Finset.add_sum_erase Finset.univ (fun c => (slice0 c A).card) (Finset.mem_univ 0),
            hA0, Finset.card_empty, Nat.zero_add]
        rw [hAsum, Finset.sum_mul]
        calc
          ∑ c ∈ Finset.univ.erase (0 : Fin q), (slice0 c A).card * ∑ d : Fin q, (slice0 d B).card
              = ∑ c ∈ Finset.univ.erase (0 : Fin q), ∑ d : Fin q, (slice0 c A).card * (slice0 d B).card := by
                  refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
          _ ≤ ∑ _c ∈ Finset.univ.erase (0 : Fin q), ∑ _d : Fin q, (q * (q - 1)) ^ k :=
                Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hsub c d
          _ = (q - 1) * (q * (q * (q - 1)) ^ k) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin q)), Fintype.card_fin]
          _ = (q * (q - 1)) ^ (k + 1) := by
                rw [Nat.pow_succ]; ring
      · have hBsum : (∑ d : Fin q, (slice0 d B).card) =
            ∑ d ∈ Finset.univ.erase (0 : Fin q), (slice0 d B).card := by
          rw [← Finset.add_sum_erase Finset.univ (fun d => (slice0 d B).card) (Finset.mem_univ 0),
            hB0, Finset.card_empty, Nat.zero_add]
        rw [hBsum, Finset.sum_mul]
        calc
          ∑ c : Fin q, (slice0 c A).card * ∑ d ∈ Finset.univ.erase (0 : Fin q), (slice0 d B).card
              = ∑ c : Fin q, ∑ d ∈ Finset.univ.erase (0 : Fin q), (slice0 c A).card * (slice0 d B).card := by
                  refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
          _ ≤ ∑ _c : Fin q, ∑ _d ∈ Finset.univ.erase (0 : Fin q), (q * (q - 1)) ^ k :=
                Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hsub c d
          _ = q * ((q - 1) * (q * (q - 1)) ^ k) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin q)), Fintype.card_fin]
          _ = (q * (q - 1)) ^ (k + 1) := by
                rw [Nat.pow_succ]; ring

private def chiChar (q : Nat) [NeZero q] (c : Fin q) : Int :=
  if c = 0 then (q : Int) - 1 else -1

private theorem sum_chiChar (q : Nat) [NeZero q] :
    (∑ c : Fin q, chiChar q c) = 0 := by
  obtain ⟨q', hq⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  subst hq
  rw [Fin.sum_univ_succ]
  have h0 : chiChar (q' + 1) 0 = (q' : Int) := by
    simp [chiChar]
  have hrest : (∑ i : Fin q', chiChar (q' + 1) i.succ) = -(q' : Int) := by
    have h1 : ∀ i : Fin q', chiChar (q' + 1) i.succ = -1 := fun i => by
      simp [chiChar, Fin.succ_ne_zero]
    simp [h1]
  rw [h0, hrest]; omega

private theorem sum_chiChar_sq (q : Nat) [NeZero q] :
    (∑ c : Fin q, (chiChar q c) ^ 2) = (q : Int) * ((q : Int) - 1) := by
  obtain ⟨q', hq⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  subst hq
  rw [Fin.sum_univ_succ]
  have h0 : (chiChar (q' + 1) 0) ^ 2 = (q' : Int) ^ 2 := by
    simp [chiChar]
  have hrest : (∑ i : Fin q', (chiChar (q' + 1) i.succ) ^ 2) = (q' : Int) := by
    have h1 : ∀ i : Fin q', (chiChar (q' + 1) i.succ) ^ 2 = 1 := fun i => by
      simp [chiChar, Fin.succ_ne_zero]
    simp [h1]
  rw [h0, hrest]
  push_cast
  ring

private def vecZeroEquivUnit (q : Nat) : (Fin 0 → Fin q) ≃ Unit where
  toFun _ := ()
  invFun _ i := i.elim0
  left_inv _ := funext fun i => Fin.elim0 i
  right_inv _ := rfl

private def vecHeadTailEquiv (k q : Nat) :
    (Fin (k + 1) → Fin q) ≃ Fin q × (Fin k → Fin q) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := Prod.ext rfl (funext fun _ => rfl)

private theorem sum_vec_prod (q : Nat) :
    ∀ (k : Nat) (f : Fin k → Fin q → Int),
      (∑ a : Fin k → Fin q, ∏ i : Fin k, f i (a i)) =
        ∏ i : Fin k, ∑ c : Fin q, f i c
  | 0, f => by
      rw [Fintype.sum_equiv (vecZeroEquivUnit q) _ (fun _ => 1) (fun _ => by simp)]
      simp
  | k + 1, f => by
      rw [Fintype.sum_equiv (vecHeadTailEquiv k q) _
        (fun p => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (fun a => by
          rw [Fin.prod_univ_succ]
          rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_vec_prod q k (fun i => f i.succ), Fin.prod_univ_succ]

private def phiSubset {k q : Nat} [NeZero q] (S : Finset (Fin k)) (a : Fin k → Fin q) : Int :=
  ∏ i ∈ S, chiChar q (a i)

private theorem phiSubset_empty {k q : Nat} [NeZero q] (a : Fin k → Fin q) :
    phiSubset (∅ : Finset (Fin k)) a = 1 := rfl

private theorem phiSubset_orthog (k q : Nat) [NeZero q] (S₁ S₂ : Finset (Fin k)) :
    (∑ a : Fin k → Fin q, phiSubset S₁ a * phiSubset S₂ a) =
      if S₁ = S₂ then (q : Int) ^ k * ((q : Int) - 1) ^ S₁.card else 0 := by
  classical
  have hmul : ∀ a : Fin k → Fin q,
      phiSubset S₁ a * phiSubset S₂ a =
        ∏ i : Fin k, (if i ∈ S₁ then chiChar q (a i) else 1) *
          (if i ∈ S₂ then chiChar q (a i) else 1) := by
    intro a
    dsimp only [phiSubset]
    have h1 : (∏ i ∈ S₁, chiChar q (a i)) = ∏ i : Fin k, if i ∈ S₁ then chiChar q (a i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have h2 : (∏ i ∈ S₂, chiChar q (a i)) = ∏ i : Fin k, if i ∈ S₂ then chiChar q (a i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, h2, Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [sum_vec_prod q k (fun i c => (if i ∈ S₁ then chiChar q c else 1) *
    (if i ∈ S₂ then chiChar q c else 1))]
  by_cases heq : S₁ = S₂
  · subst heq
    simp only [↓reduceIte]
    have hcoord : ∀ i : Fin k,
        (∑ c : Fin q, (if i ∈ S₁ then chiChar q c else 1) *
          (if i ∈ S₁ then chiChar q c else 1)) =
        (q : Int) * (if i ∈ S₁ then ((q : Int) - 1) else 1) := by
      intro i
      by_cases hi : i ∈ S₁
      · simp only [hi, ↓reduceIte, ← sq, sum_chiChar_sq]
      · simp [hi, Fintype.card_fin]
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · simp only [heq, ↓reduceIte]
    have hdiff : ∃ i₀ : Fin k, (i₀ ∈ S₁ ∧ i₀ ∉ S₂) ∨ (i₀ ∉ S₁ ∧ i₀ ∈ S₂) := by
      by_contra hall
      apply heq
      ext i
      constructor
      · intro hi; by_contra hi2; exact hall ⟨i, Or.inl ⟨hi, hi2⟩⟩
      · intro hi2; by_contra hi1; exact hall ⟨i, Or.inr ⟨hi1, hi2⟩⟩
    obtain ⟨i₀, hi₀⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, sum_chiChar]
    · simp [h1, h2, sum_chiChar]

private theorem bessel_phiSubset (k q : Nat) [NeZero q] (hq : 2 ≤ q)
    (A : Finset (Fin k → Fin q)) :
    ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (∑ a ∈ A, phiSubset S a) ^ 2 ≤
      (q : Int) ^ k * ((q : Int) - 1) ^ k * (A.card : Int) := by
  classical
  let T : Int := (q : Int) ^ k * ((q : Int) - 1) ^ k
  have hTpos : 0 < T := by
    have hq0 : (0 : Int) < q := by omega
    have hqm0 : (0 : Int) < (q : Int) - 1 := by omega
    exact mul_pos (pow_pos hq0 _) (pow_pos hqm0 _)
  let c : Finset (Fin k) → Int := fun S => ∑ a ∈ A, phiSubset S a
  have hnonneg : 0 ≤ ∑ a : Fin k → Fin q,
      (T * (if a ∈ A then (1 : Int) else 0) -
        ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ a : Fin k → Fin q, (T * (if a ∈ A then (1 : Int) else 0)) ^ 2) =
      T ^ 2 * (A.card : Int) := by
    have hterm : ∀ a : Fin k → Fin q,
        (T * (if a ∈ A then (1 : Int) else 0)) ^ 2 = if a ∈ A then T ^ 2 else 0 := fun a => by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : (∑ a : Fin k → Fin q,
      2 * (T * (if a ∈ A then (1 : Int) else 0)) *
        ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) =
      2 * T * ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by
    calc
      ∑ a : Fin k → Fin q,
          2 * (T * (if a ∈ A then (1 : Int) else 0)) *
            ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a
          = ∑ S : Finset (Fin k), ∑ a : Fin k → Fin q,
              2 * T * ((q : Int) - 1) ^ (k - S.card) * c S *
                ((if a ∈ A then (1 : Int) else 0) * phiSubset S a) := by
              have hstep : (∑ a : Fin k → Fin q,
                  2 * (T * (if a ∈ A then (1 : Int) else 0)) *
                    ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) =
                  ∑ a : Fin k → Fin q, ∑ S : Finset (Fin k),
                    2 * (T * (if a ∈ A then (1 : Int) else 0)) *
                      (((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                exact Finset.mul_sum Finset.univ
                  (fun S => ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a)
                  (2 * (T * (if a ∈ A then (1 : Int) else 0)))
              rw [hstep, Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
      _ = ∑ S : Finset (Fin k), 2 * T * ((q : Int) - 1) ^ (k - S.card) * c S *
            ∑ a : Fin k → Fin q, (if a ∈ A then phiSubset S a else 0) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              have hmul_s := Finset.mul_sum (Finset.univ : Finset (Fin k → Fin q))
                (fun a => if a ∈ A then phiSubset S a else 0)
                (2 * T * ((q : Int) - 1) ^ (k - S.card) * c S)
              rw [hmul_s]
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> ring
      _ = 2 * T * ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
                change 2 * T * ((q : Int) - 1) ^ (k - S.card) * c S * c S = _
                ring
  have h3 : (∑ a : Fin k → Fin q,
      (∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) ^ 2) =
      T * ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by
    have hp1 : (∑ a : Fin k → Fin q,
        (∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) ^ 2) =
        ∑ S₁ : Finset (Fin k), ∑ a : Fin k → Fin q, ∑ S₂ : Finset (Fin k),
          (((q : Int) - 1) ^ (k - S₁.card) * c S₁ * phiSubset S₁ a) *
            (((q : Int) - 1) ^ (k - S₂.card) * c S₂ * phiSubset S₂ a) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hp1]
    calc
      ∑ S₁ : Finset (Fin k), ∑ a : Fin k → Fin q, ∑ S₂ : Finset (Fin k),
          (((q : Int) - 1) ^ (k - S₁.card) * c S₁ * phiSubset S₁ a) *
            (((q : Int) - 1) ^ (k - S₂.card) * c S₂ * phiSubset S₂ a)
          = ∑ S₁ : Finset (Fin k), ∑ S₂ : Finset (Fin k),
              (((q : Int) - 1) ^ (k - S₁.card) * ((q : Int) - 1) ^ (k - S₂.card) * c S₁ * c S₂) *
                ∑ a : Fin k → Fin q, phiSubset S₁ a * phiSubset S₂ a := by
              refine Finset.sum_congr rfl fun S₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S₂ _ => ?_
              have hmul_rhs := Finset.mul_sum (Finset.univ : Finset (Fin k → Fin q))
                (fun a => phiSubset S₁ a * phiSubset S₂ a)
                (((q : Int) - 1) ^ (k - S₁.card) * ((q : Int) - 1) ^ (k - S₂.card) * c S₁ * c S₂)
              rw [hmul_rhs]
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
      _ = ∑ S₁ : Finset (Fin k),
              (((q : Int) - 1) ^ (k - S₁.card) * ((q : Int) - 1) ^ (k - S₁.card) * c S₁ * c S₁) *
                ((q : Int) ^ k * ((q : Int) - 1) ^ S₁.card) := by
              refine Finset.sum_congr rfl fun S₁ _ => ?_
              simp_rw [phiSubset_orthog, mul_ite, mul_zero, eq_comm (a := S₁)]
              rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
      _ = T * ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
              have hpow : ((q : Int) - 1) ^ (k - S.card) * ((q : Int) - 1) ^ S.card =
                  ((q : Int) - 1) ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hle]
              dsimp only [T]
              calc
                (((q : Int) - 1) ^ (k - S.card) * ((q : Int) - 1) ^ (k - S.card) * c S * c S) *
                    ((q : Int) ^ k * ((q : Int) - 1) ^ S.card)
                    = (q : Int) ^ k * (((q : Int) - 1) ^ (k - S.card) * ((q : Int) - 1) ^ S.card) *
                        ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by ring
                _ = (q : Int) ^ k * ((q : Int) - 1) ^ k * ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 := by
                      rw [hpow]
                _ = ((q : Int) ^ k * ((q : Int) - 1) ^ k) * (((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2) := by
                      ring
  have hexp : ∀ a : Fin k → Fin q,
      (T * (if a ∈ A then (1 : Int) else 0) -
        ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) ^ 2 =
      (T * (if a ∈ A then (1 : Int) else 0)) ^ 2 -
        2 * (T * (if a ∈ A then (1 : Int) else 0)) *
          (∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) +
        (∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * c S * phiSubset S a) ^ 2 :=
    fun a => sub_sq _ _
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3] at hnonneg
  have hmul_le : T * ∑ S : Finset (Fin k), ((q : Int) - 1) ^ (k - S.card) * (c S) ^ 2 ≤
      T * (T * (A.card : Int)) := by linarith
  exact le_of_mul_le_mul_left hmul_le hTpos

private theorem prod_sub_const_eq_sum_powerset {k : Nat} (U : Finset (Fin k))
    (c : Int) (h : Fin k → Int) :
    (∏ i ∈ U, (c - h i)) =
      ∑ S ∈ U.powerset, (-1 : Int) ^ S.card * c ^ (U.card - S.card) * ∏ i ∈ S, h i := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
      rw [Finset.prod_insert hx, ih, Finset.powerset_insert]
      have hdisj : Disjoint U.powerset (U.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_powerset] at hS1
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact hx (hS1 (Finset.mem_insert_self x T))
      have hinj_ins : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset,
          insert x S₁ = insert x S₂ → S₁ = S₂ := by
        intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_powerset] at hS₁ hS₂
        have hx1 : x ∉ S₁ := fun hm => hx (hS₁ hm)
        have hx2 : x ∉ S₂ := fun hm => hx (hS₂ hm)
        ext y
        have hy := Finset.ext_iff.mp heq y
        simp only [Finset.mem_insert] at hy
        constructor
        · intro hys
          have hne : y ≠ x := fun hxy => hx1 (hxy ▸ hys)
          exact (hy.mp (Or.inr hys)).resolve_left hne
        · intro hys
          have hne : y ≠ x := fun hxy => hx2 (hxy ▸ hys)
          exact (hy.mpr (Or.inr hys)).resolve_left hne
      rw [Finset.sum_union hdisj, Finset.sum_image hinj_ins]
      have hcard_ins : (insert x U).card = U.card + 1 := Finset.card_insert_of_notMem hx
      have hleft : c * ∑ S ∈ U.powerset, (-1 : Int) ^ S.card * c ^ (U.card - S.card) * ∏ i ∈ S, h i =
          ∑ S ∈ U.powerset, (-1 : Int) ^ S.card * c ^ ((insert x U).card - S.card) * ∏ i ∈ S, h i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcard_ins, show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ]
        ring
      have hright : (-(h x)) * ∑ S ∈ U.powerset, (-1 : Int) ^ S.card * c ^ (U.card - S.card) * ∏ i ∈ S, h i =
          ∑ S ∈ U.powerset, (-1 : Int) ^ (insert x S).card * c ^ ((insert x U).card - (insert x S).card) *
            ∏ i ∈ insert x S, h i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun hm => hx (Finset.mem_powerset.mp hS hm)
        rw [hcard_ins, Finset.card_insert_of_notMem hxS, Finset.prod_insert hxS,
          show U.card + 1 - (S.card + 1) = U.card - S.card by omega, pow_succ]
        ring
      rw [← hleft, ← hright]; ring

/-- Every `1`-monochromatic rectangle of `disjZeroFn` in `[q]^k × [q]^k` (`q ≥ 2, k ≥ 1`) satisfies
`(q - 1)^2 * A.card * B.card ≤ q ^ (2 * k)`. -/
theorem ms21_disjOneRect_card_mul_le (k q : Nat) [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    (A B : Finset (Fin k → Fin q))
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ∃ i : Fin k, a i = 0 ∧ b i = 0) :
    (q - 1) ^ 2 * (A.card * B.card) ≤ q ^ (2 * k) := by
  classical
  by_cases hzero : A.card = 0 ∨ B.card = 0
  · rcases hzero with hA | hB
    · simp [hA]
    · simp [hB]
  push Not at hzero
  obtain ⟨hApos, hBpos⟩ := hzero
  let qm : Int := (q : Int) - 1
  have hqm_pos : 0 < qm := by dsimp [qm]; omega
  have hW_zero : ∀ a ∈ A, ∀ b ∈ B,
      (∏ i : Fin k, (qm ^ 2 - chiChar q (a i) * chiChar q (b i))) = 0 := by
    intro a ha b hb
    obtain ⟨i, hai, hbi⟩ := hdisj a ha b hb
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [chiChar, hai, hbi, qm, sq]
  have hsum_W : (∑ a ∈ A, ∑ b ∈ B,
      ∏ i : Fin k, (qm ^ 2 - chiChar q (a i) * chiChar q (b i))) = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => hW_zero a ha b hb
  have hexp : ∀ a b : Fin k → Fin q,
      (∏ i : Fin k, (qm ^ 2 - chiChar q (a i) * chiChar q (b i))) =
        ∑ S : Finset (Fin k),
          (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b := by
    intro a b
    rw [prod_sub_const_eq_sum_powerset Finset.univ (qm ^ 2) (fun i => chiChar q (a i) * chiChar q (b i))]
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcard : (Finset.univ : Finset (Fin k)).card = k := Fintype.card_fin k
    rw [hcard, ← pow_mul, show 2 * (k - S.card) = (k - S.card) * 2 by ring]
    dsimp only [phiSubset]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp] at hsum_W
  have hswap : (∑ a ∈ A, ∑ b ∈ B, ∑ S : Finset (Fin k),
      (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b) =
      ∑ S : Finset (Fin k), (-1 : Int) ^ S.card *
        (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a) *
        (qm ^ (k - S.card) * ∑ b ∈ B, phiSubset S b) := by
    calc
      ∑ a ∈ A, ∑ b ∈ B, ∑ S : Finset (Fin k),
          (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b
          = ∑ a ∈ A, ∑ S : Finset (Fin k), ∑ b ∈ B,
              (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin k), ∑ a ∈ A, ∑ b ∈ B,
              (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b :=
              Finset.sum_comm
      _ = _ := by
              refine Finset.sum_congr rfl fun S _ => ?_
              have hre : ∀ a ∈ A, ∀ b ∈ B,
                  (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b =
                  ((-1 : Int) ^ S.card * qm ^ (k - S.card) * phiSubset S a) *
                    (qm ^ (k - S.card) * phiSubset S b) := fun a _ b _ => by
                rw [show 2 * (k - S.card) = (k - S.card) + (k - S.card) by omega, pow_add]
                ring
              calc
                ∑ a ∈ A, ∑ b ∈ B,
                    (-1 : Int) ^ S.card * qm ^ (2 * (k - S.card)) * phiSubset S a * phiSubset S b
                    = ∑ a ∈ A, ∑ b ∈ B,
                        ((-1 : Int) ^ S.card * qm ^ (k - S.card) * phiSubset S a) *
                          (qm ^ (k - S.card) * phiSubset S b) :=
                        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hre a ha b hb
                _ = ∑ a ∈ A, ((-1 : Int) ^ S.card * qm ^ (k - S.card) * phiSubset S a) *
                        ∑ b ∈ B, qm ^ (k - S.card) * phiSubset S b := by
                        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
                _ = (∑ a ∈ A, (-1 : Int) ^ S.card * qm ^ (k - S.card) * phiSubset S a) *
                        ∑ b ∈ B, qm ^ (k - S.card) * phiSubset S b :=
                        (Finset.sum_mul _ _ _).symm
                _ = _ := by
                        rw [← Finset.mul_sum, ← Finset.mul_sum]
                        ring
  rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))] at hsum_W
  have h0_term : (-1 : Int) ^ (∅ : Finset (Fin k)).card *
      (qm ^ (k - (∅ : Finset (Fin k)).card) * ∑ a ∈ A, phiSubset ∅ a) *
      (qm ^ (k - (∅ : Finset (Fin k)).card) * ∑ b ∈ B, phiSubset ∅ b) =
      qm ^ (2 * k) * (A.card : Int) * (B.card : Int) := by
    simp [phiSubset_empty, pow_add, show 2 * k = k + k by omega]; ring
  rw [h0_term] at hsum_W
  have hmain_eq : qm ^ (2 * k) * (A.card : Int) * (B.card : Int) =
      -(∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        (-1 : Int) ^ S.card * (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a) *
          (qm ^ (k - S.card) * ∑ b ∈ B, phiSubset S b)) := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (∅ : Finset (Fin k)))
    (fun S => (-1 : Int) ^ S.card * (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a))
    (fun S => qm ^ (k - S.card) * ∑ b ∈ B, phiSubset S b)
  have hsq_lhs : (qm ^ (2 * k) * (A.card : Int) * (B.card : Int)) ^ 2 =
      (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        ((-1 : Int) ^ S.card * (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a)) *
          (qm ^ (k - S.card) * ∑ b ∈ B, phiSubset S b)) ^ 2 := by
    rw [← neg_sq]
    congr 1
    linarith [hmain_eq]
  have hbd_fn : ∀ (C : Finset (Fin k → Fin q)),
      (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        (qm ^ (k - S.card) * ∑ x ∈ C, phiSubset S x) ^ 2) ≤
      (q : Int) ^ k * qm ^ (2 * k - 1) * (C.card : Int) := by
    intro C
    have hstep1 : (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        (qm ^ (k - S.card) * ∑ x ∈ C, phiSubset S x) ^ 2) ≤
        qm ^ (k - 1) * ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hpow_le : qm ^ (k - S.card) ≤ qm ^ (k - 1) :=
        pow_le_pow_right₀ hqm_pos (Nat.sub_le_sub_left hcard_pos k)
      have hterm_le : qm ^ (k - S.card) * (qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2) ≤
          qm ^ (k - 1) * (qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (pow_nonneg (le_of_lt hqm_pos) _) (sq_nonneg _))
      calc
        (qm ^ (k - S.card) * ∑ x ∈ C, phiSubset S x) ^ 2
            = qm ^ (k - S.card) * (qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2) := by ring
        _ ≤ _ := hterm_le
    have hsub_all : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2 ≤
        ∑ S : Finset (Fin k), qm ^ (k - S.card) * (∑ x ∈ C, phiSubset S x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun S _ _ => mul_nonneg (pow_nonneg (le_of_lt hqm_pos) _) (sq_nonneg _))
    have hbes := bessel_phiSubset k q hq C
    have hfinal : qm ^ (k - 1) * ((q : Int) ^ k * qm ^ k * (C.card : Int)) =
        (q : Int) ^ k * qm ^ (2 * k - 1) * (C.card : Int) := by
      rw [show (q : Int) ^ k * qm ^ k * (C.card : Int) = (q : Int) ^ k * (C.card : Int) * qm ^ k by ring]
      calc
        qm ^ (k - 1) * ((q : Int) ^ k * (C.card : Int) * qm ^ k)
            = (q : Int) ^ k * (C.card : Int) * (qm ^ (k - 1) * qm ^ k) := by ring
        _ = (q : Int) ^ k * (C.card : Int) * qm ^ ((k - 1) + k) := by rw [← pow_add]
        _ = (q : Int) ^ k * qm ^ (2 * k - 1) * (C.card : Int) := by
              rw [show (k - 1) + k = 2 * k - 1 by omega]; ring
    exact le_trans (le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hsub_all hbes)
      (pow_nonneg (le_of_lt hqm_pos) _))) (le_of_eq hfinal)
  have hA_sq : (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
      ((-1 : Int) ^ S.card * (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a)) ^ 2) =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        (qm ^ (k - S.card) * ∑ a ∈ A, phiSubset S a) ^ 2 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hneg1 : ((-1 : Int) ^ S.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hneg1, one_mul]
  have hcomb : (qm ^ (2 * k) * (A.card : Int) * (B.card : Int)) ^ 2 ≤
      ((q : Int) ^ k * qm ^ (2 * k - 1) * (A.card : Int)) *
        ((q : Int) ^ k * qm ^ (2 * k - 1) * (B.card : Int)) := by
    rw [hsq_lhs]
    refine le_trans hcs ?_
    rw [hA_sq]
    exact mul_le_mul (hbd_fn A) (hbd_fn B)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg (by omega) _) (pow_nonneg (le_of_lt hqm_pos) _)) (by omega))
  have hscale_pos : 0 < qm ^ (4 * k - 2) * (A.card : Int) * (B.card : Int) := by
    exact mul_pos (mul_pos (pow_pos hqm_pos _)
      (by exact_mod_cast Nat.pos_of_ne_zero hApos))
      (by exact_mod_cast Nat.pos_of_ne_zero hBpos)
  have hl_eq : (qm ^ (2 * k) * (A.card : Int) * (B.card : Int)) ^ 2 =
      (qm ^ (4 * k - 2) * (A.card : Int) * (B.card : Int)) *
        (qm ^ 2 * ((A.card : Int) * (B.card : Int))) := by
    have hpe : qm ^ (4 * k - 2) * qm ^ 2 = qm ^ (4 * k) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc
      (qm ^ (2 * k) * (A.card : Int) * (B.card : Int)) ^ 2
          = qm ^ (4 * k) * ((A.card : Int) * (B.card : Int)) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = (qm ^ (4 * k - 2) * qm ^ 2) * ((A.card : Int) * (B.card : Int)) ^ 2 := by rw [hpe]
      _ = (qm ^ (4 * k - 2) * (A.card : Int) * (B.card : Int)) *
            (qm ^ 2 * ((A.card : Int) * (B.card : Int))) := by ring
  have hr_eq : ((q : Int) ^ k * qm ^ (2 * k - 1) * (A.card : Int)) *
      ((q : Int) ^ k * qm ^ (2 * k - 1) * (B.card : Int)) =
      (qm ^ (4 * k - 2) * (A.card : Int) * (B.card : Int)) * (q : Int) ^ (2 * k) := by
    have hpe : qm ^ (2 * k - 1) * qm ^ (2 * k - 1) = qm ^ (4 * k - 2) := by
      rw [← pow_add, show (2 * k - 1) + (2 * k - 1) = 4 * k - 2 by omega]
    have hq2 : (q : Int) ^ k * (q : Int) ^ k = (q : Int) ^ (2 * k) := by
      rw [← pow_add, show k + k = 2 * k by omega]
    calc
      ((q : Int) ^ k * qm ^ (2 * k - 1) * (A.card : Int)) *
          ((q : Int) ^ k * qm ^ (2 * k - 1) * (B.card : Int))
          = (qm ^ (2 * k - 1) * qm ^ (2 * k - 1)) * (A.card : Int) * (B.card : Int) *
              ((q : Int) ^ k * (q : Int) ^ k) := by ring
      _ = (qm ^ (4 * k - 2) * (A.card : Int) * (B.card : Int)) * (q : Int) ^ (2 * k) := by
            rw [hpe, hq2]
  rw [hl_eq, hr_eq] at hcomb
  have hcancelled := le_of_mul_le_mul_left hcomb hscale_pos
  have hnat : ((q - 1 : Nat) : Int) = qm := by dsimp [qm]; omega
  rw [← hnat] at hcancelled
  exact_mod_cast hcancelled

private theorem nat_pow_le_of_mul_le {a b c d m : Nat}
    (_h1 : a * c ^ m ≤ b * d ^ m) : (a : Nat) ≤ b → True := fun _ => trivial

/-- **`NC-26` (Refutation of Linear-in-`s` Density Claim on `disjZeroRDL 3072 256`):**
On `X = Y = (Fin 3072 → Fin 256)`, `disjZeroRDL 3072 256` has length `s = 3073` and computes
`disjZeroFn`, yet NO monochromatic rectangle `A × B ⊆ X × Y` can have size exceeding
`|X| |Y| / 59604` (refuting both `|A| |B| ≥ |X| |Y| / s` and `|A| |B| ≥ (100 / 3343424) |X| |Y|`),
whereas `[MS21-E1]` (`s^2 * |A| |B| ≥ |X| |Y|`) holds cleanly. -/
theorem ms21_e1_printed_thm7_refutation :
    let X : Finset (Fin 3072 → Fin 256) := Finset.univ
    let rdl := disjZeroRDL 3072 256
    rdl.length = 3073 ∧
    (∀ a b : Fin 3072 → Fin 256, rdl.eval a b = disjZeroFn a b) ∧
    (∀ (A B : Finset (Fin 3072 → Fin 256)) (c : Bool),
      (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) →
      59604 * (A.card * B.card) < X.card * X.card ∧
      ¬ (X.card * X.card ≤ rdl.length * (A.card * B.card)) ∧
      ¬ (100 * (X.card * X.card) ≤ 3343424 * (A.card * B.card))) ∧
    (∃ (A B : Finset (Fin 3072 → Fin 256)) (c : Bool),
      (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) ∧
      X.card * X.card ≤ rdl.length ^ 2 * (A.card * B.card)) := by
  dsimp only
  have hlen : (disjZeroRDL 3072 256).length = 3073 := disjZeroRDL_length 3072 256
  have hev : ∀ a b, (disjZeroRDL 3072 256).eval a b = disjZeroFn a b := disjZeroRDL_eval 3072 256
  have hpow_add_eq : ∀ (a m₁ m₂ m₃ : Nat), m₁ + m₂ = m₃ → a ^ m₁ * a ^ m₂ = a ^ m₃ :=
    fun a m₁ m₂ m₃ h => h ▸ (Nat.pow_add a m₁ m₂).symm
  have hpow_mul_eq : ∀ (a m₁ m₂ m₃ : Nat), m₁ * m₂ = m₃ → (a ^ m₁) ^ m₂ = a ^ m₃ :=
    fun a m₁ m₂ m₃ h => h ▸ (Nat.pow_mul a m₁ m₂).symm
  have nat_pow_pos_ex : ∀ {a : Nat} (k : Nat), 0 < a → 0 < a ^ k := by
    intro a k ha
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha
  have hXcard : (Finset.univ : Finset (Fin 3072 → Fin 256)).card = 256 ^ 3072 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hXX : (Finset.univ : Finset (Fin 3072 → Fin 256)).card *
      (Finset.univ : Finset (Fin 3072 → Fin 256)).card = 256 ^ 6144 := by
    rw [hXcard]
    exact hpow_add_eq 256 3072 3072 6144 rfl
  have hstep1 : 1133 * 255 ^ 32 ≤ 1000 * 256 ^ 32 := by decide
  have hstep2 : 5 * 1000 ^ 8 ≤ 2 * 1133 ^ 8 := by decide
  have hstep3 : 59604 * 2 ^ 12 < 5 ^ 12 := by decide
  have h256 : 59604 * 255 ^ 3072 < 256 ^ 3072 := by
    have h8 : 1133 ^ 8 * (255 ^ 32) ^ 8 ≤ 1000 ^ 8 * (256 ^ 32) ^ 8 := by
      have hm := Nat.pow_le_pow_left hstep1 8
      rw [Nat.mul_pow, Nat.mul_pow] at hm
      exact hm
    have h8' : 1133 ^ 8 * 255 ^ 256 ≤ 1000 ^ 8 * 256 ^ 256 := by
      have ha := hpow_mul_eq 255 32 8 256 rfl
      have hb := hpow_mul_eq 256 32 8 256 rfl
      rw [ha, hb] at h8
      exact h8
    have h256a : 5 * 255 ^ 256 ≤ 2 * 256 ^ 256 := by
      have ha : 5 * (1133 ^ 8 * 255 ^ 256) ≤ 5 * (1000 ^ 8 * 256 ^ 256) :=
        Nat.mul_le_mul_left 5 h8'
      have hb : 5 * 1000 ^ 8 * 256 ^ 256 ≤ 2 * 1133 ^ 8 * 256 ^ 256 :=
        Nat.mul_le_mul_right _ hstep2
      have hc : 1133 ^ 8 * (5 * 255 ^ 256) ≤ 1133 ^ 8 * (2 * 256 ^ 256) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hc (by decide : 0 < 1133 ^ 8)
    have h12 : 5 ^ 12 * (255 ^ 256) ^ 12 ≤ 2 ^ 12 * (256 ^ 256) ^ 12 := by
      have hm := Nat.pow_le_pow_left h256a 12
      rw [Nat.mul_pow, Nat.mul_pow] at hm
      exact hm
    have h12' : 5 ^ 12 * 255 ^ 3072 ≤ 2 ^ 12 * 256 ^ 3072 := by
      have ha := hpow_mul_eq 255 256 12 3072 rfl
      have hb := hpow_mul_eq 256 256 12 3072 rfl
      rw [ha, hb] at h12
      exact h12
    have hlt : 2 ^ 12 * (59604 * 255 ^ 3072) < 2 ^ 12 * 256 ^ 3072 := by
      have h255_pos : 0 < 255 ^ 3072 := nat_pow_pos_ex 3072 (Nat.succ_pos 254)
      calc
        2 ^ 12 * (59604 * 255 ^ 3072) = (59604 * 2 ^ 12) * 255 ^ 3072 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 12) 59604]
        _ < 5 ^ 12 * 255 ^ 3072 := Nat.mul_lt_mul_of_pos_right hstep3 h255_pos
        _ ≤ 2 ^ 12 * 256 ^ 3072 := h12'
    exact Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨hlen, hev, ?_, ?_⟩
  · intro A B c hmono
    have hstrict : 59604 * (A.card * B.card) < 256 ^ 6144 := by
      cases c
      · have h0 : ∀ a ∈ A, ∀ b ∈ B, ∀ i : Fin 3072, ¬ (a i = 0 ∧ b i = 0) := by
          intro a ha b hb i ⟨hai, hbi⟩
          have hfalse := hmono a ha b hb
          rw [hev, disjZeroFn, decide_eq_false_iff_not] at hfalse
          exact hfalse ⟨i, hai, hbi⟩
        have hle := rectDisjZero_card_mul_le 256 3072 A B h0
        have h256_pos : 0 < 256 ^ 3072 := nat_pow_pos_ex 3072 (Nat.succ_pos 255)
        have hrect_step : ∀ (c x a b k : Nat), x ≤ (a * (a - 1)) ^ k →
            a - 1 = b → c * x ≤ (c * b ^ k) * a ^ k := by
          intro c x a b k hx hsub
          subst hsub
          calc
            c * x ≤ c * (a * (a - 1)) ^ k := Nat.mul_le_mul_left c hx
            _ = (c * (a - 1) ^ k) * a ^ k := by
              rw [Nat.mul_pow, Nat.mul_comm (a ^ k) ((a - 1) ^ k), ← Nat.mul_assoc]
        calc
          59604 * (A.card * B.card) ≤ (59604 * 255 ^ 3072) * 256 ^ 3072 :=
            hrect_step 59604 (A.card * B.card) 256 255 3072 hle rfl
          _ < 256 ^ 3072 * 256 ^ 3072 := Nat.mul_lt_mul_of_pos_right h256 h256_pos
          _ = 256 ^ 6144 := hpow_add_eq 256 3072 3072 6144 rfl
      · have h1 : ∀ a ∈ A, ∀ b ∈ B, ∃ i : Fin 3072, a i = 0 ∧ b i = 0 := by
          intro a ha b hb
          have htrue := hmono a ha b hb
          rw [hev, disjZeroFn, decide_eq_true_eq] at htrue
          exact htrue
        have hle := ms21_disjOneRect_card_mul_le 3072 256 (by omega) (by omega) A B h1
        have hdone_step : ∀ (x a b : Nat),
            (256 - 1) ^ 2 * x ≤ a ^ b → b = 6144 → 65025 * x ≤ a ^ 6144 := by
          intro x a b hx hb
          subst hb
          rwa [show (256 - 1 : Nat) ^ 2 = 65025 by decide] at hx
        have hle' : 65025 * (A.card * B.card) ≤ 256 ^ 6144 :=
          hdone_step (A.card * B.card) 256 (2 * 3072) hle rfl
        have hpos : 0 < A.card * B.card ∨ A.card * B.card = 0 := by omega
        rcases hpos with hp | hz
        · calc
            59604 * (A.card * B.card) < 65025 * (A.card * B.card) :=
              Nat.mul_lt_mul_of_pos_right (by decide) hp
            _ ≤ 256 ^ 6144 := hle'
        · rw [hz, Nat.mul_zero]
          exact nat_pow_pos_ex 6144 (Nat.succ_pos 255)
    rw [hXX]
    refine ⟨hstrict, ?_, ?_⟩
    · intro hbad
      rw [hlen] at hbad
      omega
    · intro hbad
      omega
  · obtain ⟨A, B, c, _, _, hmono, hsz⟩ :=
      rectDecisionList_large_monochromatic_rect (disjZeroRDL 3072 256) Finset.univ Finset.univ
    exact ⟨A, B, c, hmono, hsz⟩

/-! ## Section 2: Lindsey's Lemma (`Lem 8`) & Inner-Product Rectangle Bound (`Prop 6`) -/

/-- Inner product modulo `2` (`IP_m(a, b) = ⨁_{i : Fin m} (a i ∧ b i)`). -/
def ipBool {m : Nat} (a b : Fin m → Bool) : Bool :=
  xorFinset Finset.univ (fun i => a i && b i)

private theorem sgn_and_xor_eq_ite (a b z : Bool) :
    sgn (a && z) * sgn (b && z) = if (a != b) then sgn z else 1 := by
  cases a <;> cases b <;> cases z <;> rfl

/-- Exact Hadamard orthogonality for `sgn (ipBool y z)` over `z : Fin m → Bool`. -/
theorem ipBool_hadamard_orthog (m : Nat) (y₁ y₂ : Fin m → Bool) :
    (∑ z : Fin m → Bool, sgn (ipBool y₁ z) * sgn (ipBool y₂ z)) =
      if y₁ = y₂ then (2 ^ m : Int) else 0 := by
  have hprod : ∀ z : Fin m → Bool,
      sgn (ipBool y₁ z) * sgn (ipBool y₂ z) =
        ∏ i : Fin m, if (y₁ i != y₂ i) then sgn (z i) else 1 := by
    intro z
    dsimp only [ipBool]
    rw [sgn_xorFinset, sgn_xorFinset, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => sgn_and_xor_eq_ite (y₁ i) (y₂ i) (z i)
  simp_rw [hprod, sum_prod_sgn_bool_vec]
  have hiff : (∀ i : Fin m, (y₁ i != y₂ i) = false) ↔ y₁ = y₂ := by
    constructor
    · intro h; funext i; exact beq_iff_eq.mp (by simpa using h i)
    · intro h i; subst h; simp
  by_cases heq : y₁ = y₂
  · have hforall : ∀ i : Fin m, (y₁ i != y₂ i) = false := hiff.mpr heq
    rw [ite_eq_left_iff.mpr (fun hn => absurd hforall hn),
      ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
  · have hnf : ¬ ∀ i : Fin m, (y₁ i != y₂ i) = false := fun h => heq (hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnf),
      ite_eq_right_iff.mpr (fun h => absurd h heq)]

/-- **Weighted Lindsey's Lemma (`Lem 8` generalized):** for arbitrary integer weights
`f, g : (Fin m → Bool) → Int`, the squared correlation of `sgn (ipBool y z)` is bounded by
`(2 ^ m : Int) * (∑ y, f y ^ 2) * (∑ z, g z ^ 2)`. -/
theorem lindsey_lemma_weighted (m : Nat) (f g : (Fin m → Bool) → Int) :
    (∑ y : Fin m → Bool, ∑ z : Fin m → Bool, f y * g z * sgn (ipBool y z)) ^ 2 ≤
      (2 ^ m : Int) * (∑ y : Fin m → Bool, f y ^ 2) * (∑ z : Fin m → Bool, g z ^ 2) := by
  have hrewrite : (∑ y : Fin m → Bool, ∑ z : Fin m → Bool, f y * g z * sgn (ipBool y z)) =
      ∑ z : Fin m → Bool, g z * (∑ y : Fin m → Bool, f y * sgn (ipBool y z)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrewrite]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
    g (fun z => ∑ y : Fin m → Bool, f y * sgn (ipBool y z))
  have hparseval : (∑ z : Fin m → Bool, (∑ y : Fin m → Bool, f y * sgn (ipBool y z)) ^ 2) =
      (2 ^ m : Int) * ∑ y : Fin m → Bool, f y ^ 2 := by
    have hp1 : (∑ z : Fin m → Bool, (∑ y : Fin m → Bool, f y * sgn (ipBool y z)) ^ 2) =
        ∑ y₁ : Fin m → Bool, ∑ z : Fin m → Bool, ∑ y₂ : Fin m → Bool,
          (f y₁ * sgn (ipBool y₁ z)) * (f y₂ * sgn (ipBool y₂ z)) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hp1]
    calc
      ∑ y₁ : Fin m → Bool, ∑ z : Fin m → Bool, ∑ y₂ : Fin m → Bool,
          (f y₁ * sgn (ipBool y₁ z)) * (f y₂ * sgn (ipBool y₂ z))
          = ∑ y₁ : Fin m → Bool, ∑ y₂ : Fin m → Bool,
              (f y₁ * f y₂) * ∑ z : Fin m → Bool, sgn (ipBool y₁ z) * sgn (ipBool y₂ z) := by
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y₁ : Fin m → Bool, ∑ y₂ : Fin m → Bool,
            (f y₁ * f y₂) * (if y₁ = y₂ then (2 ^ m : Int) else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [ipBool_hadamard_orthog]
      _ = (2 ^ m : Int) * ∑ y : Fin m → Bool, f y ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            simp_rw [mul_ite, mul_zero, eq_comm (a := y₁)]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
  rw [hparseval] at hcs
  calc
    (∑ z : Fin m → Bool, g z * ∑ y : Fin m → Bool, f y * sgn (ipBool y z)) ^ 2
        ≤ (∑ z : Fin m → Bool, g z ^ 2) * ((2 ^ m : Int) * ∑ y : Fin m → Bool, f y ^ 2) := hcs
    _ = (2 ^ m : Int) * (∑ y : Fin m → Bool, f y ^ 2) * (∑ z : Fin m → Bool, g z ^ 2) := by ring

/-- **Lemma 8 (Lindsey's Lemma, Mengel–Slivovsky *SAT* 2021):** for any two sets
`A, B ⊆ Fin m → Bool`, `(∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)) ^ 2 ≤ (2 ^ m : Int) * A.card * B.card`. -/
theorem lindsey_lemma (m : Nat) (A B : Finset (Fin m → Bool)) :
    (∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)) ^ 2 ≤
      (2 ^ m : Int) * (A.card : Int) * (B.card : Int) := by
  let f : (Fin m → Bool) → Int := fun a => if a ∈ A then 1 else 0
  let g : (Fin m → Bool) → Int := fun b => if b ∈ B then 1 else 0
  have h := lindsey_lemma_weighted m f g
  have hlhs : (∑ a : Fin m → Bool, ∑ b : Fin m → Bool, f a * g b * sgn (ipBool a b)) =
      ∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b) := by
    have hinner : ∀ a : Fin m → Bool,
        (∑ b : Fin m → Bool, f a * g b * sgn (ipBool a b)) =
          if a ∈ A then ∑ b ∈ B, sgn (ipBool a b) else 0 := by
      intro a
      by_cases ha : a ∈ A
      · simp only [ha, ↓reduceIte, f, g]
        have ht : ∀ b : Fin m → Bool,
            1 * (if b ∈ B then (1 : Int) else 0) * sgn (ipBool a b) =
              if b ∈ B then sgn (ipBool a b) else 0 := fun b => by
          split_ifs <;> ring
        simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter]
      · simp [f, ha]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  have hf2 : (∑ a : Fin m → Bool, f a ^ 2) = (A.card : Int) := by
    have ht : ∀ a : Fin m → Bool, f a ^ 2 = if a ∈ A then (1 : Int) else 0 := fun a => by
      dsimp only [f]; split_ifs <;> ring
    simp [ht]
  have hg2 : (∑ b : Fin m → Bool, g b ^ 2) = (B.card : Int) := by
    have ht : ∀ b : Fin m → Bool, g b ^ 2 = if b ∈ B then (1 : Int) else 0 := fun b => by
      dsimp only [g]; split_ifs <;> ring
    simp [ht]
  rw [hlhs, hf2, hg2] at h
  exact h

/-- Any monochromatic rectangle `A × B` for a shifted inner product
`(a, b) ↦ ipBool a b ^^ h₁ a ^^ h₂ b` has size `A.card * B.card ≤ 2 ^ m`. -/
theorem shiftedIPBool_mono_rect_le (m : Nat) (h₁ h₂ : (Fin m → Bool) → Bool)
    (A B : Finset (Fin m → Bool)) (c : Bool)
    (hmono : ∀ a ∈ A, ∀ b ∈ B, (ipBool a b ^^ h₁ a ^^ h₂ b) = c) :
    A.card * B.card ≤ 2 ^ m := by
  by_cases hzero : A.card = 0 ∨ B.card = 0
  · rcases hzero with hA | hB
    · simp [hA]
    · simp [hB]
  push Not at hzero
  obtain ⟨hApos, hBpos⟩ := hzero
  let f : (Fin m → Bool) → Int := fun a => if a ∈ A then sgn (h₁ a) else 0
  let g : (Fin m → Bool) → Int := fun b => if b ∈ B then sgn (h₂ b) else 0
  have h := lindsey_lemma_weighted m f g
  have hlhs : (∑ a : Fin m → Bool, ∑ b : Fin m → Bool, f a * g b * sgn (ipBool a b)) =
      sgn c * (A.card : Int) * (B.card : Int) := by
    have hinner : ∀ a : Fin m → Bool,
        (∑ b : Fin m → Bool, f a * g b * sgn (ipBool a b)) =
          if a ∈ A then sgn c * (B.card : Int) else 0 := by
      intro a
      by_cases ha : a ∈ A
      · simp only [ha, ↓reduceIte, f, g]
        have ht : ∀ b : Fin m → Bool,
            sgn (h₁ a) * (if b ∈ B then sgn (h₂ b) else 0) * sgn (ipBool a b) =
              if b ∈ B then sgn c else 0 := by
          intro b
          by_cases hb : b ∈ B
          · simp only [hb, ↓reduceIte]
            have hxor := hmono a ha b hb
            rw [← hxor, sgn_xor, sgn_xor]
            ring
          · simp [hb]
        simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter]
        simp [Finset.sum_const, mul_comm]
      · simp [f, ha]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hf2 : (∑ a : Fin m → Bool, f a ^ 2) = (A.card : Int) := by
    have ht : ∀ a : Fin m → Bool, f a ^ 2 = if a ∈ A then (1 : Int) else 0 := fun a => by
      dsimp only [f]
      split_ifs
      · cases h₁ a <;> rfl
      · rfl
    simp [ht]
  have hg2 : (∑ b : Fin m → Bool, g b ^ 2) = (B.card : Int) := by
    have ht : ∀ b : Fin m → Bool, g b ^ 2 = if b ∈ B then (1 : Int) else 0 := fun b => by
      dsimp only [g]
      split_ifs
      · cases h₂ b <;> rfl
      · rfl
    simp [ht]
  have hsc : (sgn c) ^ 2 = 1 := by cases c <;> rfl
  rw [hlhs, hf2, hg2, show (sgn c * (A.card : Int) * (B.card : Int)) ^ 2 =
    (sgn c) ^ 2 * ((A.card : Int) * (B.card : Int)) ^ 2 by ring, hsc, one_mul] at h
  have hpos : (0 : Int) < (A.card : Int) * (B.card : Int) := by positivity
  have hdiv : (A.card : Int) * (B.card : Int) ≤ (2 ^ m : Int) := by
    nlinarith
  exact_mod_cast hdiv

/-- **Proposition 6 (Inner-Product Rectangle Decision-List Lower Bound, Mengel–Slivovsky *SAT* 2021):**
Every `RectDecisionList` computing `ipBool` (or `ipBool a b ^^ h₁ a ^^ h₂ b`) over
`(Fin m → Bool) × (Fin m → Bool)` has length `s` satisfying `2 ^ m ≤ s ^ 2`. -/
theorem ip_rectDecisionList_length_lb (m : Nat) (h₁ h₂ : (Fin m → Bool) → Bool)
    (rdl : RectDecisionList (Fin m → Bool) (Fin m → Bool))
    (hcomp : ∀ a b : Fin m → Bool, rdl.eval a b = (ipBool a b ^^ h₁ a ^^ h₂ b)) :
    2 ^ m ≤ rdl.length ^ 2 := by
  obtain ⟨A, B, c, _, _, hmono, hsz⟩ :=
    rectDecisionList_large_monochromatic_rect rdl Finset.univ Finset.univ
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [hcard] at hsz
  have hmono' : ∀ a ∈ A, ∀ b ∈ B, (ipBool a b ^^ h₁ a ^^ h₂ b) = c := fun a ha b hb => by
    rw [← hcomp a b, hmono a ha b hb]
  have hbd := shiftedIPBool_mono_rect_le m h₁ h₂ A B c hmono'
  have hle : 2 ^ m * 2 ^ m ≤ rdl.length ^ 2 * 2 ^ m :=
    Nat.le_trans hsz (Nat.mul_le_mul_left _ hbd)
  exact Nat.le_of_mul_le_mul_right hle (by positivity)

/-! ## Section 3: Expander Cut Induced Matchings `[MS21-E2]` & `NC-27`–`NC-29` -/

/-- Bipartite induced matching between disjoint vertex sets `X₁` and `X₂` in `G`: edge list
`M` with `u_i ∈ X₁`, `v_i ∈ X₂`, pairwise distinct endpoints, `G.adj u_i v_i = true`, and no
cross-edges `G.adj u_i v_j = false` for distinct entries in `M`. -/
def BipartiteInducedMatching {n : Nat} (G : SimpleGraphSpec n)
    (X₁ X₂ : Finset (Fin n)) (M : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ M, p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ G.adj p.1 p.2 = true) ∧
  (M.map Prod.fst).Nodup ∧
  (M.map Prod.snd).Nodup ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → G.adj p.1 q.2 = false)

private theorem flatMap_length_le_mul {α β : Type} (xs : List α) (f : α → List β) (d : Nat)
    (hd : ∀ x ∈ xs, (f x).length ≤ d) : (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hd x List.mem_cons_self
      have h2 := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
      omega

/-- **`[MS21-E2]` (Greedy Bipartite Induced Matching Extraction):**
Given a graph `G : SimpleGraphSpec n` of maximum degree `Δ` and any set of cut edges
`E ⊆ X₁ × X₂`, greedy conflict-deletion produces a `BipartiteInducedMatching G X₁ X₂ M`
with `E.card ≤ 2 * Δ ^ 2 * M.length` (and every `p ∈ M` drawn from `E`). -/
theorem greedyInducedMatching_of_cutEdges {n Δ : Nat} (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) (X₁ X₂ : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ G.adj p.1 p.2 = true) :
    ∃ M : List (Fin n × Fin n),
      BipartiteInducedMatching G X₁ X₂ M ∧ (∀ p ∈ M, p ∈ E) ∧ E.card ≤ 2 * Δ ^ 2 * M.length := by
  classical
  suffices hstrong : ∀ (k : Nat) (E0 : Finset (Fin n × Fin n)),
      E0.card ≤ k → (∀ p ∈ E0, p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ G.adj p.1 p.2 = true) →
      ∃ M : List (Fin n × Fin n),
        BipartiteInducedMatching G X₁ X₂ M ∧ (∀ p ∈ M, p ∈ E0) ∧ E0.card ≤ 2 * Δ ^ 2 * M.length by
    exact hstrong E.card E (Nat.le_refl _) hE
  intro k
  induction k with
  | zero =>
      intro E0 hle _
      have h0 : E0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
      subst h0
      refine ⟨[], ⟨fun _ h => False.elim (by cases h), List.nodup_nil, List.nodup_nil,
        fun _ h => False.elim (by cases h)⟩, fun _ h => False.elim (by cases h), by simp⟩
  | succ k ih =>
      intro E0 hle hE0
      rcases E0.eq_empty_or_nonempty with rfl | hne
      · refine ⟨[], ⟨fun _ h => False.elim (by cases h), List.nodup_nil, List.nodup_nil,
          fun _ h => False.elim (by cases h)⟩, fun _ h => False.elim (by cases h), by simp⟩
      · obtain ⟨e, he⟩ := hne
        let conflicts (p q : Fin n × Fin n) : Bool :=
          decide (q.1 = p.1) || decide (q.2 = p.2) || G.adj p.1 q.2 || G.adj q.1 p.2
        let Econ := E0.filter (fun q => conflicts e q = true)
        let Erest := E0.filter (fun q => !(conflicts e q))
        have he_con : e ∈ Econ := Finset.mem_filter.mpr ⟨he, by simp [conflicts]⟩
        have hsum := card_filter_add_not E0 (conflicts e)
        have hlt : Erest.card ≤ k := by
          have h1 : 1 ≤ Econ.card := Finset.card_pos.mpr ⟨e, he_con⟩
          change Econ.card + Erest.card = E0.card at hsum
          omega
        obtain ⟨M', hM'bim, hM'sub, hM'card⟩ :=
          ih Erest hlt (fun q hq => hE0 q (Finset.filter_subset _ _ hq))
        let S₁ : List (Fin n × Fin n) :=
          (nbrs G e.1).flatMap fun v' => (nbrs G v').map fun u' => (u', v')
        let S₂ : List (Fin n × Fin n) :=
          (nbrs G e.2).flatMap fun u' => (nbrs G u').map fun v' => (u', v')
        have hS₁len : S₁.length ≤ Δ ^ 2 := by
          have h1 := flatMap_length_le_mul (nbrs G e.1)
            (fun v' => (nbrs G v').map fun u' => (u', v')) Δ (fun v' _ => by
              rw [List.length_map]; exact hdeg v')
          exact Nat.le_trans h1 (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (hdeg e.1))
        have hS₂len : S₂.length ≤ Δ ^ 2 := by
          have h2 := flatMap_length_le_mul (nbrs G e.2)
            (fun u' => (nbrs G u').map fun v' => (u', v')) Δ (fun u' _ => by
              rw [List.length_map]; exact hdeg u')
          exact Nat.le_trans h2 (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (hdeg e.2))
        have hEcon_sub : Econ ⊆ (S₁ ++ S₂).toFinset := by
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqadj : G.adj q.1 q.2 = true := (hE0 q hq.1).2.2
          have hc := hq.2
          simp only [conflicts, Bool.or_eq_true, decide_eq_true_eq] at hc
          rw [List.mem_toFinset, List.mem_append]
          rcases hc with ((h1 | h2) | h3) | h4
          · left
            refine List.mem_flatMap.mpr ⟨q.2, (mem_nbrs_iff G e.1 q.2).mpr (h1 ▸ hqadj), ?_⟩
            refine List.mem_map.mpr ⟨q.1, (mem_nbrs_iff G q.2 q.1).mpr ((G.symm q.1 q.2).symm ▸ hqadj), rfl⟩
          · right
            refine List.mem_flatMap.mpr ⟨q.1, (mem_nbrs_iff G e.2 q.1).mpr (by
              rw [G.symm e.2 q.1, ← h2]; exact hqadj), ?_⟩
            refine List.mem_map.mpr ⟨q.2, (mem_nbrs_iff G q.1 q.2).mpr hqadj, rfl⟩
          · left
            refine List.mem_flatMap.mpr ⟨q.2, (mem_nbrs_iff G e.1 q.2).mpr h3, ?_⟩
            refine List.mem_map.mpr ⟨q.1, (mem_nbrs_iff G q.2 q.1).mpr ((G.symm q.1 q.2).symm ▸ hqadj), rfl⟩
          · right
            refine List.mem_flatMap.mpr ⟨q.1, (mem_nbrs_iff G e.2 q.1).mpr (by
              rw [G.symm e.2 q.1]; exact h4), ?_⟩
            refine List.mem_map.mpr ⟨q.2, (mem_nbrs_iff G q.1 q.2).mpr hqadj, rfl⟩
        have hEcon_le : Econ.card ≤ 2 * Δ ^ 2 := by
          calc
            Econ.card ≤ (S₁ ++ S₂).toFinset.card := Finset.card_le_card hEcon_sub
            _ ≤ (S₁ ++ S₂).length := List.toFinset_card_le _
            _ = S₁.length + S₂.length := List.length_append
            _ ≤ Δ ^ 2 + Δ ^ 2 := Nat.add_le_add hS₁len hS₂len
            _ = 2 * Δ ^ 2 := by omega
        refine ⟨e :: M', ?_, ?_, ?_⟩
        · obtain ⟨hm_edges, hm_fst, hm_snd, hm_cross⟩ := hM'bim
          have hno_con : ∀ q ∈ M', conflicts e q = false := by
            intro q hq
            have hqf := (Finset.mem_filter.mp (hM'sub q hq)).2
            simpa using hqf
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with hp_eq | hp'
            · rw [hp_eq]; exact hE0 e he
            · exact hm_edges p hp'
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hm_fst⟩
            intro hmem
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
            have hc := hno_con q hq
            simp [conflicts, hqe] at hc
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hm_snd⟩
            intro hmem
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
            have hc := hno_con q hq
            simp [conflicts, hqe] at hc
          · intro p hp q hq hpq
            rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
            · exact False.elim (hpq rfl)
            · have hc := hno_con q hq'
              simp only [conflicts, Bool.or_eq_false_iff] at hc
              exact hc.1.2
            · have hc := hno_con p hp'
              simp only [conflicts, Bool.or_eq_false_iff] at hc
              exact hc.2
            · exact hm_cross p hp' q hq' hpq
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact he
          · exact Finset.filter_subset _ _ (hM'sub p hp')
        · rw [List.length_cons, Nat.mul_succ]
          change Econ.card + Erest.card = E0.card at hsum
          omega

/-- Balanced cut induced matching on `explicitMixExpanderGraph n` (`n ≥ 144`): for any vertex
partition `(X₁, X₂)` with `X₁.card = n / 2` and `X₂ = Finset.univ \ X₁`, there exists a
`BipartiteInducedMatching` of length `M.length` satisfying `n / 4 + 1 ≤ 2 * 286 ^ 2 * M.length`. -/
theorem expanderCutInducedMatching (n : Nat) (hn : 144 ≤ n)
    (X₁ : Finset (Fin n)) (hX₁ : X₁.card = n / 2) :
    let X₂ := (Finset.univ : Finset (Fin n)) \ X₁
    ∃ M : List (Fin n × Fin n),
      BipartiteInducedMatching (explicitMixExpanderGraph n) X₁ X₂ M ∧
      n / 4 + 1 ≤ 2 * 286 ^ 2 * M.length := by
  classical
  let G := explicitMixExpanderGraph n
  let X₂ := (Finset.univ : Finset (Fin n)) \ X₁
  let U : List (Fin n) := (List.finRange n).filter (fun u => decide (u ∈ X₁))
  have hUnd : U.Nodup := (List.nodup_finRange n).filter _
  have hUlen : U.length = n / 2 := by
    rw [← hX₁]
    have heq : U.toFinset = X₁ := by
      ext u; simp [U]
    rw [← heq]
    exact (List.toFinset_card_of_nodup hUnd).symm
  have hexp := (explicitMixExpanderGraph_expansion_and_mixing n hn).2.1 U hUnd
    (by omega) (by omega)
  let pickU (v : Fin n) : Fin n :=
    match U.find? (fun u => G.adj u v) with
    | some u => u
    | none => v
  have hpick : ∀ v ∈ extNbrs G U, pickU v ∈ X₁ ∧ v ∈ X₂ ∧ G.adj (pickU v) v = true := by
    intro v hv
    obtain ⟨hv_out, u₀, hu₀, hadj₀⟩ := (mem_extNbrs_iff G U v).mp hv
    have hvX₁ : v ∉ X₁ := by
      intro hmem; exact hv_out (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hmem⟩)
    have hvX₂ : v ∈ X₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX₁⟩
    cases hfind : U.find? (fun u => G.adj u v) with
    | none =>
        have hnone := List.find?_eq_none.mp hfind u₀ hu₀
        exact absurd hadj₀ hnone
    | some u =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        have huX₁ : u ∈ X₁ := of_decide_eq_true (List.mem_filter.mp hmem).2
        have hpk : pickU v = u := by simp [pickU, hfind]
        rw [hpk]
        exact ⟨huX₁, hvX₂, hpred⟩
  let E : Finset (Fin n × Fin n) := (extNbrs G U).toFinset.image (fun v => (pickU v, v))
  have hEcard : n / 4 + 1 ≤ E.card := by
    have hinj : ∀ v₁ ∈ (extNbrs G U).toFinset, ∀ v₂ ∈ (extNbrs G U).toFinset,
        (pickU v₁, v₁) = (pickU v₂, v₂) → v₁ = v₂ := fun _ _ _ _ h => (Prod.mk.inj h).2
    have hnd_ext : (extNbrs G U).Nodup := (List.nodup_finRange n).filter _
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd_ext]
    exact hexp
  have hE : ∀ p ∈ E, p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ G.adj p.1 p.2 = true := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact hpick v (List.mem_toFinset.mp hv)
  obtain ⟨M, hMbim, _, hMcard⟩ :=
    greedyInducedMatching_of_cutEdges G (explicitMixExpanderGraph_deg_le_286 n hn) X₁ X₂ E hE
  exact ⟨M, hMbim, Nat.le_trans hEcard hMcard⟩

/-! ### `NC-27`, `NC-28`, & `NC-29`: Structural Falsification Checks -/

/-- **`NC-27` (Cut-Matching Factor `1 / (2 Δ^2)` Tightness & Asymptotic Refutation):**
In `ℚ`, the adjusted constant `1 - 2 * n * d^2 * b / (2 * (Δ^2 + 1))` becomes negative
both at concrete witness `(n = 1000, Δ = 3, d = 1/2, b = 1/4)` and asymptotically for all
sufficiently large `n`, whereas `n * d * b / (2 * Δ^2) > 0` matches `[MS21-E2]`. -/
theorem ms21_e2_nc27_asymptotic_and_witness :
    ((1 : ℚ) - 2 * 1000 * (1 / 2) ^ 2 * (1 / 4) / (2 * (3 ^ 2 + 1)) < 0) ∧
    (0 < (1000 : ℚ) * (1 / 2) * (1 / 4) / (2 * 3 ^ 2)) ∧
    (∀ (Δ : ℚ) (d b : ℚ), 0 < d → 0 < b →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        (1 : ℚ) - 2 * (n : ℚ) * d ^ 2 * b / (2 * (Δ ^ 2 + 1)) < 0) := by
  refine ⟨by norm_num, by norm_num, fun Δ d b hd hb => ?_⟩
  have hden : (0 : ℚ) < 2 * (Δ ^ 2 + 1) := by positivity
  have hcoef : (0 : ℚ) < 2 * d ^ 2 * b := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Δ ^ 2 + 1) / (2 * d ^ 2 * b))
  refine ⟨N, fun n hn => ?_⟩
  have hn_lt : 2 * (Δ ^ 2 + 1) / (2 * d ^ 2 * b) < (n : ℚ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hmul : 2 * (Δ ^ 2 + 1) < (n : ℚ) * (2 * d ^ 2 * b) := (div_lt_iff₀ hcoef).mp hn_lt
  rw [sub_lt_zero, one_lt_div hden]
  linarith

/-- Explicit 16-vertex graph witnessing `NC-28`: vertices `{0, 1}` connect to all vertices other
than themselves, `X₂ = {4..15}` forms a `K₁₂` clique, and `{2, 3}` connect only to `{0, 1}`. -/
def nc28Graph : SimpleGraphSpec 16 where
  adj u v := u != v && (u.val < 2 || v.val < 2 || (4 ≤ u.val && 4 ≤ v.val))
  symm u v := by
    have h : ∀ a b : Fin 16,
        (a != b && (a.val < 2 || b.val < 2 || (4 ≤ a.val && 4 ≤ b.val))) =
        (b != a && (b.val < 2 || a.val < 2 || (4 ≤ b.val && 4 ≤ a.val))) := by decide
    exact h u v
  irrefl u := by simp

private theorem length_filter_sub_nodup {α : Type} [DecidableEq α] (U : List α)
    (p q : α → Bool) :
    (U.filter p).length + (U.filter q).length ≤ U.length + (U.filter (fun x => p x && q x)).length := by
  induction U with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp <;> omega

private theorem nodup_le_extNbrs_of_subset {n : Nat} (G : SimpleGraphSpec n) (U sub : List (Fin n))
    (hnd : sub.Nodup) (hsub : ∀ v ∈ sub, v ∈ extNbrs G U) :
    sub.length ≤ (extNbrs G U).length := by
  classical
  have h1 : sub.length = sub.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : (extNbrs G U).length ≥ (extNbrs G U).toFinset.card := List.toFinset_card_le _
  have hsubf : sub.toFinset ⊆ (extNbrs G U).toFinset := fun v hv =>
    List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
  exact h1 ▸ le_trans (Finset.card_le_card hsubf) h2

/-- **`NC-28` (Non-Hereditary Expansion Counterexample on 16 Vertices):**
`nc28Graph` is a `(3 / 4)`-vertex-expander for every nonempty set `U` of size `≤ 8`, yet for
the partition `X₁ = {0, 1, 2, 3}`, `X₂ = {4..15}`, the subset `X'₁` of vertices in `X₁` with
a neighbor in `X₂` has size `2 < (3 / 4)^2 * 4 = 9 / 4`. -/
theorem ms21_e2_nc28_non_hereditary_expansion :
    (∀ U : List (Fin 16), U.Nodup → 1 ≤ U.length → U.length ≤ 8 →
      3 * U.length ≤ 4 * (extNbrs nc28Graph U).length) ∧
    (let X₁ : List (Fin 16) := [0, 1, 2, 3]
     let X₂ : List (Fin 16) := (List.finRange 16).filter (fun v => decide (4 ≤ v.val))
     let X'₁ := X₁.filter (fun u => X₂.any (fun v => nc28Graph.adj u v))
     X₁.length = 4 ∧ X'₁.length = 2 ∧ 4 * 4 * X'₁.length < 3 * 3 * X₁.length) := by
  refine ⟨fun U hUnd hlo hhi => ?_, ?_⟩
  · let U01 := U.filter (fun v => decide (v.val < 2))
    let U23 := U.filter (fun v => decide (v.val = 2 ∨ v.val = 3))
    let UX2 := U.filter (fun v => decide (4 ≤ v.val))
    have hsum : U01.length + U23.length + UX2.length = U.length := by
      clear hlo hhi hUnd
      have hp1 : ∀ x : Fin 16,
          (if decide (x.val < 2) then 1 else 0) +
          (if decide (x.val = 2 ∨ x.val = 3) then 1 else 0) +
          (if decide (4 ≤ x.val) then 1 else 0) = 1 := by decide
      induction U with
      | nil => simp [U01, U23, UX2]
      | cons a as ih =>
          dsimp only [U01, U23, UX2] at ih ⊢
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          have h1 := hp1 a
          cases ha1 : decide (a.val < 2) <;> cases ha2 : decide (a.val = 2 ∨ a.val = 3) <;>
            cases ha3 : decide (4 ≤ a.val) <;> simp_all <;> omega
    have h01_le : U01.length ≤ 2 := by
      have hnd : U01.Nodup := hUnd.filter _
      let C01 : List (Fin 16) := (List.finRange 16).filter (fun v => decide (v.val < 2))
      have hsub : ∀ v ∈ U01, v ∈ C01 := fun v hv =>
        List.mem_filter.mpr ⟨List.mem_finRange v, (List.mem_filter.mp hv).2⟩
      have hle : U01.length ≤ C01.length := by
        classical
        have h1 : U01.length = U01.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        have h2 : C01.toFinset.card ≤ C01.length := List.toFinset_card_le _
        have h3 : U01.toFinset ⊆ C01.toFinset := fun v hv =>
          List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
        exact h1 ▸ le_trans (Finset.card_le_card h3) h2
      have hC01 : C01.length = 2 := by decide
      omega
    have h23_le : U23.length ≤ 2 := by
      have hnd : U23.Nodup := hUnd.filter _
      let C23 : List (Fin 16) := (List.finRange 16).filter (fun v => decide (v.val = 2 ∨ v.val = 3))
      have hsub : ∀ v ∈ U23, v ∈ C23 := fun v hv =>
        List.mem_filter.mpr ⟨List.mem_finRange v, (List.mem_filter.mp hv).2⟩
      have hle : U23.length ≤ C23.length := by
        classical
        have h1 : U23.length = U23.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        have h2 : C23.toFinset.card ≤ C23.length := List.toFinset_card_le _
        have h3 : U23.toFinset ⊆ C23.toFinset := fun v hv =>
          List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
        exact h1 ▸ le_trans (Finset.card_le_card h3) h2
      have hC23 : C23.length = 2 := by decide
      omega
    by_cases ha : 1 ≤ U01.length
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U01 (by intro h; simp [h] at ha)
      have huU : u ∈ U := (List.mem_filter.mp hu).1
      have hu01 : u.val < 2 := of_decide_eq_true (List.mem_filter.mp hu).2
      let W := (List.finRange 16).filter (fun v => decide (v ∉ U))
      have hW_ext : ∀ v ∈ W, v ∈ extNbrs nc28Graph U := by
        intro v hv
        have hvU : v ∉ U := of_decide_eq_true (List.mem_filter.mp hv).2
        refine (mem_extNbrs_iff nc28Graph U v).mpr ⟨hvU, u, huU, ?_⟩
        have hne : u ≠ v := fun heq => hvU (heq ▸ huU)
        simp [nc28Graph, hne]; omega
      have hW_len : 16 - U.length ≤ W.length := by
        classical
        have h1 : W.toFinset = Finset.univ \ U.toFinset := by
          ext v; simp [W]
        have h2 : W.length ≥ W.toFinset.card := List.toFinset_card_le _
        have h3 : U.toFinset.card ≤ U.length := List.toFinset_card_le _
        rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin] at h2
        omega
      have hext := nodup_le_extNbrs_of_subset nc28Graph U W ((List.nodup_finRange 16).filter _) hW_ext
      omega
    · have ha0 : U01.length = 0 := by omega
      have hU01_empty : ∀ u ∈ U, ¬ u.val < 2 := by
        intro u hu hlt
        have hmem : u ∈ U01 := List.mem_filter.mpr ⟨hu, decide_eq_true hlt⟩
        have : U01.length ≠ 0 := List.length_pos_of_mem hmem |>.ne'
        exact this ha0
      by_cases hc : 1 ≤ UX2.length
      · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil UX2 (by intro h; simp [h] at hc)
        have huU : u ∈ U := (List.mem_filter.mp hu).1
        have huX2 : 4 ≤ u.val := of_decide_eq_true (List.mem_filter.mp hu).2
        let W := (List.finRange 16).filter (fun v => decide ((v.val < 2 ∨ 4 ≤ v.val) ∧ v ∉ U))
        have hW_ext : ∀ v ∈ W, v ∈ extNbrs nc28Graph U := by
          intro v hv
          obtain ⟨hv_kind, hvU⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
          refine (mem_extNbrs_iff nc28Graph U v).mpr ⟨hvU, u, huU, ?_⟩
          have hne : u ≠ v := fun heq => hvU (heq ▸ huU)
          rcases hv_kind with h01 | h4
          · simp [nc28Graph, hne]; omega
          · simp [nc28Graph, hne]; omega
        have hW_len : 14 - UX2.length ≤ W.length := by
          classical
          have hW_eq : W.toFinset =
              ((Finset.univ : Finset (Fin 16)).filter (fun v => v.val < 2 ∨ 4 ≤ v.val)) \
                UX2.toFinset := by
            ext v
            simp only [W, UX2, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ]
            constructor
            · rintro ⟨hk, hvU⟩
              refine ⟨hk, fun h => hvU h.1⟩
            · rintro ⟨hk, hnot⟩
              refine ⟨hk, fun hvU => ?_⟩
              rcases hk with h01 | h4
              · exact hU01_empty v hvU h01
              · exact hnot ⟨hvU, h4⟩
          have hcard14 : ((Finset.univ : Finset (Fin 16)).filter
              (fun v => v.val < 2 ∨ 4 ≤ v.val)).card = 14 := by decide
          have h2 : W.length ≥ W.toFinset.card := List.toFinset_card_le _
          have h3 : UX2.toFinset.card ≤ UX2.length := List.toFinset_card_le _
          have hsub_ux2 : UX2.toFinset ⊆ (Finset.univ : Finset (Fin 16)).filter
              (fun v => v.val < 2 ∨ 4 ≤ v.val) := by
            intro v hv
            simp only [UX2, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
            simp [hv.2]
          rw [hW_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ux2, hcard14] at h2
          omega
        have hext := nodup_le_extNbrs_of_subset nc28Graph U W ((List.nodup_finRange 16).filter _) hW_ext
        omega
      · have hc0 : UX2.length = 0 := by omega
        obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U (by intro h; simp [h] at hlo)
        have hu23 : u.val = 2 ∨ u.val = 3 := by
          have h1 := hU01_empty u hu
          have h2 : ¬ 4 ≤ u.val := by
            intro h4
            have hmem : u ∈ UX2 := List.mem_filter.mpr ⟨hu, decide_eq_true h4⟩
            have : UX2.length ≠ 0 := List.length_pos_of_mem hmem |>.ne'
            exact this hc0
          omega
        let W := (List.finRange 16).filter (fun v => decide (v.val < 2))
        have hW_ext : ∀ v ∈ W, v ∈ extNbrs nc28Graph U := by
          intro v hv
          have hv01 : v.val < 2 := of_decide_eq_true (List.mem_filter.mp hv).2
          have hvU : v ∉ U := fun hm => hU01_empty v hm hv01
          have hne : u ≠ v := fun heq => hvU (heq ▸ hu)
          refine (mem_extNbrs_iff nc28Graph U v).mpr ⟨hvU, u, hu, ?_⟩
          simp [nc28Graph, hne]; omega
        have hW_len : W.length = 2 := by decide
        have hext := nodup_le_extNbrs_of_subset nc28Graph U W ((List.nodup_finRange 16).filter _) hW_ext
        omega
  · dsimp only
    decide

/-- Explicit `4`-cycle graph `C₄` (`0-1-2-3-0`) witnessing `NC-29`. -/
def c4Graph : SimpleGraphSpec 4 where
  adj u v := decide ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val)
  symm u v := by simp [or_comm]
  irrefl u := by simp; omega

/-- **`NC-29` (`C₄` Has a Matching of Size `2` Whose Edges Are Not Induced):**
In `c4Graph` with bipartition `X₁ = {0, 2}`, `X₂ = {1, 3}`, `[(0, 1), (2, 3)]` is a valid
cut matching of size `2`, yet every `BipartiteInducedMatching c4Graph X₁ X₂ M` has length `≤ 1`. -/
theorem ms21_e2_nc29_c4_matching_not_induced :
    let X₁ : Finset (Fin 4) := {0, 2}
    let X₂ : Finset (Fin 4) := {1, 3}
    (c4Graph.adj 0 1 = true ∧ c4Graph.adj 2 3 = true ∧
      (0 : Fin 4) ∈ X₁ ∧ (2 : Fin 4) ∈ X₁ ∧ (1 : Fin 4) ∈ X₂ ∧ (3 : Fin 4) ∈ X₂) ∧
    (∀ M : List (Fin 4 × Fin 4), BipartiteInducedMatching c4Graph X₁ X₂ M → M.length ≤ 1) := by
  refine ⟨by decide, fun M hM => ?_⟩
  rcases M with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp
  · simp
  · exfalso
    obtain ⟨hE, hfst, hsnd, hcross⟩ := hM
    have hp := hE p List.mem_cons_self
    have hq := hE q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hne1 : p.1 ≠ q.1 := by
      simp only [List.map_cons, List.nodup_cons] at hfst
      exact fun heq => hfst.1 (List.mem_map.mpr ⟨q, List.mem_cons_self, heq.symm⟩)
    have hne2 : p.2 ≠ q.2 := by
      simp only [List.map_cons, List.nodup_cons] at hsnd
      exact fun heq => hsnd.1 (List.mem_map.mpr ⟨q, List.mem_cons_self, heq.symm⟩)
    have hpq : p ≠ q := fun heq => hne1 (congrArg Prod.fst heq)
    have hcr := hcross p List.mem_cons_self q (List.mem_cons_of_mem _ List.mem_cons_self) hpq
    have hcheck : ∀ (a b : Fin 4 × Fin 4),
        (a.1 ∈ ({0, 2} : Finset (Fin 4)) ∧ a.2 ∈ ({1, 3} : Finset (Fin 4)) ∧ c4Graph.adj a.1 a.2 = true) →
        (b.1 ∈ ({0, 2} : Finset (Fin 4)) ∧ b.2 ∈ ({1, 3} : Finset (Fin 4)) ∧ c4Graph.adj b.1 b.2 = true) →
        a.1 ≠ b.1 → a.2 ≠ b.2 → c4Graph.adj a.1 b.2 = false → False := by decide
    exact hcheck p q hp hq hne1 hne2 hcr

/-! ## Section 4: `Lem 9` & `Thm 9` (`2^{Ω(n)}` Lower Bound for `OBDD(|=, ∀)` on `Tseitin_¬IP_{G_n}`) -/

/-- Canonical list of ordered undirected edge pairs `(u, v)` (`u.val < v.val`) of `G`. -/
def edgePairs {n : Nat} (G : SimpleGraphSpec n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u =>
    ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).map
      (fun v => (u, v)))

/-- Membership characterization for `edgePairs G`. -/
theorem mem_edgePairs_iff {n : Nat} (G : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ edgePairs G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  dsimp only [edgePairs]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, hp⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  · rintro ⟨hlt, hadj⟩
    refine ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hlt, hadj]⟩

private theorem nodup_product_pair_filter {n : Nat} (G : SimpleGraphSpec n) :
    (edgePairs G).Nodup := by
  have h1 : ∀ u : Fin n,
      (((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).map
        (fun v => (u, v))).Nodup := fun u =>
    ((List.nodup_finRange n).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  have hflat : ∀ (xs : List (Fin n)), xs.Nodup →
      (xs.flatMap fun u => ((List.finRange n).filter
        (fun v => decide (u.val < v.val) && G.adj u v)).map (fun v => (u, v))).Nodup := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons u us ih =>
        obtain ⟨hu, hus⟩ := List.nodup_cons.mp hxs
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨h1 u, ih hus, ?_⟩
        intro p hp1 q hq1 hpq
        subst hpq
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨u', hu', hq2⟩ := List.mem_flatMap.mp hq1
        obtain ⟨v', _, hpair⟩ := List.mem_map.mp hq2
        have hu_eq := (Prod.mk.inj hpair).1
        exact hu (hu_eq ▸ hu')
  exact hflat (List.finRange n) (List.nodup_finRange n)

/-- Graph inner product `IP_G(x) = ⨁_{(u, v) ∈ E(G)} (x_u ∧ x_v)` over `x : Fin n → Bool`. -/
def ipGraph {n : Nat} (G : SimpleGraphSpec n) (x : Fin n → Bool) : Bool :=
  xorFinset (edgePairs G).toFinset (fun p => x p.1 && x p.2)

private def xorList {α : Type} (xs : List α) (g : α → Bool) : Bool :=
  xs.foldl (fun b x => b ^^ g x) false

private theorem foldl_xor_init {α : Type} (xs : List α) (g : α → Bool) (b : Bool) :
    xs.foldl (fun acc x => acc ^^ g x) b = (b ^^ xorList xs g) := by
  induction xs generalizing b with
  | nil => simp [xorList]
  | cons x xs ih =>
      simp only [xorList, List.foldl_cons, Bool.false_xor] at ih ⊢
      rw [ih (b ^^ g x), ih (g x), Bool.xor_assoc]

private theorem xorList_append {α : Type} (xs ys : List α) (g : α → Bool) :
    xorList (xs ++ ys) g = (xorList xs g ^^ xorList ys g) := by
  dsimp only [xorList]
  rw [List.foldl_append]
  exact foldl_xor_init ys g _

private theorem xorList_eq_xorFinset_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (g : α → Bool) :
    xorList xs g = xorFinset xs.toFinset g := by
  induction xs with
  | nil =>
      simp [xorList, xorFinset, sgn]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hxfin : x ∉ xs.toFinset := by simpa using hx
      have hprod : ∏ a ∈ (x :: xs).toFinset, sgn (g a) =
          sgn (g x) * ∏ a ∈ xs.toFinset, sgn (g a) := by
        rw [List.toFinset_cons, Finset.prod_insert hxfin]
      have h1 : xorList (x :: xs) g = (g x ^^ xorList xs g) := by
        simp only [xorList, List.foldl_cons, Bool.false_xor]
        exact foldl_xor_init xs g (g x)
      rw [h1, ih hxs]
      have hsgn : sgn (g x ^^ xorFinset xs.toFinset g) = sgn (xorFinset (x :: xs).toFinset g) := by
        rw [sgn_xor, sgn_xorFinset, sgn_xorFinset, hprod]
      cases hgx : (g x ^^ xorFinset xs.toFinset g) <;>
        cases hy : xorFinset (x :: xs).toFinset g <;>
        simp_all [sgn]

private def eqGateClauses (a b acc out : Nat) : List QClause :=
  [ [⟨a, true⟩, ⟨acc, false⟩, ⟨out, true⟩],
    [⟨a, true⟩, ⟨acc, true⟩, ⟨out, false⟩],
    [⟨b, true⟩, ⟨acc, false⟩, ⟨out, true⟩],
    [⟨b, true⟩, ⟨acc, true⟩, ⟨out, false⟩],
    [⟨a, false⟩, ⟨b, false⟩, ⟨acc, true⟩, ⟨out, true⟩],
    [⟨a, false⟩, ⟨b, false⟩, ⟨acc, false⟩, ⟨out, false⟩] ]

private def firstGateClauses (a b out : Nat) : List QClause :=
  [ [⟨a, false⟩, ⟨b, false⟩, ⟨out, true⟩],
    [⟨a, true⟩, ⟨out, false⟩],
    [⟨b, true⟩, ⟨out, false⟩] ]

private theorem eqGateClauses_sat_iff (a b acc out : Nat) (e : QAssign) :
    evalMatrix (eqGateClauses a b acc out) e = true ↔
      e out = (e acc ^^ (e a && e b)) := by
  dsimp only [eqGateClauses, evalMatrix, QClause.eval, QLit.eval]
  cases ha : e a <;> cases hb : e b <;> cases hacc : e acc <;> cases hout : e out <;>
    simp [ha, hb, hacc, hout]

private theorem firstGateClauses_sat_iff (a b out : Nat) (e : QAssign) :
    evalMatrix (firstGateClauses a b out) e = true ↔
      e out = (e a && e b) := by
  dsimp only [firstGateClauses, evalMatrix, QClause.eval, QLit.eval]
  cases ha : e a <;> cases hb : e b <;> cases hout : e out <;>
    simp [ha, hb, hout]

private def eqIffClauses (u v : Nat) : List QClause :=
  [ [⟨u, false⟩, ⟨v, true⟩], [⟨u, true⟩, ⟨v, false⟩] ]

private theorem eqIffClauses_sat_iff (u v : Nat) (e : QAssign) :
    evalMatrix (eqIffClauses u v) e = true ↔ e u = e v := by
  dsimp only [eqIffClauses, evalMatrix, QClause.eval, QLit.eval]
  cases hu : e u <;> cases hv : e v <;> simp [hu, hv]

private def ipGateChain {n : Nat} : List (Fin n × Fin n) → Nat → Option Nat → List QClause
  | [], _, none => []
  | [], _, some _ => []
  | (u, v) :: rest, nextVar, none =>
      firstGateClauses u.val v.val nextVar ++ ipGateChain rest (nextVar + 1) (some nextVar)
  | (u, v) :: rest, nextVar, some acc =>
      eqGateClauses u.val v.val acc nextVar ++ ipGateChain rest (nextVar + 1) (some nextVar)

private def ipMatrixAux {n : Nat} (es : List (Fin n × Fin n)) (zVar tStart : Nat) : List QClause :=
  match es with
  | [] => [[⟨zVar, false⟩]]
  | _ => ipGateChain es tStart none ++ eqIffClauses (tStart + es.length - 1) zVar

private theorem firstGateClauses_vars (a b out : Nat) :
    ∀ c ∈ firstGateClauses a b out, ∀ l ∈ c, l.var = a ∨ l.var = b ∨ l.var = out := by
  dsimp only [firstGateClauses]
  intro c hc l hl
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp
  · rcases List.mem_cons.mp hc with rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp

private theorem eqGateClauses_vars (a b acc out : Nat) :
    ∀ c ∈ eqGateClauses a b acc out, ∀ l ∈ c,
      l.var = a ∨ l.var = b ∨ l.var = acc ∨ l.var = out := by
  dsimp only [eqGateClauses]
  intro c hc l hl
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> simp
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> simp
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> simp
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> simp
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl | rfl <;> simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl | rfl <;> simp

private theorem ipGateChain_vars_lt {n : Nat} :
    ∀ (es : List (Fin n × Fin n)) (nextVar tBase : Nat),
      tBase ≤ nextVar →
      ∀ (prev : Option Nat),
        (∀ p, prev = some p → tBase ≤ p ∧ p < nextVar) →
        ∀ c ∈ ipGateChain es nextVar prev, ∀ l ∈ c,
          l.var < n ∨ (tBase ≤ l.var ∧ l.var < nextVar + es.length)
  | [], _, _, _, prev, _, c, hc => by cases prev <;> (change c ∈ [] at hc; cases hc)
  | (u, v) :: rest, nextVar, tBase, htb, none, _, c, hc => by
      simp only [ipGateChain, List.mem_append] at hc
      rcases hc with hc1 | hc2
      · intro l hl
        rcases firstGateClauses_vars u.val v.val nextVar c hc1 l hl with h | h | h
        · exact Or.inl (h ▸ u.isLt)
        · exact Or.inl (h ▸ v.isLt)
        · right; rw [h]; simp only [List.length_cons]; omega
      · have ih := ipGateChain_vars_lt rest (nextVar + 1) tBase (by omega) (some nextVar)
          (fun _ h => by cases h; omega) c hc2
        intro l hl
        rcases ih l hl with h | h
        · exact Or.inl h
        · right; simp only [List.length_cons]; omega
  | (u, v) :: rest, nextVar, tBase, htb, some acc, hprev, c, hc => by
      simp only [ipGateChain, List.mem_append] at hc
      rcases hc with hc1 | hc2
      · intro l hl
        obtain ⟨ha1, ha2⟩ := hprev acc rfl
        rcases eqGateClauses_vars u.val v.val acc nextVar c hc1 l hl with h | h | h | h
        · exact Or.inl (h ▸ u.isLt)
        · exact Or.inl (h ▸ v.isLt)
        · right; rw [h]; simp only [List.length_cons]; omega
        · right; rw [h]; simp only [List.length_cons]; omega
      · have ih := ipGateChain_vars_lt rest (nextVar + 1) tBase (by omega) (some nextVar)
          (fun _ h => by cases h; omega) c hc2
        intro l hl
        rcases ih l hl with h | h
        · exact Or.inl h
        · right; simp only [List.length_cons]; omega

private theorem nodup_ipPrefixVars (n m : Nat) :
    ((List.range n ++ [n]) ++ (List.range m).map (fun j => n + 1 + j)).Nodup := by
  have h1 : (List.range n ++ [n]).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton n, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_range, List.mem_singleton] at ha hb
    omega
  have h2 : ((List.range m).map (fun j => n + 1 + j)).Nodup :=
    List.nodup_range.map (fun a b h => by omega)
  refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
  intro a ha b hb heq
  simp only [List.mem_append, List.mem_range, List.mem_singleton, List.mem_map] at ha hb
  obtain ⟨j, _, rfl⟩ := hb
  rcases ha with ha | rfl <;> omega

/-- Explicit Tseitin QBF family `ipExpanderQBF n` (`∃ x_0 ... x_{n-1} ∀ z ∃ t_0 ... t_{|E|-1}`):
every universal winning strategy on `z = n` must compute `!(ipGraph (explicitMixExpanderGraph n) x)`. -/
def ipExpanderQBF (n : Nat) : PCNF :=
  let G := explicitMixExpanderGraph n
  let es := edgePairs G
  let pref : Prefix :=
    ((List.range n).map fun i => (.exist, i)) ++
    [(.univ, n)] ++
    ((List.range es.length).map fun j => (.exist, n + 1 + j))
  { qprefix := pref
    matrix := ipMatrixAux es n (n + 1)
    wf_prefix := by
      dsimp only [pref]
      have h1 : ((List.range n).map (fun i => (Quant.exist, i))).map Prod.snd = List.range n := by
        simp
      have h2 : ([(Quant.univ, n)] : Prefix).map Prod.snd = [n] := rfl
      have h3 : ((List.range es.length).map (fun j => (Quant.exist, n + 1 + j))).map Prod.snd =
          (List.range es.length).map (fun j => n + 1 + j) := by
        rw [List.map_map]; rfl
      rw [List.map_append, List.map_append, h1, h2, h3]
      exact nodup_ipPrefixVars n es.length
    wf_matrix := by
      dsimp only [pref]
      intro c hc l hl
      have hmem_var : ∀ v : Nat, v < n ∨ v = n ∨ (n + 1 ≤ v ∧ v < n + 1 + es.length) →
          v ∈ ((List.range n).map (fun i => (Quant.exist, i)) ++ [(Quant.univ, n)] ++
            (List.range es.length).map (fun j => (Quant.exist, n + 1 + j))).map Prod.snd := by
        intro v hv
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
          Function.comp_def, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
        rcases hv with hlt | rfl | ⟨hlo, hhi⟩
        · left; left; exact ⟨v, hlt, rfl⟩
        · left; right; rfl
        · right; exact ⟨v - (n + 1), by omega, by omega⟩
      by_cases hnil : es = []
      · dsimp only [ipMatrixAux] at hc
        rw [hnil] at hc
        simp only [List.mem_singleton] at hc; subst hc
        simp only [List.mem_singleton] at hl; subst hl
        exact hmem_var n (Or.inr (Or.inl rfl))
      · have hm : ipMatrixAux es n (n + 1) =
            ipGateChain es (n + 1) none ++ eqIffClauses ((n + 1) + es.length - 1) n := by
          dsimp only [ipMatrixAux]
          cases hes : es with
          | nil => exact absurd hes hnil
          | cons _ _ => rfl
        rw [hm, List.mem_append] at hc
        rcases hc with hc1 | hc2
        · have hlt := ipGateChain_vars_lt es (n + 1) (n + 1) (le_refl _) none
            (fun _ h => by cases h) c hc1 l hl
          exact hmem_var l.var (hlt.elim Or.inl (fun h => Or.inr (Or.inr h)))
        · have hlen : 1 ≤ es.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hnil)
          dsimp only [eqIffClauses] at hc2
          rcases List.mem_cons.mp hc2 with rfl | hc3
          · rcases List.mem_cons.mp hl with rfl | hl2
            · exact hmem_var ((n + 1) + es.length - 1) (Or.inr (Or.inr (by omega)))
            · simp only [List.mem_singleton] at hl2; subst hl2
              exact hmem_var n (Or.inr (Or.inl rfl))
          · simp only [List.mem_singleton] at hc3; subst hc3
            rcases List.mem_cons.mp hl with rfl | hl2
            · exact hmem_var ((n + 1) + es.length - 1) (Or.inr (Or.inr (by omega)))
            · simp only [List.mem_singleton] at hl2; subst hl2
              exact hmem_var n (Or.inr (Or.inl rfl)) }

private theorem quantOf_map_exist (vs : List Nat) (v : Nat) :
    quantOf (vs.map fun i => (Quant.exist, i)) v = if v ∈ vs then some .exist else none := by
  induction vs with
  | nil => simp [quantOf]
  | cons w ws ih =>
      simp only [List.map_cons, quantOf, List.mem_cons]
      by_cases hvw : v = w
      · simp [hvw]
      · simp [hvw, ih]

private theorem ipExpanderQBF_quant_specs (n : Nat) :
    quantOf (ipExpanderQBF n).qprefix n = some .univ ∧
    (∀ u : Nat, quantOf (ipExpanderQBF n).qprefix u = some .univ → u = n) ∧
    (∀ i : Nat, i < n →
      quantOf (ipExpanderQBF n).qprefix i = some .exist ∧
      levelOf (ipExpanderQBF n).qprefix i < levelOf (ipExpanderQBF n).qprefix n) ∧
    (∀ j : Nat, j < (edgePairs (explicitMixExpanderGraph n)).length →
      quantOf (ipExpanderQBF n).qprefix (n + 1 + j) = some .exist) := by
  let G := explicitMixExpanderGraph n
  let es := edgePairs G
  let P1 : Prefix := (List.range n).map (fun i => (.exist, i))
  let P2 : Prefix := [(.univ, n)]
  let P3 : Prefix := (List.range es.length).map (fun j => (.exist, n + 1 + j))
  have hp1_vars : prefixVars P1 = List.range n := by
    dsimp only [prefixVars, P1]; rw [List.map_map]; simp
  have hp3_vars : prefixVars P3 = (List.range es.length).map (fun j => n + 1 + j) := by
    dsimp only [prefixVars, P3]; rw [List.map_map]; rfl
  have hn_np1 : n ∉ prefixVars P1 := by rw [hp1_vars, List.mem_range]; omega
  have hqn : quantOf (ipExpanderQBF n).qprefix n = some .univ := by
    change quantOf ((P1 ++ P2) ++ P3) n = some .univ
    rw [quantOf_append_left (by simp [prefixVars, P2]), quantOf_append_right hn_np1]
    simp [P2, quantOf]
  refine ⟨hqn, fun u hu => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · change quantOf ((P1 ++ P2) ++ P3) u = some .univ at hu
    by_cases hp12 : u ∈ prefixVars (P1 ++ P2)
    · rw [quantOf_append_left hp12] at hu
      by_cases hp1 : u ∈ prefixVars P1
      · rw [quantOf_append_left hp1] at hu
        have h1 := quantOf_map_exist (List.range n) u
        rw [hp1_vars] at hp1
        simp only [hp1, ↓reduceIte] at h1
        change quantOf P1 u = some .univ at hu
        rw [h1] at hu; cases hu
      · rw [quantOf_append_right hp1] at hu
        dsimp only [P2, quantOf] at hu
        split_ifs at hu with heq
        exact heq
    · rw [quantOf_append_right hp12] at hu
      change quantOf P3 u = some .univ at hu
      have h3 := quantOf_map_exist ((List.range es.length).map (fun j => n + 1 + j)) u
      have hP3eq : P3 = ((List.range es.length).map (fun j => n + 1 + j)).map (fun i => (.exist, i)) := by
        dsimp only [P3]; rw [List.map_map]; rfl
      rw [hP3eq] at hu
      rw [hu] at h3
      split_ifs at h3; cases h3
  · have hi_p1 : i ∈ prefixVars P1 := by rw [hp1_vars, List.mem_range]; exact hi
    refine ⟨?_, ?_⟩
    · change quantOf ((P1 ++ P2) ++ P3) i = some .exist
      rw [quantOf_append_left (by simp [prefixVars, hi_p1]), quantOf_append_left hi_p1]
      have h1 := quantOf_map_exist (List.range n) i
      simp only [List.mem_range.mpr hi, ↓reduceIte] at h1
      exact h1
    · change levelOf ((P1 ++ P2) ++ P3) i < levelOf ((P1 ++ P2) ++ P3) n
      rw [levelOf_append_left (by simp [prefixVars, hi_p1]), levelOf_append_left hi_p1]
      rw [levelOf_append_left (by simp [prefixVars, P2]), levelOf_append_right hn_np1]
      have hlt1 := levelOf_lt_length_iff_mem_vars.mpr hi_p1
      have hln2 : levelOf P2 n = 0 := by simp [P2, levelOf]
      omega
  · have hj_np12 : n + 1 + j ∉ prefixVars (P1 ++ P2) := by
      simp only [prefixVars, List.map_append, List.mem_append, hp1_vars, P2,
        List.map_cons, List.map_nil, List.mem_singleton, List.mem_range]
      omega
    change quantOf ((P1 ++ P2) ++ P3) (n + 1 + j) = some .exist
    rw [quantOf_append_right hj_np12]
    have hP3eq : P3 = ((List.range es.length).map (fun k => n + 1 + k)).map (fun i => (.exist, i)) := by
      dsimp only [P3]; rw [List.map_map]; rfl
    rw [hP3eq, quantOf_map_exist]
    simp only [List.mem_map, List.mem_range]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨j, hj, rfl⟩ h)]

private theorem evalMatrix_append (c₁ c₂ : List QClause) (e : QAssign) :
    evalMatrix (c₁ ++ c₂) e = (evalMatrix c₁ e && evalMatrix c₂ e) := by
  dsimp only [evalMatrix]
  exact List.all_append

private theorem ipGateChain_sound {n : Nat} :
    ∀ (es : List (Fin n × Fin n)) (nextVar : Nat) (prev : Option Nat) (e : QAssign),
      es ≠ [] → evalMatrix (ipGateChain es nextVar prev) e = true →
      e (nextVar + es.length - 1) =
        ((match prev with | none => false | some acc => e acc) ^^
          xorList es (fun p => e p.1.val && e p.2.val))
  | [], _, _, _, hne, _ => absurd rfl hne
  | (u, v) :: rest, nextVar, prev, e, _, hev => by
      cases hrest : rest with
      | nil =>
          subst hrest
          have heq_len : nextVar + ([(u, v)] : List (Fin n × Fin n)).length - 1 = nextVar := by simp
          rw [heq_len]
          have hxor1 : xorList [(u, v)] (fun p => e p.1.val && e p.2.val) = (e u.val && e v.val) := by
            simp [xorList]
          rw [hxor1]
          cases prev with
          | none =>
              simp only [ipGateChain, List.append_nil] at hev
              rw [Bool.false_xor]
              exact (firstGateClauses_sat_iff u.val v.val nextVar e).mp hev
          | some acc =>
              simp only [ipGateChain, List.append_nil] at hev
              exact (eqGateClauses_sat_iff u.val v.val acc nextVar e).mp hev
      | cons hd tl =>
          have hne_rest : rest ≠ [] := by rw [hrest]; exact List.cons_ne_nil _ _
          have hsplit : evalMatrix (ipGateChain ((u, v) :: rest) nextVar prev) e = true →
              (e nextVar = ((match prev with | none => false | some acc => e acc) ^^ (e u.val && e v.val))) ∧
              evalMatrix (ipGateChain rest (nextVar + 1) (some nextVar)) e = true := by
            intro h
            cases prev with
            | none =>
                dsimp only [ipGateChain] at h
                rw [evalMatrix_append, Bool.and_eq_true] at h
                exact ⟨by rw [Bool.false_xor]; exact (firstGateClauses_sat_iff u.val v.val nextVar e).mp h.1, h.2⟩
            | some acc =>
                dsimp only [ipGateChain] at h
                rw [evalMatrix_append, Bool.and_eq_true] at h
                exact ⟨(eqGateClauses_sat_iff u.val v.val acc nextVar e).mp h.1, h.2⟩
          obtain ⟨hhead, htail⟩ := hsplit hev
          have ih := ipGateChain_sound rest (nextVar + 1) (some nextVar) e hne_rest htail
          have heq_idx : nextVar + ((u, v) :: rest).length - 1 = (nextVar + 1) + rest.length - 1 := by
            simp only [List.length_cons]; omega
          rw [← hrest]
          rw [heq_idx, ih]
          dsimp only
          rw [hhead]
          have hxor_cons : xorList ((u, v) :: rest) (fun p => e p.1.val && e p.2.val) =
              ((e u.val && e v.val) ^^ xorList rest (fun p => e p.1.val && e p.2.val)) := by
            simp only [xorList, List.foldl_cons, Bool.false_xor]
            exact foldl_xor_init rest (fun p => e p.1.val && e p.2.val) (e u.val && e v.val)
          rw [hxor_cons, Bool.xor_assoc]
          cases prev <;> rfl

private def chainExtend {n : Nat} :
    List (Fin n × Fin n) → Nat → Bool → QAssign → QAssign
  | [], _, _, e => e
  | (u, v) :: rest, nextVar, init, e =>
      let b := init ^^ (e u.val && e v.val)
      chainExtend rest (nextVar + 1) b (updateAssign e nextVar b)

private theorem chainExtend_lt {n : Nat} :
    ∀ (es : List (Fin n × Fin n)) (nextVar : Nat) (init : Bool) (e : QAssign) {v : Nat},
      v < nextVar → chainExtend es nextVar init e v = e v
  | [], _, _, _, _, _ => rfl
  | (u, v) :: rest, nextVar, init, e, w, hw => by
      dsimp only [chainExtend]
      rw [chainExtend_lt rest (nextVar + 1) _ _ (by omega)]
      exact updateAssign_ne e (by omega) _

private theorem chainExtend_complete {n : Nat} :
    ∀ (es : List (Fin n × Fin n)) (nextVar : Nat) (prev : Option Nat) (e : QAssign),
      n ≤ nextVar → (∀ p, prev = some p → p < nextVar) →
      let init := match prev with | none => false | some acc => e acc
      let e' := chainExtend es nextVar init e
      evalMatrix (ipGateChain es nextVar prev) e' = true ∧
      (es ≠ [] → e' (nextVar + es.length - 1) = (init ^^ xorList es (fun p => e p.1.val && e p.2.val)))
  | [], _, prev, _, _, _ => ⟨by cases prev <;> simp [ipGateChain, evalMatrix], fun hne => absurd rfl hne⟩
  | (u, v) :: rest, nextVar, prev, e, hn, hprev => by
      dsimp only
      let init := match prev with | none => false | some acc => e acc
      let b := init ^^ (e u.val && e v.val)
      let e1 := updateAssign e nextVar b
      let e' := chainExtend rest (nextVar + 1) b e1
      have he1_u : e1 u.val = e u.val := updateAssign_ne e (by omega) b
      have he1_v : e1 v.val = e v.val := updateAssign_ne e (by omega) b
      have he'_u : e' u.val = e u.val := (chainExtend_lt rest (nextVar + 1) b e1 (by omega)).trans he1_u
      have he'_v : e' v.val = e v.val := (chainExtend_lt rest (nextVar + 1) b e1 (by omega)).trans he1_v
      have he'_cur : e' nextVar = b := by
        dsimp only [e']
        rw [chainExtend_lt rest (nextVar + 1) b e1 (v := nextVar) (by omega)]
        exact updateAssign_self e nextVar b
      have he1_prev : ∀ p, prev = some p → e1 p = e p := fun p hp =>
        updateAssign_ne e (by have := hprev p hp; omega) b
      have he'_prev : ∀ p, prev = some p → e' p = e p := fun p hp =>
        (chainExtend_lt rest (nextVar + 1) b e1 (by have := hprev p hp; omega)).trans (he1_prev p hp)
      have hhead : evalMatrix (match prev with
          | none => firstGateClauses u.val v.val nextVar
          | some acc => eqGateClauses u.val v.val acc nextVar) e' = true := by
        cases prev with
        | none =>
            rw [firstGateClauses_sat_iff, he'_cur, he'_u, he'_v]
            simp [init, b]
        | some acc =>
            rw [eqGateClauses_sat_iff, he'_cur, he'_u, he'_v, he'_prev acc rfl]
      have he1_init : e1 nextVar = b := updateAssign_self e nextVar b
      have ih := chainExtend_complete rest (nextVar + 1) (some nextVar) e1 (by omega)
        (fun p hp => by cases hp; omega)
      have hxor_e1 : xorList rest (fun p => e1 p.1.val && e1 p.2.val) =
          xorList rest (fun p => e p.1.val && e p.2.val) := by
        clear ih hhead
        dsimp only [xorList]
        have hstep : ∀ (xs : List (Fin n × Fin n)) (acc0 : Bool),
            xs.foldl (fun acc p => acc ^^ (e1 p.1.val && e1 p.2.val)) acc0 =
              xs.foldl (fun acc p => acc ^^ (e p.1.val && e p.2.val)) acc0 := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons hd tl iht =>
              intro acc0
              have h1 : e1 hd.1.val = e hd.1.val := updateAssign_ne e (by have := hd.1.isLt; omega) b
              have h2 : e1 hd.2.val = e hd.2.val := updateAssign_ne e (by have := hd.2.isLt; omega) b
              simp only [List.foldl_cons, h1, h2]
              exact iht (acc0 ^^ (e hd.1.val && e hd.2.val))
        exact hstep rest false
      have hmat : evalMatrix (ipGateChain ((u, v) :: rest) nextVar prev) e' = true := by
        cases prev with
        | none =>
            dsimp only [ipGateChain]; rw [evalMatrix_append, Bool.and_eq_true]
            exact ⟨hhead, by simpa [he1_init] using ih.1⟩
        | some acc =>
            dsimp only [ipGateChain]; rw [evalMatrix_append, Bool.and_eq_true]
            exact ⟨hhead, by simpa [he1_init] using ih.1⟩
      refine ⟨hmat, fun _ => ?_⟩
      cases hrest : rest with
      | nil =>
          subst hrest
          have hlen1 : nextVar + ([(u, v)] : List (Fin n × Fin n)).length - 1 = nextVar := by simp
          rw [hlen1]
          dsimp only [chainExtend]
          change e' nextVar = _
          rw [he'_cur]
          simp [init, b, xorList]
      | cons hd tl =>
          have hne_r : rest ≠ [] := by rw [hrest]; exact List.cons_ne_nil _ _
          have hlast := ih.2 hne_r
          have heq_idx : nextVar + ((u, v) :: rest).length - 1 = (nextVar + 1) + rest.length - 1 := by
            simp only [List.length_cons]; omega
          rw [← hrest, heq_idx]
          have hxor_cons : xorList ((u, v) :: rest) (fun p => e p.1.val && e p.2.val) =
              ((e u.val && e v.val) ^^ xorList rest (fun p => e p.1.val && e p.2.val)) := by
            simp only [xorList, List.foldl_cons, Bool.false_xor]
            exact foldl_xor_init rest (fun p => e p.1.val && e p.2.val) (e u.val && e v.val)
          change e' ((nextVar + 1) + rest.length - 1) = _
          dsimp only [e']
          rw [show (chainExtend rest (nextVar + 1) b e1) ((nextVar + 1) + rest.length - 1) =
              (e1 nextVar ^^ xorList rest (fun p => e1 p.1.val && e1 p.2.val)) by
            simpa [he1_init] using hlast]
          rw [he1_init, hxor_e1, hxor_cons, Bool.xor_assoc]

private theorem ipExpanderQBF_univ_strategy_eq_neg_ip (n : Nat)
    (S : UnivStrategy (ipExpanderQBF n)) (hfals : S.falsifies) (x : QAssign) :
    S.resp n x = !(ipGraph (explicitMixExpanderGraph n) (fun v => x v.val)) := by
  let G := explicitMixExpanderGraph n
  let es := edgePairs G
  have hip_eq : ipGraph G (fun v => x v.val) = xorList es (fun p => x p.1.val && x p.2.val) :=
    (xorList_eq_xorFinset_of_nodup es (nodup_product_pair_filter G)
      (fun p => x p.1.val && x p.2.val)).symm
  cases hcur : (S.resp n x == ipGraph G (fun v => x v.val)) with
  | false =>
      cases hr : S.resp n x <;> cases hi : ipGraph G (fun v => x v.val) <;> simp_all
  | true =>
      exfalso
      have heq_val : S.resp n x = ipGraph G (fun v => x v.val) := beq_iff_eq.mp hcur
      let e0 : QAssign := updateAssign x n (S.resp n x)
      have hspec := ipExpanderQBF_quant_specs n
      cases hes : es with
      | nil =>
          have hfalse_g : ipGraph G (fun v => x v.val) = false := by
            rw [hip_eq, hes]; rfl
          have he0_n : e0 n = false := by simp [e0, heq_val, hfalse_g]
          have hplay : evalMatrix (ipExpanderQBF n).matrix (S.playAssign x) = true := by
            have hmat_nil : (ipExpanderQBF n).matrix = [[⟨n, false⟩]] := by
              change ipMatrixAux (edgePairs (explicitMixExpanderGraph n)) n (n + 1) = _
              dsimp only [ipMatrixAux]
              cases h : edgePairs (explicitMixExpanderGraph n) with
              | nil => rfl
              | cons _ _ => exact absurd (hes.symm.trans h) (by simp)
            rw [hmat_nil]
            simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true, QClause.eval,
              List.any_cons, List.any_nil, Bool.or_false, QLit.eval]
            have hsn : S.playAssign x n = S.resp n x := by
              simp [UnivStrategy.playAssign, hspec.1]
            rw [hsn, heq_val, hfalse_g]
            rfl
          have hbad := hfals x
          rw [hbad] at hplay; cases hplay
      | cons hd tl =>
          have hne_es : es ≠ [] := by rw [hes]; exact List.cons_ne_nil _ _
          have hc := chainExtend_complete es (n + 1) none e0 (by omega) (fun _ h => by cases h)
          let e' : QAssign := chainExtend es (n + 1) false e0
          have he'_lt : ∀ v < n + 1, e' v = e0 v := fun v hv => chainExtend_lt es (n + 1) false e0 hv
          have hag : AgreeBeforeExist (ipExpanderQBF n).qprefix n x e' := by
            intro w hqw hlw
            have hlt : w < n := by
              by_contra hge
              have hge' : n ≤ w := Nat.le_of_not_lt hge
              by_cases hwn : w = n
              · subst hwn; rw [hspec.1] at hqw; cases hqw
              · have hlt_lvl : levelOf (ipExpanderQBF n).qprefix n <
                    levelOf (ipExpanderQBF n).qprefix w := by
                  have hmem_w := mem_vars_of_quantOf_eq_some hqw
                  have hvars : prefixVars (ipExpanderQBF n).qprefix =
                      (List.range n ++ [n]) ++ (List.range es.length).map (fun j => n + 1 + j) := by
                    dsimp only [ipExpanderQBF, prefixVars]
                    have h1 : ((List.range n).map (fun i => (Quant.exist, i))).map Prod.snd =
                        List.range n := by simp
                    have h2 : ([(Quant.univ, n)] : Prefix).map Prod.snd = [n] := rfl
                    have h3 : ((List.range es.length).map (fun j => (Quant.exist, n + 1 + j))).map Prod.snd =
                        (List.range es.length).map (fun j => n + 1 + j) := by
                      rw [List.map_map]; rfl
                    rw [List.map_append, List.map_append, h1, h2, h3]
                  rw [hvars] at hmem_w
                  simp only [List.mem_append, List.mem_range, List.mem_singleton, List.mem_map] at hmem_w
                  have hj_ex : ∃ j < es.length, w = n + 1 + j := by
                    rcases hmem_w with (hltw | rfl) | ⟨j, hj, rfl⟩
                    · exact False.elim (hge hltw)
                    · exact False.elim (hwn rfl)
                    · exact ⟨j, hj, rfl⟩
                  obtain ⟨j, hj, rfl⟩ := hj_ex
                  dsimp only [ipExpanderQBF]
                  let P1 : Prefix := (List.range n).map (fun i => (.exist, i))
                  let P2 : Prefix := [(.univ, n)]
                  let P3 : Prefix := (List.range es.length).map (fun k => (.exist, n + 1 + k))
                  have hn_np1 : n ∉ prefixVars P1 := by
                    dsimp only [prefixVars, P1]; rw [List.map_map]; simp
                  have hnj_np12 : n + 1 + j ∉ prefixVars (P1 ++ P2) := by
                    simp only [prefixVars, List.map_append, List.mem_append]
                    have h1 : P1.map Prod.snd = List.range n := by
                      dsimp only [P1]; simp
                    have h2 : P2.map Prod.snd = [n] := rfl
                    rw [h1, h2]
                    simp only [List.mem_range, List.mem_singleton]
                    omega
                  change levelOf ((P1 ++ P2) ++ P3) n < levelOf ((P1 ++ P2) ++ P3) (n + 1 + j)
                  rw [levelOf_append_left (by simp [prefixVars, P2]),
                    levelOf_append_right hn_np1, levelOf_append_right hnj_np12]
                  have hln2 : levelOf P2 n = 0 := by simp [P2, levelOf]
                  have hlen_p12 : (P1 ++ P2).length = P1.length + 1 := by simp [P2]
                  omega
                omega
            have hlt_wn : w ≠ n := by omega
            rw [he'_lt w (by omega)]
            exact (updateAssign_ne x hlt_wn _).symm
          have hresp_eq : S.resp n e' = S.resp n x := (S.respects_prefix n hspec.1 x e' hag).symm
          have hplay_eq : ∀ c ∈ (ipExpanderQBF n).matrix, ∀ l ∈ c, S.playAssign e' l.var = e' l.var := by
            intro c hc l hl
            dsimp only [UnivStrategy.playAssign]
            by_cases hu : quantOf (ipExpanderQBF n).qprefix l.var == some .univ
            · have heqv : l.var = n := hspec.2.1 l.var (beq_iff_eq.mp hu)
              have hqn_b : (quantOf (ipExpanderQBF n).qprefix n == some .univ) = true :=
                beq_iff_eq.mpr hspec.1
              rw [heqv, hqn_b]
              simp only [↓reduceIte]
              rw [hresp_eq, he'_lt n (by omega)]
              exact (updateAssign_self x n (S.resp n x)).symm
            · simp [hu]
          have he'_mat : evalMatrix (ipExpanderQBF n).matrix e' = true := by
            have hmat_def : (ipExpanderQBF n).matrix =
                ipGateChain es (n + 1) none ++ eqIffClauses ((n + 1) + es.length - 1) n := by
              change ipMatrixAux es n (n + 1) = _
              dsimp only [ipMatrixAux]; rw [hes]
            rw [hmat_def, evalMatrix_append, Bool.and_eq_true]
            refine ⟨hc.1, (eqIffClauses_sat_iff _ _ _).mpr ?_⟩
            have hlast := hc.2 hne_es
            change e' (n + 1 + es.length - 1) = (false ^^ xorList es (fun p => e0 p.1.val && e0 p.2.val)) at hlast
            rw [hlast, Bool.false_xor]
            have hxor_e0 : xorList es (fun p => e0 p.1.val && e0 p.2.val) =
                xorList es (fun p => x p.1.val && x p.2.val) := by
              dsimp only [xorList]
              have hstep : ∀ (xs : List (Fin n × Fin n)) (acc0 : Bool),
                  xs.foldl (fun acc p => acc ^^ (e0 p.1.val && e0 p.2.val)) acc0 =
                    xs.foldl (fun acc p => acc ^^ (x p.1.val && x p.2.val)) acc0 := by
                intro xs
                induction xs with
                | nil => intro _; rfl
                | cons hd tl iht =>
                    intro acc0
                    have h1 : e0 hd.1.val = x hd.1.val :=
                      updateAssign_ne x (Nat.ne_of_lt hd.1.isLt) _
                    have h2 : e0 hd.2.val = x hd.2.val :=
                      updateAssign_ne x (Nat.ne_of_lt hd.2.isLt) _
                    rw [List.foldl_cons, h1, h2]
                    exact iht _
              exact hstep es false
            rw [hxor_e0, ← hip_eq, ← heq_val, he'_lt n (by omega)]
            exact (updateAssign_self x n (S.resp n x)).symm
          have hplay_mat : evalMatrix (ipExpanderQBF n).matrix (S.playAssign e') = true := by
            rw [evalMatrix_congr hplay_eq]
            exact he'_mat
          have hbad := hfals e'
          rw [hbad] at hplay_mat; cases hplay_mat

private theorem qobddSteps_lineCount_le_totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) : P.lineCount ≤ P.totalSize := by
  have haux : ∀ (prev : List (OBDD m)) (steps : List (QOBDDStep m)),
      qobddStepsValid Φ m π prev steps →
      ∀ init : Nat, init + steps.length ≤ steps.foldl (fun acc s => acc + s.obdd.size) init := by
    intro prev steps
    induction steps generalizing prev with
    | nil => intro _ init; simp
    | cons s ss ih =>
        intro hv init
        obtain ⟨hs, hss⟩ := hv
        have hwo : WellOrderedOBDD π s.obdd = true := by
          cases s with
          | axiomClause _ _ => exact hs.2.1
          | conjImplies _ _ _ => obtain ⟨_, _, _, _, h, _⟩ := hs; exact h
          | projImplies _ _ _ => obtain ⟨_, _, h, _⟩ := hs; exact h
          | entails _ _ => exact hs.1
          | univRed _ _ _ _ => obtain ⟨_, _, _, _, h, _⟩ := hs; exact h
        have hsz : 1 ≤ s.obdd.size := (WellOrderedOBDD.wellFormed hwo).2
        simp only [List.foldl_cons, List.length_cons]
        have hrec := ih (prev ++ [s.obdd]) hss (init + s.obdd.size)
        omega
  simpa [QOBDDProof.lineCount, QOBDDProof.totalSize] using haux [] P.steps P.valid 0

private theorem find_cut_rank_half (n m : Nat) (hnm : n ≤ m) (π : Equiv.Perm (Fin m)) :
    ∃ k : Nat, k ≤ m ∧
      ((List.finRange n).filter (fun u : Fin n =>
        decide ((π.symm ⟨u.val, by omega⟩).val < k))).length = n / 2 := by
  let cnt (r : Nat) : Nat :=
    ((List.finRange n).filter (fun u : Fin n => decide ((π.symm ⟨u.val, by omega⟩).val < r))).length
  have h0 : cnt 0 = 0 := by simp [cnt]
  have hm_eq : cnt m = n := by
    have hall : ∀ u : Fin n, decide ((π.symm ⟨u.val, by omega⟩).val < m) = true := fun u =>
      decide_eq_true (π.symm ⟨u.val, by omega⟩).isLt
    dsimp only [cnt]
    rw [List.filter_eq_self.mpr (fun u _ => hall u)]
    simp
  have hstep : ∀ r : Nat, cnt r ≤ cnt (r + 1) ∧ cnt (r + 1) ≤ cnt r + 1 := by
    intro r
    let L := List.finRange n
    let p := fun u : Fin n => decide ((π.symm ⟨u.val, by omega⟩).val < r)
    let q := fun u : Fin n => decide ((π.symm ⟨u.val, by omega⟩).val < r + 1)
    let eqr := fun u : Fin n => decide ((π.symm ⟨u.val, by omega⟩).val = r)
    have hsplit : ∀ xs : List (Fin n),
        (xs.filter q).length = (xs.filter p).length + (xs.filter eqr).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          by_cases ha1 : (π.symm ⟨a.val, by omega⟩).val < r
          · have ha2 : (π.symm ⟨a.val, by omega⟩).val < r + 1 := by omega
            have ha3 : (π.symm ⟨a.val, by omega⟩).val ≠ r := by omega
            have hp : p a = true := decide_eq_true ha1
            have hq : q a = true := decide_eq_true ha2
            have he : eqr a = false := decide_eq_false ha3
            rw [hp, hq, he]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · by_cases ha2 : (π.symm ⟨a.val, by omega⟩).val = r
            · have haq : (π.symm ⟨a.val, by omega⟩).val < r + 1 := by omega
              have hp : p a = false := decide_eq_false ha1
              have hq : q a = true := decide_eq_true haq
              have he : eqr a = true := decide_eq_true ha2
              rw [hp, hq, he]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have haq : ¬ (π.symm ⟨a.val, by omega⟩).val < r + 1 := by omega
              have hp : p a = false := decide_eq_false ha1
              have hq : q a = false := decide_eq_false haq
              have he : eqr a = false := decide_eq_false ha2
              rw [hp, hq, he]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih
    have hle1 : (L.filter eqr).length ≤ 1 := by
      cases hf : L.filter eqr with
      | nil => simp
      | cons a rest =>
          have hnd : (L.filter eqr).Nodup := (List.nodup_finRange n).filter _
          rw [hf] at hnd
          obtain ⟨ha_nmem, _⟩ := List.nodup_cons.mp hnd
          cases rest with
          | nil => simp
          | cons b rest' =>
              exfalso
              have hma : a ∈ L.filter eqr := by rw [hf]; exact List.mem_cons_self
              have hmb : b ∈ L.filter eqr := by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have ha_eq : (π.symm ⟨a.val, by omega⟩).val = r := of_decide_eq_true (List.mem_filter.mp hma).2
              have hb_eq : (π.symm ⟨b.val, by omega⟩).val = r := of_decide_eq_true (List.mem_filter.mp hmb).2
              have hfin : (π.symm ⟨a.val, by omega⟩) = π.symm ⟨b.val, by omega⟩ := Fin.ext (ha_eq.trans hb_eq.symm)
              have hinj := congrArg Fin.val (π.symm.injective hfin)
              have hab : a = b := Fin.ext hinj
              exact ha_nmem (hab ▸ List.mem_cons_self)
    have hs := hsplit L
    change cnt (r + 1) = cnt r + (L.filter eqr).length at hs
    omega
  have hivt : ∀ t : Nat, t ≤ m → ∀ k : Nat, cnt 0 ≤ k → k ≤ cnt t → ∃ r ≤ t, cnt r = k := by
    intro t
    induction t with
    | zero => intro _ k h1 h2; exact ⟨0, le_refl _, by omega⟩
    | succ t ih =>
        intro ht k h1 h2
        obtain ⟨hle, hadd⟩ := hstep t
        by_cases hk : k ≤ cnt t
        · obtain ⟨r, hr, hrc⟩ := ih (by omega) k h1 hk
          exact ⟨r, by omega, hrc⟩
        · exact ⟨t + 1, le_refl _, by omega⟩
  exact hivt m (le_refl _) (n / 2) (by omega) (by rw [hm_eq]; exact Nat.div_le_self n 2)

/-- **Theorem 9 (Exponential `OBDD(|=, ∀)` Lower Bound on `ipExpanderQBF n`, Mengel–Slivovsky *SAT* 2021):**
Every fixed-order `QOBDDProof (ipExpanderQBF n) m hm π` (`n ≥ 144`) has total size satisfying
`2 ^ (n / (8 * 286 ^ 2)) ≤ (P.totalSize ^ 2 + 1) ^ 2`. -/
theorem ms21_theorem9_qobdd_exp_lower_bound (n : Nat) (hn : 144 ≤ n)
    (m : Nat) (hm : pcnfVarBound (ipExpanderQBF n) ≤ m) (π : Equiv.Perm (Fin m))
    (P : QOBDDProof (ipExpanderQBF n) m hm π) :
    2 ^ (n / (8 * 286 ^ 2)) ≤ (P.totalSize ^ 2 + 1) ^ 2 := by
  classical
  have hspec := ipExpanderQBF_quant_specs n
  have hn_lt_bound : n < pcnfVarBound (ipExpanderQBF n) :=
    lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hspec.1)
  have hnm : n ≤ m := by omega
  obtain ⟨k, hk_le, hcnt⟩ := find_cut_rank_half n m hnm π
  let G := explicitMixExpanderGraph n
  let X₁_list := (List.finRange n).filter (fun u : Fin n => decide ((π.symm ⟨u.val, by omega⟩).val < k))
  let X₁ : Finset (Fin n) := X₁_list.toFinset
  have hX₁_und : X₁_list.Nodup := (List.nodup_finRange n).filter _
  have hX₁_card : X₁.card = n / 2 := by
    rw [List.toFinset_card_of_nodup hX₁_und]; exact hcnt
  let X₂ : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ X₁
  obtain ⟨M, hMbim, hMlen⟩ := expanderCutInducedMatching n hn X₁ hX₁_card
  obtain ⟨hM_edges, hM_fst, hM_snd, hM_cross⟩ := hMbim
  let lookupFst (w : Fin m) : Option (Fin M.length) :=
    (List.finRange M.length).find? (fun i => decide ((M.get i).1.val = w.val))
  let lookupSnd (w : Fin m) : Option (Fin M.length) :=
    (List.finRange M.length).find? (fun j => decide ((M.get j).2.val = w.val))
  let toLeft (y : Fin M.length → Bool) : Assignment m := fun w =>
    match lookupFst w with
    | some i => y i
    | none => false
  let toRight (z : Fin M.length → Bool) : Assignment m := fun w =>
    match lookupSnd w with
    | some j => z j
    | none => false
  have hM_fst_val_inj : ∀ i₁ i₂ : Fin M.length, (M.get i₁).1.val = (M.get i₂).1.val → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hfin : (M.get i₁).1 = (M.get i₂).1 := Fin.ext heq
    have hi1 : i₁.val < (M.map Prod.fst).length := by simp
    have hi2 : i₂.val < (M.map Prod.fst).length := by simp
    have heq_map : (M.map Prod.fst).get ⟨i₁.val, hi1⟩ = (M.map Prod.fst).get ⟨i₂.val, hi2⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact hfin
    have heq_fin : (⟨i₁.val, hi1⟩ : Fin (M.map Prod.fst).length) = ⟨i₂.val, hi2⟩ :=
      (List.Nodup.get_inj_iff hM_fst).mp heq_map
    exact Fin.ext (congrArg (fun k : Fin (M.map Prod.fst).length => k.val) heq_fin)
  have hM_snd_val_inj : ∀ j₁ j₂ : Fin M.length, (M.get j₁).2.val = (M.get j₂).2.val → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hfin : (M.get j₁).2 = (M.get j₂).2 := Fin.ext heq
    have hj1 : j₁.val < (M.map Prod.snd).length := by simp
    have hj2 : j₂.val < (M.map Prod.snd).length := by simp
    have heq_map : (M.map Prod.snd).get ⟨j₁.val, hj1⟩ = (M.map Prod.snd).get ⟨j₂.val, hj2⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact hfin
    have heq_fin : (⟨j₁.val, hj1⟩ : Fin (M.map Prod.snd).length) = ⟨j₂.val, hj2⟩ :=
      (List.Nodup.get_inj_iff hM_snd).mp heq_map
    exact Fin.ext (congrArg (fun k : Fin (M.map Prod.snd).length => k.val) heq_fin)
  have hfind_fst : ∀ (w : Fin m) (idx : Fin M.length),
      lookupFst w = some idx → (M.get idx).1.val = w.val := by
    intro w idx h
    dsimp only [lookupFst] at h
    exact of_decide_eq_true (List.find?_some (p := fun i => decide ((M.get i).1.val = w.val)) h)
  have hfind_snd : ∀ (w : Fin m) (idx : Fin M.length),
      lookupSnd w = some idx → (M.get idx).2.val = w.val := by
    intro w idx h
    dsimp only [lookupSnd] at h
    exact of_decide_eq_true (List.find?_some (p := fun j => decide ((M.get j).2.val = w.val)) h)
  have hleft_at : ∀ y (i : Fin M.length),
      toLeft y ⟨(M.get i).1.val, by omega⟩ = y i := by
    intro y i
    have hsome : ∃ idx, lookupFst ⟨(M.get i).1.val, by omega⟩ = some idx := by
      by_contra hnone
      cases hf : lookupFst ⟨(M.get i).1.val, by omega⟩ with
      | some idx => exact hnone ⟨idx, hf⟩
      | none =>
          have hn := List.find?_eq_none.mp hf i (List.mem_finRange i)
          simp at hn
    obtain ⟨idx, hidx⟩ := hsome
    have hpred : (M.get idx).1.val = (M.get i).1.val := hfind_fst _ idx hidx
    have heqi := hM_fst_val_inj idx i hpred
    subst heqi
    dsimp only [toLeft]
    rw [hidx]
  have hright_at : ∀ z (j : Fin M.length),
      toRight z ⟨(M.get j).2.val, by omega⟩ = z j := by
    intro z j
    have hsome : ∃ idx, lookupSnd ⟨(M.get j).2.val, by omega⟩ = some idx := by
      by_contra hnone
      cases hf : lookupSnd ⟨(M.get j).2.val, by omega⟩ with
      | some idx => exact hnone ⟨idx, hf⟩
      | none =>
          have hn := List.find?_eq_none.mp hf j (List.mem_finRange j)
          simp at hn
    obtain ⟨idx, hidx⟩ := hsome
    have hpred : (M.get idx).2.val = (M.get j).2.val := hfind_snd _ idx hidx
    have heqj := hM_snd_val_inj idx j hpred
    subst heqj
    dsimp only [toRight]
    rw [hidx]
  have hleft_X2_false : ∀ y (v : Fin n), v ∈ X₂ → toLeft y ⟨v.val, by omega⟩ = false := by
    intro y v hv
    have hv_not_X1 : v ∉ X₁ := (Finset.mem_sdiff.mp hv).2
    cases hf : lookupFst ⟨v.val, by omega⟩ with
    | none => simp [toLeft, hf]
    | some idx =>
        exfalso
        have hpred : (M.get idx).1.val = v.val := hfind_fst _ idx hf
        have hv_eq : (M.get idx).1 = v := Fin.ext hpred
        have hmem := (hM_edges (M.get idx) (List.get_mem M idx)).1
        exact hv_not_X1 (hv_eq ▸ hmem)
  have hright_X1_false : ∀ z (u : Fin n), u ∈ X₁ → toRight z ⟨u.val, by omega⟩ = false := by
    intro z u hu
    cases hf : lookupSnd ⟨u.val, by omega⟩ with
    | none => simp [toRight, hf]
    | some idx =>
        exfalso
        have hpred : (M.get idx).2.val = u.val := hfind_snd _ idx hf
        have hu_eq : (M.get idx).2 = u := Fin.ext hpred
        have hmem := (hM_edges (M.get idx) (List.get_mem M idx)).2.1
        have hns := (Finset.mem_sdiff.mp hmem).2
        exact hns (hu_eq ▸ hu)
  have hsplit_X1 : ∀ y z (u : Fin n), u ∈ X₁ →
      splitAssign π k (toLeft y) (toRight z) ⟨u.val, by omega⟩ = toLeft y ⟨u.val, by omega⟩ := by
    intro y z u hu
    have hmem_l : u ∈ X₁_list := List.mem_toFinset.mp hu
    have hlt : (π.symm ⟨u.val, by omega⟩).val < k :=
      of_decide_eq_true (List.mem_filter.mp hmem_l).2
    simp [splitAssign, hlt]
  have hsplit_X2 : ∀ y z (v : Fin n), v ∈ X₂ →
      splitAssign π k (toLeft y) (toRight z) ⟨v.val, by omega⟩ = toRight z ⟨v.val, by omega⟩ := by
    intro y z v hv
    have hnot_l : v ∉ X₁_list := fun hm => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hm)
    have hge : ¬ (π.symm ⟨v.val, by omega⟩).val < k := by
      intro hlt
      exact hnot_l (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hlt⟩)
    simp [splitAssign, hge]
  let h₁ : (Fin M.length → Bool) → Bool := fun y =>
    xorFinset ((edgePairs G).toFinset.filter (fun p => p.1 ∈ X₁ ∧ p.2 ∈ X₁))
      (fun p => toLeft y ⟨p.1.val, by omega⟩ && toLeft y ⟨p.2.val, by omega⟩)
  let h₂ : (Fin M.length → Bool) → Bool := fun z =>
    xorFinset ((edgePairs G).toFinset.filter (fun p => p.1 ∈ X₂ ∧ p.2 ∈ X₂))
      (fun p => toRight z ⟨p.1.val, by omega⟩ && toRight z ⟨p.2.val, by omega⟩)
  have hip_decomp : ∀ y z : Fin M.length → Bool,
      ipGraph G (fun v : Fin n => splitAssign π k (toLeft y) (toRight z) ⟨v.val, by omega⟩) =
        (ipBool y z ^^ h₁ y ^^ h₂ z) := by
    intro y z
    let E := (edgePairs G).toFinset
    let E11 := E.filter (fun p => p.1 ∈ X₁ ∧ p.2 ∈ X₁)
    let E22 := E.filter (fun p => p.1 ∈ X₂ ∧ p.2 ∈ X₂)
    let E12 := E.filter (fun p => (p.1 ∈ X₁ ∧ p.2 ∈ X₂) ∨ (p.1 ∈ X₂ ∧ p.2 ∈ X₁))
    let fcomb : (Fin n × Fin n) → Bool := fun p =>
      splitAssign π k (toLeft y) (toRight z) ⟨p.1.val, by omega⟩ &&
      splitAssign π k (toLeft y) (toRight z) ⟨p.2.val, by omega⟩
    have hunion : E = (E11 ∪ E22) ∪ E12 := by
      ext p
      simp only [E11, E22, E12, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h1 : p.1 ∈ X₁ ∨ p.1 ∈ X₂ := by
          by_cases h : p.1 ∈ X₁
          · exact Or.inl h
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have h2 : p.2 ∈ X₁ ∨ p.2 ∈ X₂ := by
          by_cases h : p.2 ∈ X₁
          · exact Or.inl h
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        rcases h1 with ha | ha <;> rcases h2 with hb | hb
        · left; left; exact ⟨hp, ha, hb⟩
        · right; exact ⟨hp, Or.inl ⟨ha, hb⟩⟩
        · right; exact ⟨hp, Or.inr ⟨ha, hb⟩⟩
        · left; right; exact ⟨hp, ha, hb⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd12 : Disjoint E11 E22 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2.1
      have h2 := (Finset.mem_filter.mp hp2).2.1
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hd12_3 : Disjoint (E11 ∪ E22) E12 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_union.mp hp1 with h | h
      · have a := (Finset.mem_filter.mp h).2
        have b := (Finset.mem_filter.mp hp2).2
        rcases b with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Finset.mem_sdiff.mp h2).2 a.2
        · exact (Finset.mem_sdiff.mp h1).2 a.1
      · have a := (Finset.mem_filter.mp h).2
        have b := (Finset.mem_filter.mp hp2).2
        rcases b with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Finset.mem_sdiff.mp a.1).2 h1
        · exact (Finset.mem_sdiff.mp a.2).2 h2
    have he11 : xorFinset E11 fcomb = h₁ y := by
      dsimp only [h₁, xorFinset]
      congr 2
      refine Finset.prod_congr rfl fun p hp => ?_
      have hm := (Finset.mem_filter.mp hp).2
      dsimp only [fcomb]
      rw [hsplit_X1 y z p.1 hm.1, hsplit_X1 y z p.2 hm.2]
    have he22 : xorFinset E22 fcomb = h₂ z := by
      dsimp only [h₂, xorFinset]
      congr 2
      refine Finset.prod_congr rfl fun p hp => ?_
      have hm := (Finset.mem_filter.mp hp).2
      dsimp only [fcomb]
      rw [hsplit_X2 y z p.1 hm.1, hsplit_X2 y z p.2 hm.2]
    have he12 : xorFinset E12 fcomb = ipBool y z := by
      let cutEdge (i : Fin M.length) : Fin n × Fin n :=
        if (M.get i).1.val < (M.get i).2.val then ((M.get i).1, (M.get i).2) else ((M.get i).2, (M.get i).1)
      have hcut_mem : ∀ i : Fin M.length, cutEdge i ∈ E12 := by
        intro i
        have hmi := hM_edges (M.get i) (List.get_mem M i)
        have hne_val : (M.get i).1.val ≠ (M.get i).2.val := fun heq => by
          have : (M.get i).1 = (M.get i).2 := Fin.ext heq
          exact (Finset.mem_sdiff.mp hmi.2.1).2 (this ▸ hmi.1)
        dsimp only [cutEdge, E12, E]
        rw [Finset.mem_filter, List.mem_toFinset, mem_edgePairs_iff]
        split_ifs with hlt
        · exact ⟨⟨hlt, hmi.2.2⟩, Or.inl ⟨hmi.1, hmi.2.1⟩⟩
        · have hlt' : (M.get i).2.val < (M.get i).1.val := by omega
          exact ⟨⟨hlt', (G.symm _ _).trans hmi.2.2⟩, Or.inr ⟨hmi.2.1, hmi.1⟩⟩
      have hcut_inj : ∀ i₁ ∈ (Finset.univ : Finset (Fin M.length)),
          ∀ i₂ ∈ (Finset.univ : Finset (Fin M.length)),
          cutEdge i₁ = cutEdge i₂ → i₁ = i₂ := by
        intro i₁ _ i₂ _ heq
        have hi₁ := hM_edges (M.get i₁) (List.get_mem M i₁)
        have hi₂ := hM_edges (M.get i₂) (List.get_mem M i₂)
        dsimp only [cutEdge] at heq
        split_ifs at heq with h1 h2
        · exact hM_fst_val_inj i₁ i₂ (congrArg (fun p => p.1.val) heq)
        · exfalso
          have h12 : (M.get i₁).1 = (M.get i₂).2 := congrArg Prod.fst heq
          exact (Finset.mem_sdiff.mp hi₂.2.1).2 (h12 ▸ hi₁.1)
        · exfalso
          have h12 : (M.get i₁).2 = (M.get i₂).1 := congrArg Prod.fst heq
          exact (Finset.mem_sdiff.mp hi₁.2.1).2 (h12 ▸ hi₂.1)
        · exact hM_snd_val_inj i₁ i₂ (congrArg (fun p => p.1.val) heq)
      have hcut_val : ∀ i : Fin M.length, fcomb (cutEdge i) = (y i && z i) := by
        intro i
        have hmi := hM_edges (M.get i) (List.get_mem M i)
        dsimp only [cutEdge, fcomb]
        split_ifs with hlt
        · rw [hsplit_X1 y z _ hmi.1, hsplit_X2 y z _ hmi.2.1, hleft_at y i, hright_at z i]
        · rw [hsplit_X2 y z _ hmi.2.1, hsplit_X1 y z _ hmi.1, hright_at z i, hleft_at y i, Bool.and_comm]
      have hout_false : ∀ p ∈ E12, p ∉ Finset.univ.image cutEdge → fcomb p = false := by
        intro p hp hnot
        have hmem_e := (Finset.mem_filter.mp hp).1
        have hkind := (Finset.mem_filter.mp hp).2
        have hadj_p : G.adj p.1 p.2 = true := ((mem_edgePairs_iff G p).mp (List.mem_toFinset.mp hmem_e)).2
        by_contra htrue
        have hftrue : fcomb p = true := by
          cases hfp : fcomb p with
          | true => rfl
          | false => exact absurd hfp htrue
        dsimp only [fcomb] at hftrue
        rw [Bool.and_eq_true] at hftrue
        rcases hkind with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hsplit_X1 y z p.1 h1, hsplit_X2 y z p.2 h2] at hftrue
          cases hf1 : lookupFst ⟨p.1.val, by omega⟩ with
          | none =>
              have hnone := hftrue.1
              dsimp only [toLeft] at hnone
              rw [hf1] at hnone
              cases hnone
          | some i =>
              cases hf2 : lookupSnd ⟨p.2.val, by omega⟩ with
              | none =>
                  have hnone := hftrue.2
                  dsimp only [toRight] at hnone
                  rw [hf2] at hnone
                  cases hnone
              | some j =>
                  have hp1 : (M.get i).1 = p.1 := Fin.ext (hfind_fst _ i hf1)
                  have hp2 : (M.get j).2 = p.2 := Fin.ext (hfind_snd _ j hf2)
                  have hij : i = j := by
                    by_contra hne
                    have hcross_ij := hM_cross (M.get i) (List.get_mem M i) (M.get j) (List.get_mem M j)
                      (fun heq => hne (hM_fst_val_inj i j (congrArg (fun q => q.1.val) heq)))
                    rw [hp1, hp2, hadj_p] at hcross_ij; cases hcross_ij
                  subst hij
                  have hlt_p := ((mem_edgePairs_iff G p).mp (List.mem_toFinset.mp hmem_e)).1
                  apply hnot
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  dsimp only [cutEdge]
                  split_ifs with hlt
                  · exact Prod.ext hp1 hp2
                  · exfalso; rw [hp1, hp2] at hlt; exact hlt hlt_p
        · rw [hsplit_X2 y z p.1 h1, hsplit_X1 y z p.2 h2] at hftrue
          cases hf2 : lookupSnd ⟨p.1.val, by omega⟩ with
          | none =>
              have hnone := hftrue.1
              dsimp only [toRight] at hnone
              rw [hf2] at hnone
              cases hnone
          | some j =>
              cases hf1 : lookupFst ⟨p.2.val, by omega⟩ with
              | none =>
                  have hnone := hftrue.2
                  dsimp only [toLeft] at hnone
                  rw [hf1] at hnone
                  cases hnone
              | some i =>
                  have hp1 : (M.get j).2 = p.1 := Fin.ext (hfind_snd _ j hf2)
                  have hp2 : (M.get i).1 = p.2 := Fin.ext (hfind_fst _ i hf1)
                  have hij : i = j := by
                    by_contra hne
                    have hcross_ij := hM_cross (M.get i) (List.get_mem M i) (M.get j) (List.get_mem M j)
                      (fun heq => hne (hM_fst_val_inj i j (congrArg (fun q => q.1.val) heq)))
                    rw [hp2, hp1, (G.symm p.1 p.2).symm, hadj_p] at hcross_ij; cases hcross_ij
                  subst hij
                  have hlt_p := ((mem_edgePairs_iff G p).mp (List.mem_toFinset.mp hmem_e)).1
                  apply hnot
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  dsimp only [cutEdge]
                  split_ifs with hlt
                  · exfalso; rw [hp2, hp1] at hlt; omega
                  · exact Prod.ext hp1 hp2
      have hsub_img : Finset.univ.image cutEdge ⊆ E12 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact hcut_mem i
      have hsgn_eq : sgn (xorFinset E12 fcomb) = sgn (ipBool y z) := by
        rw [sgn_xorFinset, ipBool, sgn_xorFinset]
        rw [← Finset.prod_sdiff hsub_img]
        have hsdiff1 : ∏ p ∈ E12 \ Finset.univ.image cutEdge, sgn (fcomb p) = 1 :=
          Finset.prod_eq_one fun p hp => by
            obtain ⟨hp12, hpimg⟩ := Finset.mem_sdiff.mp hp
            rw [hout_false p hp12 hpimg]; rfl
        rw [hsdiff1, one_mul, Finset.prod_image hcut_inj]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hcut_val]
      have eq_of_sgn_eq : ∀ a b : Bool, sgn a = sgn b → a = b := fun a b h => by
        cases a <;> cases b <;> first | rfl | cases h
      exact eq_of_sgn_eq _ _ hsgn_eq
    have hsgn_total : sgn (ipGraph G (fun v : Fin n => splitAssign π k (toLeft y) (toRight z) ⟨v.val, by omega⟩)) =
        sgn (ipBool y z ^^ h₁ y ^^ h₂ z) := by
      dsimp only [ipGraph]
      rw [sgn_xorFinset]
      change (∏ p ∈ E, sgn (fcomb p)) = _
      rw [hunion, Finset.prod_union hd12_3, Finset.prod_union hd12]
      have he11' : (∏ p ∈ E11, sgn (fcomb p)) = sgn (h₁ y) := by rw [← he11, sgn_xorFinset]
      have he22' : (∏ p ∈ E22, sgn (fcomb p)) = sgn (h₂ z) := by rw [← he22, sgn_xorFinset]
      have he12' : (∏ p ∈ E12, sgn (fcomb p)) = sgn (ipBool y z) := by rw [← he12, sgn_xorFinset]
      change (∏ p ∈ E11, sgn (fcomb p)) * (∏ p ∈ E22, sgn (fcomb p)) * (∏ p ∈ E12, sgn (fcomb p)) = _
      rw [he11', he22', he12', sgn_xor, sgn_xor]
      ring
    have eq_of_sgn_eq : ∀ a b : Bool, sgn a = sgn b → a = b := fun a b h => by
      cases a <;> cases b <;> first | rfl | cases h
    exact eq_of_sgn_eq _ _ hsgn_total
  obtain ⟨hfals, hdl_all⟩ := qobdd_extracts_winning_strategy P
  obtain ⟨hdl_len, hdl_rules⟩ := hdl_all n
  let dl := extractQOBDDDecisionList P n
  obtain ⟨rdl, hrdl_len, hrdl_eval⟩ :=
    obddDecisionList_to_rectDecisionList dl hdl_rules hk_le toLeft toRight
  have hrdl_comp : ∀ y z : Fin M.length → Bool,
      rdl.eval y z = (ipBool y z ^^ (fun u => !(h₁ u)) y ^^ h₂ z) := by
    intro y z
    rw [hrdl_eval]
    have houter := extractQOBDDUnivStrategy_outermost P hspec.1
      (fun u' hu' => by rw [hspec.2.1 u' hu']) (finToQAssign (splitAssign π k (toLeft y) (toRight z)))
    rw [qAssignToFin_finToQAssign] at houter
    change dl.eval (splitAssign π k (toLeft y) (toRight z)) = _
    rw [← houter, ipExpanderQBF_univ_strategy_eq_neg_ip n (extractQOBDDUnivStrategy P) hfals]
    have heq_sub : (fun v : Fin n => finToQAssign (splitAssign π k (toLeft y) (toRight z)) v.val) =
        (fun v : Fin n => splitAssign π k (toLeft y) (toRight z) ⟨v.val, by omega⟩) := by
      funext v
      dsimp only [finToQAssign]
      split_ifs with hlt
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le v.isLt hnm) hlt
    rw [heq_sub, hip_decomp y z]
    dsimp only
    cases (ipBool y z) <;> cases (h₁ y) <;> cases (h₂ z) <;> rfl
  have hpow_lb := ip_rectDecisionList_length_lb M.length (fun u => !(h₁ u)) h₂ rdl hrdl_comp
  have hdl_len' : dl.length ≤ P.lineCount + 1 := hdl_len
  have hdl_sub : dl.length - 1 ≤ P.lineCount := by omega
  have hline_sz : P.lineCount ≤ P.totalSize := qobddSteps_lineCount_le_totalSize P
  have hmax_sz : P.maxWidth ≤ P.totalSize := P.maxWidth_le_totalSize
  have hrdl_le_tot : rdl.length ≤ P.totalSize ^ 2 + 1 := by
    have hmul : P.maxWidth * (dl.length - 1) ≤ P.totalSize * P.totalSize :=
      Nat.mul_le_mul hmax_sz (le_trans hdl_sub hline_sz)
    rw [← Nat.pow_two] at hmul
    omega
  have hsq_le : rdl.length ^ 2 ≤ (P.totalSize ^ 2 + 1) ^ 2 := Nat.pow_le_pow_left hrdl_le_tot 2
  have hm_div : n / (8 * 286 ^ 2) ≤ M.length := by
    have h1 : n / 4 ≤ 2 * 286 ^ 2 * M.length := by omega
    have h2 : (n / (8 * 286 ^ 2)) * (8 * 286 ^ 2) ≤ n := Nat.div_mul_le_self n _
    have h3 : (n / (8 * 286 ^ 2)) * (2 * 286 ^ 2) ≤ n / 4 := by
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    nlinarith
  have hpow_mono : 2 ^ (n / (8 * 286 ^ 2)) ≤ 2 ^ M.length :=
    Nat.pow_le_pow_right (by omega) hm_div
  exact le_trans (le_trans hpow_mono hpow_lb) hsq_le

/-- **Superpolynomial Impossibility Corollary (Theorem 9):**
No polynomial `A * (n + 2) ^ k` can upper-bound the minimum `QOBDDProof` size of
`ipExpanderQBF n` across all `n ≥ 144`. -/
theorem ms21_theorem9_qobdd_superpoly (A k : Nat) :
    ¬ (∀ n : Nat, 144 ≤ n → ∃ (m : Nat) (hm : pcnfVarBound (ipExpanderQBF n) ≤ m)
      (π : Equiv.Perm (Fin m)) (P : QOBDDProof (ipExpanderQBF n) m hm π),
      P.totalSize ≤ A * (n + 2) ^ k) := by
  intro hpoly
  let C : Nat := 8 * 286 ^ 2
  let polyVal : Nat → Nat := fun t => (A * (C * (t + 1) + 2) ^ k) ^ 2 + 1
  have hle : ∀ t : Nat, 2 ^ t ≤ (polyVal t) ^ 2 := by
    intro t
    have hn : 144 ≤ C * (t + 1) := by dsimp [C]; omega
    obtain ⟨m, hm, π, P, hsz⟩ := hpoly (C * (t + 1)) hn
    have hlb := ms21_theorem9_qobdd_exp_lower_bound (C * (t + 1)) hn m hm π P
    have hdiv : (C * (t + 1)) / C = t + 1 := Nat.mul_div_right (t + 1) (by dsimp [C]; omega)
    have ht_le : t ≤ (C * (t + 1)) / (8 * 286 ^ 2) := by change t ≤ (C * (t + 1)) / C; rw [hdiv]; omega
    have hpow : 2 ^ t ≤ 2 ^ ((C * (t + 1)) / (8 * 286 ^ 2)) := Nat.pow_le_pow_right (by omega) ht_le
    have hsz2 : (P.totalSize ^ 2 + 1) ^ 2 ≤ (polyVal t) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pow_le_pow_left hsz 2)) 2
    exact le_trans (le_trans hpow hlb) hsz2
  have hpoly_deg : ∃ A' k' : Nat, ∀ t : Nat, (polyVal t) ^ 2 ≤ A' * (t + 2) ^ k' := by
    refine ⟨((A + 1) * (C + 2) ^ k + 1) ^ 4, 4 * k + 1, fun t => ?_⟩
    have h1 : C * (t + 1) + 2 ≤ (C + 2) * (t + 2) := by
      have : C * (t + 1) ≤ C * (t + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : (C * (t + 1) + 2) ^ k ≤ ((C + 2) * (t + 2)) ^ k := Nat.pow_le_pow_left h1 k
    have h3 : A * (C * (t + 1) + 2) ^ k ≤ (A + 1) * (C + 2) ^ k * (t + 2) ^ k := by
      calc
        A * (C * (t + 1) + 2) ^ k ≤ (A + 1) * ((C + 2) * (t + 2)) ^ k :=
          Nat.mul_le_mul (by omega) h2
        _ = (A + 1) * (C + 2) ^ k * (t + 2) ^ k := by rw [Nat.mul_pow]; ring
    have ht1 : 1 ≤ (t + 2) ^ k := Nat.one_le_pow k (t + 2) (by omega)
    have h4 : (A * (C * (t + 1) + 2) ^ k) ^ 2 ≤
        ((A + 1) * (C + 2) ^ k) ^ 2 * (t + 2) ^ (2 * k) := by
      calc
        (A * (C * (t + 1) + 2) ^ k) ^ 2 ≤ (((A + 1) * (C + 2) ^ k) * (t + 2) ^ k) ^ 2 :=
          Nat.pow_le_pow_left h3 2
        _ = ((A + 1) * (C + 2) ^ k) ^ 2 * ((t + 2) ^ k) ^ 2 := Nat.mul_pow _ _ 2
        _ = ((A + 1) * (C + 2) ^ k) ^ 2 * (t + 2) ^ (2 * k) := by
          rw [← Nat.pow_mul, show k * 2 = 2 * k by omega]
    have ht2 : 1 ≤ (t + 2) ^ (2 * k) := Nat.one_le_pow (2 * k) (t + 2) (by omega)
    have h5 : polyVal t ≤ (((A + 1) * (C + 2) ^ k) ^ 2 + 1) * (t + 2) ^ (2 * k) := by
      dsimp only [polyVal]; nlinarith
    have h6 : (polyVal t) ^ 2 ≤ (((A + 1) * (C + 2) ^ k) ^ 2 + 1) ^ 2 * (t + 2) ^ (4 * k) := by
      calc
        (polyVal t) ^ 2 ≤ ((((A + 1) * (C + 2) ^ k) ^ 2 + 1) * (t + 2) ^ (2 * k)) ^ 2 :=
          Nat.pow_le_pow_left h5 2
        _ = (((A + 1) * (C + 2) ^ k) ^ 2 + 1) ^ 2 * ((t + 2) ^ (2 * k)) ^ 2 := Nat.mul_pow _ _ 2
        _ = (((A + 1) * (C + 2) ^ k) ^ 2 + 1) ^ 2 * (t + 2) ^ (4 * k) := by
          rw [← Nat.pow_mul, show 2 * k * 2 = 4 * k by omega]
    have h7 : (((A + 1) * (C + 2) ^ k) ^ 2 + 1) ^ 2 ≤ ((A + 1) * (C + 2) ^ k + 1) ^ 4 := by
      let z := (A + 1) * (C + 2) ^ k
      change (z ^ 2 + 1) ^ 2 ≤ (z + 1) ^ 4
      have h1z : (z ^ 2 + 1) ^ 2 = z ^ 4 + 2 * z ^ 2 + 1 := by ring
      have h2z : (z + 1) ^ 4 = z ^ 4 + 4 * z ^ 3 + 6 * z ^ 2 + 4 * z + 1 := by ring
      rw [h1z, h2z]; omega
    have h8 : (t + 2) ^ (4 * k) ≤ (t + 2) ^ (4 * k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h6 (Nat.mul_le_mul h7 h8)
  obtain ⟨A', k', hbd⟩ := hpoly_deg
  have hfinal : ∀ t : Nat, 2 ^ t ≤ A' * (t + 2) ^ k' := fun t => le_trans (hle t) (hbd t)
  have hsq_lt : ∀ x : Nat, 5 ≤ x → x * x < 2 ^ x := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
        by_cases hx5 : x = 4
        · subst hx5; decide
        · have hx' : 5 ≤ x := by omega
          have ih' := ih hx'
          have h2 : 2 * x + 1 < x * x := by nlinarith
          have h3 : (x + 1) * (x + 1) < 2 * (x * x) := by nlinarith
          have hpow : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
  have hlarge : ∃ T : Nat, A' * (T + 2) ^ k' < 2 ^ T := by
    let x : Nat := A' + 2 * k' + 5
    refine ⟨2 ^ x, ?_⟩
    have hx5 : 5 ≤ x := by omega
    have hxsq : x * x < 2 ^ x := hsq_lt x hx5
    have hA : A' < 2 ^ (A' + 1) := lt_trans (Nat.lt_succ_self A') Nat.lt_two_pow_self
    have hx1 : 1 ≤ x := by omega
    have hT2 : 2 ^ x + 2 ≤ 2 ^ (x + 1) := by
      have h2le : 2 ≤ 2 ^ x := by
        have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hx1
        simpa using h
      have hsucc : 2 ^ (x + 1) = 2 ^ x + 2 ^ x := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hT2pow : (2 ^ x + 2) ^ k' ≤ 2 ^ ((x + 1) * k') := by
      have hp := Nat.pow_le_pow_left hT2 k'
      rwa [← Nat.pow_mul] at hp
    have hexp : A' + 1 + (x + 1) * k' ≤ x * x := by
      dsimp only [x]
      nlinarith
    have hcomb1 : A' * (2 ^ x + 2) ^ k' < 2 ^ (A' + 1) * 2 ^ ((x + 1) * k') := by
      have hpos : 0 < (2 ^ x + 2) ^ k' := by positivity
      calc
        A' * (2 ^ x + 2) ^ k' < 2 ^ (A' + 1) * (2 ^ x + 2) ^ k' :=
          Nat.mul_lt_mul_of_pos_right hA hpos
        _ ≤ 2 ^ (A' + 1) * 2 ^ ((x + 1) * k') := Nat.mul_le_mul_left _ hT2pow
    have hcomb2 : 2 ^ (A' + 1) * 2 ^ ((x + 1) * k') ≤ 2 ^ (x * x) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp
    have hcomb3 : 2 ^ (x * x) < 2 ^ (2 ^ x) :=
      Nat.pow_lt_pow_right (by omega) hxsq
    exact lt_trans (lt_of_lt_of_le hcomb1 hcomb2) hcomb3
  obtain ⟨T, hT⟩ := hlarge
  exact absurd (hfinal T) (Nat.not_le.mpr hT)

end PNP.MS21RectangleAndExpanderIPLB
