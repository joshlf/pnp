/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Sqrt
import PNP.CC18MultiOutputBPAndFind1Core
import PNP.CC18PairwiseEqualityAdversaryCore
/-!
# `Memory` Time-Space Tradeoff (`Theorem 3`), Hypergeometric `Lemma 4`, & Card-Index `Lemma 5` (`CC18`)
Formalizes Sections 4–5 of Amit Chakrabarti & Yining Chen, *"Time-Space Tradeoffs for the Memory Game"*,
Dartmouth CS `TR2018-860`, `arXiv:1712.01330v2` (`https://arxiv.org/abs/1712.01330`,
`https://doi.org/10.48550/arXiv.1712.01330`): Las Vegas multi-output QBPs & Yao/Markov extraction,
uniform random-pairing `(2n - 1)!!` decks across ALL `R ≥ n`, zero-black-box hypergeometric `Lemma 4`,
repaired card-index `Lemma 5` (`[CC18-E2..E7]`, zero `R - r` division), read floor `n ≤ T`, & `Theorem 3`.
-/
set_option autoImplicit false
namespace PNP.CC18MemoryTimeSpaceTradeoffTheorem
open scoped BigOperators Classical
open Finset Nat PNP.CC18MultiOutputBPAndFind1Core PNP.CC18MultiOutputBPAndFind1Core.StageDT
open PNP.CC18PairwiseEqualityAdversaryCore

/-! ## Section 1: Las Vegas Multi-Output QBPs, Yao/Markov Extraction, & Las Vegas `Find1` -/
/-- Las Vegas space-`S` multi-output branching program: finite rational distribution over space-`S`
programs `(P, len)` halting silently after `len x` steps on input `x`. -/
structure LasVegasMultiOutQBP (N : ℕ) (D Out St : Type*) [Fintype St] (S : ℕ) where
  entries : List (ℚ × (MultiOutQBP N D Out St × ((Fin N → D) → ℕ)))
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  sum_one : (entries.map Prod.fst).sum = 1
  hasSpace : ∀ e ∈ entries, e.2.1.HasSpace S
  halt_silent : ∀ e ∈ entries, ∀ (x : Fin N → D) (k : ℕ), e.2.2 x ≤ k →
    e.2.1.emitList k (e.2.1.run x k) (x (e.2.1.query k (e.2.1.run x k))) = []
namespace LasVegasMultiOutQBP
variable {N S : ℕ} {D Out St : Type*}
/-- Expected running time of `LV` on input `x`. -/
def expTime [Fintype St] (LV : LasVegasMultiOutQBP N D Out St S) (x : Fin N → D) : ℚ :=
  (LV.entries.map fun e => e.1 * (e.2.2 x : ℚ)).sum
/-- `LV` is zero-error on `X` for `Spec` iff every realization satisfies `Spec`. -/
def ZeroErrorOn [Fintype St] (LV : LasVegasMultiOutQBP N D Out St S) (X : Finset (Fin N → D))
    (Spec : (Fin N → D) → List Out → Prop) : Prop :=
  ∀ e ∈ LV.entries, ∀ x ∈ X, Spec x (e.2.1.outputsList (e.2.2 x) x)
private theorem stageList_eq_nil_of_silent (P : MultiOutQBP N D Out St) (x : Fin N → D) (t_halt : ℕ)
    (hsil : ∀ k, t_halt ≤ k → P.emitList k (P.run x k) (x (P.query k (P.run x k))) = []) :
    ∀ t₀ d, t_halt ≤ t₀ → P.stageList t₀ d (P.run x t₀) x = []
  | _, 0, _ => rfl
  | t₀, d + 1, hle => by
      dsimp only [MultiOutQBP.stageList]; rw [hsil t₀ hle, List.nil_append, show P.next t₀ (P.run x t₀)
        (x (P.query t₀ (P.run x t₀))) = P.run x (t₀ + 1) by simp [MultiOutQBP.run, MultiOutQBP.runFrom]]
      exact stageList_eq_nil_of_silent P x t_halt hsil (t₀ + 1) d (by omega)
private theorem outputsList_eq_of_ge_halt (P : MultiOutQBP N D Out St) (x : Fin N → D) {t_halt T : ℕ}
    (hle : t_halt ≤ T) (hsil : ∀ k, t_halt ≤ k → P.emitList k (P.run x k) (x (P.query k (P.run x k))) = []) :
    P.outputsList T x = P.outputsList t_halt x := by
  unfold MultiOutQBP.outputsList; rw [show T = t_halt + (T - t_halt) by omega, P.stageList_add, Nat.zero_add]
  exact (congrArg _ (stageList_eq_nil_of_silent P x t_halt hsil t_halt (T - t_halt) le_rfl)).trans (List.append_nil _)
private theorem list_map_sum_le {α : Type*} (f g : α → ℚ) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ g a) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | a :: L, h => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self) (list_map_sum_le f g L fun b hb => h b (List.mem_cons_of_mem _ hb))
private theorem list_mul_sum_eq {α : Type*} (c : ℚ) (f : α → ℚ) :
    ∀ L : List α, c * (L.map f).sum = (L.map fun a => c * f a).sum
  | [] => by simp
  | a :: L => by simp only [List.map_cons, List.sum_cons, mul_add, list_mul_sum_eq c f L]
private theorem sum_list_map_finset_comm {α β : Type*} (S : Finset β) (g : α → β → ℚ) :
    ∀ L : List α, (L.map fun a => ∑ b ∈ S, g a b).sum = ∑ b ∈ S, (L.map fun a => g a b).sum
  | [] => by simp
  | a :: L => by simp only [List.map_cons, List.sum_cons, sum_list_map_finset_comm S g L, sum_add_distrib]
private theorem exists_mem_le_of_weighted_sum_le {α : Type*} (L : List (ℚ × α)) (f : α → ℚ) (B : ℚ)
    (hnn : ∀ e ∈ L, 0 ≤ e.1) (hsum : (L.map Prod.fst).sum = 1)
    (havg : (L.map fun e => e.1 * f e.2).sum ≤ B) : ∃ e ∈ L, f e.2 ≤ B := by
  by_contra hall; push Not at hall; have haux : ∀ M : List (ℚ × α), (∀ e ∈ M, 0 ≤ e.1) → (∀ e ∈ M, B < f e.2) →
      B * (M.map Prod.fst).sum ≤ (M.map fun e => e.1 * f e.2).sum ∧
      (0 < (M.map Prod.fst).sum → B * (M.map Prod.fst).sum < (M.map fun e => e.1 * f e.2).sum) := fun M => by
    induction M with
    | nil => simp
    | cons e M ih =>
        intro h1 h2; have he0 := h1 e List.mem_cons_self; have heB := h2 e List.mem_cons_self
        have ⟨hle, hlt⟩ := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        have hM0 : 0 ≤ (M.map Prod.fst).sum := List.sum_nonneg fun r hr => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact h1 x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, mul_add]; refine ⟨by nlinarith, fun hpos => ?_⟩
        by_cases hepos : 0 < e.1
        · nlinarith
        · have hez : e.1 = 0 := le_antisymm (not_lt.mp hepos) he0; have := hlt (by linarith); nlinarith
  have hgt := (haux L hnn hall).2 (by linarith); rw [hsum, mul_one] at hgt; linarith
/-- **Yao/Markov `9/10`-Accuracy Extraction:** Any zero-error Las Vegas space-`S` program with expected
time `≤ T_avg` on `X` gives a deterministic space-`S` program of length `10 * T_avg` on `X'' ⊆ X` (`9|X| ≤ 10|X''|`). -/
theorem lasVegas_markov_yao_det_extraction [Fintype St] (LV : LasVegasMultiOutQBP N D Out St S)
    {X : Finset (Fin N → D)} {Spec : (Fin N → D) → List Out → Prop} {T_avg : ℕ}
    (hZero : LV.ZeroErrorOn X Spec) (hExp : ∀ x ∈ X, LV.expTime x ≤ (T_avg : ℚ)) :
    ∃ (P : MultiOutQBP N D Out St) (X'' : Finset (Fin N → D)),
      P.HasSpace S ∧ X'' ⊆ X ∧ 9 * X.card ≤ 10 * X''.card ∧ ∀ x ∈ X'', Spec x (P.outputsList (10 * T_avg) x) := by
  let badC (len : (Fin N → D) → ℕ) : ℕ := (X.filter fun x => 10 * T_avg < len x).card
  let c : ℚ := if T_avg = 0 then 1 else 10 * (T_avg : ℚ)
  have hmark : c * (LV.entries.map fun e => e.1 * (badC e.2.2 : ℚ)).sum ≤ (X.card : ℚ) * (T_avg : ℚ) := by
    refine (?_ : _ ≤ (LV.entries.map fun e => ∑ x ∈ X, e.1 * (e.2.2 x : ℚ)).sum).trans (by
      rw [sum_list_map_finset_comm]; exact (sum_le_sum fun x hx => by simpa [expTime] using hExp x hx).trans (by simp))
    rw [list_mul_sum_eq]; refine list_map_sum_le _ _ LV.entries fun e he => ?_
    have hce : (badC e.2.2 : ℚ) = ∑ x ∈ X, if 10 * T_avg < e.2.2 x then (1 : ℚ) else 0 := by
      dsimp only [badC]; rw [card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [show c * (e.1 * (badC e.2.2 : ℚ)) = e.1 * (c * (badC e.2.2 : ℚ)) by ring, ← mul_sum, hce, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (LV.nonneg e he); split_ifs with hlt
    · rw [mul_one]; dsimp only [c]; split_ifs with h0
      · exact_mod_cast (by omega : 1 ≤ e.2.2 x)
      · exact_mod_cast hlt.le
    · simp
  have havg_bad : (LV.entries.map fun e => e.1 * (badC e.2.2 : ℚ)).sum ≤ (X.card : ℚ) / 10 := by
    dsimp only [c] at hmark; split_ifs at hmark with h0
    · subst h0; simp only [one_mul, Nat.cast_zero, mul_zero] at hmark
      linarith [div_nonneg (Nat.cast_nonneg (α := ℚ) X.card) (by norm_num : (0 : ℚ) ≤ 10)]
    · have : (0 : ℚ) < (T_avg : ℚ) := (by exact_mod_cast (by omega : 0 < T_avg)); nlinarith
  obtain ⟨e, he, hbad⟩ := exists_mem_le_of_weighted_sum_le LV.entries (fun a => (badC a.2 : ℚ))
    ((X.card : ℚ) / 10) LV.nonneg LV.sum_one havg_bad
  let X'' := X.filter fun x => e.2.2 x ≤ 10 * T_avg; have hpart : X''.card + badC e.2.2 = X.card := by
    rw [show badC e.2.2 = (X.filter fun x => ¬ (e.2.2 x ≤ 10 * T_avg)).card by
      dsimp only [badC]; congr 1; ext x; simp [not_le]]; exact card_filter_add_card_filter_not _
  have h10b : 10 * badC e.2.2 ≤ X.card := by exact_mod_cast (by linarith : (10 : ℚ) * (badC e.2.2 : ℚ) ≤ X.card)
  refine ⟨e.2.1, X'', LV.hasSpace e he, filter_subset _ _, by omega, fun x hx => ?_⟩
  rw [outputsList_eq_of_ge_halt e.2.1 x (mem_filter.mp hx).2 (LV.halt_silent e he x)]
  exact hZero e he x (mem_filter.mp hx).1
end LasVegasMultiOutQBP
/-- **`Theorem 1` Las Vegas (`OrderedFind1`):** For `n ≥ 48`, `(1/10000) n² ≤ (S + ⌈log₂ n⌉ + 1) T_avg`. -/
theorem cc18_thm1_find1_las_vegas_timespace_lb {n S T_avg : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (LV : LasVegasMultiOutQBP n (Fin n) (Fin n) St S)
    (hZero : LV.ZeroErrorOn (PermInputs n) fun x out => out.map x = List.finRange n)
    (hExp : ∀ x ∈ PermInputs n, LV.expTime x ≤ (T_avg : ℚ)) :
    (1 / 10000 : ℚ) * (n : ℚ) ^ 2 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T_avg : ℚ) := by
  obtain ⟨P, X'', hSp, hSub, hAcc, hCorr⟩ := LV.lasVegas_markov_yao_det_extraction hZero hExp
  have h1 := cc18_thm1_orderedFind1_9_10_timespace_lb hn P hSp X'' hSub hAcc hCorr
  rw [show ((10 * T_avg : ℕ) : ℚ) = 10 * (T_avg : ℚ) by push_cast; ring] at h1; linarith

/-! ## Section 2: Uniform Random Pairing `(2n - 1)!!` Input Space Across ALL `R ≥ n` -/
private theorem card_perm_compl {N : ℕ} (S : Finset (Fin N)) :
    (univ : Finset (Equiv.Perm {i : Fin N // i ∉ S})).card = factorial (N - S.card) := by
  rw [card_univ, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
private theorem card_queriedSet_eq {N r : ℕ} {D α : Type*} {T : StageDT N D α}
    (h : T.IsUniformNoRepeat r ∅) (x : Fin N → D) : (T.queriedSet x).card = r :=
  (List.toFinset_card_of_nodup (h.queriedList_props x).2.1).trans (h.queriedList_props x).1
private theorem matching_edge_eq_of_endpoint_eq {n : ℕ} {M : PerfectMatching n} {e₁ e₂ : CardPair n}
    (h1 : e₁ ∈ M.edges) (h2 : e₂ ∈ M.edges)
    (hv : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) : e₁ = e₂ := by
  have hm1 := (M.mem_edges_iff e₁).mp h1; have hm2 := (M.mem_edges_iff e₂).mp h2; rcases hv with h | h | h | h
  · exact Subtype.ext (Prod.ext h (hm1.symm.trans (h ▸ hm2)))
  · exact (lt_asymm e₁.2 (by rw [h, show e₁.1.2 = e₂.1.1 by rw [← hm1, h, ← hm2, M.invol]]; exact e₂.2)).elim
  · exact (lt_asymm e₂.2 (by rw [← h, show e₂.1.2 = e₁.1.1 by rw [← hm2, ← h, ← hm1, M.invol]]; exact e₁.2)).elim
  · exact Subtype.ext (Prod.ext (by rw [← M.invol e₁.1.1, hm1, h, ← hm2, M.invol]) h)
/-- Valid Memory decks over `2 * n` cards and `R` values (`R ≥ n`, including `R = n`). -/
noncomputable def ValidMemoryInputs (n R : ℕ) : Finset (Fin (2 * n) → Fin R) :=
  univ.filter fun x => ∃ M : PerfectMatching n, ValQueryDT.IsDeckOf x M
/-- A valid deck uniquely determines its underlying perfect matching. -/
theorem isDeckOf_unique {n R : ℕ} {x : Fin (2 * n) → Fin R} {M₁ M₂ : PerfectMatching n}
    (h1 : ValQueryDT.IsDeckOf x M₁) (h2 : ValQueryDT.IsDeckOf x M₂) : M₁ = M₂ := by
  ext i; exact congrArg Fin.val
    (((h2 i (M₁.mate i)).mp ((h1 i (M₁.mate i)).mpr (Or.inr rfl))).resolve_left (M₁.no_fix i).symm).symm
/-- Conjugating a deck by a card permutation `σ` conjugates its matching by `σ`. -/
theorem isDeckOf_conj {n R : ℕ} {x : Fin (2 * n) → Fin R} {M : PerfectMatching n}
    (σ : Equiv.Perm (Fin (2 * n))) (hd : ValQueryDT.IsDeckOf x M) : ValQueryDT.IsDeckOf (x ∘ σ) (M.conj σ) :=
  fun i j => (hd (σ i) (σ j)).trans
    ⟨fun h => h.elim (fun h1 => Or.inl (σ.injective h1)) fun h2 => Or.inr (by simp [PerfectMatching.conj, h2]),
     fun h => h.elim (fun h1 => Or.inl (by rw [h1]))
       fun h2 => Or.inr (by simp only [PerfectMatching.conj] at h2; rw [← h2, σ.apply_symm_apply])⟩
/-- Unique matching realized by a valid Memory deck `x ∈ ValidMemoryInputs n R`. -/
noncomputable def matchingOf {n R : ℕ} {x : Fin (2 * n) → Fin R} (hx : x ∈ ValidMemoryInputs n R) :
    PerfectMatching n := (mem_filter.mp hx).2.choose
/-- Specification: `x` is a valid deck of `matchingOf hx`. -/
theorem isDeckOf_matchingOf {n R : ℕ} {x : Fin (2 * n) → Fin R} (hx : x ∈ ValidMemoryInputs n R) :
    ValQueryDT.IsDeckOf x (matchingOf hx) := (mem_filter.mp hx).2.choose_spec
/-- Characterization: if `IsDeckOf x M` then `matchingOf hx = M`. -/
theorem matchingOf_eq_of_isDeckOf {n R : ℕ} {x : Fin (2 * n) → Fin R} (hx : x ∈ ValidMemoryInputs n R)
    {M : PerfectMatching n} (hM : ValQueryDT.IsDeckOf x M) : matchingOf hx = M :=
  isDeckOf_unique (isDeckOf_matchingOf hx) hM
/-- Exact fiber cardinality: for every matching `M`, `|{x : Fin (2n) → Fin R | IsDeckOf x M}| = (R)_n`. -/
theorem card_decksOf_eq {n R : ℕ} (M : PerfectMatching n) :
    (univ.filter fun x : Fin (2 * n) → Fin R => ValQueryDT.IsDeckOf x M).card = descFactorial R n := by
  let E := {e : CardPair n // e ∈ M.edges}; rw [show descFactorial R n = (univ : Finset (E ↪ Fin R)).card by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, M.card_edges]]
  refine card_bij (t := (univ : Finset (E ↪ Fin R)))
    (fun x hx => ⟨fun e => x e.1.1.1, fun e₁ e₂ he => Subtype.ext (by
      rcases ((mem_filter.mp hx).2 e₁.1.1.1 e₂.1.1.1).mp he with h1 | h2
      · exact matching_edge_eq_of_endpoint_eq e₁.2 e₂.2 (Or.inl h1)
      · exact matching_edge_eq_of_endpoint_eq e₁.2 e₂.2
          (Or.inr (Or.inr (Or.inl (((M.mem_edges_iff e₁.1).mp e₁.2).symm.trans h2)))))⟩)
    (fun _ _ => mem_univ _) (fun x₁ h1 x₂ h2 h => funext fun i => by
      let e := CardPair.mkOfNe (M.no_fix i).symm; have heM : e ∈ M.edges := (M.mkOfNe_mem_edges_iff _).mpr rfl
      have hi1 : e.1.1 = i ∨ M.mate e.1.1 = i := by
        dsimp only [e, CardPair.mkOfNe]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (M.invol i)
      exact (((mem_filter.mp h1).2 _ _).mpr hi1).symm.trans
        ((congrArg (fun f : E ↪ Fin R => f ⟨e, heM⟩) h).trans (((mem_filter.mp h2).2 _ _).mpr hi1)))
    (fun f _ => ⟨fun i => f ⟨CardPair.mkOfNe (M.no_fix i).symm, (M.mkOfNe_mem_edges_iff _).mpr rfl⟩,
      mem_filter.mpr ⟨mem_univ _, fun i j => by
        rw [f.injective.eq_iff, Subtype.mk.injEq, CardPair.mkOfNe_eq_iff]
        exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => Or.inl h1) fun ⟨_, h2⟩ => Or.inr h2,
          fun h => h.elim (fun h1 => Or.inl ⟨h1, by rw [h1]⟩) fun h2 => Or.inr ⟨by rw [← h2, M.invol], h2⟩⟩⟩,
      Function.Embedding.ext fun ⟨e, he⟩ => congrArg f (Subtype.ext (by
        have hm := (M.mem_edges_iff e).mp he; dsimp only [CardPair.mkOfNe]; split_ifs with hlt
        · exact Subtype.ext (Prod.ext rfl hm)
        · exact (hlt (hm.symm ▸ e.2)).elim))⟩)
/-- Exact total cardinality `|ValidMemoryInputs n R| = (R)_n · (2n - 1)!!` across ALL `R ≥ n`. -/
theorem card_validMemoryInputs (n R : ℕ) : (ValidMemoryInputs n R).card = descFactorial R n * doubleFact n := by
  rw [show ValidMemoryInputs n R = (PerfectMatching.AllMatchings n).biUnion fun M =>
        univ.filter fun x : Fin (2 * n) → Fin R => ValQueryDT.IsDeckOf x M by
      ext x; simp [ValidMemoryInputs, PerfectMatching.AllMatchings],
    card_biUnion (t := fun M => univ.filter fun x : Fin (2 * n) → Fin R => ValQueryDT.IsDeckOf x M)
      fun M₁ _ M₂ _ hne => disjoint_left.mpr fun x h1 h2 =>
        hne (isDeckOf_unique (mem_filter.mp h1).2 (mem_filter.mp h2).2),
    sum_const_nat fun M _ => card_decksOf_eq M, PerfectMatching.card_allMatchings, mul_comm]
/-- Positivity `0 < |ValidMemoryInputs n R|` whenever `n ≤ R`. -/
theorem validMemoryInputs_card_pos {n R : ℕ} (hR : n ≤ R) : 0 < (ValidMemoryInputs n R).card := by
  rw [card_validMemoryInputs]; exact Nat.mul_pos (Nat.descFactorial_pos.mpr hR) (doubleFact_pos n)
/-- `ValidMemoryInputs n R` is invariant under every permutation of the `2 * n` card positions. -/
theorem validMemoryInputs_fixedPermInv (n R : ℕ) : FixedPermInv ∅ (ValidMemoryInputs n R) := fun σ _ _x hx =>
  mem_filter.mpr ⟨mem_univ _, (matchingOf hx).conj σ, isDeckOf_conj σ (isDeckOf_matchingOf hx)⟩

/-! ## Section 3: Zero-Black-Box Hypergeometric `Lemma 4` Tail -/
/-- Product of odd factors `∏_{j=0}^{t-1} (2n - 2j - 1)`, satisfying `(2n)_{2t} = 2^t (n)_t · oddProd n t`. -/
def oddProd (n : ℕ) : ℕ → ℕ | 0 => 1 | t + 1 => oddProd n t * (2 * n - 2 * t - 1)
/-- Exact factorization `descFactorial (2 * n) (2 * t) = 2 ^ t * descFactorial n t * oddProd n t`. -/
theorem descFactorial_two_mul_eq (n : ℕ) :
    ∀ t, t ≤ n → descFactorial (2 * n) (2 * t) = 2 ^ t * descFactorial n t * oddProd n t
  | 0, _ => by simp [oddProd]
  | t + 1, htn => by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
        descFactorial_two_mul_eq n t (by omega), Nat.descFactorial_succ, pow_succ, oddProd,
        ← (show 2 * n - (2 * t + 1) = 2 * n - 2 * t - 1 by omega),
        show 2 * n - 2 * t = 2 * (n - t) by omega]; ring
/-- Lower bound `n ^ t ≤ oddProd n t` whenever `2 * t ≤ n`. -/
theorem pow_le_oddProd {n : ℕ} : ∀ {t : ℕ}, 2 * t ≤ n → n ^ t ≤ oddProd n t
  | 0, _ => le_rfl
  | t + 1, ht => by rw [pow_succ, oddProd]; exact Nat.mul_le_mul (pow_le_oddProd (by omega)) (by omega)
/-- Number of matched pairs of `x` whose BOTH endpoints lie in query set `Q`. -/
def matchedPairsIn {n R : ℕ} (Q : Finset (Fin (2 * n))) (x : Fin (2 * n) → Fin R) : ℕ :=
  (univ.filter fun e : CardPair n => e.1.1 ∈ Q ∧ e.1.2 ∈ Q ∧ x e.1.1 = x e.1.2).card
/-- On a valid deck `x` of `M`, `matchedPairsIn Q x` counts `{e ∈ M.edges | e.1.1 ∈ Q ∧ e.1.2 ∈ Q}`. -/
theorem matchedPairsIn_eq_edges_card {n R : ℕ} {x : Fin (2 * n) → Fin R} {M : PerfectMatching n}
    (hd : ValQueryDT.IsDeckOf x M) (Q : Finset (Fin (2 * n))) :
    matchedPairsIn Q x = (M.edges.filter fun e => e.1.1 ∈ Q ∧ e.1.2 ∈ Q).card := by
  unfold matchedPairsIn; congr 1; ext e
  simp only [mem_filter, mem_univ, true_and, PerfectMatching.mem_edges_iff]; rw [hd]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3.resolve_left e.2.ne, h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h3, Or.inr h1⟩⟩
/-- Exact distinct-value identity on valid decks: `(Q.image x).card + matchedPairsIn Q x = Q.card`. -/
theorem card_image_add_matchedPairsIn {n R : ℕ} {x : Fin (2 * n) → Fin R} {M : PerfectMatching n}
    (hd : ValQueryDT.IsDeckOf x M) (Q : Finset (Fin (2 * n))) : (Q.image x).card + matchedPairsIn Q x = Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp [matchedPairsIn]
  | @insert i Q hi ih =>
      rw [image_insert, card_insert_of_notMem hi, matchedPairsIn_eq_edges_card hd (insert i Q)]
      rw [matchedPairsIn_eq_edges_card hd Q] at ih
      let ei := CardPair.mkOfNe (M.no_fix i).symm; have heiM : ei ∈ M.edges := (M.mkOfNe_mem_edges_iff _).mpr rfl
      have hxim : x i ∈ Q.image x ↔ M.mate i ∈ Q := ⟨fun h => by
          obtain ⟨j, hjQ, hxj⟩ := mem_image.mp h
          exact ((hd j i).mp hxj).elim (fun hje => (hi (hje ▸ hjQ)).elim) fun hm => by rwa [← hm, M.invol],
        fun hm => mem_image.mpr ⟨M.mate i, hm, (hd _ _).mpr (Or.inr (M.invol i))⟩⟩
      have he_of_i : ∀ e ∈ M.edges, (e.1.1 ∈ insert i Q ∧ e.1.2 ∈ insert i Q) →
          (e.1.1 ∈ Q ∧ e.1.2 ∈ Q) ∨ (M.mate i ∈ Q ∧ e = ei) := fun e heM ⟨h1, h2⟩ => by
        have hm := (M.mem_edges_iff e).mp heM
        rcases mem_insert.mp h1 with rfl | h1 <;> rcases mem_insert.mp h2 with h2' | h2'
        · exact (e.2.ne h2'.symm).elim
        · exact Or.inr ⟨hm ▸ h2', matching_edge_eq_of_endpoint_eq heM heiM
            (by dsimp [ei, CardPair.mkOfNe]; split_ifs <;> simp)⟩
        · exact Or.inr ⟨(show M.mate i = e.1.1 by rw [← h2', ← hm, M.invol]) ▸ h1,
            matching_edge_eq_of_endpoint_eq heM heiM (by dsimp [ei, CardPair.mkOfNe]; split_ifs <;> simp [h2'])⟩
        · exact Or.inl ⟨h1, h2'⟩
      by_cases hmQ : M.mate i ∈ Q
      · have hfeq : (M.edges.filter fun e => e.1.1 ∈ insert i Q ∧ e.1.2 ∈ insert i Q) =
            insert ei (M.edges.filter fun e => e.1.1 ∈ Q ∧ e.1.2 ∈ Q) := by
          ext e; rw [mem_filter, mem_insert (s := M.edges.filter _), mem_filter]
          refine ⟨fun ⟨heM, h⟩ => (he_of_i e heM h).elim (fun h' => Or.inr ⟨heM, h'⟩) fun ⟨_, h'⟩ => Or.inl h', ?_⟩
          rintro (rfl | ⟨heM, h1, h2⟩)
          · exact ⟨heiM, by dsimp [ei, CardPair.mkOfNe]; split_ifs <;> simp [hmQ]⟩
          · exact ⟨heM, mem_insert_of_mem h1, mem_insert_of_mem h2⟩
        have hnot : ei ∉ M.edges.filter fun e => e.1.1 ∈ Q ∧ e.1.2 ∈ Q := fun h => by
          have ⟨h1, h2⟩ := (mem_filter.mp h).2; dsimp [ei, CardPair.mkOfNe] at h1 h2
          split_ifs at h1 h2 <;> exact hi ‹_›
        rw [insert_eq_of_mem (hxim.mpr hmQ), hfeq, card_insert_of_notMem hnot]; omega
      · rw [card_insert_of_notMem (mt hxim.mp hmQ),
          show (M.edges.filter fun e => e.1.1 ∈ insert i Q ∧ e.1.2 ∈ insert i Q) =
            M.edges.filter fun e => e.1.1 ∈ Q ∧ e.1.2 ∈ Q by
              ext e; simp only [mem_filter]
              exact ⟨fun ⟨heM, h⟩ => ⟨heM, (he_of_i e heM h).resolve_right fun ⟨hm, _⟩ => hmQ hm⟩,
                fun ⟨heM, h1, h2⟩ => ⟨heM, mem_insert_of_mem h1, mem_insert_of_mem h2⟩⟩]; omega
/-- `matchedPairsIn` under coordinate permutation `x ∘ σ` equals `matchedPairsIn (Q.image σ) x`. -/
theorem matchedPairsIn_comp_perm {n R : ℕ} {x : Fin (2 * n) → Fin R} {M : PerfectMatching n}
    (hd : ValQueryDT.IsDeckOf x M) (Q : Finset (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    matchedPairsIn Q (x ∘ σ) = matchedPairsIn (Q.image σ) x := by
  have h1 := card_image_add_matchedPairsIn (isDeckOf_conj σ hd) Q
  have h2 := card_image_add_matchedPairsIn hd (Q.image σ)
  rw [Finset.image_image, card_image_of_injective Q σ.injective] at h2; omega
/-- Uniform no-repeat query trees preserve exact `matchedPairsIn` distribution vs `firstRSet (2 * n) r`. -/
theorem unif_matchedPairsIn_card_eq_firstR {n R r t : ℕ} {α : Type*} (hr : r ≤ 2 * n)
    {T : StageDT (2 * n) (Fin R) α} (hunif : T.IsUniformNoRepeat r ∅) :
    ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x).card =
      ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (firstRSet (2 * n) r) x).card := by
  have ⟨hl, hnd, hfs⟩ := firstRCoords_props hr
  let pred : List (Fin R) → Bool := fun w => decide (t ≤ r - w.toFinset.card)
  have hrel : ∀ (Q : Finset (Fin (2 * n))) (l : List (Fin (2 * n))) (x : Fin (2 * n) → Fin R),
      x ∈ ValidMemoryInputs n R → l.toFinset = Q → Q.card = r →
      (t ≤ matchedPairsIn Q x ↔ pred (l.map x) = true) := fun Q l x hx hlQ hQc => by
    have hsum := card_image_add_matchedPairsIn (isDeckOf_matchingOf hx) Q
    rw [hQc, show Q.image x = (l.map x).toFinset by ext v; simp [← hlQ]] at hsum
    simp only [pred, decide_eq_true_eq]; rw [show matchedPairsIn Q x = r - (l.map x).toFinset.card by omega]
  rw [show ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x) =
        (ValidMemoryInputs n R).filter fun x => pred (T.queriedValues x) = true by
      ext x; simp only [mem_filter]; refine and_congr_right fun hx => ?_
      rw [StageDT.queriedValues_eq_map_queriedList]; exact hrel _ _ x hx rfl (card_queriedSet_eq hunif x),
    show ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (firstRSet (2 * n) r) x) =
        (ValidMemoryInputs n R).filter fun x => pred ((firstRCoords r hr).map x) = true by
      ext x; simp only [mem_filter]; exact and_congr_right fun hx => hrel _ _ x hx hfs (card_firstRSet hr)]
  exact uniform_noRepeat_word_dist_eq hunif (firstRCoords r hr) hl hnd (by simp)
    (ValidMemoryInputs n R) (validMemoryInputs_fixedPermInv n R) pred
private theorem card_perm_maps_subset_le {N : ℕ} (V Q : Finset (Fin N)) :
    ((univ : Finset (Equiv.Perm (Fin N))).filter fun σ => ∀ v ∈ V, σ.symm v ∈ Q).card ≤
      descFactorial Q.card V.card * factorial (N - V.card) := by
  let Emb := {v : Fin N // v ∈ V} ↪ {q : Fin N // q ∈ Q}
  let mkEmb (σ : Equiv.Perm (Fin N)) (h : ∀ v ∈ V, σ.symm v ∈ Q) : Emb :=
    ⟨fun v => ⟨σ.symm v.1, h v.1 v.2⟩, fun _ _ he => Subtype.ext (σ.symm.injective (congrArg Subtype.val he))⟩
  let proj (σ : Equiv.Perm (Fin N)) : Option Emb := if h : ∀ v ∈ V, σ.symm v ∈ Q then some (mkEmb σ h) else none
  rw [card_eq_sum_card_fiberwise (f := proj) (t := (univ : Finset Emb).image some) fun σ hσ =>
    mem_image.mpr ⟨mkEmb σ (mem_filter.mp hσ).2, mem_univ _,
      by dsimp only [proj]; rw [dite_eq_left_of_eq_true (eq_true (mem_filter.mp hσ).2)]⟩]
  refine (sum_le_sum (g := fun _ => factorial (N - V.card)) fun y _ => ?_).trans (by
    rw [sum_const_nat fun _ _ => rfl, card_image_of_injective _ (Option.some_injective Emb), card_univ,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe])
  let fib := ((univ : Finset (Equiv.Perm (Fin N))).filter fun σ => ∀ v ∈ V, σ.symm v ∈ Q).filter fun σ => proj σ = y
  by_cases hne : fib.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne; rw [← card_perm_compl V]
    refine card_le_card_of_injOn (fun σ =>
      if h : ∀ i : {i : Fin N // i ∉ V}, σ₀ (σ.symm i.1) ∉ V then
        Equiv.ofBijective (fun i => ⟨σ₀ (σ.symm i.1), h i⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ he => Subtype.ext (σ.symm.injective (σ₀.injective (congrArg Subtype.val he))), rfl⟩)
      else Equiv.refl _) (fun _ _ => mem_univ _) fun σ₁ h1 σ₂ h2 heq => by
        have hV : ∀ σ ∈ fib, ∀ v ∈ V, σ.symm v = σ₀.symm v := fun σ hσ v hv => by
          have hp := ((mem_filter.mp hσ).2).trans ((mem_filter.mp hσ₀).2).symm; dsimp only [proj] at hp
          rw [dite_eq_left_of_eq_true (eq_true (mem_filter.mp (mem_filter.mp hσ).1).2),
            dite_eq_left_of_eq_true (eq_true (mem_filter.mp (mem_filter.mp hσ₀).1).2)] at hp
          exact congrArg (fun g : Emb => (g ⟨v, hv⟩).1) (Option.some.inj hp)
        have hcl : ∀ σ ∈ fib, ∀ i : {i : Fin N // i ∉ V}, σ₀ (σ.symm i.1) ∉ V := fun σ hσ ⟨i, hi⟩ hm => by
          have := hV σ hσ (σ₀ (σ.symm i)) hm; rw [σ₀.symm_apply_apply] at this
          exact hi ((σ.symm.injective this).symm ▸ hm)
        dsimp only at heq; rw [dite_eq_left_of_eq_true (eq_true (hcl σ₁ h1)),
          dite_eq_left_of_eq_true (eq_true (hcl σ₂ h2))] at heq
        exact Equiv.symm_bijective.1 (Equiv.ext fun i => by
          by_cases hi : i ∈ V
          · rw [hV σ₁ h1 i hi, hV σ₂ h2 i hi]
          · exact σ₀.injective (congrArg (fun π : Equiv.Perm {x // x ∉ V} => (π ⟨i, hi⟩).1) heq))
  · have h0 : fib = ∅ := not_nonempty_iff_eq_empty.mp hne; change fib.card ≤ _; rw [h0]; simp
/-- **Exact Hypergeometric Union Bound:** For ANY `Q` (`|Q| = r`), `t ≤ n`, and ALL `R`:
`card {x | t ≤ matchedPairsIn Q x} * (2n)_{2t} ≤ C(n,t)(r)_{2t} * |ValidMemoryInputs n R|`. -/
theorem memory_pair_hypergeometric_ub {n R r t : ℕ} {Q : Finset (Fin (2 * n))} (hQ : Q.card = r) (ht : t ≤ n) :
    ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn Q x).card * descFactorial (2 * n) (2 * t) ≤
      choose n t * descFactorial r (2 * t) * (ValidMemoryInputs n R).card := by
  let X := ValidMemoryInputs n R; let G : Finset (Equiv.Perm (Fin (2 * n))) := univ
  let S := X.filter fun x => t ≤ matchedPairsIn Q x; have h1 : factorial (2 * n) * S.card =
      ∑ x ∈ X, (G.filter fun σ : Equiv.Perm (Fin (2 * n)) => t ≤ matchedPairsIn Q (x ∘ ⇑σ)).card := by
    have hfix : ∀ σ ∈ G, (X.filter fun x => t ≤ matchedPairsIn Q (x ∘ ⇑σ)).card = S.card := fun σ _ =>
      card_bij (fun x _ => x ∘ ⇑σ) (fun x hx => mem_filter.mpr
          ⟨validMemoryInputs_fixedPermInv n R σ (by simp) x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (σ.symm i))
        (fun y hy => ⟨y ∘ ⇑σ.symm, mem_filter.mpr
          ⟨validMemoryInputs_fixedPermInv n R σ.symm (by simp) y (mem_filter.mp hy).1,
           by convert (mem_filter.mp hy).2 using 2; funext i; simp⟩, by funext i; simp⟩)
    rw [show factorial (2 * n) = G.card by rw [card_univ, Fintype.card_perm, Fintype.card_fin], ← sum_const_nat hfix]
    simp only [card_filter]; exact sum_comm
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (2 * n - 2 * t))
  calc (S.card * descFactorial (2 * n) (2 * t)) * factorial (2 * n - 2 * t)
      = (descFactorial (2 * n) (2 * t) * factorial (2 * n - 2 * t)) * S.card := by ring
    _ = factorial (2 * n) * S.card := by rw [descFactorial_mul_factorial (by omega)]
    _ ≤ ∑ _x ∈ X, (choose n t * (descFactorial r (2 * t) * factorial (2 * n - 2 * t))) := h1 ▸ sum_le_sum fun x hx => by
        let M := matchingOf hx; have hd := isDeckOf_matchingOf hx
        let verts (B : Finset (CardPair n)) : Finset (Fin (2 * n)) := B.biUnion fun e => {e.1.1, e.1.2}
        have hvc : ∀ B ∈ M.edges.powersetCard t, (verts B).card = 2 * t := fun B hB => by
          obtain ⟨hBsub, hBc⟩ := mem_powersetCard.mp hB
          rw [card_biUnion fun e₁ he1 e₂ he2 hne => disjoint_left.mpr fun v hv1 hv2 => by
              simp only [mem_insert, mem_singleton] at hv1 hv2
              exact hne (matching_edge_eq_of_endpoint_eq (hBsub he1) (hBsub he2)
                (by rcases hv1 with rfl | rfl <;> tauto)),
            sum_const_nat fun e _ => card_pair e.2.ne, hBc, mul_comm]
        calc (G.filter fun σ : Equiv.Perm (Fin (2 * n)) => t ≤ matchedPairsIn Q (x ∘ ⇑σ)).card
            ≤ ∑ B ∈ M.edges.powersetCard t,
                (G.filter fun σ : Equiv.Perm (Fin (2 * n)) => ∀ v ∈ verts B, σ.symm v ∈ Q).card :=
              (card_le_card fun σ hσ => by
                have hmp := (mem_filter.mp hσ).2
                rw [matchedPairsIn_comp_perm hd, matchedPairsIn_eq_edges_card hd] at hmp
                obtain ⟨B, hBs, hBc⟩ := exists_subset_card_eq hmp
                refine mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨hBs.trans (filter_subset _ _), hBc⟩,
                  mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩⟩
                obtain ⟨e, heB, hve⟩ := mem_biUnion.mp hv; have ⟨h1, h2⟩ := (mem_filter.mp (hBs heB)).2
                simp only [mem_insert, mem_singleton] at hve; rcases hve with rfl | rfl
                · obtain ⟨u, hu, heq⟩ := mem_image.mp h1; rw [← heq, σ.symm_apply_apply]; exact hu
                · obtain ⟨u, hu, heq⟩ := mem_image.mp h2; rw [← heq, σ.symm_apply_apply]; exact hu).trans
                card_biUnion_le
          _ ≤ ∑ _B ∈ M.edges.powersetCard t, (descFactorial r (2 * t) * factorial (2 * n - 2 * t)) :=
              sum_le_sum fun B hB => (card_perm_maps_subset_le (verts B) Q).trans_eq (by rw [hQ, hvc B hB])
          _ = choose n t * (descFactorial r (2 * t) * factorial (2 * n - 2 * t)) := by
              rw [sum_const_nat fun _ _ => rfl, card_powersetCard, M.card_edges]
    _ = (choose n t * descFactorial r (2 * t) * X.card) * factorial (2 * n - 2 * t) := by
        rw [sum_const_nat fun _ _ => rfl]; ring
/-- **`Lemma 4` Zero-Black-Box Hypergeometric Tail:** For `1 ≤ t`, `2t ≤ n`, `6r² ≤ nt`, `r ≤ 2n`,
`n ≤ R`, and uniform depth-`r` `T`, `Pr[Y ≥ t] ≤ C(n, t)(r)_{2t}/(2n)_{2t} < 4^{-t}`. -/
theorem cc18_lem4_memory_pair_tail {n R r t : ℕ} {α : Type*} (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
    (hr2 : 6 * r ^ 2 ≤ n * t) (hr : r ≤ 2 * n) (hR : n ≤ R)
    {T : StageDT (2 * n) (Fin R) α} (hunif : T.IsUniformNoRepeat r ∅) :
    (((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x).card : ℚ) /
        ((ValidMemoryInputs n R).card : ℚ) ≤
      (choose n t : ℚ) * (descFactorial r (2 * t) : ℚ) / (descFactorial (2 * n) (2 * t) : ℚ) ∧
    (choose n t : ℚ) * (descFactorial r (2 * t) : ℚ) / (descFactorial (2 * n) (2 * t) : ℚ) < (1 / 4 : ℚ) ^ t ∧
    4 ^ t * ((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x).card <
      (ValidMemoryInputs n R).card := by
  have hXpos : (0 : ℚ) < ((ValidMemoryInputs n R).card : ℚ) := by exact_mod_cast validMemoryInputs_card_pos hR
  have hdpos : (0 : ℚ) < (descFactorial (2 * n) (2 * t) : ℚ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 * t ≤ 2 * n)
  have h1 : (((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x).card : ℚ) /
      ((ValidMemoryInputs n R).card : ℚ) ≤
      (choose n t : ℚ) * (descFactorial r (2 * t) : ℚ) / (descFactorial (2 * n) (2 * t) : ℚ) := by
    rw [unif_matchedPairsIn_card_eq_firstR hr hunif, div_le_div_iff₀ hXpos hdpos]
    exact_mod_cast memory_pair_hypergeometric_ub (card_firstRSet hr) (by omega)
  have h2 : (choose n t : ℚ) * (descFactorial r (2 * t) : ℚ) / (descFactorial (2 * n) (2 * t) : ℚ) <
      (1 / 4 : ℚ) ^ t := by
    have hnat : 12 ^ t * (choose n t * descFactorial r (2 * t) * factorial t) ≤
        t ^ t * descFactorial (2 * n) (2 * t) :=
      calc 12 ^ t * (choose n t * descFactorial r (2 * t) * factorial t)
          = (12 ^ t * descFactorial r (2 * t)) * (choose n t * factorial t) := by ring
        _ ≤ (12 ^ t * r ^ (2 * t)) * descFactorial n t := by
            rw [show choose n t * factorial t = descFactorial n t by
              rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow r (2 * t)))
        _ ≤ (t ^ t * (2 ^ t * n ^ t)) * descFactorial n t := Nat.mul_le_mul_right _ (
            calc 12 ^ t * r ^ (2 * t) = 2 ^ t * (6 * r ^ 2) ^ t := by
                    rw [show 12 = 2 * 6 by rfl, mul_pow, mul_pow, pow_mul]; ring
              _ ≤ 2 ^ t * (n * t) ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 t)
              _ = t ^ t * (2 ^ t * n ^ t) := by rw [mul_pow]; ring)
        _ = t ^ t * (2 ^ t * descFactorial n t * n ^ t) := by ring
        _ ≤ t ^ t * (2 ^ t * descFactorial n t * oddProd n t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_oddProd h2t))
        _ = t ^ t * descFactorial (2 * n) (2 * t) := by rw [descFactorial_two_mul_eq n t (by omega)]
    have : (0 : ℚ) < (factorial t : ℚ) := (by exact_mod_cast Nat.factorial_pos t)
    refine (?_ : _ ≤ (t : ℚ) ^ t / ((12 : ℚ) ^ t * (factorial t : ℚ))).trans_lt (t_pow_div_12_fact_lt_quarter_pow ht)
    rw [div_le_div_iff₀ hdpos (by positivity)]
    have hq : ((12 ^ t * (choose n t * descFactorial r (2 * t) * factorial t) : ℕ) : ℚ) ≤
        ((t ^ t * descFactorial (2 * n) (2 * t) : ℕ) : ℚ) := (by exact_mod_cast hnat); push_cast at hq; linarith
  refine ⟨h1, h2, ?_⟩
  have hlt := h1.trans_lt h2; rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hXpos (by positivity)] at hlt
  exact_mod_cast (by linarith : (4 : ℚ) ^ t *
    (((ValidMemoryInputs n R).filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x).card : ℚ) <
      ((ValidMemoryInputs n R).card : ℚ))
/-- Tight `n = 2, r = 2, t = 1` hypergeometric witness (`Pr[Y ≥ 1] = C(2, 1)(2)_2/(4)_2 = 1/3`). -/
theorem cc18_lem4_tight_n2_witness :
    (choose 2 1 : ℚ) * (descFactorial 2 2 : ℚ) / (descFactorial 4 2 : ℚ) = 1 / 3 ∧
    descFactorial 4 2 = 2 ^ 1 * descFactorial 2 1 * oddProd 2 1 :=
  ⟨by norm_num [Nat.choose, Nat.descFactorial], descFactorial_two_mul_eq 2 1 (by omega)⟩

/-! ## Section 4: `[CC18-E2..E7]` Card-Index `Lemma 5` (Zero `R - r` Division, Permutation-Swap Bound) -/
/-- Extend a permutation `σ` on `{i // i ∉ Q}` to `Fin (2 * n)` fixing `Q` pointwise. -/
def extPermOff {n : ℕ} (Q : Finset (Fin (2 * n))) (σ : Equiv.Perm {i : Fin (2 * n) // i ∉ Q}) :
    Equiv.Perm (Fin (2 * n)) where
  toFun i := if hi : i ∉ Q then (σ ⟨i, hi⟩).1 else i
  invFun i := if hi : i ∉ Q then (σ.symm ⟨i, hi⟩).1 else i
  left_inv i := by by_cases hi : i ∉ Q <;> simp [hi, (σ _).2]
  right_inv i := by by_cases hi : i ∉ Q <;> simp [hi, (σ.symm _).2]
/-- `extPermOff Q σ` fixes every `i ∈ Q`. -/
theorem extPermOff_of_mem {n : ℕ} (Q : Finset (Fin (2 * n))) (σ : Equiv.Perm {i : Fin (2 * n) // i ∉ Q})
    {i : Fin (2 * n)} (hi : i ∈ Q) : extPermOff Q σ i = i := by simp [extPermOff, hi]
/-- On `i ∉ Q`, `extPermOff Q σ i = (σ ⟨i, hi⟩).1`. -/
theorem extPermOff_of_notMem {n : ℕ} (Q : Finset (Fin (2 * n))) (σ : Equiv.Perm {i : Fin (2 * n) // i ∉ Q})
    {i : Fin (2 * n)} (hi : i ∉ Q) : extPermOff Q σ i = (σ ⟨i, hi⟩).1 := by simp [extPermOff, hi]
/-- **Permutation-Swap Multi-Pair Bound (`card_goodPerm_mul_le`):** For `M`, `Q` (`|Q| = r`), and disjoint
`E` with each `e ∈ E` having an endpoint outside `Q`, `(2n - r - (2|E| - 1))^{|E|} · |Good| ≤ (2n - r)!`. -/
theorem card_goodPerm_mul_le {n r : ℕ} (M : PerfectMatching n) (Q : Finset (Fin (2 * n))) (hQ : Q.card = r) :
    ∀ (E : Finset (CardPair n)), (∀ e ∈ E, e.1.1 ∉ Q ∨ e.1.2 ∉ Q) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) {e₂.1.1, e₂.1.2}) →
      (2 * n - r - (2 * E.card - 1)) ^ E.card *
        ((univ : Finset (Equiv.Perm {i : Fin (2 * n) // i ∉ Q})).filter fun σ =>
          ∀ e ∈ E, M.mate (extPermOff Q σ e.1.1) = extPermOff Q σ e.1.2).card ≤ factorial (2 * n - r) := by
  intro E; induction E using Finset.induction_on with
  | empty => intro _ _; simp only [card_empty, pow_zero, one_mul, notMem_empty, false_implies, implies_true,
      filter_true, card_perm_compl, hQ]; exact le_rfl
  | @insert e E' he_not ih =>
      intro hneQ hdisj; let U := {i : Fin (2 * n) // i ∉ Q}
      obtain ⟨a, b, hb, hab, hb_e, hab_mate⟩ : ∃ a b : Fin (2 * n), b ∉ Q ∧ a ≠ b ∧
          b ∈ ({e.1.1, e.1.2} : Finset (Fin (2 * n))) ∧ ∀ σ : Equiv.Perm U,
            M.mate (extPermOff Q σ e.1.1) = extPermOff Q σ e.1.2 ↔ M.mate (extPermOff Q σ a) = extPermOff Q σ b := by
        rcases hneQ e (mem_insert_self _ _) with h1 | h2
        · exact ⟨e.1.2, e.1.1, h1, e.2.ne.symm, by simp, fun σ =>
            ⟨fun h => by rw [← h, M.invol], fun h => by rw [← h, M.invol]⟩⟩
        · exact ⟨e.1.1, e.1.2, h2, e.2.ne, by simp, fun _ => Iff.rfl⟩
      let bU : U := ⟨b, hb⟩; let forbPts : Finset (Fin (2 * n)) := insert a (E'.biUnion fun f => {f.1.1, f.1.2})
      let G_all := (univ : Finset (Equiv.Perm U)).filter fun σ =>
        ∀ f ∈ insert e E', M.mate (extPermOff Q σ f.1.1) = extPermOff Q σ f.1.2
      let G_rest := (univ : Finset (Equiv.Perm U)).filter fun σ =>
        ∀ f ∈ E', M.mate (extPermOff Q σ f.1.1) = extPermOff Q σ f.1.2
      have hforb_le : forbPts.card ≤ 2 * E'.card + 1 := (card_insert_le _ _).trans (by
        have := (card_biUnion_le (s := E') (t := fun f => ({f.1.1, f.1.2} : Finset (Fin (2 * n))))).trans_eq
          (by rw [sum_const_nat fun f _ => card_pair f.2.ne, mul_comm]); omega)
      have hb_not_forb : b ∉ forbPts := by
        simp only [forbPts, mem_insert, mem_biUnion, mem_singleton, not_or]; refine ⟨hab.symm, fun ⟨f, hf, hbf⟩ =>
          disjoint_left.mp (hdisj e (mem_insert_self _ _) f (mem_insert_of_mem hf) fun hc => he_not (hc ▸ hf))
            hb_e (by simpa using hbf)⟩
      let avail (σ : Equiv.Perm U) : Finset U := univ \ (univ.filter fun w => (σ.symm w).1 ∈ forbPts)
      let Φ : (Σ _ : Equiv.Perm U, U) → Equiv.Perm U := fun ⟨σ, w⟩ => σ.trans (Equiv.swap (σ bU) w)
      have hfix_forb : ∀ (σ : Equiv.Perm U) (w : U), w ∈ avail σ → ∀ i ∈ forbPts,
          extPermOff Q (Φ ⟨σ, w⟩) i = extPermOff Q σ i := fun σ w hw i hi => by
        by_cases hiQ : i ∉ Q
        · rw [extPermOff_of_notMem Q _ hiQ, extPermOff_of_notMem Q _ hiQ]
          have h1 : σ ⟨i, hiQ⟩ ≠ σ bU := fun he =>
            hb_not_forb ((show i = b from congrArg Subtype.val (σ.injective he)) ▸ hi)
          have h2 : σ ⟨i, hiQ⟩ ≠ w := fun he => (mem_sdiff.mp hw).2
            (mem_filter.mpr ⟨mem_univ _, by rw [← he, σ.symm_apply_apply]; exact hi⟩)
          exact congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne h1 h2)
        · rw [extPermOff_of_mem Q _ (not_not.mp hiQ), extPermOff_of_mem Q _ (not_not.mp hiQ)]
      have hstep : (2 * n - r - (2 * E'.card + 1)) * G_all.card ≤ G_rest.card :=
        calc (2 * n - r - (2 * E'.card + 1)) * G_all.card ≤ ∑ σ ∈ G_all, (avail σ).card := by
              rw [mul_comm, ← sum_const_nat (f := fun _ => 2 * n - r - (2 * E'.card + 1)) fun _ _ => rfl]
              refine sum_le_sum fun σ _ => ?_
              have hf_le : (univ.filter fun w : U => (σ.symm w).1 ∈ forbPts).card ≤ forbPts.card :=
                card_le_card_of_injOn (fun w : U => (σ.symm w).1) (fun w hw => (mem_filter.mp hw).2)
                  (fun _ _ _ _ he => σ.symm.injective (Subtype.ext he))
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_subtype_compl,
                Fintype.card_fin, Fintype.card_coe, hQ]; omega
          _ = (G_all.sigma avail).card := (card_sigma _ _).symm
          _ ≤ G_rest.card := card_le_card_of_injOn Φ (fun ⟨σ, w⟩ hsw => by
                obtain ⟨hσ, hw⟩ := mem_sigma.mp hsw; refine mem_filter.mpr ⟨mem_univ _, fun f hf => ?_⟩
                rw [hfix_forb σ w hw f.1.1 (mem_insert_of_mem (mem_biUnion.mpr ⟨f, hf, mem_insert_self _ _⟩)),
                  hfix_forb σ w hw f.1.2 (mem_insert_of_mem (mem_biUnion.mpr ⟨f, hf, by simp⟩))]
                exact (mem_filter.mp hσ).2 f (mem_insert_of_mem hf))
              (fun ⟨σ₁, w₁⟩ h1 ⟨σ₂, w₂⟩ h2 heq => by
                obtain ⟨hσ1, hw1⟩ := mem_sigma.mp h1; obtain ⟨hσ2, hw2⟩ := mem_sigma.mp h2
                have hw : w₁ = w₂ := (by have := congrArg (fun π : Equiv.Perm U => π bU) heq; simpa [Φ] using this)
                have ha_eq : extPermOff Q σ₁ a = extPermOff Q σ₂ a := by
                  rw [← hfix_forb σ₁ w₁ hw1 a (mem_insert_self _ _), heq, hfix_forb σ₂ w₂ hw2 a (mem_insert_self _ _)]
                have hb_eq : σ₁ bU = σ₂ bU := Subtype.ext (by
                  have hm1 := (hab_mate σ₁).mp ((mem_filter.mp hσ1).2 e (mem_insert_self _ _))
                  have hm2 := (hab_mate σ₂).mp ((mem_filter.mp hσ2).2 e (mem_insert_self _ _))
                  simpa [extPermOff_of_notMem Q _ hb, bU] using
                    (show extPermOff Q σ₁ b = extPermOff Q σ₂ b by rw [← hm1, ha_eq, hm2]))
                have hσ : σ₁ = σ₂ := Equiv.ext fun x => (Equiv.swap (σ₁ bU) w₁).injective
                  (by have := congrArg (fun π : Equiv.Perm U => π x) heq; simpa [Φ, hb_eq, hw] using this)
                subst hσ; subst hw; rfl)
      rw [card_insert_of_notMem he_not]
      calc (2 * n - r - (2 * (E'.card + 1) - 1)) ^ (E'.card + 1) * G_all.card
          = (2 * n - r - (2 * (E'.card + 1) - 1)) ^ E'.card * ((2 * n - r - (2 * E'.card + 1)) * G_all.card) := by
              rw [pow_succ, show 2 * (E'.card + 1) - 1 = 2 * E'.card + 1 by omega]; ring
        _ ≤ (2 * n - r - (2 * E'.card - 1)) ^ E'.card * G_rest.card :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hstep
        _ ≤ factorial (2 * n - r) := ih (fun f hf => hneQ f (mem_insert_of_mem hf))
            (fun e₁ h1 e₂ h2 => hdisj e₁ (mem_insert_of_mem h1) e₂ (mem_insert_of_mem h2))
/-- **Exact Card-Index Path-Fiber Claim Bound (`[CC18-E2..E7]`):** Along ANY uniform depth-`r` path `π`
(`Q = T.queriedSet x₀`, `|Q| = r`), disjoint `E` with endpoints outside `Q` obeys
`(2n - r - (2|E| - 1))^{|E|} · |F_cl| ≤ |F_π|` across ALL `R ≥ n` (incl. `R = n`). -/
theorem card_fiber_claimed_pairs_mul_le {n R r : ℕ} {α : Type*}
    {T : StageDT (2 * n) (Fin R) α} (hunif : T.IsUniformNoRepeat r ∅)
    (x₀ : Fin (2 * n) → Fin R) (E : Finset (CardPair n))
    (hneQ : ∀ e ∈ E, e.1.1 ∉ T.queriedSet x₀ ∨ e.1.2 ∉ T.queriedSet x₀)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) {e₂.1.1, e₂.1.2}) :
    (2 * n - r - (2 * E.card - 1)) ^ E.card *
      (((ValidMemoryInputs n R).filter fun x =>
          T.queriedValues x = T.queriedValues x₀ ∧ ∀ e ∈ E, x e.1.1 = x e.1.2).card) ≤
      ((ValidMemoryInputs n R).filter fun x => T.queriedValues x = T.queriedValues x₀).card := by
  let Q := T.queriedSet x₀; let U := {i : Fin (2 * n) // i ∉ Q}; let G : Finset (Equiv.Perm U) := univ
  have hQ : Q.card = r := card_queriedSet_eq hunif x₀
  let F := (ValidMemoryInputs n R).filter fun x => T.queriedValues x = T.queriedValues x₀
  let Fcl := (ValidMemoryInputs n R).filter fun x =>
    T.queriedValues x = T.queriedValues x₀ ∧ ∀ e ∈ E, x e.1.1 = x e.1.2
  have hact_F : ∀ σ : Equiv.Perm U, ∀ x ∈ F, x ∘ ⇑(extPermOff Q σ) ∈ F := fun σ x hx => by
    obtain ⟨hxV, hxw⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨validMemoryInputs_fixedPermInv n R _ (by simp) x hxV, ?_⟩
    rw [samePath_iff_agree_on_queriedSet] at hxw ⊢; intro i hi
    simp only [Function.comp_apply, extPermOff_of_mem Q σ hi]; exact hxw i hi
  have hsum : factorial (2 * n - r) * Fcl.card =
      ∑ x ∈ F, (G.filter fun σ : Equiv.Perm U =>
        ∀ e ∈ E, (x ∘ ⇑(extPermOff Q σ)) e.1.1 = (x ∘ ⇑(extPermOff Q σ)) e.1.2).card := by
    have hfix : ∀ σ ∈ G, (F.filter fun x => ∀ e ∈ E,
        (x ∘ ⇑(extPermOff Q σ)) e.1.1 = (x ∘ ⇑(extPermOff Q σ)) e.1.2).card = Fcl.card := fun σ _ =>
      card_bij (fun x _ => x ∘ ⇑(extPermOff Q σ))
        (fun x hx => by
          obtain ⟨hxF, hcl⟩ := mem_filter.mp hx; have hxF' := hact_F σ x hxF
          exact mem_filter.mpr ⟨(mem_filter.mp hxF').1, (mem_filter.mp hxF').2, hcl⟩)
        (fun _ _ _ _ h => funext fun i => by simpa using congrFun h ((extPermOff Q σ).symm i))
        (fun y hy => by
          obtain ⟨hyV, hyw, hcl⟩ := mem_filter.mp hy
          have hcomp : (y ∘ ⇑(extPermOff Q σ.symm)) ∘ ⇑(extPermOff Q σ) = y := funext fun i => by
            by_cases hi : i ∈ Q
            · simp [extPermOff_of_mem Q _ hi]
            · simp [extPermOff_of_notMem Q _ hi, extPermOff_of_notMem Q _ (σ ⟨i, hi⟩).2]
          exact ⟨y ∘ ⇑(extPermOff Q σ.symm), mem_filter.mpr ⟨hact_F σ.symm y (mem_filter.mpr ⟨hyV, hyw⟩),
            fun e he => by rw [hcomp]; exact hcl e he⟩, hcomp⟩)
    rw [show factorial (2 * n - r) = G.card by rw [card_perm_compl Q, hQ], ← sum_const_nat hfix]
    simp only [card_filter]; exact sum_comm
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (2 * n - r))
  calc ((2 * n - r - (2 * E.card - 1)) ^ E.card * Fcl.card) * factorial (2 * n - r)
      = (2 * n - r - (2 * E.card - 1)) ^ E.card * (factorial (2 * n - r) * Fcl.card) := by ring
    _ = ∑ x ∈ F, (2 * n - r - (2 * E.card - 1)) ^ E.card *
          (G.filter fun σ : Equiv.Perm U =>
            ∀ e ∈ E, (x ∘ ⇑(extPermOff Q σ)) e.1.1 = (x ∘ ⇑(extPermOff Q σ)) e.1.2).card := by rw [hsum, mul_sum]
    _ ≤ ∑ _x ∈ F, factorial (2 * n - r) := sum_le_sum fun x hx => by
          let M := matchingOf (mem_filter.mp hx).1; have hd := isDeckOf_matchingOf (mem_filter.mp hx).1
          have hsub_g : (G.filter fun σ : Equiv.Perm U =>
              ∀ e ∈ E, (x ∘ ⇑(extPermOff Q σ)) e.1.1 = (x ∘ ⇑(extPermOff Q σ)) e.1.2) ⊆
              (G.filter fun σ : Equiv.Perm U => ∀ e ∈ E, M.mate (extPermOff Q σ e.1.1) = extPermOff Q σ e.1.2) :=
            fun σ hσ => mem_filter.mpr ⟨mem_univ _, fun e he => ((hd _ _).mp ((mem_filter.mp hσ).2 e he)).resolve_left
              fun hc => e.2.ne ((extPermOff Q σ).injective hc)⟩
          exact (Nat.mul_le_mul_left _ (card_le_card hsub_g)).trans (card_goodPerm_mul_le M Q hQ E hneQ hdisj)
    _ = F.card * factorial (2 * n - r) := by rw [sum_const_nat fun _ _ => rfl]
/-- **`[CC18-E2]` Overlapping-Pairs Zero-Mass Lemma:** Two distinct claimed pairs sharing a card
position are satisfied by ZERO valid Memory decks. -/
theorem cc18_e2_overlapping_pairs_zero {n R : ℕ} {e₁ e₂ : CardPair n} (hne : e₁ ≠ e₂)
    (hsh : ¬ Disjoint ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) {e₂.1.1, e₂.1.2}) :
    ((ValidMemoryInputs n R).filter fun x => x e₁.1.1 = x e₁.1.2 ∧ x e₂.1.1 = x e₂.1.2).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; intro x hx ⟨h1, h2⟩
  let M := matchingOf hx; have hd := isDeckOf_matchingOf hx
  obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.mp hsh; simp only [mem_insert, mem_singleton] at hv1 hv2
  exact hne (matching_edge_eq_of_endpoint_eq ((M.mem_edges_iff e₁).mpr (((hd _ _).mp h1).resolve_left e₁.2.ne))
    ((M.mem_edges_iff e₂).mpr (((hd _ _).mp h2).resolve_left e₂.2.ne)) (by rcases hv1 with rfl | rfl <;> tauto))
/-- **`Lemma 5` Unproductive Shallow Memory Stage (`[CC18-E2..E7]`):** Any uniform depth-`r` tree `T`
emitting `≥ 2t` valid matched pairs on `X_prod` obeys `Pr[X_prod] < 4^{-t} + (n - r - t)^{-(t + 1)}`. -/
theorem cc18_lem5_shallow_stage_unproductive {n R r t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
    (hr2 : 6 * r ^ 2 ≤ n * t) (hrt : r + 2 * t + 1 ≤ n) (hR : n ≤ R)
    {T : StageDT (2 * n) (Fin R) (List (CardPair n))} (hunif : T.IsUniformNoRepeat r ∅)
    (X_prod : Finset (Fin (2 * n) → Fin R)) (hSub : X_prod ⊆ ValidMemoryInputs n R)
    (hValid : ∀ x ∈ X_prod, 2 * t ≤ (T.eval x).toFinset.card ∧ ∀ e ∈ (T.eval x).toFinset, x e.1.1 = x e.1.2) :
    ((X_prod.card : ℚ) / ((ValidMemoryInputs n R).card : ℚ) <
      (1 / 4 : ℚ) ^ t + ((n - r - t : ℕ) : ℚ)⁻¹ ^ (t + 1)) ∧
    (4 ≤ n - r - t → 4 ^ t * X_prod.card < 2 * (ValidMemoryInputs n R).card) := by
  let X := ValidMemoryInputs n R; let X_good := X.filter fun x => t ≤ matchedPairsIn (T.queriedSet x) x
  let X_bad := X_prod.filter fun x => matchedPairsIn (T.queriedSet x) x < t
  have hsplit : X_prod.card ≤ X_good.card + X_bad.card := (card_le_card fun x hx => mem_union.mpr <|
    if hge : t ≤ matchedPairsIn (T.queriedSet x) x then Or.inl (mem_filter.mpr ⟨hSub hx, hge⟩)
    else Or.inr (mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hge⟩)).trans (card_union_le _ _)
  have hgood : 4 ^ t * X_good.card < X.card := (cc18_lem4_memory_pair_tail ht h2t hr2 (by omega) hR hunif).2.2
  have hbad_pow : (n - r - t) ^ (t + 1) * X_bad.card ≤ X.card := by
    refine card_mul_le_of_path_fiber ((n - r - t) ^ (t + 1)) T X_bad X fun x₀ hx₀ => ?_
    have hx₀_p := (mem_filter.mp hx₀).1; have hx₀_lt := (mem_filter.mp hx₀).2; have ⟨hlen, hok₀⟩ := hValid x₀ hx₀_p
    let C := (T.eval x₀).toFinset; let Q := T.queriedSet x₀; let C_in := C.filter fun e => e.1.1 ∈ Q ∧ e.1.2 ∈ Q
    have hCin_lt : C_in.card < t := lt_of_le_of_lt (card_le_card fun e he => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp he).2.1, (mem_filter.mp he).2.2, hok₀ e (mem_filter.mp he).1⟩) hx₀_lt
    have hsd : (C \ C_in).card + C_in.card = C.card :=
      (by have h := card_sdiff_add_card_inter C C_in; rwa [inter_eq_right.mpr (filter_subset _ C)] at h)
    obtain ⟨E_u, hEu_sub, hEu_c⟩ :=
      exists_subset_card_eq (by have : 2 * t ≤ C.card := hlen; omega : t + 1 ≤ (C \ C_in).card)
    have hneQ : ∀ e ∈ E_u, e.1.1 ∉ Q ∨ e.1.2 ∉ Q := fun e he => by
      have hnot := (mem_sdiff.mp (hEu_sub he)).2; simp only [C_in, mem_filter, not_and] at hnot
      have := hnot (mem_sdiff.mp (hEu_sub he)).1; tauto
    have hdisj : ∀ e₁ ∈ E_u, ∀ e₂ ∈ E_u, e₁ ≠ e₂ →
        Disjoint ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) {e₂.1.1, e₂.1.2} := fun e₁ h1 e₂ h2 hne => by
      by_contra hsh; have h0 := cc18_e2_overlapping_pairs_zero (R := R) hne hsh
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 (hSub hx₀_p) ⟨hok₀ e₁ (mem_sdiff.mp (hEu_sub h1)).1, hok₀ e₂ (mem_sdiff.mp (hEu_sub h2)).1⟩
    have hcf := card_fiber_claimed_pairs_mul_le hunif x₀ E_u hneQ hdisj; rw [hEu_c] at hcf
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : n - r - t ≤ 2 * n - r - (2 * (t + 1) - 1)) _)
      (card_le_card fun x hx => by
        obtain ⟨hxB, hxw⟩ := mem_filter.mp hx; have hxP := (mem_filter.mp hxB).1
        refine mem_filter.mpr ⟨hSub hxP, hxw, fun e he => (hValid x hxP).2 e ?_⟩
        rw [(samePath_props T x x₀ hxw).2.1]; exact (mem_sdiff.mp (hEu_sub he)).1)).trans hcf
  have hXpos : (0 : ℚ) < (X.card : ℚ) := (by exact_mod_cast validMemoryInputs_card_pos hR); refine ⟨?_, fun h4 => ?_⟩
  · have hq_good : (X_good.card : ℚ) / (X.card : ℚ) < (1 / 4 : ℚ) ^ t := by
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hXpos (by positivity)]
      exact_mod_cast (by simpa [mul_comm] using hgood)
    have hq_bad : (X_bad.card : ℚ) / (X.card : ℚ) ≤ ((n - r - t : ℕ) : ℚ)⁻¹ ^ (t + 1) := by
      have : (0 : ℚ) < ((n - r - t : ℕ) : ℚ) := (by exact_mod_cast (by omega : 0 < n - r - t))
      rw [inv_pow, ← one_div, div_le_div_iff₀ hXpos (by positivity)]
      exact_mod_cast (by simpa [mul_comm] using hbad_pow)
    have hq_sp : (X_prod.card : ℚ) / (X.card : ℚ) ≤
        (X_good.card : ℚ) / (X.card : ℚ) + (X_bad.card : ℚ) / (X.card : ℚ) :=
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) hXpos.le); linarith
  · have hbad4 : 4 ^ t * X_bad.card ≤ X.card := (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by omega : 1 ≤ 4) (Nat.le_succ t)).trans (Nat.pow_le_pow_left h4 (t + 1)))).trans hbad_pow
    change 4 ^ t * X_prod.card < 2 * X.card
    have hmul := Nat.mul_le_mul_left (4 ^ t) hsplit; rw [mul_add] at hmul; omega

/-! ## Section 5: Read Floor (`n ≤ T`) & `Theorem 3` (`S T² = Ω(n³)` Deterministic & Las Vegas) -/
/-- `P` solves `Memory` on `X` in `T` steps iff its emitted set of `CardPair n` equals `(matchingOf hx).edges`. -/
def SolvesMemoryOn {n R : ℕ} {St : Type*} (P : MultiOutQBP (2 * n) (Fin R) (CardPair n) St) (T : ℕ)
    (X : Finset (Fin (2 * n) → Fin R)) (hSub : X ⊆ ValidMemoryInputs n R) : Prop :=
  ∀ x (hx : x ∈ X), (P.outputsList T x).toFinset = (matchingOf (hSub hx)).edges
/-- **Large-`S` Memory Read Floor:** For `n ≥ 4`, `R ≥ n`, `9/10`-accuracy on `Memory` forces `n ≤ T`. -/
theorem memory_nine_tenths_time_lb {n R T : ℕ} {St : Type*} (hn : 4 ≤ n) (hR : n ≤ R)
    (P : MultiOutQBP (2 * n) (Fin R) (CardPair n) St)
    (X'' : Finset (Fin (2 * n) → Fin R)) (hSub : X'' ⊆ ValidMemoryInputs n R)
    (hAcc : 9 * (ValidMemoryInputs n R).card ≤ 10 * X''.card) (hSol : SolvesMemoryOn P T X'' hSub) : n ≤ T := by
  by_contra hlt; push Not at hlt; let T_pad := padStageDT (n - 1) (StageDT.unfoldStageList P 0 T P.start [])
  have ⟨hunif, hpad⟩ := padStageDT_spec
    ((StageDT.unfoldStageList_hasDepthLe P 0 T P.start []).mono (by omega : T ≤ n - 1)) (by omega : n - 1 ≤ 2 * n)
  have h4 : 4 * X''.card ≤ (ValidMemoryInputs n R).card := by
    refine card_mul_le_of_path_fiber 4 T_pad X'' (ValidMemoryInputs n R) fun x₀ hx₀ => ?_
    let Q := T_pad.queriedSet x₀; let M₀ := matchingOf (hSub hx₀)
    have hQc : Q.card = n - 1 := card_queriedSet_eq hunif x₀; have hex : ∃ e ∈ M₀.edges, e.1.1 ∉ Q ∨ e.1.2 ∉ Q := by
      by_contra hall; push Not at hall; have h2n : 2 * n ≤ Q.card := by
        simpa using card_le_card (s := (univ : Finset (Fin (2 * n)))) (t := Q) fun i _ => by
          have he := hall (CardPair.mkOfNe (M₀.no_fix i).symm) ((M₀.mkOfNe_mem_edges_iff _).mpr rfl)
          dsimp only [CardPair.mkOfNe] at he; split_ifs at he
          · exact he.1
          · exact he.2
      omega
    obtain ⟨e, heM, heQ⟩ := hex
    have hcf := card_fiber_claimed_pairs_mul_le hunif x₀ {e} (fun f hf => (mem_singleton.mp hf) ▸ heQ)
      (fun _ h1 _ h2 hne => (hne ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim)
    simp only [card_singleton, pow_one] at hcf
    refine (Nat.mul_le_mul (by omega : 4 ≤ 2 * n - (n - 1) - (2 * 1 - 1)) (card_le_card fun x hx => ?_)).trans hcf
    obtain ⟨hxIn, hxw⟩ := mem_filter.mp hx; have he_x : e ∈ (matchingOf (hSub hxIn)).edges := by
      rw [← hSol x hxIn, show P.outputsList T x = P.outputsList T x₀ by
        simpa [T_pad, (hpad x).1, (hpad x₀).1, StageDT.unfoldStageList_eval, MultiOutQBP.outputsList] using
          (samePath_props T_pad x x₀ hxw).2.1, hSol x₀ hx₀]; exact heM
    refine mem_filter.mpr ⟨hSub hxIn, hxw, fun f hf => ?_⟩; rw [mem_singleton.mp hf]
    exact (isDeckOf_matchingOf (hSub hxIn) _ _).mpr (Or.inr ((matchingOf (hSub hxIn)).mem_edges_iff e |>.mp he_x))
  have hpos := validMemoryInputs_card_pos hR; omega
private theorem range_flatMap_toFinset_exists_large {α : Type*} [DecidableEq α] (f : ℕ → List α)
    {n L k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hLk : k * L ≤ n)
    (hcard : n ≤ ((List.range L).flatMap f).toFinset.card) : ∃ j < L, k ≤ (f j).toFinset.card := by
  by_contra hall; push Not at hall; have hsum : n ≤ L * (k - 1) :=
    calc n ≤ ((Finset.range L).biUnion fun j => (f j).toFinset).card := hcard.trans (card_le_card fun a ha => by
            obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
            exact mem_biUnion.mpr ⟨j, mem_range.mpr (List.mem_range.mp hj), List.mem_toFinset.mpr haj⟩)
      _ ≤ ∑ j ∈ Finset.range L, (f j).toFinset.card := card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range L, (k - 1) := sum_le_sum fun j hj => by have := hall j (mem_range.mp hj); omega
      _ = L * (k - 1) := by simp
  have hL1 : 1 ≤ L := by
    by_cases hL : L = 0
    · subst hL; simp at hsum; omega
    · omega
  have : L * (k - 1) + L = k * L := (by zify [hk]; ring); omega
/-- **`Theorem 3` (`9/10`-Accuracy Core):** For ALL `n ≥ 48`, `S ≥ 0`, `R ≥ n` (incl. `R = n`),
solving `Memory` on `≥ (9/10)` of `ValidMemoryInputs n R` obeys `(1/1200) n³ ≤ (S + ⌈log₂ n⌉ + 1) T²`. -/
theorem cc18_thm3_memory_9_10_timespace_lb {n R S T : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (hR : n ≤ R) (P : MultiOutQBP (2 * n) (Fin R) (CardPair n) St) (hSp : P.HasSpace S)
    (X'' : Finset (Fin (2 * n) → Fin R)) (hSub : X'' ⊆ ValidMemoryInputs n R)
    (hAcc : 9 * (ValidMemoryInputs n R).card ≤ 10 * X''.card) (hSol : SolvesMemoryOn P T X'' hSub) :
    (1 / 1200 : ℚ) * (n : ℚ) ^ 3 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2 := by
  have hT_fl : n ≤ T := memory_nine_tenths_time_lb (by omega) hR P X'' hSub hAcc hSol; let t : ℕ := S + clog 2 n + 3
  have ht1 : 1 ≤ t := (by dsimp [t]; omega); have ht_ub : t ≤ 3 * (S + clog 2 n + 1) := (by dsimp [t]; omega)
  by_cases hlarge : n < 24 * t
  · have hnat : n ^ 3 ≤ 1200 * ((S + clog 2 n + 1) * T ^ 2) :=
      calc n ^ 3 = n * n ^ 2 := by ring
        _ ≤ (72 * (S + clog 2 n + 1)) * T ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hT_fl 2)
        _ ≤ 1200 * ((S + clog 2 n + 1) * T ^ 2) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have : (n : ℚ) ^ 3 ≤ 1200 * (((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2) := (by exact_mod_cast hnat); linarith
  · push Not at hlarge; let r : ℕ := Nat.sqrt (n * t / 6); let L : ℕ := (T + (r - 1)) / r
    have hr6 : 6 * r ^ 2 ≤ n * t := by
      dsimp only [r]; rw [sq]; exact (Nat.mul_le_mul_left 6 (Nat.sqrt_le _)).trans (Nat.mul_div_le _ 6)
    have hr_ge4 : 4 ≤ r := Nat.le_sqrt.mpr (by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 6)]; have : 3 ≤ t := (by dsimp [t]; omega); nlinarith)
    have hr_12 : 12 * r ≤ n := (by nlinarith); have hr_nt : n * t ≤ 25 * r ^ 2 := by
      have hlt := Nat.lt_succ_sqrt (n * t / 6); have hdm := Nat.div_add_mod (n * t) 6
      have hmd := Nat.mod_lt (n * t) (by omega : 0 < 6); have : n * t < 6 * (r + 1) ^ 2 := (by
        have hlt' : n * t / 6 + 1 ≤ (r + 1) * (r + 1) := hlt; dsimp only [r] at hlt' ⊢; rw [sq]; omega); nlinarith
    have hTL : T ≤ L * r := by
      have := Nat.div_add_mod (T + (r - 1)) r; have := Nat.mod_lt (T + (r - 1)) (by omega : 0 < r)
      rw [Nat.mul_comm]; dsimp only [L]; omega
    have hL_gt : n < 2 * t * L := by
      by_contra hL_le; push Not at hL_le; have hLp : 1 ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)
      let sl (x : Fin (2 * n) → Fin R) (j : ℕ) := P.stageList (j * r) (min r (T - j * r)) (P.run x (j * r)) x
      let Em (j : ℕ) (v : St) (x : Fin (2 * n) → Fin R) := P.run x (j * r) = v ∧ 2 * t ≤ (sl x j).toFinset.card
      let idx := Finset.range L ×ˢ (univ : Finset St); let cnt (p : ℕ × St) := (X''.filter fun x => Em p.1 p.2 x).card
      have hXpos := validMemoryInputs_card_pos hR
      obtain ⟨xw, _⟩ := (card_pos.mp (by omega : 0 < X''.card) : X''.Nonempty)
      obtain ⟨⟨j₀, v₀⟩, hmem, hmax⟩ := exists_max_image idx cnt
        (Nonempty.product (nonempty_range_iff.mpr (by omega)) ⟨P.run xw 0, mem_univ _⟩)
      have hX_ub : X''.card ≤ L * 2 ^ S * cnt (j₀, v₀) :=
        (((card_le_card fun x hx => by
            have hcard : n ≤ ((List.range L).flatMap (sl x)).toFinset.card := by
              rw [← P.outputsList_eq_flatMap_stages T r L hTL x, hSol x hx, (matchingOf (hSub hx)).card_edges]
            obtain ⟨j, hj, hjl⟩ := range_flatMap_toFinset_exists_large (sl x) (by omega) (by omega) hL_le hcard
            exact mem_biUnion.mpr ⟨(j, P.run x (j * r)), mem_product.mpr ⟨mem_range.mpr hj, mem_univ _⟩,
              mem_filter.mpr ⟨hx, rfl, hjl⟩⟩).trans card_biUnion_le).trans
          ((sum_le_sum fun p hp => hmax p hp).trans_eq (sum_const_nat fun _ _ => rfl))).trans
          (by rw [show idx.card = L * Fintype.card St by simp [idx, card_product]]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hSp))
      have hlow : 18 * t * (ValidMemoryInputs n R).card ≤ 10 * n * 2 ^ S * cnt (j₀, v₀) :=
        calc 18 * t * (ValidMemoryInputs n R).card = 2 * t * (9 * (ValidMemoryInputs n R).card) := by ring
          _ ≤ 10 * ((2 * t * L) * 2 ^ S * cnt (j₀, v₀)) :=
              (Nat.mul_le_mul_left _ hAcc).trans ((by ring : 2 * t * (10 * X''.card) = 10 * (2 * t * X''.card)) ▸
                Nat.mul_le_mul_left 10 ((Nat.mul_le_mul_left _ hX_ub).trans_eq (by ring)))
          _ ≤ 10 * (n * 2 ^ S * cnt (j₀, v₀)) :=
              Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL_le))
          _ = 10 * n * 2 ^ S * cnt (j₀, v₀) := by ring
      let len₀ := min r (T - j₀ * r); let T_pad := padStageDT r (StageDT.unfoldStageList P (j₀ * r) len₀ v₀ [])
      have ⟨hunif, hpad⟩ := padStageDT_spec
        ((StageDT.unfoldStageList_hasDepthLe P (j₀ * r) len₀ v₀ []).mono (Nat.min_le_left _ _)) (by omega : r ≤ 2 * n)
      have hcnt_lt : 4 ^ t * cnt (j₀, v₀) < 2 * (ValidMemoryInputs n R).card :=
        (cc18_lem5_shallow_stage_unproductive ht1 (by omega) hr6 (by omega) hR hunif
          (X''.filter fun x => Em j₀ v₀ x) ((filter_subset _ _).trans hSub) fun x hx => by
            obtain ⟨hxIn, hrun, hcard⟩ := mem_filter.mp hx
            rw [show T_pad.eval x = sl x j₀ by simp [T_pad, (hpad x).1, StageDT.unfoldStageList_eval, sl, len₀, hrun]]
            refine ⟨hcard, fun e he => ?_⟩; have he_out : e ∈ (P.outputsList T x).toFinset := by
              rw [P.outputsList_eq_flatMap_stages T r L hTL x, List.mem_toFinset]
              exact List.mem_flatMap.mpr ⟨j₀, List.mem_range.mpr (mem_range.mp (mem_product.mp hmem).1),
                List.mem_toFinset.mp he⟩
            rw [hSol x hxIn] at he_out; exact (isDeckOf_matchingOf (hSub hxIn) _ _).mpr
              (Or.inr ((matchingOf (hSub hxIn)).mem_edges_iff e |>.mp he_out))).2 (by omega)
      have hth : 10 * n * 2 ^ S < 9 * t * 4 ^ t := by
        have h4t : 64 * n * 2 ^ S ≤ 4 ^ t := by
          rw [show 4 ^ t = 64 * 4 ^ clog 2 n * 4 ^ S by dsimp [t]; rw [pow_add, pow_add]; ring]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 64
            ((Nat.le_pow_clog (by omega : 1 < 2) n).trans (Nat.pow_le_pow_left (by omega) _)))
            (Nat.pow_le_pow_left (by omega) _)
        nlinarith [show 3 ≤ t by dsimp [t]; omega]
      have hc1 : 18 * t * 4 ^ t * (ValidMemoryInputs n R).card < 20 * n * 2 ^ S * (ValidMemoryInputs n R).card :=
        calc 18 * t * 4 ^ t * (ValidMemoryInputs n R).card = 4 ^ t * (18 * t * (ValidMemoryInputs n R).card) := by ring
          _ ≤ (10 * n * 2 ^ S) * (4 ^ t * cnt (j₀, v₀)) := (Nat.mul_le_mul_left _ hlow).trans_eq (by ring)
          _ < (10 * n * 2 ^ S) * (2 * (ValidMemoryInputs n R).card) :=
              Nat.mul_lt_mul_of_pos_left hcnt_lt (by positivity)
          _ = 20 * n * 2 ^ S * (ValidMemoryInputs n R).card := by ring
      have := Nat.mul_lt_mul_of_pos_right (by linarith : 20 * n * 2 ^ S < 18 * t * 4 ^ t) hXpos; omega
    have hL5 : 5 ≤ L := (by by_contra h; have := Nat.mul_le_mul_left (2 * t) (by omega : L ≤ 4); omega)
    have hT_ge : (L - 1) * r ≤ T := by
      have := Nat.div_mul_le_self (T + (r - 1)) r; rw [Nat.sub_mul, Nat.one_mul]; dsimp only [L] at this ⊢; omega
    have hcube_t : n ^ 3 * t ≤ 400 * t ^ 2 * T ^ 2 :=
      calc n ^ 3 * t = n ^ 2 * (n * t) := by ring
        _ ≤ (4 * t * (L - 1)) ^ 2 * (25 * r ^ 2) := Nat.mul_le_mul (Nat.pow_le_pow_left
            (hL_gt.le.trans ((Nat.mul_le_mul_left (2 * t) (by omega : L ≤ 2 * (L - 1))).trans_eq (by ring))) 2) hr_nt
        _ = 400 * t ^ 2 * ((L - 1) * r) ^ 2 := by ring
        _ ≤ 400 * t ^ 2 * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_ge 2)
    have hcube : n ^ 3 ≤ 1200 * ((S + clog 2 n + 1) * T ^ 2) :=
      calc n ^ 3 ≤ 400 * t * T ^ 2 := Nat.le_of_mul_le_mul_right
            (hcube_t.trans_eq (by ring : 400 * t ^ 2 * T ^ 2 = (400 * t * T ^ 2) * t)) (by omega)
        _ ≤ 400 * (3 * (S + clog 2 n + 1)) * T ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 400 ht_ub)
        _ = 1200 * ((S + clog 2 n + 1) * T ^ 2) := by ring
    have : (n : ℚ) ^ 3 ≤ 1200 * (((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2) := (by exact_mod_cast hcube); linarith
/-- **`Theorem 3` Deterministic:** For ALL `n ≥ 48`, `S ≥ 0`, `R ≥ n`, solving `Memory` obeys
`(1/1200) n³ ≤ (S + ⌈log₂ n⌉ + 1) T²` (and `(1/2400) n³ ≤ S T²` for `⌈log₂ n⌉ + 1 ≤ S`). -/
theorem cc18_thm3_memory_det_timespace_lb {n R S T : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (hR : n ≤ R) (P : MultiOutQBP (2 * n) (Fin R) (CardPair n) St) (hSp : P.HasSpace S)
    (hSol : SolvesMemoryOn P T (ValidMemoryInputs n R) Subset.rfl) :
    (1 / 1200 : ℚ) * (n : ℚ) ^ 3 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2 ∧
    (clog 2 n + 1 ≤ S → (1 / 2400 : ℚ) * (n : ℚ) ^ 3 ≤ (S : ℚ) * (T : ℚ) ^ 2) := by
  have h1 := cc18_thm3_memory_9_10_timespace_lb hn hR P hSp (ValidMemoryInputs n R) Subset.rfl (by omega) hSol
  refine ⟨h1, fun hS => ?_⟩
  have : ((S + clog 2 n + 1 : ℕ) : ℚ) ≤ 2 * (S : ℚ) := (by exact_mod_cast (by omega : S + clog 2 n + 1 ≤ 2 * S))
  nlinarith [sq_nonneg (T : ℚ)]
/-- **`Theorem 3` Las Vegas:** For ALL `n ≥ 48`, `S ≥ 0`, `R ≥ n`, zero-error Las Vegas `Memory` in
expected time `≤ T_avg` obeys `n ≤ 10 T_avg`, `(1/120000) n³ ≤ (S + ⌈log₂ n⌉ + 1) T_avg²`, and `S T_avg² = Ω(n³)`. -/
theorem cc18_thm3_memory_las_vegas_timespace_lb {n R S T_avg : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (hR : n ≤ R) (LV : LasVegasMultiOutQBP (2 * n) (Fin R) (CardPair n) St S)
    (hZero : LV.ZeroErrorOn (ValidMemoryInputs n R) fun x out =>
      ∃ M : PerfectMatching n, ValQueryDT.IsDeckOf x M ∧ out.toFinset = M.edges)
    (hExp : ∀ x ∈ ValidMemoryInputs n R, LV.expTime x ≤ (T_avg : ℚ)) :
    n ≤ 10 * T_avg ∧ (1 / 120000 : ℚ) * (n : ℚ) ^ 3 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T_avg : ℚ) ^ 2 ∧
    (clog 2 n + 1 ≤ S → (1 / 240000 : ℚ) * (n : ℚ) ^ 3 ≤ (S : ℚ) * (T_avg : ℚ) ^ 2) := by
  obtain ⟨P, X'', hSp, hSub, hAcc, hCorr⟩ := LV.lasVegas_markov_yao_det_extraction hZero hExp
  have hSol : SolvesMemoryOn P (10 * T_avg) X'' hSub := fun x hx => by
    obtain ⟨M, hd, heq⟩ := hCorr x hx; rwa [matchingOf_eq_of_isDeckOf (hSub hx) hd]
  have h1 := cc18_thm3_memory_9_10_timespace_lb hn hR P hSp X'' hSub hAcc hSol
  rw [show ((10 * T_avg : ℕ) : ℚ) ^ 2 = 100 * (T_avg : ℚ) ^ 2 by push_cast; ring] at h1
  refine ⟨memory_nine_tenths_time_lb (by omega) hR P X'' hSub hAcc hSol, by linarith, fun hS => ?_⟩
  have : ((S + clog 2 n + 1 : ℕ) : ℚ) ≤ 2 * (S : ℚ) := (by exact_mod_cast (by omega : S + clog 2 n + 1 ≤ 2 * S))
  nlinarith [sq_nonneg (T_avg : ℚ)]
end PNP.CC18MemoryTimeSpaceTradeoffTheorem
