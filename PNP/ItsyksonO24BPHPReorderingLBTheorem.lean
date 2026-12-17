/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ItsyksonO24OneNBPLiftingCore

/-!
# Itsykson–Ovcharov (SAT 2024) Exponential Lower Bounds for `OBDD(∧, ∃, reordering)` on `BPHP`

Formalizes Section 4 of Dmitry Itsykson and Sergei Ovcharov, *"On Limits of Symbolic Approach to
SAT Solving"* (*SAT 2024*, LIPIcs Vol. 305, Art. 19, pp. 19:1–19:22,
`doi:10.4230/LIPIcs.SAT.2024.19`):
1. Row-projection, variable-order ranking, and distinct-row extension helpers for `BPHP`.
2. `Lemma 25` (`lemma25_bphp_fooling_lb`), `Lemma 22` (`lemma22_few_projected_rows_lb`),
   `Corollary 26` (`corollary26_all_distinct_obdd_lb`), and `Lemma 27`
   (`lemma27_exists_distinct_obdd_lb`).
3. `Lemma 23` (`lemma23_heavy_row_lb`): heavy projected row dichotomy.
4. `Lemma 24` (`lemma24_many_projected_rows_lb`) & `Claims 28–29`: many projected rows lower bound.
5. `Theorem 21` (`theorem21_bphp_reordering_lb_1_5` for `l ≥ 65`, and
   `theorem21_bphp_reordering_lb_11_50` for `l ≥ 60`): unconditional exponential lower bounds for
   every `OBDD(∧, ∃, reordering)` execution track on unordered `BPHP_{2^l}^{2^l + 1}`.
-/

set_option autoImplicit false

namespace PNP.ItsyksonO24BPHPReorderingLBTheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.ItsyksonO24SymbolicSATModelCore
open PNP.ItsyksonO24OneNBPLiftingCore

/-! ## Section 1: Row Projections, Ordering Ranks, Subcubes, and Row-Extension Helpers -/

private theorem strictMono_fin_inj {n : Nat} {α : Type} {rk : α → Nat} {f : Fin n → α}
    (hm : ∀ i j : Fin n, i.val < j.val → rk (f i) < rk (f j)) : Function.Injective f := fun u v h => by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Nat.ne_of_lt (hm u v hlt) (h ▸ rfl)
  · exact Nat.ne_of_lt (hm v u hgt) (h ▸ rfl)

private theorem card_bitStrings (l : Nat) : (Finset.univ : Finset (Fin l → Bool)).card = 2 ^ l := by
  rw [Finset.card_univ, Fintype.card_pi]; simp

private theorem card_sdiff_pair_ge {α : Type} [DecidableEq α] (S : Finset α) {a b : α} (hab : a ≠ b) :
    S.card - 2 ≤ (S \ {a, b}).card := by
  have h1 := Finset.card_sdiff_add_card_inter S ({a, b} : Finset α)
  have h2 := Nat.le_trans (Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := {a, b})))
    (by rw [Finset.card_pair hab])
  omega

private theorem obdd_lb_of_fin_sep {n t k : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n} {f : (Fin n → Bool) → Bool}
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = f x) (hk : k ≤ n) (ρ : (Fin t → Bool) → (Fin k → Bool))
    (hsep : ∀ p q, p ≠ q → ∃ x, f (patchPrefix π k (ρ p) x) ≠ f (patchPrefix π k (ρ q) x)) :
    2 ^ t ≤ G.size := by
  simpa [Fintype.card_pi] using obdd_size_ge_of_separating_family hwo hk ρ fun p q hne =>
    let ⟨x, hx⟩ := hsep p q hne; ⟨x, by simpa [heval] using hx⟩

/-- A row `i` with `(rowZCols Z i).card < l` has a unique `π`-minimal non-`Z` column. -/
theorem exists_first_nonZ_col {l : Nat} (π : Equiv.Perm (Fin (bphpNumVars l)))
    (Z : Finset (Fin (bphpNumVars l))) (i : Fin (2 ^ l + 1)) (hfree : (rowZCols Z i).card < l) :
    ∃ j : Fin l, bphpVar l i j ∉ Z ∧
      ∀ j' : Fin l, bphpVar l i j' ∉ Z →
        (π.symm (bphpVar l i j)).val ≤ (π.symm (bphpVar l i j')).val := by
  classical
  have hne : (Finset.univ \ rowZCols Z i).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (rowZCols Z i))
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega)
  rcases Finset.exists_min_image _ (fun j => (π.symm (bphpVar l i j)).val) hne with ⟨j, hjS, hmin⟩
  exact ⟨j, by simpa [rowZCols] using (Finset.mem_sdiff.mp hjS).2,
    fun j' hj' => hmin j' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [rowZCols, hj']⟩)⟩

/-- The `π`-first non-`Z` column of row `i` (totalized via `Classical.choose` when `(rowZCols Z i).card < l`). -/
noncomputable def firstNonZCol {l : Nat} (hl : 0 < l) (π : Equiv.Perm (Fin (bphpNumVars l)))
    (Z : Finset (Fin (bphpNumVars l))) (i : Fin (2 ^ l + 1)) : Fin l :=
  if h : (rowZCols Z i).card < l then (exists_first_nonZ_col π Z i h).choose else ⟨0, hl⟩

/-- The `π`-rank of the `π`-first non-`Z` variable of row `i`. -/
noncomputable def firstNonZRank {l : Nat} (hl : 0 < l) (π : Equiv.Perm (Fin (bphpNumVars l)))
    (Z : Finset (Fin (bphpNumVars l))) (i : Fin (2 ^ l + 1)) : Nat :=
  (π.symm (bphpVar l i (firstNonZCol hl π Z i))).val

/-- Specification of `firstNonZCol` and `firstNonZRank` for any row with at least one non-`Z` variable. -/
theorem firstNonZCol_spec {l : Nat} (hl : 0 < l) (π : Equiv.Perm (Fin (bphpNumVars l)))
    (Z : Finset (Fin (bphpNumVars l))) {i : Fin (2 ^ l + 1)} (hfree : (rowZCols Z i).card < l) :
    bphpVar l i (firstNonZCol hl π Z i) ∉ Z ∧
    ∀ j : Fin l, bphpVar l i j ∉ Z → firstNonZRank hl π Z i ≤ (π.symm (bphpVar l i j)).val := by
  simpa only [firstNonZRank, firstNonZCol, hfree, ↓reduceDIte] using (exists_first_nonZ_col π Z i hfree).choose_spec

/-- `firstNonZRank` is strictly injective across all rows `Fin (2 ^ l + 1)`. -/
theorem firstNonZRank_injective {l : Nat} (hl : 0 < l) (π : Equiv.Perm (Fin (bphpNumVars l)))
    (Z : Finset (Fin (bphpNumVars l))) : Function.Injective (firstNonZRank hl π Z) :=
  fun _ _ h => (bphpVar_injective l (π.symm.injective (Fin.ext h))).1

/-- Subcube `V(a, J) = {s ∈ {0, 1}^l | ∀ j ∉ J, s j = a j}` agreeing with `a` outside `J`. -/
def subcubeV {l : Nat} (a : Fin l → Bool) (J : Finset (Fin l)) : Finset (Fin l → Bool) :=
  Finset.univ.filter fun s => ∀ j ∉ J, s j = a j

/-- Exact cardinality `|V(a, J)| = 2 ^ |J|`. -/
theorem subcubeV_card {l : Nat} (a : Fin l → Bool) (J : Finset (Fin l)) :
    (subcubeV a J).card = 2 ^ J.card := by
  classical
  let emb : (J → Bool) → (Fin l → Bool) := fun g j => if h : j ∈ J then g ⟨j, h⟩ else a j
  have himg : (Finset.univ : Finset (J → Bool)).image emb = subcubeV a J := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, subcubeV, Finset.mem_filter]
    exact ⟨fun ⟨g, hg⟩ j hj => by rw [← hg]; simp [emb, hj],
      fun hs => ⟨fun ⟨j, _⟩ => s j, funext fun j => by by_cases hj : j ∈ J <;> simp [emb, hj, hs]⟩⟩
  rw [← himg, Finset.card_image_of_injective _ fun g₁ g₂ h => funext fun ⟨j, hj⟩ => by
    simpa [emb, hj] using congrFun h j]; simp

/-- Every string in `subcubeV a J` is at Hamming distance `≤ |J|` from `a`. -/
theorem hammingDist_le_of_mem_subcubeV {l : Nat} {a s : Fin l → Bool} {J : Finset (Fin l)}
    (hs : s ∈ subcubeV a J) : hammingDist a s ≤ J.card :=
  Finset.card_le_card fun j hj => by
    by_contra hJ; exact (Finset.mem_filter.mp hj).2 ((Finset.mem_filter.mp hs).2 j hJ).symm

private theorem hamming_sep_of_dist {l r₁ r₂ : Nat} (u v : Fin l → Bool) {x y : Fin l → Bool}
    (hd : r₁ + r₂ < hammingDist u v) (hx : hammingDist u x ≤ r₁) (hy : hammingDist v y ≤ r₂) : x ≠ y :=
  fun h => by have h1 := hammingDist_triangle u x v; rw [← h, hammingDist_comm v x] at hy; omega

/-! ## Section 2: `Lemma 25`, `Lemma 22`, `Corollary 26`, and `Lemma 27` (Sections 4.1–4.2) -/

/-- **Lemma 25 (Separating-Family Core, Itsykson–Ovcharov 2024, Section 4.1):** Under any variable
order `π` and cut `k`, `t` disjoint non-`Z` row pairs `(s₁ m, s₂ m)` straddling the cut with a
distance-`3` family `{a₀, a₁, ..., a_t}` and clauses `(s₁ m, s₂ m, a m) ∈ C` produce a `2 ^ t`-element
separating family for `ExistsCNF Z C` across cut `k`. -/
theorem lemma25_separating_family {l : Nat} (hl : 0 < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}
    (hne_ij : i₀ ≠ j₀) (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀)
    {Z : Finset (Fin (bphpNumVars l))} (π : Equiv.Perm (Fin (bphpNumVars l))) {k : Nat} (hk : k ≤ bphpNumVars l)
    {t : Nat} (s₁ s₂ : Fin t → Fin (2 ^ l + 1)) (hs₁_nonZ : ∀ m, s₁ m ∈ nonZRows Z)
    (hs₂_nonZ : ∀ m, s₂ m ∈ nonZRows Z) (hs₁_ne : ∀ m, s₁ m ≠ i₀ ∧ s₁ m ≠ j₀)
    (hs₂_ne : ∀ m, s₂ m ≠ i₀ ∧ s₂ m ≠ j₀) (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs_disj : ∀ m₁ m₂, s₁ m₁ ≠ s₂ m₂) (hcut₁ : ∀ m, ∃ j : Fin l, (π.symm (bphpVar l (s₁ m) j)).val < k)
    (hcut₂ : ∀ m, ∀ j : Fin l, k ≤ (π.symm (bphpVar l (s₂ m) j)).val) (a : Fin t → Fin l → Bool)
    (ha₀ : ∀ m, 3 ≤ hammingDist a₀ (a m)) (ha_dist : ∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ hammingDist (a m₁) (a m₂))
    (hC_pair : ∀ m, hasBPHPClause C (s₁ m) (s₂ m) (a m)) :
    ∃ ρ : (Fin t → Bool) → (Fin k → Bool), ∀ p q : Fin t → Bool, p ≠ q →
      ∃ x : Fin (bphpNumVars l) → Bool,
        existSet Z (evalCNF C) (patchPrefix π k (ρ p) x) ≠ existSet Z (evalCNF C) (patchPrefix π k (ρ q) x) := by
  classical
  choose kCol hkCol using hcut₁
  let Assigned : Finset (Fin (2 ^ l + 1)) := {i₀, j₀} ∪ Finset.univ.image s₁ ∪ Finset.univ.image s₂
  let flipA : Fin t → Fin l → Bool := fun m => flipBit (kCol m) (a m)
  have hfl : ∀ m, hammingDist (a m) (flipA m) = 1 := fun m => hammingDist_flipBit (kCol m) (a m)
  let codeStr : (Fin t → Bool) → Bool → Fin t → Fin l → Bool := fun r side m =>
    if xor (r m) side then flipA m else a m
  have hcs_dist : ∀ r sd m, hammingDist (a m) (codeStr r sd m) ≤ 1 := fun r sd m => by
    dsimp only [codeStr]; split_ifs; exact (hfl m).le; simp
  have hcs_ne0 : ∀ r sd m, codeStr r sd m ≠ a₀ := fun r sd m h =>
    hamming_sep_of_dist a₀ (a m) (r₁ := 0) (r₂ := 1) (by have := ha₀ m; omega) (by simp) (hcs_dist r sd m) h.symm
  have hcs_inj : ∀ r sd₁ m₁ sd₂ m₂, codeStr r sd₁ m₁ = codeStr r sd₂ m₂ → sd₁ = sd₂ ∧ m₁ = m₂ := by
    intro r sd₁ m₁ sd₂ m₂ h
    have hm : m₁ = m₂ := by
      by_contra hne
      exact hamming_sep_of_dist (a m₁) (a m₂) (r₁ := 1) (r₂ := 1) (by have := ha_dist m₁ m₂ hne; omega)
        (hcs_dist r sd₁ m₁) (hcs_dist r sd₂ m₂) h
    subst hm; refine ⟨?_, rfl⟩; by_contra hsd
    have hne_fl : a m₁ ≠ flipA m₁ := fun heq => by have := hfl m₁; rw [heq, hammingDist_self] at this; omega
    cases hrm : r m₁ <;> cases sd₁ <;> cases sd₂ <;> simp_all [codeStr]
  let fOf : (Fin t → Bool) → Fin (2 ^ l + 1) → Fin l → Bool := fun r row =>
    if h1 : ∃ m, s₁ m = row then codeStr r false h1.choose
    else if h2 : ∃ m, s₂ m = row then codeStr r true h2.choose else a₀
  have hf_s₁ : ∀ r m, fOf r (s₁ m) = if r m then flipA m else a m := fun r m => by
    have h1 : ∃ m', s₁ m' = s₁ m := ⟨m, rfl⟩
    simp only [fOf, h1, ↓reduceDIte, hs₁_inj h1.choose_spec, codeStr, Bool.xor_false]
  have hf_s₂ : ∀ r m, fOf r (s₂ m) = if r m then a m else flipA m := fun r m => by
    have h1 : ¬ ∃ m', s₁ m' = s₂ m := fun ⟨m', hm'⟩ => hs_disj m' m hm'
    have h2 : ∃ m', s₂ m' = s₂ m := ⟨m, rfl⟩
    simp only [fOf, h1, h2, ↓reduceDIte, hs₂_inj h2.choose_spec, codeStr, Bool.xor_true]; cases r m <;> rfl
  have hf_ij : ∀ r, fOf r i₀ = a₀ ∧ fOf r j₀ = a₀ := fun r => by
    have mk : ∀ u, (∀ m, s₁ m ≠ u) → (∀ m, s₂ m ≠ u) → fOf r u = a₀ := fun u h1 h2 => by
      simp [fOf, show ¬ ∃ m, s₁ m = u from fun ⟨m, hm⟩ => h1 m hm, show ¬ ∃ m, s₂ m = u from fun ⟨m, hm⟩ => h2 m hm]
    exact ⟨mk i₀ (fun m => (hs₁_ne m).1) (fun m => (hs₂_ne m).1), mk j₀ (fun m => (hs₁_ne m).2) (fun m => (hs₂_ne m).2)⟩
  have hexRows : ∀ r : Fin t → Bool, ∃ rows : Fin (2 ^ l + 1) → Fin l → Bool,
      (∀ u ∈ Assigned, rows u = fOf r u) ∧ existSet Z (evalCNF C) (assignOfRows hl rows) = true := fun r => by
    have hcls : ∀ u ∈ Assigned, u ≠ i₀ → u ≠ j₀ → ∃ sd m, (if sd then s₂ m else s₁ m) = u ∧
        fOf r u = codeStr r sd m := fun u hu h1 h2 => by
      rcases Finset.mem_union.mp hu with h12 | h3
      · rcases Finset.mem_image.mp ((Finset.mem_union.mp h12).resolve_left (by simp [h1, h2])) with ⟨m, _, rfl⟩
        exact ⟨false, m, rfl, by rw [hf_s₁]; simp [codeStr]; cases r m <;> rfl⟩
      · rcases Finset.mem_image.mp h3 with ⟨m, _, rfl⟩; exact ⟨true, m, rfl, by rw [hf_s₂]; simp [codeStr]⟩
    have hne0 : ∀ u ∈ Assigned, u ≠ i₀ → u ≠ j₀ → fOf r u ≠ a₀ := fun u hu h1 h2 =>
      let ⟨sd, m, _, hv⟩ := hcls u hu h1 h2; hv ▸ hcs_ne0 r sd m
    rcases extend_rows_sat_of_dup_pair hl hsub Assigned (by simp [Assigned]) (by simp [Assigned]) hne_ij (fOf r)
        (by rw [(hf_ij r).1, (hf_ij r).2]) (fun p hp q hq hne heq => by
      by_cases hp0 : p = i₀ ∨ p = j₀
      · by_cases hq0 : q = i₀ ∨ q = j₀
        · rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl
          · exact False.elim (hne rfl)
          · exact (hf_ij r).1 ▸ hmiss
          · exact (hf_ij r).2 ▸ fun h => hmiss (hasBPHPClause_symm.mp h)
          · exact False.elim (hne rfl)
        · push Not at hq0; exact False.elim (hne0 q hq hq0.1 hq0.2
            (heq.symm.trans (hp0.elim (· ▸ (hf_ij r).1) (· ▸ (hf_ij r).2))))
      · push Not at hp0; by_cases hq0 : q = i₀ ∨ q = j₀
        · exact False.elim (hne0 p hp hp0.1 hp0.2 (heq.trans (hq0.elim (· ▸ (hf_ij r).1) (· ▸ (hf_ij r).2))))
        · push Not at hq0
          rcases hcls p hp hp0.1 hp0.2 with ⟨sd₁, m₁, hpu, hpv⟩
          rcases hcls q hq hq0.1 hq0.2 with ⟨sd₂, m₂, hqu, hqv⟩
          rw [hpv, hqv] at heq; rcases hcs_inj r sd₁ m₁ sd₂ m₂ heq with ⟨rfl, rfl⟩
          exact False.elim (hne (hpu.symm.trans hqu))) with ⟨rows, hag, hsatC⟩
    exact ⟨rows, hag, existSet_of_true Z _ _ hsatC⟩
  choose rowsOf hrows_ag hsat using hexRows
  have hrows_s₁ : ∀ r m, rowsOf r (s₁ m) = if r m then flipA m else a m := fun r m => by
    rw [hrows_ag r _ (by simp [Assigned]), hf_s₁]
  have hrows_s₂ : ∀ r m, rowsOf r (s₂ m) = if r m then a m else flipA m := fun r m => by
    rw [hrows_ag r _ (by simp [Assigned]), hf_s₂]
  let ρ : (Fin t → Bool) → (Fin k → Bool) := fun r idx =>
    assignOfRows hl (rowsOf r) (π ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩)
  have hpatch_self : ∀ r, patchPrefix π k (ρ r) (assignOfRows hl (rowsOf r)) = assignOfRows hl (rowsOf r) :=
    fun r => funext fun v => by
      unfold patchPrefix; split_ifs with hlt; simp only [ρ]; congr 1; exact Equiv.apply_symm_apply π v; rfl
  have hcross : ∀ p q : Fin t → Bool, ∀ m, p m = false → q m = true →
      existSet Z (evalCNF C) (patchPrefix π k (ρ p) (assignOfRows hl (rowsOf q))) = false := fun p q m hpm hqm =>
    existSet_bphp_false_of_nonZ (hC_pair m) (hs₁_nonZ m) (hs₂_nonZ m)
      (funext fun j => by
        simp only [rowVec, patchPrefix]; split_ifs with hlt
        · simp only [ρ, Equiv.apply_symm_apply π (bphpVar l (s₁ m) j), assignOfRows, bphpRow_bphpVar,
            bphpCol_bphpVar, hrows_s₁ p m, hpm, Bool.false_eq_true, ↓reduceIte]
        · simp only [assignOfRows, bphpRow_bphpVar, bphpCol_bphpVar, hrows_s₁ q m, hqm, ↓reduceIte, flipA, flipBit,
            Function.update_of_ne (show j ≠ kCol m from fun h => hlt (h ▸ hkCol m))])
      (funext fun j => by
        simp only [rowVec, patchPrefix, Nat.not_lt.mpr (hcut₂ m j), ↓reduceDIte, assignOfRows,
          bphpRow_bphpVar, bphpCol_bphpVar, hrows_s₂ q m, hqm, ↓reduceIte])
  refine ⟨ρ, fun p q hne => ?_⟩
  have ⟨m, hm⟩ : ∃ m, p m ≠ q m := by by_contra h; push Not at h; exact hne (funext h)
  cases hpm : p m <;> cases hqm : q m
  · exact False.elim (hm (hpm.trans hqm.symm))
  · exact ⟨assignOfRows hl (rowsOf q), by rw [hcross p q m hpm hqm, hpatch_self q, hsat q]; decide⟩
  · exact ⟨assignOfRows hl (rowsOf p), by rw [hpatch_self p, hsat p, hcross q p m hqm hpm]; decide⟩
  · exact False.elim (hm (hpm.trans hqm.symm))

/-- **Lemma 25 (OBDD Size Lower Bound, Itsykson–Ovcharov 2024, Section 4.1):** Any `WellOrdered π G`
OBDD computing `ExistsCNF Z C` under the hypotheses of `lemma25_separating_family` has `2 ^ t ≤ G.size`. -/
theorem lemma25_bphp_fooling_lb {l : Nat} (hl : 0 < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}
    (hne_ij : i₀ ≠ j₀) (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀)
    {Z : Finset (Fin (bphpNumVars l))} {π : Equiv.Perm (Fin (bphpNumVars l))} {k : Nat} (hk : k ≤ bphpNumVars l)
    {t : Nat} (s₁ s₂ : Fin t → Fin (2 ^ l + 1)) (hs₁_nonZ : ∀ m, s₁ m ∈ nonZRows Z)
    (hs₂_nonZ : ∀ m, s₂ m ∈ nonZRows Z) (hs₁_ne : ∀ m, s₁ m ≠ i₀ ∧ s₁ m ≠ j₀)
    (hs₂_ne : ∀ m, s₂ m ≠ i₀ ∧ s₂ m ≠ j₀) (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs_disj : ∀ m₁ m₂, s₁ m₁ ≠ s₂ m₂) (hcut₁ : ∀ m, ∃ j : Fin l, (π.symm (bphpVar l (s₁ m) j)).val < k)
    (hcut₂ : ∀ m, ∀ j : Fin l, k ≤ (π.symm (bphpVar l (s₂ m) j)).val) (a : Fin t → Fin l → Bool)
    (ha₀ : ∀ m, 3 ≤ hammingDist a₀ (a m)) (ha_dist : ∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ hammingDist (a m₁) (a m₂))
    (hC_pair : ∀ m, hasBPHPClause C (s₁ m) (s₂ m) (a m)) {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G)
    (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) : 2 ^ t ≤ G.size :=
  let ⟨ρ, hsep⟩ := lemma25_separating_family hl hsub hne_ij hmiss π hk s₁ s₂ hs₁_nonZ hs₂_nonZ hs₁_ne hs₂_ne
    hs₁_inj hs₂_inj hs_disj hcut₁ hcut₂ a ha₀ ha_dist hC_pair
  obdd_lb_of_fin_sep hwo heval hk ρ hsep

/-- **Lemma 22 (Separating-Family Core, Itsykson–Ovcharov 2024, Section 4.1):** For any proper
subset `C ⊆ bphpCNF l` and non-`Z` row subset `Y` whose pairwise inequality clauses all lie in `C`,
every ordering `π` admits a cut `k` with a separating family of size `2 ^ min (|Y|/2 - 2) (2^l/(2*l) - 1)`. -/
theorem lemma22_separating_family {l : Nat} (hl : 1 ≤ l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}
    (hne_ij : i₀ ≠ j₀) (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀) {Z : Finset (Fin (bphpNumVars l))}
    {Y : Finset (Fin (2 ^ l + 1))} (hY_nonZ : Y ⊆ nonZRows Z)
    (hY_all : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ∀ a, hasBPHPClause C i j a) (π : Equiv.Perm (Fin (bphpNumVars l))) :
    let t := min (Y.card / 2 - 2) (2 ^ l / (2 * l) - 1)
    ∃ (k : Nat) (_ : k ≤ bphpNumVars l) (ρ : (Fin t → Bool) → (Fin k → Bool)),
      ∀ p q : Fin t → Bool, p ≠ q → ∃ x : Fin (bphpNumVars l) → Bool,
        existSet Z (evalCNF C) (patchPrefix π k (ρ p) x) ≠ existSet Z (evalCNF C) (patchPrefix π k (ρ q) x) := by
  classical
  intro t
  by_cases ht0 : t = 0
  · exact ⟨0, Nat.zero_le _, fun _ => Fin.elim0, fun _ _ hne => False.elim (hne (funext fun i => (ht0 ▸ i).elim0))⟩
  · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hY_big : t + 2 ≤ Y.card / 2 := by have : t ≤ Y.card / 2 - 2 := Nat.min_le_left _ _; omega
    have hH_big : t + 1 ≤ 2 ^ l / (2 * l) := by have : t ≤ 2 ^ l / (2 * l) - 1 := Nat.min_le_right _ _; omega
    rcases lemma6_hamming_code hl with ⟨H, h0H, hHdist, hHcard⟩
    rcases code_translate H 3 a₀ hHdist with ⟨hH'card, hH'dist, ha0H'⟩
    set H' := H.image (fun c => xorVec c a₀)
    have hHer_card : t ≤ (H'.erase a₀).card := by
      rw [Finset.card_erase_of_mem (ha0H' h0H), hH'card]
      have := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm] : 2 ^ l ≤ (2 * l) * H.card); omega
    rcases exists_inj_of_card_le (Finset.univ : Finset (Fin t)) (H'.erase a₀) (by simpa using hHer_card) with
      ⟨a, ha_mem, ha_inj'⟩
    rcases exists_strictMono_enum Y (firstNonZRank hl π Z) ((firstNonZRank_injective hl π Z).injOn) with
      ⟨e, he_mem, he_surj, he_mono⟩
    let half := Y.card / 2; have hhalf_lt : half < Y.card := by omega
    let cut := firstNonZRank hl π Z (e ⟨half, hhalf_lt⟩)
    let Y₁ := Y.filter fun r => firstNonZRank hl π Z r < cut
    have hY₁_eq : Y₁ = (Finset.univ : Finset (Fin half)).image fun r => e ⟨r.val, Nat.lt_trans r.isLt hhalf_lt⟩ := by
      ext r; simp only [Y₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; constructor
      · rintro ⟨hrY, hlt⟩; rcases he_surj r hrY with ⟨idx, rfl⟩
        refine ⟨⟨idx.val, ?_⟩, rfl⟩; by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · rw [show idx = ⟨half, hhalf_lt⟩ from Fin.ext heq.symm] at hlt; exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_asymm hlt (he_mono ⟨half, hhalf_lt⟩ idx hgt)
      · rintro ⟨idx, rfl⟩; exact ⟨he_mem _, he_mono _ _ idx.isLt⟩
    have hY₁_card : Y₁.card = half := by
      rw [hY₁_eq, Finset.card_image_of_injective _ fun _ _ h =>
        Fin.ext (by simpa using congrArg Fin.val (strictMono_fin_inj he_mono h))]; simp
    have hS₁_card : t ≤ (Y₁ \ {i₀, j₀}).card := by have := card_sdiff_pair_ge Y₁ hne_ij; omega
    have hS₂_card : t ≤ ((Y \ Y₁) \ {i₀, j₀}).card := by
      have := card_sdiff_pair_ge (Y \ Y₁) hne_ij
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun r => firstNonZRank hl π Z r < cut) Y)
      change (Y \ Y₁).card + Y₁.card = Y.card at h2; omega
    rcases exists_inj_of_card_le (Finset.univ : Finset (Fin t)) (Y₁ \ {i₀, j₀}) (by simpa using hS₁_card) with
      ⟨s₁, hs₁m, hs₁i⟩
    rcases exists_inj_of_card_le (Finset.univ : Finset (Fin t)) ((Y \ Y₁) \ {i₀, j₀}) (by simpa using hS₂_card) with
      ⟨s₂, hs₂m, hs₂i⟩
    have hs₁Y₁ : ∀ m, s₁ m ∈ Y₁ := fun m => (Finset.mem_sdiff.mp (hs₁m m (Finset.mem_univ _))).1
    have hs₂Y₂ : ∀ m, s₂ m ∈ Y \ Y₁ := fun m => (Finset.mem_sdiff.mp (hs₂m m (Finset.mem_univ _))).1
    have hs_disj : ∀ m₁ m₂, s₁ m₁ ≠ s₂ m₂ := fun m₁ m₂ h => (Finset.mem_sdiff.mp (hs₂Y₂ m₂)).2 (h ▸ hs₁Y₁ m₁)
    rcases lemma25_separating_family hl hsub hne_ij hmiss π (Nat.le_of_lt (π.symm _).isLt) s₁ s₂
      (fun m => hY_nonZ (Finset.mem_filter.mp (hs₁Y₁ m)).1) (fun m => hY_nonZ (Finset.mem_sdiff.mp (hs₂Y₂ m)).1)
      (fun m => by simpa using (Finset.mem_sdiff.mp (hs₁m m (Finset.mem_univ _))).2)
      (fun m => by simpa using (Finset.mem_sdiff.mp (hs₂m m (Finset.mem_univ _))).2)
      (fun _ _ h => hs₁i (Finset.mem_univ _) (Finset.mem_univ _) h)
      (fun _ _ h => hs₂i (Finset.mem_univ _) (Finset.mem_univ _) h) hs_disj
      (fun m => ⟨firstNonZCol hl π Z (s₁ m), (Finset.mem_filter.mp (hs₁Y₁ m)).2⟩)
      (fun m j => by
        have hnz := mem_nonZRows.mp (hY_nonZ (Finset.mem_sdiff.mp (hs₂Y₂ m)).1)
        have hfree : (rowZCols Z (s₂ m)).card < l := by
          rw [show rowZCols Z (s₂ m) = ∅ from Finset.filter_eq_empty_iff.mpr fun j' _ => hnz j']; simp; omega
        have hge : cut ≤ firstNonZRank hl π Z (s₂ m) := Nat.le_of_not_lt fun h =>
          (Finset.mem_sdiff.mp (hs₂Y₂ m)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hs₂Y₂ m)).1, h⟩)
        exact Nat.le_trans hge ((firstNonZCol_spec hl π Z hfree).2 j (hnz j)))
      a (fun m => let hm := Finset.mem_erase.mp (ha_mem m (Finset.mem_univ _))
        hH'dist a₀ (ha0H' h0H) (a m) hm.2 hm.1.symm)
      (fun m₁ m₂ hne => hH'dist (a m₁) (Finset.mem_erase.mp (ha_mem m₁ (Finset.mem_univ _))).2
        (a m₂) (Finset.mem_erase.mp (ha_mem m₂ (Finset.mem_univ _))).2
        fun h => hne (ha_inj' (Finset.mem_univ _) (Finset.mem_univ _) h))
      (fun m => hY_all (s₁ m) (Finset.mem_filter.mp (hs₁Y₁ m)).1 (s₂ m) (Finset.mem_sdiff.mp (hs₂Y₂ m)).1
        (hs_disj m m) (a m)) with ⟨ρ, hsep⟩
    exact ⟨cut, Nat.le_of_lt (π.symm _).isLt, ρ, hsep⟩

/-- **Lemma 22 (Itsykson–Ovcharov 2024, Section 4.1):** Every OBDD computing `ExistsCNF Z C` with
a non-`Z` row subset `Y` having all pairwise inequality clauses in `C` satisfies
`2 ^ min (|Y| / 2 - 2) (2 ^ l / (2 * l) - 1) ≤ G.size`. -/
theorem lemma22_few_projected_rows_lb {l : Nat} (hl : 1 ≤ l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool} (hne_ij : i₀ ≠ j₀)
    (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀) {Z : Finset (Fin (bphpNumVars l))} {Y : Finset (Fin (2 ^ l + 1))}
    (hY_nonZ : Y ⊆ nonZRows Z) (hY_all : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ∀ a, hasBPHPClause C i j a)
    {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G)
    (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) :
    2 ^ min (Y.card / 2 - 2) (2 ^ l / (2 * l) - 1) ≤ G.size :=
  let ⟨_, hk, ρ, hsep⟩ := lemma22_separating_family hl hsub hne_ij hmiss hY_nonZ hY_all π
  obdd_lb_of_fin_sep hwo heval hk ρ hsep

/-- All pairwise inequality clauses `[X_i ≠ X_j]` on rows `1 ≤ i < j ≤ 2 ^ k` (excluding row `0`). -/
def allDistinctCNF (k : Nat) : CNF (bphpNumVars k) :=
  (orderedPairs (2 ^ k + 1)).flatMap fun p =>
    if 0 < p.1.val then (allBitStrings k).map fun a => bphpClause k p.1 p.2 a else []

/-- Arithmetic inequality `2 ^ k / (2 * k) - 1 ≤ 2 ^ k / 2 - 2` for all `k ≥ 3`. -/
theorem two_pow_div_le_half_sub_two {k : Nat} (hk : 3 ≤ k) : 2 ^ k / (2 * k) - 1 ≤ 2 ^ k / 2 - 2 := by
  have := Nat.le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk)
  have := Nat.div_le_div_left (a := 2 ^ k) (by omega : 6 ≤ 2 * k) (by omega); omega

/-- Semantic equivalence of `allDistinctCNF k`: holds iff rows `1..2^k` are pairwise distinct. -/
theorem evalCNF_allDistinctCNF_iff {k : Nat} (x : Fin (bphpNumVars k) → Bool) :
    evalCNF (allDistinctCNF k) x = true ↔
      ∀ i j : Fin (2 ^ k + 1), 0 < i.val → 0 < j.val → i ≠ j → rowVec x i ≠ rowVec x j := by
  simp only [evalCNF, List.all_eq_true, allDistinctCNF, List.mem_flatMap]; constructor
  · intro h i j hi hj hne heq
    have hlt_use : ∀ u v : Fin (2 ^ k + 1), 0 < u.val → u.val < v.val → rowVec x u = rowVec x v → False :=
      fun u v hu huv heq' =>
        let hc := h (bphpClause k u v (rowVec x u)) ⟨(u, v), (mem_orderedPairs (u, v)).mpr huv, by
          simp only [hu, ↓reduceIte]; exact List.mem_map.mpr ⟨_, mem_allBitStrings _, rfl⟩⟩
        ((evalClause_bphpClause k u v (rowVec x u) x).mp hc).elim (fun h1 => h1 rfl) (fun h1 => h1 heq'.symm)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_use i j hi hlt heq
    · exact hlt_use j i hj hgt heq.symm
  · rintro h c ⟨⟨i, j⟩, hp, hcm⟩; rw [mem_orderedPairs] at hp; dsimp only at hp; split_ifs at hcm with hi
    · rcases List.mem_map.mp hcm with ⟨a, _, rfl⟩; rw [evalClause_bphpClause]
      exact (em (rowVec x i = a)).elim (fun hia => Or.inr fun hja =>
        h i j hi (by omega) (fun he => by subst he; omega) (hia.trans hja.symm)) Or.inl
    · cases hcm

/-- Boolean function `F(X_1, ..., X_{2^k}) = ∃ X_0, ⋀_{i ≠ 0} [X_0 ≠ X_i]` (`Lemma 27`). -/
noncomputable def existsDistinctFn (k : Nat) (x : Fin (bphpNumVars k) → Bool) : Bool :=
  by classical exact decide (∃ s : Fin k → Bool, ∀ i : Fin (2 ^ k + 1), 0 < i.val → s ≠ rowVec x i)

/-- **Lemma 27 Equivalence:** `existsDistinctFn k x = !(evalCNF (allDistinctCNF k) x)`. -/
theorem existsDistinctFn_eq_not_allDistinct {k : Nat} (x : Fin (bphpNumVars k) → Bool) :
    existsDistinctFn k x = !(evalCNF (allDistinctCNF k) x) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [existsDistinctFn, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, evalCNF_allDistinctCNF_iff]
  let rest : Finset (Fin (2 ^ k + 1)) := Finset.univ.erase 0
  have hrcard : rest.card = 2 ^ k := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hpos : ∀ r : Fin (2 ^ k + 1), r ∈ rest ↔ 0 < r.val := fun r =>
    ⟨fun hr => Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h),
      fun h => Finset.mem_erase.mpr ⟨fun h0 => by subst h0; exact Nat.lt_irrefl 0 h, Finset.mem_univ _⟩⟩
  constructor
  · rintro ⟨s, hs⟩ hall
    have hinj : Set.InjOn (rowVec x) rest := fun i hi j hj heq => by
      by_contra hne; exact hall i j ((hpos i).mp hi) ((hpos j).mp hj) hne heq
    have himg : rest.image (rowVec x) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn hinj, hrcard]; simp [Fintype.card_pi])
    rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ s) with ⟨i, hi, his⟩
    exact hs i ((hpos i).mp hi) his.symm
  · intro hnot; push Not at hnot; rcases hnot with ⟨i, j, hi, hj, hne, heq⟩
    have hsub : rest.image (rowVec x) ⊆ (rest.erase j).image (rowVec x) := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      by_cases hrj : r = j
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, (hpos i).mpr hi⟩, hrj ▸ heq⟩
      · exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrj, hr⟩, rfl⟩
    have hc1 := Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Finset.card_erase_of_mem ((hpos j).mpr hj), hrcard] at hc1
    rcases Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (rest.image (rowVec x)))
      have := card_bitStrings k; omega : 0 < (Finset.univ \ rest.image (rowVec x)).card) with ⟨s, hs⟩
    exact ⟨s, fun r hr hsr => (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨r, (hpos r).mpr hr, hsr.symm⟩)⟩

/-- **Corollary 26 (Separating-Family Core):** For `k ≥ 3` and any variable order `π`,
`allDistinctCNF k` admits a cut with a separating family of size `2 ^ (2 ^ k / (2 * k) - 1)`. -/
theorem corollary26_separating_family {k : Nat} (hk : 3 ≤ k) (π : Equiv.Perm (Fin (bphpNumVars k))) :
    let t := 2 ^ k / (2 * k) - 1
    ∃ (cut : Nat) (_ : cut ≤ bphpNumVars k) (ρ : (Fin t → Bool) → (Fin cut → Bool)),
      ∀ p q : Fin t → Bool, p ≠ q → ∃ x : Fin (bphpNumVars k) → Bool,
        evalCNF (allDistinctCNF k) (patchPrefix π cut (ρ p) x) ≠
        evalCNF (allDistinctCNF k) (patchPrefix π cut (ρ q) x) := by
  classical
  have hsub : ∀ c ∈ allDistinctCNF k, c ∈ bphpCNF k := fun c hc => by
    rcases List.mem_flatMap.mp hc with ⟨⟨i, j⟩, hp, hcm⟩; split_ifs at hcm with hi
    · rcases List.mem_map.mp hcm with ⟨a, _, rfl⟩
      exact (mem_bphpCNF _).mpr ⟨i, j, a, (mem_orderedPairs (i, j)).mp hp, rfl⟩
    · cases hcm
  have h1lt : 1 < 2 ^ k + 1 := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk; omega
  let i₀ : Fin (2 ^ k + 1) := 0; let j₀ : Fin (2 ^ k + 1) := ⟨1, h1lt⟩
  have hmiss : ¬ hasBPHPClause (allDistinctCNF k) i₀ j₀ (fun _ => false) := by
    rintro (⟨_, hm⟩ | ⟨hlt, _⟩)
    · rcases List.mem_flatMap.mp hm with ⟨⟨i, j⟩, _, hcm⟩; split_ifs at hcm with hi
      · rcases List.mem_map.mp hcm with ⟨_, _, heq⟩
        have h0 := (bphpClause_injective (by omega) heq).1; subst h0; simp [i₀] at hi
      · cases hcm
    · simp [i₀, j₀] at hlt
  let Y : Finset (Fin (2 ^ k + 1)) := Finset.univ.erase i₀
  have hmin : min (Y.card / 2 - 2) (2 ^ k / (2 * k) - 1) = 2 ^ k / (2 * k) - 1 := by
    rw [show Y.card = 2 ^ k by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp]
    exact Nat.min_eq_right (two_pow_div_le_half_sub_two hk)
  have h22 := lemma22_separating_family (by omega : 1 ≤ k) hsub
    (fun h => by have := congrArg Fin.val h; simp [i₀, j₀] at this)
    hmiss (Z := ∅) (Y := Y) (fun _ _ => mem_nonZRows.mpr fun _ => Finset.notMem_empty _)
    (fun i hi j hj hne a => by
      have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have mk : ∀ u v : Fin (2 ^ k + 1), 0 < u.val → u.val < v.val → bphpClause k u v a ∈ allDistinctCNF k :=
        fun u v hu huv => List.mem_flatMap.mpr ⟨(u, v), (mem_orderedPairs (u, v)).mpr huv, by
          simp only [hu, ↓reduceIte]; exact List.mem_map.mpr ⟨a, mem_allBitStrings a, rfl⟩⟩
      exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (fun hlt => Or.inl ⟨hlt, mk i j hi0 hlt⟩) (fun hgt => Or.inr ⟨hgt, mk j i hj0 hgt⟩)) π
  dsimp only at h22; rw [hmin] at h22; rcases h22 with ⟨cut, hcut, ρ, hsep⟩
  exact ⟨cut, hcut, ρ, fun p q hne => let ⟨x, hx⟩ := hsep p q hne; ⟨x, by simpa using hx⟩⟩

/-- **Corollary 26 (Itsykson–Ovcharov 2024, Section 4.1):** For `k ≥ 3`, every OBDD computing
`⋀_{0 < i < j ≤ 2^k} [X_i ≠ X_j]` has size at least `2 ^ (2 ^ k / (2 * k) - 1)`. -/
theorem corollary26_all_distinct_obdd_lb {k : Nat} (hk : 3 ≤ k)
    {π : Equiv.Perm (Fin (bphpNumVars k))} {G : OBDD (bphpNumVars k)}
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = evalCNF (allDistinctCNF k) x) :
    2 ^ (2 ^ k / (2 * k) - 1) ≤ G.size :=
  let ⟨_, hcut, ρ, hsep⟩ := corollary26_separating_family hk π; obdd_lb_of_fin_sep hwo heval hcut ρ hsep

/-- **Lemma 27 (Separating-Family Core, Itsykson–Ovcharov 2024, Section 4.2):** For `k ≥ 3` and any
ordering `π`, `existsDistinctFn k` admits a separating family of size `2 ^ (2 ^ k / (2 * k) - 1)`. -/
theorem lemma27_separating_family {k : Nat} (hk : 3 ≤ k) (π : Equiv.Perm (Fin (bphpNumVars k))) :
    let t := 2 ^ k / (2 * k) - 1
    ∃ (cut : Nat) (_ : cut ≤ bphpNumVars k) (ρ : (Fin t → Bool) → (Fin cut → Bool)),
      ∀ p q : Fin t → Bool, p ≠ q → ∃ x : Fin (bphpNumVars k) → Bool,
        existsDistinctFn k (patchPrefix π cut (ρ p) x) ≠ existsDistinctFn k (patchPrefix π cut (ρ q) x) :=
  let ⟨cut, hcut, ρ, hsep⟩ := corollary26_separating_family hk π
  ⟨cut, hcut, ρ, fun p q hne => let ⟨x, hx⟩ := hsep p q hne
    ⟨x, fun h => hx (Bool.not_inj (by simpa [existsDistinctFn_eq_not_allDistinct] using h))⟩⟩

/-- **Lemma 27 (Itsykson–Ovcharov 2024, Section 4.2):** For `k ≥ 3`, every OBDD computing
`∃ X_0, ⋀_{i ≠ 0} [X_0 ≠ X_i]` has size at least `2 ^ (2 ^ k / (2 * k) - 1)`. -/
theorem lemma27_exists_distinct_obdd_lb {k : Nat} (hk : 3 ≤ k)
    {π : Equiv.Perm (Fin (bphpNumVars k))} {G : OBDD (bphpNumVars k)}
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = existsDistinctFn k x) :
    2 ^ (2 ^ k / (2 * k) - 1) ≤ G.size :=
  let ⟨_, hcut, ρ, hsep⟩ := lemma27_separating_family hk π; obdd_lb_of_fin_sep hwo heval hcut ρ hsep

/-! ## Section 3: `Lemma 23` — Heavy Projected Row Dichotomy (Section 4.2) -/

/-- Set `A_{i,j}` of strings `a ∈ {0, 1}^l` for which clause `(X_i ≠ a ∨ X_j ≠ a)` lies in `C`. -/
noncomputable def pairClauseSet {l : Nat} (C : CNF (bphpNumVars l))
    (i j : Fin (2 ^ l + 1)) : Finset (Fin l → Bool) :=
  by classical exact Finset.univ.filter fun a => hasBPHPClause C i j a

/-- Set `A_T = ⋃_{i, j ∈ T} A_{i,j}` of strings blocked on some pair of rows inside `T`. -/
noncomputable def subsetClauseSet {l : Nat} (C : CNF (bphpNumVars l))
    (T : Finset (Fin (2 ^ l + 1))) : Finset (Fin l → Bool) :=
  by classical exact Finset.univ.filter fun a => ∃ i ∈ T, ∃ j ∈ T, hasBPHPClause C i j a

/-- **Lemma 23, Case 1:** If some `T ⊆ nonZRows Z` of size `2 ^ k` has `|A_T| < 2 ^ (l - k)`,
restricting non-`Z₀` columns of `T ∪ {r₀}` to an unused suffix `b` and other rows to distinct
non-`b`-suffix strings reduces `existSet Z (evalCNF C)` to `existsDistinctFn k` directly via
`obdd_size_ge_of_restricted_separating_family`. -/
theorem lemma23_case1_lb {l k : Nat} (hk3 : 3 ≤ k) (hkl : k < l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {Z : Finset (Fin (bphpNumVars l))}
    (hZall : ∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a)
    {r₀ : Fin (2 ^ l + 1)} (hr₀ : (rowZCols Z r₀).card = k) {T : Finset (Fin (2 ^ l + 1))}
    (hTsub : T ⊆ nonZRows Z) (hTcard : T.card = 2 ^ k) (hAT_lt : (subsetClauseSet C T).card < 2 ^ (l - k))
    {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G)
    (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) : 2 ^ (2 ^ k / (2 * k) - 1) ≤ G.size := by
  classical
  have hl : 0 < l := by omega
  have hk0 : 0 < k := by omega
  let Z₀ := rowZCols Z r₀; let Z₀c := Finset.univ \ Z₀
  have hZ₀c_card : Z₀c.card = l - k := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z₀)
    simp only [Finset.card_univ, Fintype.card_fin] at this; dsimp only [Z₀c]; rw [show Z₀.card = k from hr₀] at this
    omega
  let suf : (Fin l → Bool) → (Z₀c → Bool) := fun s j => s j.val
  have ⟨b, hb_not⟩ : ∃ b : Z₀c → Bool, b ∉ (subsetClauseSet C T).image suf := by
    have h1 := Finset.card_image_le (s := subsetClauseSet C T) (f := suf)
    have h2 : (Finset.univ : Finset (Z₀c → Bool)).card = 2 ^ (l - k) := by
      rw [Finset.card_univ, Fintype.card_pi]; simp [hZ₀c_card]
    rcases Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((subsetClauseSet C T).image suf)); omega :
      0 < (Finset.univ \ (subsetClauseSet C T).image suf).card) with ⟨b, hb⟩
    exact ⟨b, (Finset.mem_sdiff.mp hb).2⟩
  have : Inhabited (Fin l) := ⟨⟨0, hl⟩⟩
  rcases exists_bij_of_card_eq (Finset.univ : Finset (Fin k)) Z₀ (by simpa [Z₀] using hr₀.symm) with
    ⟨colMap, hcolMem, hcolInj, hcolSurj⟩
  rcases exists_bij_of_card_eq (Finset.univ : Finset (Fin (2 ^ k))) T (by simpa using hTcard.symm) with
    ⟨rowT, hrowTMem, hrowTInj, hrowTSurj⟩
  have hr₀_z : r₀ ∈ zRows Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
  have hr₀_notT : r₀ ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 hr₀_z
  let rowMap : Fin (2 ^ k + 1) → Fin (2 ^ l + 1) := fun i =>
    if h : i.val = 0 then r₀ else rowT ⟨i.val - 1, by omega⟩
  have hrowMap_inj : Function.Injective rowMap := fun i₁ i₂ h => by
    dsimp only [rowMap] at h; split_ifs at h with h1 h2
    · exact Fin.ext (by omega)
    · exact False.elim (hr₀_notT (h ▸ hrowTMem _ (Finset.mem_univ _)))
    · exact False.elim (hr₀_notT (h.symm ▸ hrowTMem _ (Finset.mem_univ _)))
    · have hv := congrArg Fin.val (hrowTInj (Finset.mem_univ _) (Finset.mem_univ _) h)
      dsimp only at hv; exact Fin.ext (by omega)
  let Active := insert r₀ T; let NonBSuf := Finset.univ.filter fun s => suf s ≠ b
  have hNonB_card : (Finset.univ \ Active).card = NonBSuf.card := by
    let bExt : Fin l → Bool := fun j => if h : j ∈ Z₀c then b ⟨j, h⟩ else false
    have hcomp : Finset.univ \ subcubeV bExt Z₀ = NonBSuf := by
      ext s; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, subcubeV, Finset.mem_filter, NonBSuf]; constructor
      · intro h heq; exact h fun j hjZ => by
          have hjc : j ∈ Z₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjZ⟩
          simpa [suf, bExt, hjc] using congrFun heq ⟨j, hjc⟩
      · intro h hall; exact h (funext fun ⟨j, hjc⟩ => by
          simpa [suf, bExt, hjc] using hall j (Finset.mem_sdiff.mp hjc).2)
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Active)
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (subcubeV bExt Z₀))
    have : Active.card = 2 ^ k + 1 := by rw [Finset.card_insert_of_notMem hr₀_notT, hTcard]
    have : (subcubeV bExt Z₀).card = 2 ^ k := by rw [subcubeV_card, hr₀]
    have : (Finset.univ : Finset (Fin (2 ^ l + 1))).card = 2 ^ l + 1 := by simp
    have := card_bitStrings l; rw [← hcomp]; omega
  rcases exists_bij_of_card_eq (Finset.univ \ Active) NonBSuf hNonB_card with ⟨u, huMem, huInj, _⟩
  let σ : PartialAssign (bphpNumVars l) := fun v =>
    if bphpRow l hl v ∈ Active then
      if h : bphpCol l hl v ∈ Z₀c then some (b ⟨bphpCol l hl v, h⟩) else none
    else some (u (bphpRow l hl v) (bphpCol l hl v))
  let emb : Fin (bphpNumVars k) → Fin (bphpNumVars l) := fun w =>
    bphpVar l (rowMap (bphpRow k hk0 w)) (colMap (bphpCol k hk0 w))
  have hemb_inj : Function.Injective emb := fun w₁ w₂ h => by
    rcases bphpVar_injective l h with ⟨hr, hc⟩
    rw [← bphpVar_row_col k hk0 w₁, ← bphpVar_row_col k hk0 w₂, hrowMap_inj hr,
      hcolInj (Finset.mem_univ _) (Finset.mem_univ _) hc]
  have hcol_inv : ∀ j ∈ Z₀, ∃ c : Fin k, colMap c = j := fun j hj => let ⟨c, _, hc⟩ := hcolSurj j hj; ⟨c, hc⟩
  let unemb : Fin (bphpNumVars l) → Option (Fin (bphpNumVars k)) := fun v =>
    if h : ∃ w, emb w = v then some h.choose else none
  have hunemb_emb : ∀ w, unemb (emb w) = some w := fun w => by
    have h : ∃ w', emb w' = emb w := ⟨w, rfl⟩; simp only [unemb, h, ↓reduceDIte, hemb_inj h.choose_spec]
  rcases exists_strictMono_enum (Finset.univ : Finset (Fin (bphpNumVars k))) (fun w => (π.symm (emb w)).val)
      (fun w₁ _ w₂ _ h => hemb_inj (π.symm.injective (Fin.ext h))) with ⟨eOrd, _, heOrdSurj, heOrdMono⟩
  have hcard_k : (Finset.univ : Finset (Fin (bphpNumVars k))).card = bphpNumVars k := by simp
  let πk : Equiv.Perm (Fin (bphpNumVars k)) := Equiv.ofBijective (fun i => eOrd (Fin.cast hcard_k.symm i))
    ⟨fun _ _ h => Fin.cast_injective _ (strictMono_fin_inj (rk := fun w => (π.symm (emb w)).val) heOrdMono h), fun w =>
      let ⟨i, hi⟩ := heOrdSurj w (Finset.mem_univ _)
      ⟨Fin.cast hcard_k i, by simp only [Fin.cast_cast, Fin.cast_refl]; exact hi⟩⟩
  have hπk_mono : ∀ i j : Fin (bphpNumVars k), i.val < j.val →
      (π.symm (emb (πk i))).val < (π.symm (emb (πk j))).val := fun i j hij =>
    heOrdMono (Fin.cast hcard_k.symm i) (Fin.cast hcard_k.symm j) (by simp only [Fin.val_cast]; exact hij)
  rcases lemma27_separating_family hk3 πk with ⟨cutk, hcutk, ρk, hsepk⟩
  let K : Nat := if h : 0 < cutk then (π.symm (emb (πk ⟨cutk - 1, by omega⟩))).val + 1 else 0
  have hK_le : K ≤ bphpNumVars l := by dsimp only [K]; split_ifs; exact (π.symm _).isLt; exact Nat.zero_le _
  have hcut_iff : ∀ w : Fin (bphpNumVars k), (π.symm (emb w)).val < K ↔ (πk.symm w).val < cutk := fun w => by
    dsimp only [K]; split_ifs with hpos
    · constructor
      · intro hlt; by_contra hge
        have h1 := hπk_mono ⟨cutk - 1, by omega⟩ (πk.symm w) (by dsimp only; omega)
        rw [Equiv.apply_symm_apply] at h1; omega
      · intro hlt; rcases Nat.eq_or_lt_of_le (show (πk.symm w).val ≤ cutk - 1 by omega) with heq | hst
        · rw [show (⟨cutk - 1, by omega⟩ : Fin (bphpNumVars k)) = πk.symm w from Fin.ext heq.symm,
            Equiv.apply_symm_apply]; omega
        · have h1 := hπk_mono (πk.symm w) ⟨cutk - 1, by omega⟩ hst; rw [Equiv.apply_symm_apply] at h1; omega
    · simp [show cutk = 0 by omega]
  have hequiv : ∀ y : Fin (bphpNumVars l) → Bool,
      existSet Z (evalCNF C) (σ.apply y) = existsDistinctFn k (fun w => y (emb w)) := fun y => by
    apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existsDistinctFn, decide_eq_true_eq]; constructor
    · rintro ⟨w, hag, hw⟩
      refine ⟨fun c => w (bphpVar l r₀ (colMap c)), fun i hi heq => ?_⟩
      have hiT : rowMap i ∈ T := by
        dsimp only [rowMap]; simp only [show i.val ≠ 0 by omega, ↓reduceDIte]; exact hrowTMem _ (Finset.mem_univ _)
      have hrow_eq : rowVec w r₀ = rowVec w (rowMap i) := funext fun j => by
        by_cases hj : j ∈ Z₀
        · rcases hcol_inv j hj with ⟨c, rfl⟩
          have h1 := congrFun heq c; simp only [rowVec, emb, bphpRow_bphpVar, bphpCol_bphpVar] at h1
          have hσ0 : σ (bphpVar l (rowMap i) (colMap c)) = none := by
            have hnc : colMap c ∉ Z₀c := fun h => (Finset.mem_sdiff.mp h).2 (hcolMem c (Finset.mem_univ _))
            simp [σ, Active, hiT, hnc]
          simp only [rowVec]; rw [h1, hag _ (mem_nonZRows.mp (hTsub hiT) (colMap c)), PartialAssign.apply, hσ0]; rfl
        · have hjc : j ∈ Z₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          simp only [rowVec]
          rw [hag _ (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), hag _ (mem_nonZRows.mp (hTsub hiT) j)]
          simp [PartialAssign.apply, σ, Active, hiT, hjc]
      have hfl := evalCNF_false_of_hasBPHPClause
        (hZall r₀ (rowMap i) (rowVec w r₀) (fun h => hr₀_notT (h ▸ hiT)) (Or.inl hr₀_z)) rfl hrow_eq.symm
      rw [hw] at hfl; cases hfl
    · rintro ⟨s₀, hs₀⟩
      let rows : Fin (2 ^ l + 1) → Fin l → Bool := fun r j =>
        if r = r₀ then if h : j ∈ Z₀c then b ⟨j, h⟩ else
          s₀ (hcol_inv j (by by_contra hnz; exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnz⟩))).choose
        else if r ∈ T then if h : j ∈ Z₀c then b ⟨j, h⟩ else y (bphpVar l r j) else u r j
      refine ⟨assignOfRows hl rows, fun v hv => ?_, ?_⟩
      · simp only [assignOfRows, PartialAssign.apply, σ, rows]
        by_cases hr : bphpRow l hl v = r₀
        · have hnc : bphpCol l hl v ∈ Z₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
            simp only [Z₀, rowZCols, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [← hr, bphpVar_row_col] at hm; exact hv hm⟩
          simp [Active, hr, hnc]
        · by_cases hrT : bphpRow l hl v ∈ T
          · by_cases hnc : bphpCol l hl v ∈ Z₀c <;> simp [Active, hr, hrT, hnc, bphpVar_row_col]
          · simp [Active, hr, hrT]
      · refine evalCNF_true_of_row_collisions_omitted hl hsub rows fun p q hne heq hcl => ?_
        have hsuf_eq : ∀ r ∈ Active, suf (rows r) = b := fun r hr => funext fun ⟨j, hjc⟩ =>
          (Finset.mem_insert.mp hr).elim (fun h => by simp [suf, rows, h, hjc])
            (fun hrT => by simp [suf, rows, hjc, show r ≠ r₀ from fun h => hr₀_notT (h ▸ hrT), hrT])
        have hrow_u : ∀ r ∉ Active, rows r = u r := fun r hr => funext fun j => by
          simp [rows, show r ≠ r₀ from fun h => hr (h ▸ Finset.mem_insert_self _ _),
            show r ∉ T from fun h => hr (Finset.mem_insert_of_mem h)]
        have hsuf_ne : ∀ r ∉ Active, suf (rows r) ≠ b := fun r hr =>
          hrow_u r hr ▸ (Finset.mem_filter.mp (huMem r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩))).2
        have hr0_ne_T : ∀ r ∈ T, rows r₀ ≠ rows r := fun r hr hEq => by
          rcases hrowTSurj r hr with ⟨i, _, rfl⟩
          refine hs₀ ⟨i.val + 1, by omega⟩ (by simp) (funext fun c => ?_)
          have hcolZ := hcolMem c (Finset.mem_univ _)
          have hc_eq := congrFun hEq (colMap c)
          simp only [rows, show colMap c ∉ Z₀c from fun h => (Finset.mem_sdiff.mp h).2 hcolZ, ↓reduceIte,
            ↓reduceDIte, show rowT i ≠ r₀ from fun h => hr₀_notT (h ▸ hr), hr] at hc_eq
          rw [hcolInj (Finset.mem_univ _) (Finset.mem_univ _) (hcol_inv (colMap c) hcolZ).choose_spec] at hc_eq
          simpa [rowVec, emb, rowMap] using hc_eq
        by_cases hpA : p ∈ Active <;> by_cases hqA : q ∈ Active
        · rcases Finset.mem_insert.mp hpA with rfl | hpT <;> rcases Finset.mem_insert.mp hqA with rfl | hqT
          · exact hne rfl
          · exact hr0_ne_T q hqT heq
          · exact hr0_ne_T p hpT heq.symm
          · exact hb_not (Finset.mem_image.mpr ⟨rows p,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpT, q, hqT, hcl⟩, hsuf_eq p hpA⟩)
        · exact hsuf_ne q hqA (heq ▸ hsuf_eq p hpA)
        · exact hsuf_ne p hpA (heq.symm ▸ hsuf_eq q hqA)
        · rw [hrow_u p hpA, hrow_u q hqA] at heq
          exact hne (huInj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpA⟩)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqA⟩) heq)
  let ρl : (Fin (2 ^ k / (2 * k) - 1) → Bool) → (Fin K → Bool) := fun p idx =>
    match unemb (π ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hK_le⟩) with
    | some w => if h : (πk.symm w).val < cutk then ρk p ⟨(πk.symm w).val, h⟩ else false
    | none => false
  simpa [Fintype.card_pi] using obdd_size_ge_of_restricted_separating_family hwo hK_le σ ρl fun p q hne => by
    rcases hsepk p q hne with ⟨xk, hxk⟩
    let xl : Fin (bphpNumVars l) → Bool := fun v => match unemb v with | some w => xk w | none => false
    refine ⟨xl, ?_⟩; rw [heval, heval, hequiv, hequiv]
    have hmatch : ∀ c, (fun w => patchPrefix π K (ρl c) xl (emb w)) = patchPrefix πk cutk (ρk c) xk := fun c =>
      funext fun w => by
        unfold patchPrefix; by_cases hlt : (π.symm (emb w)).val < K
        · simp only [hlt, (hcut_iff w).mp hlt, ↓reduceDIte, ρl, Equiv.apply_symm_apply π (emb w), hunemb_emb]
        · simp only [hlt, show ¬ (πk.symm w).val < cutk from fun h => hlt ((hcut_iff w).mpr h),
            ↓reduceDIte, xl, hunemb_emb]
    rw [hmatch p, hmatch q]; exact hxk

/-- **Lemma 23, Case 2:** If every `2 ^ k`-row subset `T ⊆ nonZRows Z` has `|A_T| ≥ 2 ^ (l - k)`,
strided sets over `π`-ordered `W = nonZRows Z \ {i₀, j₀}` plus greedy radius-2 ball avoidance
yield `2 ^ t ≤ G.size` via `Lemma 25`. -/
theorem lemma23_case2_lb {l k t : Nat} (hk3 : 3 ≤ k) (h3k : 3 * k ≤ l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool} (hne_ij : i₀ ≠ j₀)
    (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀) {Z : Finset (Fin (bphpNumVars l))}
    (hY_big : 2 ^ (l - 1) + 1 ≤ (nonZRows Z).card)
    (hcase2 : ∀ T ⊆ nonZRows Z, T.card = 2 ^ k → 2 ^ (l - k) ≤ (subsetClauseSet C T).card)
    (ht_I : t ≤ ((2 ^ (l - 1) - 1) / 2 ^ k) / 2 ^ k) (ht_vol : t * hammingVol l 2 < 2 ^ (l - 3 * k))
    {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G)
    (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) : 2 ^ t ≤ G.size := by
  classical
  have hl : 0 < l := by omega
  by_cases ht0 : t = 0
  · subst ht0; exact obdd_lb_of_fin_sep hwo heval (Nat.zero_le _) (fun _ => Fin.elim0)
      (fun _ _ hne => False.elim (hne (funext fun i => i.elim0)))
  · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hpair_dense : ∀ T ⊆ nonZRows Z, T.card = 2 ^ k →
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ 2 ^ (l - 3 * k) ≤ (pairClauseSet C i j).card := fun T hTsub hTcard => by
      by_contra hall; push Not at hall
      have hcov : subsetClauseSet C T ⊆ T.offDiag.biUnion fun p => pairClauseSet C p.1 p.2 := fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨i, hiT, j, hjT, hcl⟩
        have hne : i ≠ j := by rcases hcl with ⟨h, _⟩ | ⟨h, _⟩ <;> intro hEq <;> subst hEq <;> omega
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨hiT, hjT, hne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      have hoff_lt : T.offDiag.card < 2 ^ (2 * k) := by
        rw [Finset.offDiag_card, hTcard, ← Nat.pow_add, show k + k = 2 * k by omega]
        have := Nat.pow_pos (a := 2) (n := k) (by norm_num)
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show k ≤ 2 * k by omega); omega
      have hsum : (subsetClauseSet C T).card < 2 ^ (l - k) := calc
        (subsetClauseSet C T).card ≤ ∑ p ∈ T.offDiag, (pairClauseSet C p.1 p.2).card :=
            Nat.le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ T.offDiag, 2 ^ (l - 3 * k) := Finset.sum_le_sum fun p hp =>
            let ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp; Nat.le_of_lt (hall p.1 h1 p.2 h2 hne)
        _ < 2 ^ (2 * k) * 2 ^ (l - 3 * k) := by
            simpa using Nat.mul_lt_mul_of_pos_right hoff_lt (Nat.pow_pos (a := 2) (n := l - 3 * k) (by norm_num))
        _ = 2 ^ (l - k) := by rw [← Nat.pow_add]; congr 1; omega
      have := hcase2 T hTsub hTcard; omega
    let W := nonZRows Z \ {i₀, j₀}
    have hW_card : 2 ^ (l - 1) - 1 ≤ W.card := by have := card_sdiff_pair_ge (nonZRows Z) hne_ij; dsimp only [W]; omega
    rcases exists_strictMono_enum W (firstNonZRank hl π Z) ((firstNonZRank_injective hl π Z).injOn) with
      ⟨w, hwMem, _, hwMono⟩
    have hw_inj : Function.Injective w := strictMono_fin_inj hwMono
    let d := W.card / 2 ^ k
    have hd_ge : (2 ^ (l - 1) - 1) / 2 ^ k ≤ d := Nat.div_le_div_right hW_card
    have hd_pos : 0 < d := by
      have h1 : 1 ≤ d / 2 ^ k := Nat.le_trans ht_pos (Nat.le_trans ht_I (Nat.div_le_div_right hd_ge))
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.zero_div] at h1; omega
    have hidx_lt : ∀ (idx : Fin d) (r : Fin (2 ^ k)), idx.val + r.val * d < W.card := fun idx r => by
      have h1 := Nat.mul_le_mul_right d (show r.val + 1 ≤ 2 ^ k by omega)
      have h2 : (r.val + 1) * d = d + r.val * d := by ring
      have h3 : 2 ^ k * d ≤ W.card := Nat.mul_div_le W.card (2 ^ k); have h4 := idx.isLt; omega
    have hstride : ∀ idx : Fin d, ∃ e f : Fin (2 ^ k), e.val < f.val ∧
        2 ^ (l - 3 * k) ≤ (pairClauseSet C (w ⟨idx.val + e.val * d, hidx_lt idx e⟩)
          (w ⟨idx.val + f.val * d, hidx_lt idx f⟩)).card := fun idx => by
      let L := (Finset.univ : Finset (Fin (2 ^ k))).image fun r => w ⟨idx.val + r.val * d, hidx_lt idx r⟩
      have hLcard : L.card = 2 ^ k := by
        rw [Finset.card_image_of_injective _ fun _ _ h => by
          have hv := congrArg Fin.val (hw_inj h); dsimp only at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos (by omega))]; simp
      rcases hpair_dense L (fun _ hx => let ⟨_, _, hr⟩ := Finset.mem_image.mp hx
        hr ▸ (Finset.mem_sdiff.mp (hwMem _)).1) hLcard with ⟨_, hxL, _, hyL, hne, hcard⟩
      rcases Finset.mem_image.mp hxL with ⟨r₁, _, rfl⟩; rcases Finset.mem_image.mp hyL with ⟨r₂, _, rfl⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h : r₁ = r₂ => hne (h ▸ rfl))) with hlt | hgt
      · exact ⟨r₁, r₂, hlt, hcard⟩
      · have hsym : ∀ u v, pairClauseSet C u v = pairClauseSet C v u := fun _ _ => by
          ext a; simp [pairClauseSet, hasBPHPClause_symm]
        exact ⟨r₂, r₁, hgt, hsym _ _ ▸ hcard⟩
    choose eIdx fIdx hef_lt hef_card using hstride
    have ⟨f₀, hf₀_card⟩ : ∃ f₀ : Fin (2 ^ k), t ≤ (Finset.univ.filter fun idx : Fin d => fIdx idx = f₀).card := by
      by_contra hlt; push Not at hlt
      have hsum : d < 2 ^ k * t := calc
        d = ∑ f₀ : Fin (2 ^ k), (Finset.univ.filter fun idx : Fin d => fIdx idx = f₀).card := by
            rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]; simp
        _ ≤ ∑ _f₀ : Fin (2 ^ k), (t - 1) := Finset.sum_le_sum fun f₀ _ => Nat.le_sub_one_of_lt (hlt f₀)
        _ < 2 ^ k * t := by
            simpa using Nat.mul_lt_mul_of_pos_left (by omega : t - 1 < t) (Nat.pow_pos (a := 2) (n := k) (by norm_num))
      have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))).mpr (by rwa [Nat.mul_comm] : d < t * 2 ^ k)
      have := Nat.le_trans ht_I (Nat.div_le_div_right hd_ge); omega
    have : Inhabited (Fin d) := ⟨⟨0, hd_pos⟩⟩
    rcases exists_inj_of_card_le (Finset.univ : Finset (Fin t)) (Finset.univ.filter fun idx => fIdx idx = f₀)
      (by simpa using hf₀_card) with ⟨pick, hpickM, hpickI⟩
    have hpick_f : ∀ m : Fin t, fIdx (pick m) = f₀ := fun m => (Finset.mem_filter.mp (hpickM m (Finset.mem_univ _))).2
    have hcut_lt : f₀.val * d < W.card := by simpa using hidx_lt ⟨0, hd_pos⟩ f₀
    let cut := firstNonZRank hl π Z (w ⟨f₀.val * d, hcut_lt⟩)
    let s₁ : Fin t → Fin (2 ^ l + 1) := fun m =>
      w ⟨(pick m).val + (eIdx (pick m)).val * d, hidx_lt (pick m) (eIdx (pick m))⟩
    let s₂ : Fin t → Fin (2 ^ l + 1) := fun m => w ⟨(pick m).val + f₀.val * d, hidx_lt (pick m) f₀⟩
    have hlt_cut_idx : ∀ m : Fin t, (pick m).val + (eIdx (pick m)).val * d < f₀.val * d := fun m => by
      have := hpick_f m ▸ hef_lt (pick m)
      have := Nat.mul_le_mul_right d (show (eIdx (pick m)).val + 1 ≤ f₀.val by omega)
      have : ((eIdx (pick m)).val + 1) * d = d + (eIdx (pick m)).val * d := by ring
      have := (pick m).isLt; omega
    have hs₁_inj : Function.Injective s₁ := fun m₁ m₂ h => by
      have hmod := congrArg (· % d) (congrArg Fin.val (hw_inj h)); dsimp only at hmod
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (pick m₁).isLt, Nat.mod_eq_of_lt (pick m₂).isLt] at hmod
      exact hpickI (Finset.mem_univ _) (Finset.mem_univ _) (Fin.ext hmod)
    have hs₂_inj : Function.Injective s₂ := fun _ _ h =>
      hpickI (Finset.mem_univ _) (Finset.mem_univ _)
        (Fin.ext (by have := congrArg Fin.val (hw_inj h); dsimp only at this; omega))
    have hs_disj : ∀ m₁ m₂, s₁ m₁ ≠ s₂ m₂ := fun m₁ _ h => by
      have := congrArg Fin.val (hw_inj h); dsimp only at this; have := hlt_cut_idx m₁; omega
    have hgreedy : ∀ (q : Nat) (hq : q ≤ t), ∃ a : Fin q → Fin l → Bool,
        (∀ m : Fin q, a m ∈ pairClauseSet C (s₁ ⟨m.val, by omega⟩) (s₂ ⟨m.val, by omega⟩)) ∧
        (∀ m : Fin q, 3 ≤ hammingDist a₀ (a m)) ∧
        (∀ m₁ m₂ : Fin q, m₁ ≠ m₂ → 3 ≤ hammingDist (a m₁) (a m₂)) := by
      intro q; induction q with
      | zero => exact fun _ => ⟨Fin.elim0, fun m => m.elim0, fun m => m.elim0, fun m _ _ => m.elim0⟩
      | succ q ih =>
        intro hqle; rcases ih (by omega) with ⟨a', ha'M, ha'0, ha'D⟩
        let Aq := pairClauseSet C (s₁ ⟨q, by omega⟩) (s₂ ⟨q, by omega⟩)
        let forb := hammingBall a₀ 2 ∪ (Finset.univ : Finset (Fin q)).biUnion fun j => hammingBall (a' j) 2
        have hforb_lt : forb.card < Aq.card := by
          have hc1 : forb.card ≤ (q + 1) * hammingVol l 2 := calc
            forb.card ≤ (hammingBall a₀ 2).card + ∑ j : Fin q, (hammingBall (a' j) 2).card :=
                Nat.le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)
            _ = (q + 1) * hammingVol l 2 := by simp [hammingBall_card_eq]; ring
          have := Nat.mul_le_mul_right (hammingVol l 2) hqle
          have : 2 ^ (l - 3 * k) ≤ Aq.card := by
            have h := hef_card (pick ⟨q, by omega⟩); dsimp only [Aq, s₁, s₂]; rw [← hpick_f ⟨q, by omega⟩]; exact h
          omega
        rcases Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_inter Aq forb
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Aq) (s₂ := forb)); omega :
          0 < (Aq \ forb).card) with ⟨anew, hanew⟩
        rw [Finset.mem_sdiff] at hanew
        have hdist_old : ∀ j : Fin q, 3 ≤ hammingDist (a' j) anew := fun j => by
          by_contra hlt; exact hanew.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))
        refine ⟨Fin.snoc a' anew, fun m => Fin.lastCases (by simpa using hanew.1) (fun j => by simpa using ha'M j) m,
          fun m => Fin.lastCases (by
            simp only [Fin.snoc_last]; by_contra hlt
            exact hanew.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)))
            (fun j => by simpa using ha'0 j) m,
          fun m₁ m₂ hne => Fin.lastCases (fun m₂ hne => Fin.lastCases (fun h => False.elim (h rfl))
            (fun j₂ _ => by simpa [hammingDist_comm] using hdist_old j₂) m₂ hne)
            (fun j₁ m₂ hne => Fin.lastCases (fun _ => by simpa using hdist_old j₁)
              (fun j₂ hne => by simpa using ha'D j₁ j₂ (fun h => hne (h ▸ rfl))) m₂ hne) m₁ m₂ hne⟩
    rcases hgreedy t (Nat.le_refl t) with ⟨a, haM, ha0, haD⟩
    refine lemma25_bphp_fooling_lb hl hsub hne_ij hmiss (Nat.le_of_lt (π.symm _).isLt) s₁ s₂
      (fun _ => (Finset.mem_sdiff.mp (hwMem _)).1) (fun _ => (Finset.mem_sdiff.mp (hwMem _)).1)
      (fun _ => by simpa using (Finset.mem_sdiff.mp (hwMem _)).2)
      (fun _ => by simpa using (Finset.mem_sdiff.mp (hwMem _)).2) hs₁_inj hs₂_inj hs_disj
      (fun m => ⟨firstNonZCol hl π Z (s₁ m),
        hwMono ⟨(pick m).val + (eIdx (pick m)).val * d, hidx_lt (pick m) (eIdx (pick m))⟩ ⟨f₀.val * d, hcut_lt⟩
          (hlt_cut_idx m)⟩)
      (fun m j => by
        have hnz := mem_nonZRows.mp (Finset.mem_sdiff.mp (hwMem ⟨(pick m).val + f₀.val * d, hidx_lt (pick m) f₀⟩)).1
        have hfree : (rowZCols Z (s₂ m)).card < l := by
          rw [show rowZCols Z (s₂ m) = ∅ from Finset.filter_eq_empty_iff.mpr fun j' _ => hnz j']; simp; omega
        have hle1 : cut ≤ firstNonZRank hl π Z (s₂ m) := (Nat.eq_zero_or_pos (pick m).val).elim
          (fun hp0 => by simp only [s₂, show (⟨(pick m).val + f₀.val * d, hidx_lt (pick m) f₀⟩ : Fin W.card) =
            ⟨f₀.val * d, hcut_lt⟩ from Fin.ext (by dsimp only; omega)]; exact Nat.le_refl _)
          (fun hp0 => Nat.le_of_lt (hwMono ⟨f₀.val * d, hcut_lt⟩ ⟨(pick m).val + f₀.val * d, hidx_lt (pick m) f₀⟩
            (by dsimp only; omega)))
        exact Nat.le_trans hle1 ((firstNonZCol_spec hl π Z hfree).2 j (hnz j)))
      a ha0 haD (fun m => (Finset.mem_filter.mp (haM m)).2) hwo heval

/-- **Lemma 23 (Itsykson–Ovcharov 2024, Section 4.2):** Under any proper subset `C ⊆ bphpCNF l`
containing all `Z`-clauses, if `Z` touches `≤ 2 ^ (l - 1)` rows and some row `r₀` has exactly
`k` variables in `Z` (`3 ≤ k`, `3 * k ≤ l`), then every OBDD computing `existSet Z (evalCNF C)`
has size at least `2 ^ min (2 ^ k / (2 * k) - 1) t`. -/
theorem lemma23_heavy_row_lb {l k t : Nat} (hk3 : 3 ≤ k) (h3k : 3 * k ≤ l) {C : CNF (bphpNumVars l)}
    (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool} (hne_ij : i₀ ≠ j₀)
    (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀) {Z : Finset (Fin (bphpNumVars l))}
    (hZall : ∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a)
    {r₀ : Fin (2 ^ l + 1)} (hr₀ : (rowZCols Z r₀).card = k) (hZ_le : (zRows Z).card ≤ 2 ^ (l - 1))
    (ht_I : t ≤ ((2 ^ (l - 1) - 1) / 2 ^ k) / 2 ^ k) (ht_vol : t * hammingVol l 2 < 2 ^ (l - 3 * k))
    {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G)
    (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) : 2 ^ min (2 ^ k / (2 * k) - 1) t ≤ G.size := by
  classical
  have hY_big : 2 ^ (l - 1) + 1 ≤ (nonZRows Z).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (zRows Z))
    have h2 : (Finset.univ : Finset (Fin (2 ^ l + 1))).card = 2 ^ l + 1 := by simp
    have h3 : 2 ^ l = 2 * 2 ^ (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    dsimp only [nonZRows]; omega
  by_cases h1 : ∃ T ⊆ nonZRows Z, T.card = 2 ^ k ∧ (subsetClauseSet C T).card < 2 ^ (l - k)
  · rcases h1 with ⟨T, hTsub, hTcard, hAT_lt⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _))
      (lemma23_case1_lb hk3 (by omega) hsub hZall hr₀ hTsub hTcard hAT_lt hwo heval)
  · push Not at h1
    exact Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _))
      (lemma23_case2_lb hk3 h3k hsub hne_ij hmiss hY_big h1 ht_I ht_vol hwo heval)

/-! ## Section 4: `Lemma 24` & `Claims 28–29` — Many Projected Rows Lower Bound (Section 4.3) -/

/-- **Unified `Claims 28–29` Unsatisfiability Core:** If a special row `w₀ ∈ zRows Z` agrees with
`u` on all non-`Z` columns and every string in `subcubeV u (rowZCols Z w₀)` already appears on
some non-`Z` row in `Cov`, then `existSet Z (evalCNF C) x = false`. -/
theorem claim28_29_false_of_covered_subcube {l : Nat} {C : CNF (bphpNumVars l)}
    {Z : Finset (Fin (bphpNumVars l))} (hZall : ∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a)
    {w₀ : Fin (2 ^ l + 1)} (hw₀ : w₀ ∈ zRows Z) {u : Fin l → Bool} {Cov : Finset (Fin (2 ^ l + 1))}
    (hCov : Cov ⊆ nonZRows Z) {x : Fin (bphpNumVars l) → Bool}
    (hw₀_out : ∀ j ∉ rowZCols Z w₀, rowVec x w₀ j = u j)
    (hsurj : ∀ s ∈ subcubeV u (rowZCols Z w₀), ∃ r ∈ Cov, rowVec x r = s) : existSet Z (evalCNF C) x = false := by
  cases he : existSet Z (evalCNF C) x with
  | false => rfl
  | true =>
    rcases (existSet_eq_true_iff Z (evalCNF C) x).mp he with ⟨w, hag, hw⟩
    have hmemV : rowVec w w₀ ∈ subcubeV u (rowZCols Z w₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
      (hag _ fun hm => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)).trans (hw₀_out j hj)⟩
    rcases hsurj (rowVec w w₀) hmemV with ⟨r, hrCov, hrx⟩
    have hwr : rowVec w r = rowVec w w₀ := funext fun j =>
      (hag _ (mem_nonZRows.mp (hCov hrCov) j)).trans (congrFun hrx j)
    have hfl := evalCNF_false_of_hasBPHPClause
      (hZall w₀ r (rowVec w w₀) (fun h => (Finset.mem_sdiff.mp (hCov (h ▸ hrCov))).2 hw₀) (Or.inl hw₀)) rfl hwr
    rw [hw] at hfl; cases hfl

/-- **Lemma 24 (Itsykson–Ovcharov 2024, Section 4.3, with explicit excluded pair `{i₀, j₀}`):**
For any proper subset `C ⊆ bphpCNF l` containing all `Z`-clauses, if `Z` touches exactly `T ≥ 1`
rows each with `≤ d` variables (`1 ≤ d < l`), `ECC` has size `T + 1` and distance `d + 3`, and
`1 + (l + 1) * T * 2 ^ (d + 1) < 2 ^ (l - 1)`, then every OBDD computing `existSet Z (evalCNF C)`
has size at least `2 ^ T`. -/
theorem lemma24_many_projected_rows_lb {l d T : Nat} (hd_lo : 1 ≤ d) (hd_hi : d < l) (hT_lo : 1 ≤ T)
    {C : CNF (bphpNumVars l)} (hsub : ∀ c ∈ C, c ∈ bphpCNF l) {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}
    (hne_ij : i₀ ≠ j₀) (hmiss : ¬ hasBPHPClause C i₀ j₀ a₀) {Z : Finset (Fin (bphpNumVars l))}
    (hZall : ∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a)
    (hZrows : (zRows Z).card = T) (hZdeg : ∀ i, (rowZCols Z i).card ≤ d) {ECC : Finset (Fin l → Bool)}
    (hECC_card : ECC.card = T + 1) (hECC_dist : IsCodeWithDist ECC (d + 3))
    (hbad : 1 + (l + 1) * T * 2 ^ (d + 1) < 2 ^ (l - 1)) {π : Equiv.Perm (Fin (bphpNumVars l))}
    {G : OBDD (bphpNumVars l)} (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = existSet Z (evalCNF C) x) :
    2 ^ T ≤ G.size := by
  classical
  have hl : 0 < l := by omega
  have hpow2 : 2 ^ l = 2 * 2 ^ (l - 1) := by conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpow_ge : 2 ≤ 2 ^ (l - 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2d_ge : 4 ≤ 2 ^ (d + 1) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2T_le : 2 * T ≤ 2 ^ (l - 1) - 1 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right T (show 3 ≤ l + 1 by omega)) h2d_ge
    have : 3 * T * 4 = 12 * T := by ring
    omega
  have hTd_le : T + 2 ^ d ≤ 2 ^ (l - 1) := by
    have : 2 ^ d * 2 = 2 ^ (d + 1) := Nat.pow_succ 2 d
    have : 2 ^ d ≤ T * 2 ^ (d + 1) := Nat.le_trans (by omega) (Nat.mul_le_mul_right (2 ^ (d + 1)) hT_lo)
    have : T ≤ T * 2 ^ (d + 1) := Nat.le_mul_of_pos_right T (by omega)
    have : 2 * (T * 2 ^ (d + 1)) ≤ (l + 1) * T * 2 ^ (d + 1) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (T * 2 ^ (d + 1)) (by omega : 2 ≤ l + 1)
    omega
  rcases Finset.card_pos.mp (by omega : 0 < ECC.card) with ⟨c₀, hc₀⟩
  let ECC' := ECC.image fun c => xorVec c (xorVec c₀ a₀)
  have hECC'_spec := code_translate ECC (d + 3) (xorVec c₀ a₀) hECC_dist
  have ha₀_mem : a₀ ∈ ECC' := Finset.mem_image.mpr ⟨c₀, hc₀, funext fun j => by
    simp only [xorVec]; cases c₀ j <;> cases a₀ j <;> rfl⟩
  have hECC'_er : (ECC'.erase a₀).card = T := by rw [Finset.card_erase_of_mem ha₀_mem, hECC'_spec.1, hECC_card]; omega
  rcases exists_bij_of_card_eq (Finset.univ : Finset (Fin T)) (ECC'.erase a₀) (by simpa using hECC'_er.symm) with
    ⟨a, haMem, haInj, _⟩
  have ha_dist0 : ∀ i : Fin T, d + 3 ≤ hammingDist a₀ (a i) := fun i =>
    let hm := Finset.mem_erase.mp (haMem i (Finset.mem_univ _)); hECC'_spec.2.1 a₀ ha₀_mem (a i) hm.2 hm.1.symm
  have ha_dist : ∀ i₁ i₂ : Fin T, i₁ ≠ i₂ → d + 3 ≤ hammingDist (a i₁) (a i₂) := fun i₁ i₂ hne =>
    hECC'_spec.2.1 (a i₁) (Finset.mem_erase.mp (haMem i₁ (Finset.mem_univ _))).2
      (a i₂) (Finset.mem_erase.mp (haMem i₂ (Finset.mem_univ _))).2
      fun h => hne (haInj (Finset.mem_univ _) (Finset.mem_univ _) h)
  let Rem : Finset (Fin (2 ^ l + 1)) := (Finset.univ.erase i₀).erase j₀
  have hRem_card : Rem.card = 2 ^ l - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rcases exists_strictMono_enum Rem (firstNonZRank hl π Z) ((firstNonZRank_injective hl π Z).injOn) with
    ⟨s, hsMem, hsSurj, hsMono⟩
  let half := 2 ^ (l - 1) - 1; have hhalf_lt : half < Rem.card := by dsimp only [half]; omega
  let cut : Nat := firstNonZRank hl π Z (s ⟨half - 1, by omega⟩) + 1
  have hcut_le : cut ≤ bphpNumVars l := (π.symm _).isLt
  let S₁ := Rem.filter fun r => firstNonZRank hl π Z r < cut
  let S₂ := Rem \ S₁
  have hS₁_eq : S₁ = (Finset.univ : Finset (Fin half)).image fun idx =>
      s ⟨idx.val, Nat.lt_trans idx.isLt hhalf_lt⟩ := by
    ext r; simp only [S₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨hrR, hlt⟩; rcases hsSurj r hrR with ⟨idx, rfl⟩
      refine ⟨⟨idx.val, ?_⟩, rfl⟩; by_contra hge
      have := hsMono ⟨half - 1, by omega⟩ idx (by dsimp only; omega); dsimp only [cut] at hlt; omega
    · rintro ⟨idx, rfl⟩; refine ⟨hsMem _, ?_⟩
      by_cases hEq : idx.val = half - 1
      · rw [show (⟨idx.val, Nat.lt_trans idx.isLt hhalf_lt⟩ : Fin Rem.card) = ⟨half - 1, by omega⟩ from
          Fin.ext (by dsimp only; omega)]; exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hsMono _ _ (by dsimp only; omega)) (Nat.lt_succ_self _)
  have hS₁_card : S₁.card = half := by
    rw [hS₁_eq, Finset.card_image_of_injective _ fun _ _ h =>
      Fin.ext (by simpa using congrArg Fin.val (strictMono_fin_inj hsMono h))]; simp
  have hS₂_card : S₂.card = 2 ^ (l - 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun r => firstNonZRank hl π Z r < cut) Rem)
    change S₂.card + S₁.card = Rem.card at h1; dsimp only [half] at hS₁_card; omega
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hS_union : S₁ ∪ S₂ = Rem := Finset.union_sdiff_of_subset (Finset.filter_subset _ Rem)
  have hRem_ne : ∀ r ∈ Rem, r ≠ i₀ ∧ r ≠ j₀ := fun _ hr =>
    let h1 := Finset.mem_erase.mp hr; ⟨(Finset.mem_erase.mp h1.2).1, h1.1⟩
  have hS₁_ne_ij : ∀ r ∈ S₁, r ≠ i₀ ∧ r ≠ j₀ := fun r hr => hRem_ne r (Finset.mem_filter.mp hr).1
  have hS₂_ne_ij : ∀ r ∈ S₂, r ≠ i₀ ∧ r ≠ j₀ := fun r hr => hRem_ne r (Finset.mem_sdiff.mp hr).1
  have hZ_sub_Rem : zRows Z ⊆ Rem := fun r hr => Finset.mem_erase.mpr
    ⟨fun h => hmiss (hZall i₀ j₀ a₀ hne_ij (Or.inr (h ▸ hr))),
     Finset.mem_erase.mpr ⟨fun h => hmiss (hZall i₀ j₀ a₀ hne_ij (Or.inl (h ▸ hr))), Finset.mem_univ _⟩⟩
  have hS₁_lt_cut : ∀ r ∈ S₁, firstNonZRank hl π Z r < cut := fun _ hr => (Finset.mem_filter.mp hr).2
  have hS₂_ge_cut : ∀ r ∈ S₂, ∀ j : Fin l, bphpVar l r j ∉ Z →
      cut ≤ (π.symm (bphpVar l r j)).val := fun r hr j hjnz =>
    Nat.le_trans (Nat.le_of_not_lt fun h =>
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, h⟩))
      ((firstNonZCol_spec hl π Z (Nat.lt_of_le_of_lt (hZdeg _) hd_hi)).2 j hjnz)
  have hflip_dist : ∀ (fl : Bool) (c : Fin l) (v : Fin l → Bool),
      hammingDist v (if fl then flipBit c v else v) ≤ 1 := fun fl c v => by cases fl <;> simp [hammingDist_flipBit]
  let prefOf : (Fin (2 ^ l + 1) → Fin l → Bool) → (Fin cut → Bool) := fun pr idx =>
    assignOfRows hl pr (π ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hcut_le⟩)
  -- Unified prefix + bad-set + extension engine shared by Case 1 (`sel = w`) and Case 2 (`sel = f`).
  have hbuild : ∀ (sel : Fin T → Fin (2 ^ l + 1)) (J : Fin T → Finset (Fin l)),
      (∀ i, sel i ∈ S₁) → Function.Injective sel → (∀ i, (J i).card ≤ d) →
      (∀ (prefRow : (Fin T → Bool) → Fin (2 ^ l + 1) → Fin l → Bool) (Bad : Finset (Fin l → Bool)),
        (∀ α i, prefRow α (sel i) = if α i then flipBit (firstNonZCol hl π Z (sel i)) (a i) else a i) →
        (∀ i s t, s ∈ subcubeV (a i) (insert (firstNonZCol hl π Z (sel i)) (J i)) → hammingDist s t ≤ 1 → t ∈ Bad) →
        (∀ (γ : Fin T → Bool) (Extra : Finset (Fin (2 ^ l + 1))) (extraVal : Fin (2 ^ l + 1) → Fin l → Bool),
          Extra ⊆ S₂ → (∀ r ∈ Extra, extraVal r ∈ Bad) → (∀ r ∈ Extra, extraVal r ≠ a₀) →
          (∀ i r, r ∈ Extra → (if γ i then flipBit (firstNonZCol hl π Z (sel i)) (a i) else a i) = extraVal r →
            ¬ hasBPHPClause C (sel i) r (extraVal r)) → Set.InjOn extraVal Extra →
          ∃ rows : Fin (2 ^ l + 1) → Fin l → Bool,
            (∀ r ∈ ({i₀, j₀} ∪ S₁ ∪ Extra), rows r = if r ∈ Extra then extraVal r else prefRow γ r) ∧
            existSet Z (evalCNF C) (patchPrefix π cut (prefOf (prefRow γ)) (assignOfRows hl rows)) = true) →
        ∀ α β : Fin T → Bool, ∀ m : Fin T, α m = false → β m = true →
          ∃ x, existSet Z (evalCNF C) (patchPrefix π cut (prefOf (prefRow α)) x) ≠
            existSet Z (evalCNF C) (patchPrefix π cut (prefOf (prefRow β)) x)) →
      2 ^ T ≤ G.size := fun sel J hsel_S₁ hsel_inj hJ_le hsep_dir => by
    let Core := Finset.univ.image sel; let kCol : Fin T → Fin l := fun i => firstNonZCol hl π Z (sel i)
    let Bad := {a₀} ∪ (Finset.univ : Finset (Fin T)).biUnion fun i =>
      (subcubeV (a i) (insert (kCol i) (J i))).biUnion fun s => hammingBall s 1
    have hB_avail : (S₁ \ Core).card ≤ (Finset.univ \ Bad).card := by
      have hv1 : hammingVol l 1 = l + 1 := by unfold hammingVol; simp [Finset.sum_range_succ, Nat.add_comm]
      have hc : Bad.card ≤ 1 + (l + 1) * T * 2 ^ (d + 1) := calc
        Bad.card ≤ 1 + ∑ i : Fin T,
            ((subcubeV (a i) (insert (kCol i) (J i))).biUnion fun s => hammingBall s 1).card := by
            refine Nat.le_trans (Finset.card_union_le ..) ?_
            rw [Finset.card_singleton]; exact Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ i : Fin T, (subcubeV (a i) (insert (kCol i) (J i))).card * (l + 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ =>
              Nat.le_trans Finset.card_biUnion_le (by simp [hammingBall_card_eq, hv1])) 1
        _ ≤ 1 + ∑ _i : Fin T, 2 ^ (d + 1) * (l + 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by
              rw [subcubeV_card]; exact Nat.pow_le_pow_right (by norm_num)
                (Nat.le_trans (Finset.card_insert_le _ _) (by have := hJ_le i; omega)))) 1
        _ = 1 + (l + 1) * T * 2 ^ (d + 1) := by simp; ring
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad); have h2 := card_bitStrings l
      have h3 : (S₁ \ Core).card ≤ half := Nat.le_trans (Finset.card_le_card Finset.sdiff_subset) hS₁_card.le
      dsimp only [half] at h3; omega
    rcases exists_inj_of_card_le (S₁ \ Core) (Finset.univ \ Bad) hB_avail with ⟨bRow, hbMem, hbInj⟩
    have hmem_Bad : ∀ i s t, s ∈ subcubeV (a i) (insert (kCol i) (J i)) → hammingDist s t ≤ 1 → t ∈ Bad :=
      fun i s t hs hd1 => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩⟩⟩)
    let prefRow : (Fin T → Bool) → Fin (2 ^ l + 1) → Fin l → Bool := fun α r =>
      if r = i₀ ∨ r = j₀ then a₀
      else if h : ∃ i, sel i = r then
        if α h.choose then flipBit (kCol h.choose) (a h.choose) else a h.choose
      else bRow r
    have hpref_sel : ∀ α i, prefRow α (sel i) = if α i then flipBit (kCol i) (a i) else a i := fun α i => by
      have hex : ∃ i', sel i' = sel i := ⟨i, rfl⟩
      have hne : ¬ (sel i = i₀ ∨ sel i = j₀) := fun h => let h1 := hS₁_ne_ij (sel i) (hsel_S₁ i); h.elim h1.1 h1.2
      simp only [prefRow, hne, hex, ↓reduceIte, ↓reduceDIte, hsel_inj hex.choose_spec]
    have hpref_b : ∀ α r, r ∈ S₁ \ Core → prefRow α r = bRow r := fun α r hr => by
      simp only [prefRow, show ¬ (r = i₀ ∨ r = j₀) from fun h =>
        let h1 := hS₁_ne_ij r (Finset.mem_sdiff.mp hr).1; h.elim h1.1 h1.2,
        show ¬ ∃ i, sel i = r from fun ⟨i, hi⟩ =>
          (Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩), ↓reduceIte, ↓reduceDIte]
    have hsat_ext : ∀ (γ : Fin T → Bool) (Extra : Finset (Fin (2 ^ l + 1))) (extraVal : Fin (2 ^ l + 1) → Fin l → Bool),
        Extra ⊆ S₂ → (∀ r ∈ Extra, extraVal r ∈ Bad) → (∀ r ∈ Extra, extraVal r ≠ a₀) →
        (∀ i r, r ∈ Extra → (if γ i then flipBit (kCol i) (a i) else a i) = extraVal r →
          ¬ hasBPHPClause C (sel i) r (extraVal r)) → Set.InjOn extraVal Extra →
        ∃ rows : Fin (2 ^ l + 1) → Fin l → Bool,
          (∀ r ∈ ({i₀, j₀} ∪ S₁ ∪ Extra), rows r = if r ∈ Extra then extraVal r else prefRow γ r) ∧
          existSet Z (evalCNF C) (patchPrefix π cut (prefOf (prefRow γ)) (assignOfRows hl rows)) = true :=
      fun γ Extra extraVal hEsub hEBad hE0 hEsel hEinj => by
      let Assigned := {i₀, j₀} ∪ S₁ ∪ Extra
      let fγ : Fin (2 ^ l + 1) → Fin l → Bool := fun r => if r ∈ Extra then extraVal r else prefRow γ r
      have hnotE_S₁ : ∀ r ∈ S₁, r ∉ Extra := fun r hr hE => Finset.disjoint_left.mp hS_disj hr (hEsub hE)
      have hnotE_ij : i₀ ∉ Extra ∧ j₀ ∉ Extra :=
        ⟨fun h => (hS₂_ne_ij i₀ (hEsub h)).1 rfl, fun h => (hS₂_ne_ij j₀ (hEsub h)).2 rfl⟩
      have hfγ_s : ∀ i, fγ (sel i) = if γ i then flipBit (kCol i) (a i) else a i := fun i => by
        simp [fγ, hnotE_S₁ _ (hsel_S₁ i), hpref_sel]
      have hfγ_b : ∀ r ∈ S₁ \ Core, fγ r = bRow r := fun r hr => by
        simp [fγ, hnotE_S₁ r (Finset.mem_sdiff.mp hr).1, hpref_b γ r hr]
      have hcls : ∀ r ∈ Assigned, r ∉ S₁ \ Core → r ≠ i₀ → r ≠ j₀ → (∃ i, sel i = r) ∨ r ∈ Extra :=
        fun r hr hnb h1 h2 => (em (r ∈ Extra)).elim Or.inr fun hE =>
          let ⟨i, _, hi⟩ := Finset.mem_image.mp (show r ∈ Core from by
            by_contra hnc
            exact hnb (Finset.mem_sdiff.mpr
              ⟨(Finset.mem_union.mp ((Finset.mem_union.mp hr).resolve_right hE)).resolve_left (by simp [h1, h2]), hnc⟩))
          Or.inl ⟨i, hi⟩
      have htoBad : ∀ r ∈ Assigned, r ∉ S₁ \ Core → fγ r ∈ Bad := fun r hr hnb => by
        by_cases h1 : r = i₀
        · subst h1; simp [fγ, hnotE_ij.1, prefRow, Bad]
        · by_cases h2 : r = j₀
          · subst h2; simp [fγ, hnotE_ij.2, prefRow, Bad]
          · rcases hcls r hr hnb h1 h2 with ⟨i, rfl⟩ | hE
            · rw [hfγ_s i]; let sv := if γ i then flipBit (kCol i) (a i) else a i
              exact hmem_Bad i sv sv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
                dsimp only [sv]; cases γ i; rfl
                simp [flipBit, Function.update_of_ne (show j ≠ kCol i from fun h =>
                  hj (h ▸ Finset.mem_insert_self _ _))]⟩) (by simp)
            · simp [fγ, hE, hEBad r hE]
      have hne0 : ∀ r ∈ Assigned, r ≠ i₀ → r ≠ j₀ → fγ r ≠ a₀ := fun r hr h1 h2 => by
        by_cases hnb : r ∈ S₁ \ Core
        · rw [hfγ_b r hnb]; exact fun h => (Finset.mem_sdiff.mp (hbMem r hnb)).2 (h ▸ by simp [Bad])
        · rcases hcls r hr hnb h1 h2 with ⟨i, rfl⟩ | hE
          · rw [hfγ_s i]; exact (hamming_sep_of_dist a₀ (a i) (r₁ := 0) (r₂ := 1) (by have := ha_dist0 i; omega)
              (by simp) (hflip_dist (γ i) (kCol i) (a i))).symm
          · simp [fγ, hE, hE0 r hE]
      have hcol_guard : ∀ p q, p ∈ Assigned → q ∈ Assigned → p ≠ q → fγ p = fγ q →
          (p ∈ S₁ \ Core ∨ p = i₀ ∨ p = j₀) → ¬ hasBPHPClause C p q (fγ p) := fun p q hp hq hne heq hpg => by
        rcases hpg with hpB | hp0
        · by_cases hqB : q ∈ S₁ \ Core
          · rw [hfγ_b p hpB, hfγ_b q hqB] at heq; exact False.elim (hne (hbInj hpB hqB heq))
          · rw [hfγ_b p hpB] at heq; exact False.elim ((Finset.mem_sdiff.mp (hbMem p hpB)).2 (heq ▸ htoBad q hq hqB))
        · by_cases hq0 : q = i₀ ∨ q = j₀
          · rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl
            · exact False.elim (hne rfl)
            · simp only [fγ, hnotE_ij.1, ↓reduceIte, prefRow, true_or]; exact hmiss
            · simp only [fγ, hnotE_ij.2, ↓reduceIte, prefRow, or_true]; exact fun h => hmiss (hasBPHPClause_symm.mp h)
            · exact False.elim (hne rfl)
          · push Not at hq0; exact False.elim (hne0 q hq hq0.1 hq0.2 (heq.symm.trans (by
              rcases hp0 with rfl | rfl <;> simp [fγ, hnotE_ij.1, hnotE_ij.2, prefRow])))
      rcases extend_rows_sat_of_dup_pair hl hsub Assigned (by simp [Assigned]) (by simp [Assigned]) hne_ij fγ
          (by simp [fγ, hnotE_ij.1, hnotE_ij.2, prefRow]) (fun p hp q hq hne heq => by
        by_cases hpG : p ∈ S₁ \ Core ∨ p = i₀ ∨ p = j₀
        · exact hcol_guard p q hp hq hne heq hpG
        · by_cases hqG : q ∈ S₁ \ Core ∨ q = i₀ ∨ q = j₀
          · exact fun h => hcol_guard q p hq hp hne.symm heq.symm hqG (heq ▸ hasBPHPClause_symm.mp h)
          · push Not at hpG hqG
            rcases hcls p hp hpG.1 hpG.2.1 hpG.2.2 with ⟨i₁, rfl⟩ | hpE <;>
              rcases hcls q hq hqG.1 hqG.2.1 hqG.2.2 with ⟨i₂, rfl⟩ | hqE
            · rw [hfγ_s i₁, hfγ_s i₂] at heq
              exact False.elim (hamming_sep_of_dist (a i₁) (a i₂) (r₁ := 1) (r₂ := 1)
                (by have := ha_dist i₁ i₂ (fun h => hne (h ▸ rfl)); omega)
                (hflip_dist (γ i₁) (kCol i₁) (a i₁)) (hflip_dist (γ i₂) (kCol i₂) (a i₂)) heq)
            · rw [hfγ_s i₁] at heq; simp only [fγ, hqE, ↓reduceIte] at heq
              rw [hfγ_s i₁, heq]; exact hEsel i₁ q hqE heq
            · rw [hfγ_s i₂] at heq; simp only [fγ, hpE, ↓reduceIte] at heq
              simp only [fγ, hpE, ↓reduceIte]; exact fun h => hEsel i₂ p hpE heq.symm (hasBPHPClause_symm.mp h)
            · simp only [fγ, hpE, hqE, ↓reduceIte] at heq; exact False.elim (hne (hEinj hpE hqE heq))) with
        ⟨rows, hagree, hsatC⟩
      refine ⟨rows, hagree, ?_⟩
      rw [existSet_eq_of_agree_outside Z (evalCNF C) _ (assignOfRows hl rows) (fun v hv => by
        unfold patchPrefix; split_ifs with hlt
        · have hvEq : π ⟨(π.symm v).val, Nat.lt_of_lt_of_le hlt hcut_le⟩ = v := Equiv.apply_symm_apply π v
          simp only [prefOf, hvEq, assignOfRows]
          by_cases hrS₂ : bphpRow l hl v ∈ S₂
          · have hge := hS₂_ge_cut _ hrS₂ (bphpCol l hl v) (by simpa using hv); simp at hge; omega
          · by_cases h1 : bphpRow l hl v = i₀
            · rw [h1, hagree i₀ (by simp [Assigned])]; simp [fγ, hnotE_ij.1]
            · by_cases h2 : bphpRow l hl v = j₀
              · rw [h2, hagree j₀ (by simp [Assigned])]; simp [fγ, hnotE_ij.2]
              · have hS1 : bphpRow l hl v ∈ S₁ := (Finset.mem_union.mp (hS_union.symm ▸
                  Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)).resolve_right hrS₂
                rw [hagree _ (Finset.mem_union_left _ (Finset.mem_union_right _ hS1))]; simp [fγ, hnotE_S₁ _ hS1]
        · rfl)]
      exact existSet_of_true Z _ _ hsatC
    have hdir := hsep_dir prefRow Bad hpref_sel hmem_Bad hsat_ext
    refine obdd_lb_of_fin_sep hwo heval hcut_le (fun α => prefOf (prefRow α)) fun α β hne => ?_
    have ⟨m, hm⟩ : ∃ m, α m ≠ β m := by by_contra h; push Not at h; exact hne (funext h)
    cases hαm : α m <;> cases hβm : β m
    · exact False.elim (hm (hαm.trans hβm.symm))
    · exact hdir α β m hαm hβm
    · rcases hdir β α m hβm hαm with ⟨x, hx⟩; exact ⟨x, hx.symm⟩
    · exact False.elim (hm (hαm.trans hβm.symm))
  have hpatch_S₂ : ∀ (pr rows : Fin (2 ^ l + 1) → Fin l → Bool) (r : Fin (2 ^ l + 1)) (j : Fin l),
      r ∈ S₂ → bphpVar l r j ∉ Z →
      rowVec (patchPrefix π cut (prefOf pr) (assignOfRows hl rows)) r j = rows r j := fun pr rows r j hr hj => by
    simp only [rowVec, patchPrefix, Nat.not_lt.mpr (hS₂_ge_cut r hr j hj), ↓reduceDIte, assignOfRows,
      bphpRow_bphpVar, bphpCol_bphpVar]
  have hpatch_S₁_flip : ∀ (pr rows : Fin (2 ^ l + 1) → Fin l → Bool) (r : Fin (2 ^ l + 1))
      (u : Fin l → Bool) (fl : Bool), r ∈ S₁ → pr r = (if fl then flipBit (firstNonZCol hl π Z r) u else u) →
      rows r = (if !fl then flipBit (firstNonZCol hl π Z r) u else u) →
      rowVec (patchPrefix π cut (prefOf pr) (assignOfRows hl rows)) r = pr r := fun pr rows r u fl hr hpr hrr =>
    funext fun j => by
      simp only [rowVec, patchPrefix]; split_ifs with hlt
      · simp only [prefOf, Equiv.apply_symm_apply π (bphpVar l r j), assignOfRows, bphpRow_bphpVar, bphpCol_bphpVar]
      · have hne_k : j ≠ firstNonZCol hl π Z r := fun h => hlt (h ▸ hS₁_lt_cut r hr)
        simp only [assignOfRows, bphpRow_bphpVar, bphpCol_bphpVar, hrr, hpr]
        cases fl <;> simp [flipBit, Function.update_of_ne hne_k]
  by_cases hcase1 : zRows Z ⊆ S₁
  · -- **Case 1:** All `T` special rows lie in `S₁`.
    rcases exists_bij_of_card_eq (Finset.univ : Finset (Fin T)) (zRows Z) (by simpa using hZrows.symm) with
      ⟨w, hwMem, hwInj, _⟩
    refine hbuild w (fun i => rowZCols Z (w i)) (fun i => hcase1 (hwMem i (Finset.mem_univ _)))
      (fun _ _ h => hwInj (Finset.mem_univ _) (Finset.mem_univ _) h) (fun i => hZdeg (w i))
      fun prefRow _ hpref_w hmem_Bad hsat_ext α β m hαm hβm => ?_
    have hG_avail : (subcubeV (a m) (rowZCols Z (w m))).card ≤ S₂.card := by
      rw [subcubeV_card, hS₂_card]; exact Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (hZdeg (w m))) (by omega)
    rcases Finset.exists_subset_card_eq hG_avail with ⟨Grows, hGsub, hGcard⟩
    rcases exists_bij_of_card_eq Grows (subcubeV (a m) (rowZCols Z (w m))) hGcard with ⟨g, hgMem, hgInj, hgSurj⟩
    have hk_notJ : firstNonZCol hl π Z (w m) ∉ rowZCols Z (w m) := fun hm =>
      (firstNonZCol_spec hl π Z (Nat.lt_of_le_of_lt (hZdeg _) hd_hi)).1 (Finset.mem_filter.mp hm).2
    rcases hsat_ext β Grows g hGsub
        (fun r hr => hmem_Bad m (g r) (g r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
          (Finset.mem_filter.mp (hgMem r hr)).2 j fun hJ => hj (Finset.mem_insert_of_mem hJ)⟩) (by simp))
        (fun r hr => (hamming_sep_of_dist a₀ (a m) (r₁ := 0) (r₂ := d) (by have := ha_dist0 m; omega) (by simp)
          (Nat.le_trans (hammingDist_le_of_mem_subcubeV (hgMem r hr)) (hZdeg (w m)))).symm)
        (fun i r hr hEq => False.elim (by
          by_cases him : i = m
          · subst him; simp only [hβm, ↓reduceIte] at hEq
            have h1 := congrFun hEq (firstNonZCol hl π Z (w i)); simp only [flipBit, Function.update_self] at h1
            rw [(Finset.mem_filter.mp (hgMem r hr)).2 _ hk_notJ] at h1
            cases a i (firstNonZCol hl π Z (w i)) <;> simp at h1
          · exact hamming_sep_of_dist (a i) (a m) (r₁ := 1) (r₂ := d) (by have := ha_dist i m him; omega)
              (hflip_dist (β i) _ (a i))
              (Nat.le_trans (hammingDist_le_of_mem_subcubeV (hgMem r hr)) (hZdeg (w m))) hEq))
        hgInj with ⟨rows, hagree, hβ_true⟩
    have hw_row : rows (w m) = flipBit (firstNonZCol hl π Z (w m)) (a m) := by
      have hwS1 := hcase1 (hwMem m (Finset.mem_univ _))
      rw [hagree _ (Finset.mem_union_left _ (Finset.mem_union_right _ hwS1))]
      simp [show w m ∉ Grows from fun h => Finset.disjoint_left.mp hS_disj hwS1 (hGsub h), hpref_w β m, hβm]
    exact ⟨assignOfRows hl rows, by
      rw [claim28_29_false_of_covered_subcube hZall (hwMem m (Finset.mem_univ _)) (u := a m)
        (fun r hr => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hz =>
          Finset.disjoint_left.mp hS_disj (hcase1 hz) (hGsub hr)⟩)
        (fun j _ => by
          rw [hpatch_S₁_flip (prefRow α) rows (w m) (a m) false (hcase1 (hwMem m (Finset.mem_univ _)))
            (by simp [hpref_w α m, hαm]) (by simpa using hw_row), hpref_w α m, hαm]; rfl)
        (fun s hs => by
          rcases hgSurj s hs with ⟨r, hrG, rfl⟩; refine ⟨r, hrG, funext fun j => ?_⟩
          have hrnz : bphpVar l r j ∉ Z := fun hm => Finset.disjoint_left.mp hS_disj
            (hcase1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩⟩))
            (hGsub hrG)
          rw [hpatch_S₂ (prefRow α) rows r j (hGsub hrG) hrnz, hagree r (Finset.mem_union_right _ hrG)]; simp [hrG]),
        hβ_true]; decide⟩
  · -- **Case 2:** Some special row `w₀ ∈ zRows Z` lies in `S₂`.
    have ⟨w₀, hw₀Z, hw₀S₂⟩ : ∃ w₀ ∈ zRows Z, w₀ ∈ S₂ := by
      by_contra hnone; push Not at hnone
      exact hcase1 fun r hr => (Finset.mem_union.mp (hS_union.symm ▸ hZ_sub_Rem hr)).resolve_right (hnone r hr)
    let J₀ := rowZCols Z w₀; have hJ₀_le : J₀.card ≤ d := hZdeg w₀
    have hS₁nz_card : T ≤ (S₁ \ zRows Z).card := by
      have h1 := Finset.card_sdiff_add_card_inter S₁ (zRows Z)
      have h2 : (S₁ ∩ zRows Z).card ≤ T - 1 := Nat.le_trans (Finset.card_le_card fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hS_disj (Finset.mem_inter.mp hr).1 (h ▸ hw₀S₂),
          (Finset.mem_inter.mp hr).2⟩) (by rw [Finset.card_erase_of_mem hw₀Z, hZrows])
      dsimp only [half] at hS₁_card; omega
    rcases exists_inj_of_card_le (Finset.univ : Finset (Fin T)) (S₁ \ zRows Z) (by simpa using hS₁nz_card) with
      ⟨f, hfMem, hfInj⟩
    have hf_S₁ : ∀ i, f i ∈ S₁ := fun i => (Finset.mem_sdiff.mp (hfMem i (Finset.mem_univ _))).1
    have hf_nonZ : ∀ i, f i ∈ nonZRows Z := fun i =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hfMem i (Finset.mem_univ _))).2⟩
    refine hbuild f (fun _ => J₀) hf_S₁ (fun _ _ h => hfInj (Finset.mem_univ _) (Finset.mem_univ _) h)
      (fun _ => hJ₀_le) fun prefRow Bad hpref_f hmem_Bad hsat_ext α β m hαm hβm => ?_
    have hS₂nz_card : ((subcubeV (a m) J₀).erase (a m)).card ≤ (S₂ \ zRows Z).card := by
      have hamV : a m ∈ subcubeV (a m) J₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      rw [Finset.card_erase_of_mem hamV, subcubeV_card]
      have h1 := Finset.card_sdiff_add_card_inter S₂ (zRows Z)
      have h2 : (S₂ ∩ zRows Z).card ≤ T := Nat.le_trans (Finset.card_le_card Finset.inter_subset_right) hZrows.le
      have h3 : 2 ^ J₀.card ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hJ₀_le; omega
    rcases Finset.exists_subset_card_eq hS₂nz_card with ⟨Grows, hGsub, hGcard⟩
    rcases exists_bij_of_card_eq Grows ((subcubeV (a m) J₀).erase (a m)) hGcard with ⟨g, hgMem, hgInj, hgSurj⟩
    have hGS₂ : Grows ⊆ S₂ := Finset.Subset.trans hGsub Finset.sdiff_subset
    have hGnz : Grows ⊆ nonZRows Z := fun r hr =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hGsub hr)).2⟩
    have hw₀_notG : w₀ ∉ Grows := fun h => (Finset.mem_sdiff.mp (hGsub h)).2 hw₀Z
    have hcase2_sat : ∀ (γ : Fin T → Bool) (w₀v : Fin l → Bool), w₀v ∈ Bad → a₀ ≠ w₀v →
        (∀ i, w₀v ≠ if γ i then flipBit (firstNonZCol hl π Z (f i)) (a i) else a i) →
        (∀ r ∈ Grows, w₀v ≠ g r) →
        (∀ i r, r ∈ Grows → (if γ i then flipBit (firstNonZCol hl π Z (f i)) (a i) else a i) = g r →
          ¬ hasBPHPClause C (f i) r (g r)) →
        ∃ rows : Fin (2 ^ l + 1) → Fin l → Bool,
          (∀ r ∈ ({i₀, j₀} ∪ S₁ ∪ insert w₀ Grows),
            rows r = if r = w₀ then w₀v else if r ∈ Grows then g r else prefRow γ r) ∧
          existSet Z (evalCNF C) (patchPrefix π cut (prefOf (prefRow γ)) (assignOfRows hl rows)) = true :=
      fun γ w₀v hw₀B hw₀0 hw₀F hw₀G hfG => by
      rcases hsat_ext γ (insert w₀ Grows) (fun r => if r = w₀ then w₀v else g r) (Finset.insert_subset hw₀S₂ hGS₂)
          (fun r hr => (Finset.mem_insert.mp hr).elim (fun h => by simpa [h] using hw₀B) fun hrG => by
            simp only [show r ≠ w₀ from fun h => hw₀_notG (h ▸ hrG), ↓reduceIte]
            exact hmem_Bad m (g r) (g r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
              (Finset.mem_filter.mp (Finset.mem_erase.mp (hgMem r hrG)).2).2 j fun hJ =>
                hj (Finset.mem_insert_of_mem hJ)⟩) (by simp))
          (fun r hr => (Finset.mem_insert.mp hr).elim (fun h => by simpa [h] using hw₀0.symm) fun hrG => by
            simp only [show r ≠ w₀ from fun h => hw₀_notG (h ▸ hrG), ↓reduceIte]
            exact (hamming_sep_of_dist a₀ (a m) (r₁ := 0) (r₂ := d) (by have := ha_dist0 m; omega) (by simp)
              (Nat.le_trans (hammingDist_le_of_mem_subcubeV (Finset.mem_erase.mp (hgMem r hrG)).2) hJ₀_le)).symm)
          (fun i r hr hEq => (Finset.mem_insert.mp hr).elim
            (fun h => by subst h; simp only [↓reduceIte] at hEq; exact False.elim (hw₀F i hEq.symm))
            (fun hrG => by simp only [show r ≠ w₀ from fun h => hw₀_notG (h ▸ hrG), ↓reduceIte] at hEq ⊢
                           exact hfG i r hrG hEq))
          (fun p hp q hq hEq => by
            rcases Finset.mem_insert.mp hp with hpw | hpG <;> rcases Finset.mem_insert.mp hq with hqw | hqG
            · exact hpw.trans hqw.symm
            · simp only [hpw, ↓reduceIte, show q ≠ w₀ from fun h => hw₀_notG (h ▸ hqG)] at hEq
              exact False.elim (hw₀G q hqG hEq)
            · simp only [hqw, ↓reduceIte, show p ≠ w₀ from fun h => hw₀_notG (h ▸ hpG)] at hEq
              exact False.elim (hw₀G p hpG hEq.symm)
            · simp only [show p ≠ w₀ from fun h => hw₀_notG (h ▸ hpG),
                show q ≠ w₀ from fun h => hw₀_notG (h ▸ hqG), ↓reduceIte] at hEq
              exact hgInj hpG hqG hEq) with ⟨rows, hag, hsat⟩
      exact ⟨rows, fun r hr => by
        rw [hag r hr]; by_cases hrw : r = w₀; simp [hrw]; by_cases hrG : r ∈ Grows <;> simp [hrw, hrG], hsat⟩
    by_cases hblocked : ∃ rstar ∈ Grows, g rstar = flipBit (firstNonZCol hl π Z (f m)) (a m) ∧
        hasBPHPClause C (f m) rstar (flipBit (firstNonZCol hl π Z (f m)) (a m))
    · -- **Subcase 2.2b:** Flip one non-`Z` bit `jfree ∉ J₀` of `w₀` -> `ρ α` sat, `ρ β` unsat.
      rcases hblocked with ⟨rstar, hrstarG, hgrstar, hcl_star⟩
      have ⟨jfree, hjfree⟩ : ∃ j : Fin l, j ∉ J₀ := by
        by_contra hall; push Not at hall
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hJ₀_le; omega
      rcases hcase2_sat α (flipBit jfree (a m))
          (hmem_Bad m (a m) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
            (by simp [hammingDist_flipBit]))
          (hamming_sep_of_dist a₀ (a m) (r₁ := 0) (r₂ := 1) (by have := ha_dist0 m; omega) (by simp)
            (by simp [hammingDist_flipBit]))
          (fun i hEq => by
            by_cases him : i = m
            · subst him; simp only [hαm, Bool.false_eq_true, ↓reduceIte] at hEq
              have h1 := hammingDist_flipBit jfree (a i); rw [hEq, hammingDist_self] at h1; omega
            · exact hamming_sep_of_dist (a m) (a i) (r₁ := 1) (r₂ := 1) (by have := ha_dist m i (Ne.symm him); omega)
                (by simp [hammingDist_flipBit]) (hflip_dist (α i) _ (a i)) hEq)
          (fun r hr hEq => by
            have h1 := congrFun hEq jfree; simp only [flipBit, Function.update_self] at h1
            rw [(Finset.mem_filter.mp (Finset.mem_erase.mp (hgMem r hr)).2).2 jfree hjfree] at h1
            cases a m jfree <;> simp at h1)
          (fun i r hr hEq => False.elim (by
            by_cases him : i = m
            · subst him; simp only [hαm, Bool.false_eq_true, ↓reduceIte] at hEq
              exact (Finset.mem_erase.mp (hgMem r hr)).1 hEq.symm
            · exact hamming_sep_of_dist (a i) (a m) (r₁ := 1) (r₂ := d) (by have := ha_dist i m him; omega)
                (hflip_dist (α i) _ (a i))
                (Nat.le_trans (hammingDist_le_of_mem_subcubeV (Finset.mem_erase.mp (hgMem r hr)).2) hJ₀_le) hEq)) with
        ⟨rows, hagree, hα_true⟩
      have hfm_row : rows (f m) = a m := by
        rw [hagree (f m) (Finset.mem_union_left _ (Finset.mem_union_right _ (hf_S₁ m)))]
        simp [show f m ≠ w₀ from fun h => Finset.disjoint_left.mp hS_disj (hf_S₁ m) (h ▸ hw₀S₂),
          show f m ∉ Grows from fun h => Finset.disjoint_left.mp hS_disj (hf_S₁ m) (hGS₂ h), hpref_f α m, hαm]
      exact ⟨assignOfRows hl rows, by
        rw [hα_true, existSet_bphp_false_of_nonZ hcl_star (hf_nonZ m) (hGnz hrstarG)
          (by rw [hpatch_S₁_flip (prefRow β) rows (f m) (a m) true (hf_S₁ m) (by simp [hpref_f β m, hβm])
                (by simpa using hfm_row), hpref_f β m, hβm]; rfl)
          (funext fun j => by
            rw [hpatch_S₂ (prefRow β) rows rstar j (hGS₂ hrstarG) (mem_nonZRows.mp (hGnz hrstarG) j),
              hagree rstar (Finset.mem_union_right _ (Finset.mem_insert_of_mem hrstarG))]
            simp [show rstar ≠ w₀ from fun h => hw₀_notG (h ▸ hrstarG), hrstarG, hgrstar])]; decide⟩
    · -- **Subcases 2.1 & 2.2a:** `w₀ ↦ a m` -> `ρ β` sat, `ρ α` unsat (`Claim 29`).
      push Not at hblocked
      rcases hcase2_sat β (a m)
          (hmem_Bad m (a m) (a m) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) (by simp))
          (hamming_sep_of_dist a₀ (a m) (r₁ := 0) (r₂ := 0) (by have := ha_dist0 m; omega) (by simp) (by simp))
          (fun i hEq => by
            by_cases him : i = m
            · subst him; simp only [hβm, ↓reduceIte] at hEq
              have h1 := hammingDist_flipBit (firstNonZCol hl π Z (f i)) (a i)
              rw [← hEq, hammingDist_self] at h1; omega
            · exact hamming_sep_of_dist (a m) (a i) (r₁ := 0) (r₂ := 1) (by have := ha_dist m i (Ne.symm him); omega)
                (by simp) (hflip_dist (β i) _ (a i)) hEq)
          (fun r hr hEq => (Finset.mem_erase.mp (hgMem r hr)).1 hEq.symm)
          (fun i r hr hEq => by
            by_cases him : i = m
            · subst him; simp only [hβm, ↓reduceIte] at hEq; rw [← hEq]; exact hblocked r hr hEq.symm
            · exact False.elim (hamming_sep_of_dist (a i) (a m) (r₁ := 1) (r₂ := d) (by have := ha_dist i m him; omega)
                (hflip_dist (β i) _ (a i))
                (Nat.le_trans (hammingDist_le_of_mem_subcubeV (Finset.mem_erase.mp (hgMem r hr)).2) hJ₀_le) hEq)) with
        ⟨rows, hagree, hβ_true⟩
      have hfm : rows (f m) = flipBit (firstNonZCol hl π Z (f m)) (a m) := by
        rw [hagree (f m) (Finset.mem_union_left _ (Finset.mem_union_right _ (hf_S₁ m)))]
        simp [show f m ≠ w₀ from fun h => Finset.disjoint_left.mp hS_disj (hf_S₁ m) (h ▸ hw₀S₂),
          show f m ∉ Grows from fun h => Finset.disjoint_left.mp hS_disj (hf_S₁ m) (hGS₂ h), hpref_f β m, hβm]
      exact ⟨assignOfRows hl rows, by
        rw [claim28_29_false_of_covered_subcube hZall hw₀Z (u := a m) (Finset.insert_subset (hf_nonZ m) hGnz)
          (fun j hj => by
            rw [hpatch_S₂ (prefRow α) rows w₀ j hw₀S₂ fun hm => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
              hagree w₀ (by simp)]; simp)
          (fun s hs => by
            by_cases hsam : s = a m
            · exact ⟨f m, Finset.mem_insert_self _ _, by
                rw [hpatch_S₁_flip (prefRow α) rows (f m) (a m) false (hf_S₁ m) (by simp [hpref_f α m, hαm])
                  (by simpa using hfm), hpref_f α m, hαm, hsam]; rfl⟩
            · rcases hgSurj s (Finset.mem_erase.mpr ⟨hsam, hs⟩) with ⟨r, hrG, rfl⟩
              exact ⟨r, Finset.mem_insert_of_mem hrG, funext fun j => by
                rw [hpatch_S₂ (prefRow α) rows r j (hGS₂ hrG) (mem_nonZRows.mp (hGnz hrG) j),
                  hagree r (Finset.mem_union_right _ (Finset.mem_insert_of_mem hrG))]
                simp [show r ≠ w₀ from fun h => hw₀_notG (h ▸ hrG), hrG]⟩),
          hβ_true]; decide⟩

/-! ## Section 5: Flagship `Theorem 21` — `OBDD(∧, ∃, reordering)` Lower Bounds on `BPHP` -/

/-- Any `OBDDExec` containing a state satisfying `P` has a prefix ending at the first `P`-state. -/
theorem obddExec_first_bad {n : Nat} {φ : CNF n}
    (P : (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n)) → Prop)
    {states : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))} (h : OBDDExec φ states)
    (hinit : ∀ π₀, ¬ P (⟨π₀, OBDD.const n true⟩, φ, [], ∅)) (hex : ∃ s ∈ states, P s) :
    ∃ (pref : List (OBDDWithOrder n × CNF n × CNF n × Finset (Fin n))) (st : _),
      OBDDExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧ (∀ s ∈ pref ++ [st], s ∈ states) := by
  classical
  have hstep : ∀ {xs st'}, OBDDExec φ (xs ++ [st']) →
      ((∃ s ∈ xs, P s) → ∃ pref st, OBDDExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧
        (∀ s ∈ pref ++ [st], s ∈ xs)) →
      (∃ s ∈ xs ++ [st'], P s) → ∃ pref st, OBDDExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧
        (∀ s ∈ pref ++ [st], s ∈ xs ++ [st']) := fun {xs st'} hex' ih' hxs => by
    by_cases hp : ∃ s ∈ xs, P s
    · rcases ih' hp with ⟨pref, st, hex₁, hno, hP, hsub⟩
      exact ⟨pref, st, hex₁, hno, hP, fun s hs => List.mem_append_left _ (hsub s hs)⟩
    · push Not at hp
      have hP' : P st' := let ⟨s, hs, hPs⟩ := hxs
        (List.mem_append.mp hs).elim (fun hm => False.elim (hp s hm hPs)) (fun hEq => List.mem_singleton.mp hEq ▸ hPs)
      exact ⟨xs, st', hex', hp, hP', fun _ hs => hs⟩
  induction h with
  | init π₀ => rcases hex with ⟨s, hs, hP⟩; rw [List.mem_singleton] at hs; exact False.elim (hinit π₀ (hs ▸ hP))
  | join hprev h1 h2 h3 ih => exact hstep (OBDDExec.join hprev h1 h2 h3) ih hex
  | project hprev h1 h2 h3 h4 h5 ih => exact hstep (OBDDExec.project hprev h1 h2 h3 h4 h5) ih hex
  | reorder hprev h1 h2 h3 ih => exact hstep (OBDDExec.reorder hprev h1 h2 h3) ih hex

/-- At every state `(G, S, C, Z)` of an `OBDDExec (bphpCNF l)`, all `BPHP` clauses touching any
projected row in `zRows Z` belong to `C`. -/
theorem obddExec_z_clauses_in_C {l : Nat}
    {states : List (OBDDWithOrder (bphpNumVars l) × CNF (bphpNumVars l) × CNF (bphpNumVars l) ×
      Finset (Fin (bphpNumVars l)))} (h : OBDDExec (bphpCNF l) states) {G S C Z} (hst : (G, S, C, Z) ∈ states) :
    ∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a := by
  have hinv := obddExec_invariant h (G, S, C, Z) hst
  intro p q a hne hZ
  have hmemC : ∀ u v : Fin (2 ^ l + 1), u.val < v.val → (u ∈ zRows Z ∨ v ∈ zRows Z) →
      bphpClause l u v a ∈ C := fun u v huv hZv =>
    (List.mem_append.mp (hinv.2.1.symm.subset ((mem_bphpCNF _).mpr ⟨u, v, a, huv, rfl⟩))).elim
      (fun hS => False.elim <| hZv.elim
        (fun hu => let ⟨j, hj⟩ := (Finset.mem_filter.mp hu).2; hinv.2.2.1 _ (Finset.mem_filter.mp hj).2
          ((mem_varsCNF S _).mpr ⟨_, hS, (mem_varsClause_bphpClause l u v a _).mpr ⟨j, Or.inl rfl⟩⟩))
        (fun hv => let ⟨j, hj⟩ := (Finset.mem_filter.mp hv).2; hinv.2.2.1 _ (Finset.mem_filter.mp hj).2
          ((mem_varsCNF S _).mpr ⟨_, hS, (mem_varsClause_bphpClause l u v a _).mpr ⟨j, Or.inr rfl⟩⟩))) id
  exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
    (fun hlt => Or.inl ⟨hlt, hmemC p q hlt hZ⟩) (fun hgt => Or.inr ⟨hgt, hmemC q p hgt hZ.symm⟩)

/-- Any remaining clause `c ∈ S` at a state `(G, S, C, Z)` of `OBDDExec (bphpCNF l)` (`l ≥ 1`)
witnesses a missing `BPHP` clause `(i₀, j₀, a₀)` omitted from `C`. -/
theorem obddExec_missing_of_mem_S {l : Nat} (hl : 0 < l)
    {states : List (OBDDWithOrder (bphpNumVars l) × CNF (bphpNumVars l) × CNF (bphpNumVars l) ×
      Finset (Fin (bphpNumVars l)))} (h : OBDDExec (bphpCNF l) states)
    {G S C Z} (hst : (G, S, C, Z) ∈ states) {c : Clause (bphpNumVars l)} (hcS : c ∈ S) :
    ∃ (i₀ j₀ : Fin (2 ^ l + 1)) (a₀ : Fin l → Bool),
      i₀.val < j₀.val ∧ c = bphpClause l i₀ j₀ a₀ ∧ ¬ hasBPHPClause C i₀ j₀ a₀ := by
  have hinv := obddExec_invariant h (G, S, C, Z) hst
  have hcnotC : c ∉ C := fun hcC =>
    (List.nodup_append.mp (hinv.2.1.nodup_iff.mpr (nodup_bphpCNF hl))).2.2 c hcS c hcC rfl
  rcases (mem_bphpCNF c).mp (hinv.2.1.subset (List.mem_append_left _ hcS)) with ⟨i₀, j₀, a₀, hij, rfl⟩
  exact ⟨i₀, j₀, a₀, hij, rfl, fun hcl => hcl.elim (fun h1 => hcnotC h1.2) (fun h2 => by omega)⟩

/-- Every finished `OBDDTrack (bphpCNF l)` (`l ≥ 1`) passes through a pre-final-join state
`(G, [c₀], C, Z)` where `C` contains every clause of `bphpCNF l` except `c₀ = bphpClause l i₀ j₀ a₀`. -/
theorem obddExec_case1_last_join {l : Nat} (hl : 0 < l) (track : OBDDTrack (bphpCNF l)) :
    ∃ (G : OBDDWithOrder (bphpNumVars l)) (C : CNF (bphpNumVars l)) (Z : Finset (Fin (bphpNumVars l)))
      (i₀ j₀ : Fin (2 ^ l + 1)) (a₀ : Fin l → Bool),
      (G, [bphpClause l i₀ j₀ a₀], C, Z) ∈ track.states ∧ i₀ ≠ j₀ ∧ ¬ hasBPHPClause C i₀ j₀ a₀ ∧
      ∀ p ∈ nonZRows Z \ {i₀, j₀}, ∀ q ∈ nonZRows Z \ {i₀, j₀}, p ≠ q → ∀ a, hasBPHPClause C p q a := by
  have h1lt : 1 < 2 ^ l + 1 := by have := Nat.pow_pos (a := 2) (n := l) (by norm_num); omega
  have hne_bphp : bphpCNF l ≠ [] := fun h0 => by
    have hm : bphpClause l 0 ⟨1, h1lt⟩ (fun _ => false) ∈ bphpCNF l :=
      (mem_bphpCNF _).mpr ⟨0, ⟨1, h1lt⟩, fun _ => false, by simp, rfl⟩
    rw [h0] at hm; cases hm
  rcases track.finished with ⟨Gf, Cf, Zf, hflast⟩
  rcases obddExec_first_bad (fun st => st.2.1 = []) track.exec (fun _ => hne_bphp)
      ⟨(Gf, [], Cf, Zf), List.mem_of_getLast? hflast, rfl⟩ with ⟨pref, ⟨Ge, Se, Ce, Ze⟩, hexP, hnoP, hSe, hsub⟩
  dsimp only at hSe; subst hSe; generalize hsts : pref ++ [(Ge, [], Ce, Ze)] = sts at hexP
  cases hexP with
  | init π₀ => have h1 := congrArg List.getLast? hsts; simp at h1; exact False.elim (hne_bphp h1.2.1)
  | @project _ _ _ _ _ _ _ _ hneS _ _ _ _ =>
    have hlast := List.append_inj_right' hsts rfl; injection hlast with hlast; cases hlast; exact False.elim (hneS rfl)
  | @reorder _ Gp _ _ _ _ _ _ _ _ =>
    have hpref := List.append_inj_left' hsts rfl; have hlast := List.append_inj_right' hsts rfl
    injection hlast with hlast; cases hlast; exact False.elim (hnoP (Gp, [], Ce, Ze) (by rw [hpref]; simp) rfl)
  | @join _ Gp _ S₁ S₂ Cp c₀ _ _ _ _ _ =>
    have hpref := List.append_inj_left' hsts rfl; have hlast := List.append_inj_right' hsts rfl
    injection hlast with hlast; rcases Prod.mk.inj hlast with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨hS12, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; subst hpref
    rcases List.append_eq_nil_iff.mp hS12.symm with ⟨rfl, rfl⟩
    have hmem_tr : (Gp, [c₀], Cp, Ze) ∈ track.states := hsub _ (by simp)
    rcases obddExec_missing_of_mem_S hl track.exec hmem_tr (List.mem_cons_self ..) with ⟨i₀, j₀, a₀, hij, rfl, hmiss⟩
    have hinv := obddExec_invariant track.exec (Gp, [bphpClause l i₀ j₀ a₀], Cp, Ze) hmem_tr
    refine ⟨Gp, Cp, Ze, i₀, j₀, a₀, hmem_tr, fun h => by subst h; omega, hmiss, fun p hp q hq hne a => ?_⟩
    have hmemC : ∀ u v : Fin (2 ^ l + 1), u.val < v.val → (u ≠ i₀ ∧ u ≠ j₀) → bphpClause l u v a ∈ Cp :=
      fun u v huv hu => (List.mem_cons.mp (hinv.2.1.symm.subset ((mem_bphpCNF _).mpr ⟨u, v, a, huv, rfl⟩))).elim
        (fun heq => False.elim (hu.1 (bphpClause_injective hl heq).1)) id
    exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun hlt => Or.inl ⟨hlt, hmemC p q hlt (by simpa using (Finset.mem_sdiff.mp hp).2)⟩)
      (fun hgt => Or.inr ⟨hgt, hmemC q p hgt (by simpa using (Finset.mem_sdiff.mp hq).2)⟩)

/-- **Parametric Theorem 21 (Itsykson–Ovcharov 2024, Section 4):** Any parameters `(l, d, T)`
satisfying the pure-`ℕ` `Lemmas 22–24` inequalities and a distance-`(d + 2)` code of size `T + 1`
force every `OBDD(∧, ∃, reordering)` execution track on `bphpCNF l` to contain a diagram of size
at least `2 ^ T`. -/
theorem theorem21_bphp_reordering_lb_param {l d T : Nat} (hd4 : 4 ≤ d) (h3d : 3 * d ≤ l) (hT_lo : 1 ≤ T)
    (hT_22y : T ≤ (2 ^ (l - 1) - 1) / 2 - 2) (hT_22h : T ≤ 2 ^ l / (2 * l) - 1)
    (hT_23c1 : T ≤ 2 ^ d / (2 * d) - 1) (hT_23I : T ≤ ((2 ^ (l - 1) - 1) / 2 ^ d) / 2 ^ d)
    (hT_23vol : T * hammingVol l 2 < 2 ^ (l - 3 * d)) (hT_24bad : 1 + (l + 1) * T * 2 ^ d < 2 ^ (l - 1))
    (hECC : ∃ ECC : Finset (Fin l → Bool), ECC.card = T + 1 ∧ IsCodeWithDist ECC (d + 2))
    (track : OBDDTrack (bphpCNF l)) : ∃ G ∈ track.diagrams, 2 ^ T ≤ G.bdd.size := by
  have hl : 0 < l := by omega
  have hpow2 : 2 ^ l = 2 * 2 ^ (l - 1) := by conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  by_cases hcase1 : ∀ st ∈ track.states, (zRows st.2.2.2).card ≤ 2 ^ (l - 1)
  · rcases obddExec_case1_last_join hl track with ⟨G, C, Z, i₀, j₀, a₀, hmem, hne_ij, hmiss, hYall⟩
    have hinv := obddExec_invariant track.exec (G, [bphpClause l i₀ j₀ a₀], C, Z) hmem; dsimp only at hinv
    let Y' : Finset (Fin (2 ^ l + 1)) := nonZRows Z \ {i₀, j₀}
    have hY'_card : 2 ^ (l - 1) - 1 ≤ Y'.card := by
      have hZle : (zRows Z).card ≤ 2 ^ (l - 1) := hcase1 (G, [bphpClause l i₀ j₀ a₀], C, Z) hmem
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (zRows Z))
      have : (Finset.univ : Finset (Fin (2 ^ l + 1))).card = 2 ^ l + 1 := by simp
      have h3 := card_sdiff_pair_ge (nonZRows Z) hne_ij; dsimp only [Y', nonZRows] at h1 h3 ⊢; omega
    exact ⟨G, List.mem_map.mpr ⟨_, hmem, rfl⟩, Nat.le_trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_min.mpr ⟨Nat.le_trans hT_22y (Nat.sub_le_sub_right (Nat.div_le_div_right hY'_card) 2), hT_22h⟩))
      (lemma22_few_projected_rows_lb hl (fun c hc => hinv.2.1.subset (List.mem_append_right _ hc)) hne_ij hmiss
        (Y := Y') Finset.sdiff_subset hYall hinv.1 hinv.2.2.2)⟩
  · push Not at hcase1; rcases hcase1 with ⟨stBig, hstBig, hZbig⟩
    have hT_lt_half : T < 2 ^ (l - 1) := by
      have := Nat.le_trans (Nat.le_mul_of_pos_left T (by omega : 0 < l + 1))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (a := 2) (n := d) (by norm_num))); omega
    let P : (OBDDWithOrder (bphpNumVars l) × CNF (bphpNumVars l) × CNF (bphpNumVars l) ×
        Finset (Fin (bphpNumVars l))) → Prop :=
      fun st => (∃ r, d ≤ (rowZCols st.2.2.2 r).card) ∨ T ≤ (zRows st.2.2.2).card
    have hinit : ∀ π₀, ¬ P (⟨π₀, OBDD.const (bphpNumVars l) true⟩, bphpCNF l, [], ∅) := by
      rintro _ (⟨r, hr⟩ | hT0)
      · rw [show rowZCols (l := l) ∅ r = ∅ by simp [rowZCols], Finset.card_empty] at hr; omega
      · rw [show zRows (l := l) ∅ = ∅ by simp [zRows, rowZCols], Finset.card_empty] at hT0; omega
    rcases obddExec_first_bad P track.exec hinit ⟨stBig, hstBig, Or.inr (by omega)⟩ with
      ⟨pref, ⟨G', S', C', Z'⟩, hexP, hnoP, hP, hsubP⟩
    generalize hsts : pref ++ [(G', S', C', Z')] = sts at hexP
    cases hexP with
    | init π₀ =>
      have h1 := congrArg List.getLast? hsts; simp at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; exact False.elim (hinit π₀ hP)
    | @join tr Gp _ S₁ S₂ Cp c Zp _ _ _ _ =>
      have hpref := List.append_inj_left' hsts rfl; have hlast := List.append_inj_right' hsts rfl
      injection hlast with hlast; cases hlast
      exact False.elim (hnoP (Gp, S₁ ++ c :: S₂, Cp, Z') (by rw [hpref]; simp) hP)
    | @reorder tr Gp _ Sp Cp Zp _ _ _ _ =>
      have hpref := List.append_inj_left' hsts rfl; have hlast := List.append_inj_right' hsts rfl
      injection hlast with hlast; cases hlast; exact False.elim (hnoP (Gp, S', C', Z') (by rw [hpref]; simp) hP)
    | @project tr Gp _ Sp Cp Zp v hprev hneS _ _ _ _ =>
      have hpref := List.append_inj_left' hsts rfl; have hlast := List.append_inj_right' hsts rfl
      injection hlast with hlast; cases hlast; subst hpref
      have hprev_no : ¬ P (Gp, S', C', Zp) := hnoP _ (by simp); dsimp only [P] at hprev_no
      have hprev_deg : ∀ r, (rowZCols Zp r).card < d := fun r => by by_contra h; exact hprev_no (Or.inl ⟨r, by omega⟩)
      have hprev_rows : (zRows Zp).card < T := by by_contra h; exact hprev_no (Or.inr (by omega))
      have hdeg_step : ∀ r, (rowZCols (insert v Zp) r).card ≤ (rowZCols Zp r).card + 1 := fun r =>
        Nat.le_trans (Finset.card_le_card fun j hj => by
          simp only [rowZCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
          exact hj.imp (fun h => by rw [← h, bphpCol_bphpVar]) id)
          (Finset.card_insert_le (bphpCol l hl v) (rowZCols Zp r))
      have hrows_step : (zRows (insert v Zp)).card ≤ (zRows Zp).card + 1 :=
        Nat.le_trans (Finset.card_le_card fun r hr => by
          rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj⟩
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hj).2 with heq | hz
          · exact Finset.mem_insert.mpr (Or.inl (by rw [← heq, bphpRow_bphpVar]))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩⟩)))
          (Finset.card_insert_le (bphpRow l hl v) (zRows Zp))
      have hmem_st : (G', S', C', insert v Zp) ∈ track.states := hsubP _ (by simp)
      have hinv := obddExec_invariant track.exec (G', S', C', insert v Zp) hmem_st
      have hsubC : ∀ c ∈ C', c ∈ bphpCNF l := fun c hc => hinv.2.1.subset (List.mem_append_right _ hc)
      have hZall := obddExec_z_clauses_in_C track.exec hmem_st
      rcases List.exists_mem_of_ne_nil S' hneS with ⟨c₀, hc₀⟩
      rcases obddExec_missing_of_mem_S hl track.exec hmem_st hc₀ with ⟨i₀, j₀, a₀, hij, _, hmiss⟩
      have hne_ij : i₀ ≠ j₀ := fun h => by subst h; omega
      by_cases hheavy : ∃ r₀, d ≤ (rowZCols (insert v Zp) r₀).card
      · rcases hheavy with ⟨r₀, hr₀⟩
        have hr₀_eq : (rowZCols (insert v Zp) r₀).card = d := by have := hdeg_step r₀; have := hprev_deg r₀; omega
        exact ⟨G', List.mem_map.mpr ⟨_, hmem_st, rfl⟩,
          Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_min.mpr ⟨hT_23c1, Nat.le_refl T⟩))
            (lemma23_heavy_row_lb (by omega : 3 ≤ d) h3d hsubC hne_ij hmiss hZall hr₀_eq
              (by omega : (zRows (insert v Zp)).card ≤ 2 ^ (l - 1)) hT_23I hT_23vol hinv.1 hinv.2.2.2)⟩
      · push Not at hheavy
        have hZrows_eq : (zRows (insert v Zp)).card = T := by
          dsimp only [P] at hP; have := hP.elim (fun ⟨r, hr⟩ => False.elim (Nat.not_le.mpr (hheavy r) hr)) id; omega
        rcases hECC with ⟨ECC, hECC_card, hECC_dist⟩
        exact ⟨G', List.mem_map.mpr ⟨_, hmem_st, rfl⟩, lemma24_many_projected_rows_lb (d := d - 1) (by omega) (by omega)
          hT_lo hsubC hne_ij hmiss hZall hZrows_eq (fun r => by have := hheavy r; omega)
          hECC_card (by simpa [show d - 1 + 3 = d + 2 by omega] using hECC_dist)
          (by simpa [show d - 1 + 1 = d by omega] using hT_24bad) hinv.1 hinv.2.2.2⟩

/-- Elementary pure-`ℕ` growth lemma: `100 * l ≤ 2 ^ (l / 5)` for all `l ≥ 65`. -/
theorem hundred_mul_le_two_pow_div5 : ∀ l : Nat, 65 ≤ l → 100 * l ≤ 2 ^ (l / 5) := fun l => by
  induction l using Nat.strong_induction_on with | h l ih =>
  intro hl; by_cases hbase : l < 70
  · have h13 : 2 ^ 13 ≤ 2 ^ (l / 5) := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at h13; omega
  · have := ih (l - 5) (by omega) (by omega); rw [show l / 5 = (l - 5) / 5 + 1 by omega, Nat.pow_succ]; omega

/-- Elementary pure-`ℕ` growth lemma: `100 * l ≤ 2 ^ ((11 * l) / 50)` for all `l ≥ 60`. -/
theorem hundred_mul_le_two_pow_11_50 : ∀ l : Nat, 60 ≤ l → 100 * l ≤ 2 ^ ((11 * l) / 50) := fun l => by
  induction l using Nat.strong_induction_on with | h l ih =>
  intro hl; by_cases hbase : l < 65
  · have h13 : 2 ^ 13 ≤ 2 ^ ((11 * l) / 50) := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at h13; omega
  · have := ih (l - 5) (by omega) (by omega)
    have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show (11 * (l - 5)) / 50 + 1 ≤ (11 * l) / 50 by omega)
    rw [Nat.pow_succ] at hpow; omega

/-- Elementary pure-`ℕ` growth lemma: `l < 100 * 2 ^ (l / 10 + 3)` for every `l`. -/
theorem linear_lt_hundred_mul_two_pow_div10 : ∀ l : Nat, l < 100 * 2 ^ (l / 10 + 3) := fun l => by
  induction l using Nat.strong_induction_on with | h l ih =>
  by_cases hbase : l < 10
  · have := Nat.pow_pos (a := 2) (n := l / 10 + 3) (by norm_num); omega
  · have := ih (l - 10) (by omega); rw [show l / 10 + 3 = ((l - 10) / 10 + 3) + 1 by omega, Nat.pow_succ]; omega

/-- Shared arithmetic verifier instantiating `theorem21_bphp_reordering_lb_param` for `m` with
`13 ≤ m`, `l / 10 ≤ l - 4 * m`, `100 * l ≤ 2 ^ m`, and a GV code of distance `m + 1`. -/
theorem theorem21_from_exponent {l m : Nat} (hl60 : 60 ≤ l) (hm13 : 13 ≤ m)
    (hgap : l / 10 ≤ l - 4 * m) (h4m : 4 * m ≤ l) (hTpos : 100 * l ≤ 2 ^ m)
    (hECC : ∃ ECC : Finset (Fin l → Bool), ECC.card = 2 ^ m / (100 * l) + 1 ∧ IsCodeWithDist ECC (m + 1))
    (track : OBDDTrack (bphpCNF l)) : ∃ G ∈ track.diagrams, 2 ^ (2 ^ m / (100 * l)) ≤ G.bdd.size := by
  let d := m - 1; let T := 2 ^ m / (100 * l)
  have hT_mul : T * (100 * l) ≤ 2 ^ m := Nat.div_mul_le_self (2 ^ m) (100 * l)
  have hT_lo : 1 ≤ T := Nat.div_pos hTpos (by omega)
  have hpow_d : 2 ^ m = 2 * 2 ^ d := by
    dsimp only [d]; conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hd8 : 8 ≤ 2 ^ d := Nat.le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hT_23c1 : T ≤ 2 ^ d / (2 * d) - 1 := by
    have hlin : ∀ k, 12 ≤ k → 4 * k ≤ 2 ^ k := fun k => by
      induction k with | zero => omega | succ k ih =>
      intro hk; by_cases hk12 : k < 12
      · have hk11 : k = 11 := by omega
        subst hk11; norm_num
      · have := ih (by omega); rw [Nat.pow_succ]; omega
    have hmul : (T + 1) * (2 * d) ≤ 2 ^ d := by
      have := Nat.mul_le_mul_left T (show 2 * d ≤ l by omega)
      have : 100 * (T * l) ≤ 2 ^ m := by linarith
      have := hlin d (by omega); have hadd : (T + 1) * (2 * d) = T * (2 * d) + 2 * d := by ring
      omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr hmul; omega
  have hT_24bad : 1 + (l + 1) * T * 2 ^ d < 2 ^ (l - 1) := by
    have h1 : (l + 1) * T ≤ 2 ^ m := by have := Nat.mul_le_mul_right T (show l + 1 ≤ 100 * l by omega); linarith
    have h2 : (l + 1) * T * 2 ^ d ≤ 2 ^ (m + d) := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
    have h3 : 2 ^ (m + d) * 2 ≤ 2 ^ (l - 1) := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 1 < 2 ^ (m + d) :=
      Nat.lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hT_22y : T ≤ (2 ^ (l - 1) - 1) / 2 - 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right T (show 6 ≤ l + 1 by omega)) hd8; have : 6 * T * 8 = 48 * T := by ring
    omega
  have hT_22h : T ≤ 2 ^ l / (2 * l) - 1 := by
    have hpow2 : 2 ^ l = 2 * 2 ^ (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hmul : (T + 1) * (2 * l) ≤ 2 ^ l := by
      have : (T + 1) * l ≤ 2 * l * T := by nlinarith
      have := Nat.mul_le_mul (Nat.mul_le_mul_right T (show l ≤ l + 1 by omega)) (show 4 ≤ 2 ^ d by omega); linarith
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * l)).mpr hmul; omega
  have hT_23I : T ≤ ((2 ^ (l - 1) - 1) / 2 ^ d) / 2 ^ d := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))).mpr ?_
    have h1 : T * 2 ^ (d + d) ≤ 2 ^ (m + (d + d)) := by
      rw [Nat.pow_add 2 m (d + d)]; exact Nat.mul_le_mul_right _ (by nlinarith : T ≤ 2 ^ m)
    have h2 : 2 ^ (m + (d + d)) * 2 ≤ 2 ^ (l - 1) := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ (m + (d + d)) := Nat.pow_pos (by norm_num); omega
  have hT_23vol : T * hammingVol l 2 < 2 ^ (l - 3 * d) := by
    have hvol_le : hammingVol l 2 ≤ l * l := by
      rw [hammingVol_two]; have := Nat.mul_div_le (l * (l - 1)) 2
      have := Nat.mul_le_mul_left l (show l - 1 ≤ l by omega); nlinarith
    have h1 : (100 * l) * (T * hammingVol l 2) ≤ 2 ^ m * (l * l) := by have := Nat.mul_le_mul hT_mul hvol_le; linarith
    have h2 : l < 100 * 2 ^ (l - 4 * m + 3) := Nat.lt_of_lt_of_le (linear_lt_hundred_mul_two_pow_div10 l)
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h3 : 2 ^ m * (l * l) < (100 * l) * 2 ^ (l - 3 * d) := by
      rw [show 2 ^ (l - 3 * d) = 2 ^ m * 2 ^ (l - 4 * m + 3) by rw [← Nat.pow_add]; congr 1; dsimp only [d]; omega]
      have hpos : 0 < 2 ^ m * l := Nat.mul_pos (Nat.pow_pos (a := 2) (n := m) (by norm_num)) (by omega)
      have := Nat.mul_lt_mul_of_pos_left h2 hpos
      linarith
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h3)
  exact theorem21_bphp_reordering_lb_param (by omega) (by omega) hT_lo hT_22y hT_22h hT_23c1
    hT_23I hT_23vol hT_24bad (by simpa [d, show m - 1 + 2 = m + 1 by omega] using hECC) track

/-- **Theorem 21 (`ε = 1/5` Threshold `l₀ = 65`, Itsykson–Ovcharov 2024, Section 4):** For every
`l ≥ 65`, every `OBDD(∧, ∃, reordering)` execution track on `BPHP_{2^l}^{2^l + 1}` contains an
OBDD of size at least `2 ^ (2 ^ (l / 5) / (100 * l))`. -/
theorem theorem21_bphp_reordering_lb_1_5 {l : Nat} (hl : 65 ≤ l) (track : OBDDTrack (bphpCNF l)) :
    ∃ G ∈ track.diagrams, 2 ^ (2 ^ (l / 5) / (100 * l)) ≤ G.bdd.size :=
  theorem21_from_exponent (by omega) (by omega) (by omega) (by omega)
    (hundred_mul_le_two_pow_div5 l hl)
    (gv_code_1_5 (d := l / 5 + 1) (by omega) (by omega) (Nat.div_lt_self (Nat.pow_pos (by norm_num)) (by omega)))
    track

/-- **Theorem 21 (`ε = 11/50` Threshold `l₀ = 60`, Itsykson–Ovcharov 2024, Section 4):** For every
`l ≥ 60`, every `OBDD(∧, ∃, reordering)` execution track on `BPHP_{2^l}^{2^l + 1}` contains an
OBDD of size at least `2 ^ (2 ^ ((11 * l) / 50) / (100 * l))`. -/
theorem theorem21_bphp_reordering_lb_11_50 {l : Nat} (hl : 60 ≤ l) (track : OBDDTrack (bphpCNF l)) :
    ∃ G ∈ track.diagrams, 2 ^ (2 ^ ((11 * l) / 50) / (100 * l)) ≤ G.bdd.size :=
  theorem21_from_exponent hl (by omega) (by omega) (by omega)
    (hundred_mul_le_two_pow_11_50 l hl)
    (gv_code_11_50 (d := (11 * l) / 50 + 1) (by omega) (by omega)
      (Nat.div_lt_self (Nat.pow_pos (by norm_num)) (by omega)))
    track

end PNP.ItsyksonO24BPHPReorderingLBTheorem
