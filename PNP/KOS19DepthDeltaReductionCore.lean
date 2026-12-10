/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS19RightHeavyMultiKicBalanceCore
import PNP.AgrawalVinayTavenasDepth4Chasm

/-!
# Kumar–Oliveira–Saptharishi (2019) `Lemma 6.1`, `Theorem 1.7`, `Theorem 1.8`, & `Corollary 1.9`

This module formalizes the depth-`2Δ` multilinear / multi-`k`-ic depth-reduction cascade of
Kumar–Oliveira–Saptharishi (*ICALP 2019*, `10.4230/LIPIcs.ICALP.2019.78`, `§6`, Theorem 1.7,
Theorem 1.8, and Corollary 1.9), built cleanly atop the repaired right-heavy balanced DAG compiler
`kos19BalanceDAG` from `PNP.KOS19RightHeavyMultiKicBalanceCore`:

1. **Monomial Box Expansion (`Section 1`, `[KOS19-E3]`):**
   - Enumerates all monomials `μ ≤ v` via `boxExps v` in cardinality
     `∏ i, (v i + 1) ≤ 2 ^ |Var(v)|` — strictly `≤ 2 ^ t` when `|Var(v)| ≤ t` (repairing the
     paper's `2 ^ (k * t)` typo and eliminating all `n`-dependence from bottom-layer fan-in).
2. **`Lemma 6.1` Potential-Drop Unrolling & Depth-4 Collapse (`Section 2`, `[KOS19-E3, E7]`):**
   - Replaces the flawed `|Var(∏ g_{i,j})| < 3t / 4` threshold in Case 2 of `Lemma 6.1` with the
     repaired `4 * S + t < 4 * |Var(g)|` vs `4 * |Var(g)| ≤ 4 * S + t` split (`[KOS19-E7]`) under
     the balanced factor bound `|Var(g_{i,j})| ≤ |Var(g)| / 2`.
   - Proves universal additive potential drop `phiList B t term.2 + t ≤ phiAtom B t (.inl g)` for all
     `1 ≤ t`, compiling `B : BalancedSumProdDAG F n` to both a depth-4 `Depth4SPSP F n` formula
     and an alternating `MultiKicAC0Circuit F n` (`prodDepth ≤ 2`) with top fan-in
     `≤ 1 + 80 * V / t` and bottom fan-in `≤ t`.
3. **`Theorem 1.8` (`|Var(C)| ≤ V` Induction), `Theorem 1.7`, & `Corollary 1.9` (`Section 3`, `[KOS19-E4]`):**
   - Compiles `C : UnboundedDAG F n` via a single top-level call to `kos19BalanceDAG`, then runs
     level-by-level threshold unrolling along a shared `AC0SpecGate` DAG over `Δ ≥ 1` levels using
     global variable-degree budget `|Var(C)| ≤ V` (`[KOS19-E4]`), giving uniform exponent constant
     `A = 160` independent of `Δ`, specializing `Theorem 1.7` at `Δ = 2`, and proving both
     quantitative and asymptotic `Corollary 1.9`.
4. **Kernel-Checked Errata Witnesses (`Section 4`):**
   - Machine-checked witnesses for `[KOS19-E7]` (`|Var(g)| = 10t`, `|Var(g_{i,1})| = 5t`) and
     `[KOS19-E3]` (`2^t` vs `2^{k*t}`).
-/

namespace PNP.KOS19DepthDeltaReductionCore

open PNP.KOS19EdgeFrontierBase
open PNP.ConstDepthMultilinearCircuitCore
open PNP.KOS19RightHeavyMultiKicBalanceCore
open PNP.AgrawalVinayDepth4Chasm (Depth4Monom Depth4BotSum Depth4TopGate Depth4SPSP)

/-! ## Section 1: Monomial Box Enumeration (`[KOS19-E3]`, Tight `≤ 2^t` Bound) -/

/-- Enumerate all exponent lists on a deduplicated variable list `xs` whose coordinate counts do
not exceed `v i` for `i ∈ xs` and vanish outside `xs`. -/
def boxExpsOn {n : Nat} (v : Fin n → Nat) : List (Fin n) → List (List (Fin n))
  | [] => [[]]
  | i :: rest =>
      (List.range (v i + 1)).flatMap fun c =>
        (boxExpsOn v rest).map fun tail => List.replicate c i ++ tail

/-- Active variables of a degree vector `v : Fin n → Nat` (preserves `Nodup` from `List.finRange n`). -/
def activeVars {n : Nat} (v : Fin n → Nat) : List (Fin n) :=
  (List.finRange n).filter fun i => 0 < v i

/-- Enumerate all canonical exponent lists `e` satisfying `e.count i ≤ v i` (`[KOS19-E3]`). -/
def boxExps {n : Nat} (v : Fin n → Nat) : List (List (Fin n)) :=
  boxExpsOn v (activeVars v)

/-- Monomial `(coeff, exponentList)` expansion of `P` bounded by `v` using `boxExps v`. -/
noncomputable def expandBoxTerms {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (v : Fin n → Nat) : List (F × List (Fin n)) :=
  (boxExps v).map fun e => (P.coeff (listMonoToFinsupp e), e)

private theorem boxExpsOn_length {n : Nat} (v : Fin n → Nat) :
    ∀ xs : List (Fin n), (boxExpsOn v xs).length = (xs.map fun i => v i + 1).prod
  | [] => by simp [boxExpsOn]
  | i :: rest => by
      simp only [boxExpsOn, List.length_flatMap, List.map_cons, List.prod_cons]
      have ih := boxExpsOn_length v rest
      have hmap : ((List.range (v i + 1)).map fun c =>
          ((boxExpsOn v rest).map fun tail => List.replicate c i ++ tail).length) =
          List.replicate (v i + 1) (rest.map fun j => v j + 1).prod := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_map, List.length_map, List.getElem_replicate, ih]
      rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem kos19DD_succ_le_two_pow : ∀ m : Nat, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
      have ih := kos19DD_succ_le_two_pow (m + 1)
      have hp : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

private theorem list_prod_succ_le_two_pow {n : Nat} (v : Fin n → Nat) :
    ∀ xs : List (Fin n), (xs.map fun i => v i + 1).prod ≤ 2 ^ (xs.map v).sum
  | [] => by simp
  | i :: rest => by
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
      exact Nat.mul_le_mul (kos19DD_succ_le_two_pow (v i)) (list_prod_succ_le_two_pow v rest)

private theorem kos19DD_nodup_map_sum {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (xs : List α) (hnd : xs.Nodup) (f : α → R) :
    (xs.map f).sum = ∑ a ∈ xs.toFinset, f a := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private theorem list_sum_nodup_fin_le {n : Nat} (v : Fin n → Nat)
    (xs : List (Fin n)) (hnd : xs.Nodup) : (xs.map v).sum ≤ varCard v := by
  rw [kos19DD_nodup_map_sum xs hnd v]
  exact Finset.sum_le_sum_of_subset (f := v) (Finset.subset_univ _)

/-- Tight `[KOS19-E3]` monomial count bound: `(boxExps v).length ≤ 2 ^ varCard v` (never `2 ^ (k * t)`
and independent of ambient dimension `n`). -/
theorem boxExps_length_le_two_pow {n : Nat} (v : Fin n → Nat) :
    (boxExps v).length ≤ 2 ^ varCard v := by
  unfold boxExps activeVars
  rw [boxExpsOn_length]
  have h1 := list_prod_succ_le_two_pow v ((List.finRange n).filter fun i => 0 < v i)
  have hnd : ((List.finRange n).filter fun i => 0 < v i).Nodup :=
    (List.nodup_finRange n).filter _
  have h2 := list_sum_nodup_fin_le v ((List.finRange n).filter fun i => 0 < v i) hnd
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

private theorem count_replicate_eq {n : Nat} (c : Nat) (i j : Fin n) :
    (List.replicate c i).count j = if j = i then c else 0 := by
  induction c with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.count_cons, ih]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]

private theorem mem_boxExpsOn_props {n : Nat} (v : Fin n → Nat) :
    ∀ (xs : List (Fin n)), xs.Nodup → ∀ e ∈ boxExpsOn v xs,
      (∀ j, j ∉ xs → e.count j = 0) ∧
      (∀ j ∈ xs, e.count j ≤ v j) ∧
      e.length ≤ (xs.map v).sum
  | [], _, e, he => by
      simp only [boxExpsOn, List.mem_singleton] at he; subst he
      exact ⟨fun _ _ => rfl, fun _ h => by simp at h, by simp⟩
  | i :: rest, hnd, e, he => by
      simp only [List.nodup_cons] at hnd
      simp only [boxExpsOn, List.mem_flatMap, List.mem_range, List.mem_map] at he
      rcases he with ⟨c, hc_lt, t, ht_mem, rfl⟩
      obtain ⟨hnot, hin, hlen⟩ := mem_boxExpsOn_props v rest hnd.2 t ht_mem
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hj
        rw [List.count_append, count_replicate_eq]
        simp [hj.1]
        exact hnot j hj.2
      · simp only [List.mem_cons] at hj
        rcases hj with rfl | hjr
        · rw [List.count_append, count_replicate_eq]
          simp [hnot j hnd.1]
          omega
        · rw [List.count_append, count_replicate_eq]
          by_cases hji : j = i
          · subst hji; exact absurd hjr hnd.1
          · simp [hji]; exact hin j hjr
      · simp only [List.length_append, List.length_replicate, List.map_cons, List.sum_cons]
        omega

private theorem listMonoToFinsupp_append {n : Nat} (xs ys : List (Fin n)) :
    listMonoToFinsupp (xs ++ ys) = listMonoToFinsupp xs + listMonoToFinsupp ys := by
  ext i
  rw [Finsupp.add_apply, listMonoToFinsupp_apply, listMonoToFinsupp_apply,
    listMonoToFinsupp_apply, List.count_append]

private theorem listMonoToFinsupp_replicate {n : Nat} (c : Nat) (i : Fin n) :
    listMonoToFinsupp (List.replicate c i) = Finsupp.single i c := by
  ext j
  rw [listMonoToFinsupp_apply, count_replicate_eq, Finsupp.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private theorem boxExpsOn_nodup_and_cover {n : Nat} (v : Fin n → Nat) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      ((boxExpsOn v xs).map listMonoToFinsupp).Nodup ∧
      ∀ μ : Fin n →₀ Nat, (∀ i ∈ xs, μ i ≤ v i) → (∀ i, i ∉ xs → μ i = 0) →
        μ ∈ (boxExpsOn v xs).map listMonoToFinsupp
  | [], _ => by
      refine ⟨by simp [boxExpsOn], fun μ _ h0 => ?_⟩
      have hμ : μ = 0 := Finsupp.ext fun i => by simpa using h0 i (by simp)
      subst hμ; simp [boxExpsOn, listMonoToFinsupp]
  | i :: rest, hnd => by
      simp only [List.nodup_cons] at hnd
      obtain ⟨ih_nd, ih_cov⟩ := boxExpsOn_nodup_and_cover v rest hnd.2
      have hmap_fm : ((boxExpsOn v (i :: rest)).map listMonoToFinsupp) =
          (List.range (v i + 1)).flatMap fun c =>
            (boxExpsOn v rest).map fun t =>
              Finsupp.single i c + listMonoToFinsupp t := by
        simp only [boxExpsOn, List.map_flatMap]
        congr 1; funext c
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, listMonoToFinsupp_append, listMonoToFinsupp_replicate]
      constructor
      · rw [hmap_fm, List.nodup_flatMap]
        refine ⟨fun c _ => ?_, ?_⟩
        · have hinj : Function.Injective (fun μ : Fin n →₀ Nat => Finsupp.single i c + μ) := by
            intro a b hab
            ext k
            have hk := congrArg (fun f : Fin n →₀ Nat => f k) hab
            simp only [Finsupp.add_apply] at hk
            omega
          rw [show ((boxExpsOn v rest).map fun t => Finsupp.single i c + listMonoToFinsupp t) =
              ((boxExpsOn v rest).map listMonoToFinsupp).map (fun μ => Finsupp.single i c + μ) by
            rw [List.map_map]; rfl]
          exact ih_nd.map hinj
        · refine (List.nodup_range (n := v i + 1)).pairwise_of_forall_ne ?_
          intro c1 _ c2 _ hne
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro μ hm1 hm2
          simp only [List.mem_map] at hm1 hm2
          obtain ⟨t1, ht1, rfl⟩ := hm1
          obtain ⟨t2, ht2, hEq⟩ := hm2
          have hc1 := (mem_boxExpsOn_props v rest hnd.2 t1 ht1).1 i hnd.1
          have hc2 := (mem_boxExpsOn_props v rest hnd.2 t2 ht2).1 i hnd.1
          have hval := congrArg (fun f : Fin n →₀ Nat => f i) hEq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, listMonoToFinsupp_apply,
            hc1, hc2, add_zero] at hval
          exact hne hval.symm
      · intro μ hle hzero
        let μ' : Fin n →₀ Nat := μ - Finsupp.single i (μ i)
        have hle' : ∀ j ∈ rest, μ' j ≤ v j := by
          intro j hj
          have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
          have h1 := hle j (List.mem_cons_of_mem i hj)
          have hμj : μ' j = μ j := by
            simp [μ', Finsupp.tsub_apply, Ne.symm hji]
          rw [hμj]; exact h1
        have hzero' : ∀ j, j ∉ rest → μ' j = 0 := by
          intro j hj
          by_cases hji : j = i
          · subst hji; simp [μ', Finsupp.tsub_apply, Finsupp.single_eq_same]
          · have h1 := hzero j (by simp [hji, hj])
            have hμj : μ' j = μ j := by
              simp [μ', Finsupp.tsub_apply, Ne.symm hji]
            rw [hμj]; exact h1
        obtain ⟨t, ht_in, ht_eq⟩ := List.mem_map.mp (ih_cov μ' hle' hzero')
        refine List.mem_map.mpr ⟨List.replicate (μ i) i ++ t, ?_, ?_⟩
        · simp only [boxExpsOn, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨μ i, Nat.lt_succ_of_le (hle i List.mem_cons_self), t, ht_in, rfl⟩
        · rw [listMonoToFinsupp_append, listMonoToFinsupp_replicate, ht_eq]
          ext j
          rw [Finsupp.add_apply]
          by_cases hji : j = i
          · subst hji; simp [μ', Finsupp.tsub_apply, Finsupp.single_eq_same]
          · simp [μ', Finsupp.tsub_apply, Ne.symm hji]

/-- **Specification of `expandBoxTerms` (`[KOS19-E3]`):**
for any `P` with `PolyDegLeVec P v`, `expandBoxTerms P v` has length `≤ 2 ^ varCard v`, every term
`(c, e)` has `e.length ≤ varCard v` and `varLe (listVarVec e) v`, and the expanded sum equals `P`. -/
theorem expandBoxTerms_spec {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (v : Fin n → Nat) (hP : PolyDegLeVec P v) :
    (expandBoxTerms P v).length ≤ 2 ^ varCard v ∧
    (∀ t ∈ expandBoxTerms P v, t.2.length ≤ varCard v ∧ varLe (listVarVec t.2) v) ∧
    ((expandBoxTerms P v).map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum = P := by
  have hnd_act : (activeVars v).Nodup := (List.nodup_finRange n).filter _
  refine ⟨by simpa [expandBoxTerms, List.length_map] using boxExps_length_le_two_pow v, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hnot, hin, hlen⟩ := mem_boxExpsOn_props v (activeVars v) hnd_act e he
    refine ⟨hlen.trans (list_sum_nodup_fin_le v (activeVars v) hnd_act), fun j => ?_⟩
    by_cases hj : 0 < v j
    · exact hin j (List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩)
    · have hnot_mem : j ∉ activeVars v := by
        simp only [activeVars, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hj
      have hc0 := hnot j hnot_mem
      change e.count j ≤ v j
      omega
  · classical
    unfold expandBoxTerms
    rw [List.map_map]
    have hcongr : ((boxExps v).map
        ((fun t : F × List (Fin n) => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) ∘
          fun e => (P.coeff (listMonoToFinsupp e), e))).sum =
        (((boxExps v).map listMonoToFinsupp).map
          fun μ => MvPolynomial.monomial μ (P.coeff μ)).sum := by
      congr 1; rw [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, listMono_prod_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hcongr]
    obtain ⟨hnd, hcov⟩ := boxExpsOn_nodup_and_cover v (activeVars v) hnd_act
    unfold boxExps
    rw [kos19DD_nodup_map_sum _ hnd]
    have hsub : P.support ⊆ ((boxExpsOn v (activeVars v)).map listMonoToFinsupp).toFinset := by
      intro μ hμ
      apply List.mem_toFinset.mpr
      refine hcov μ (fun i _ => hP μ hμ i) (fun i hi => ?_)
      have hi0 : v i = 0 := by
        by_contra hpos
        exact hi (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [Nat.pos_of_ne_zero hpos]⟩)
      have h1 := hP μ hμ i
      omega
    rw [← Finset.sum_subset hsub]
    · exact (MvPolynomial.as_sum P).symm
    · intro μ _ hns
      simp [MvPolynomial.notMem_support_iff.mp hns]

/-! ## Section 2: `Lemma 6.1` Potential Unrolling (`[KOS19-E7]`) & Depth-4 Collapse (`[KOS19-E3]`) -/

/-- Variable degree count `|Var(f)|` of a balanced factor `.inl h` or `.inr j`. -/
def facCard {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) : Fin B.numGates ⊕ Fin n → Nat
  | .inl h => varCard (B.varsVec h)
  | .inr _ => 1

/-- Heavy-factor indicator (`16 * |Var(f)| > t`) used uniformly in `Lemma 6.1` (`[KOS19-E7]`). -/
def isHeavyFactor {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat)
    (f : Fin B.numGates ⊕ Fin n) : Bool :=
  decide (t < 16 * facCard B f)

/-- Additive per-factor potential atom `20 * |Var(f)| - t * 1_{16|Var(f)| > t}`. -/
def phiAtom {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat)
    (f : Fin B.numGates ⊕ Fin n) : Nat :=
  if isHeavyFactor B t f then 20 * facCard B f - t else 20 * facCard B f

/-- Additive list potential `Φ(fs) = ∑_{f ∈ fs} phiAtom B t f` (`20 * V(fs) - t * C(fs)`). -/
def phiList {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat)
    (fs : List (Fin B.numGates ⊕ Fin n)) : Nat :=
  (fs.map (phiAtom B t)).sum

private theorem facCard_eq_varCard {F : Type} {n : Nat} (B : BalancedSumProdDAG F n)
    (f : Fin B.numGates ⊕ Fin n) : facCard B f = varCard (B.factorVar f) := by
  cases f with
  | inl h => rfl
  | inr j => simp [facCard, BalancedSumProdDAG.factorVar, factorVarVec, varCard_single]

private theorem sum_facCard_le_of_varLe {F : Type} {n : Nat} (B : BalancedSumProdDAG F n)
    (fs : List (Fin B.numGates ⊕ Fin n)) (bound : Fin n → Nat)
    (hle : varLe (fun i => (fs.map fun f => B.factorVar f i).sum) bound) :
    (fs.map (facCard B)).sum ≤ varCard bound := by
  have hsum_comm : ∀ xs : List (Fin B.numGates ⊕ Fin n),
      (xs.map (facCard B)).sum =
        ∑ i : Fin n, (xs.map fun f => B.factorVar f i).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons f tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, facCard_eq_varCard]
        rfl
  rw [hsum_comm]
  exact Finset.sum_le_sum fun i _ => hle i

private theorem phiList_add_heavy_mul {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat) :
    ∀ fs : List (Fin B.numGates ⊕ Fin n),
      phiList B t fs + (fs.filter (isHeavyFactor B t)).length * t =
        20 * (fs.map (facCard B)).sum
  | [] => by simp [phiList]
  | f :: tl => by
      have ih := phiList_add_heavy_mul B t tl
      unfold phiList at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hh : isHeavyFactor B t f = true
      · have hgt : t < 16 * facCard B f := by simpa [isHeavyFactor] using hh
        have ht_le : t ≤ 20 * facCard B f := by omega
        simp only [hh, ↓reduceIte, phiAtom, List.length_cons, Nat.succ_mul]
        omega
      · have hhf : isHeavyFactor B t f = false := Bool.eq_false_iff.mpr hh
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, phiAtom]
        omega

private theorem split_heavy_light_facCard {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat) :
    ∀ fs : List (Fin B.numGates ⊕ Fin n),
      (fs.map (facCard B)).sum =
        ((fs.filter (isHeavyFactor B t)).map (facCard B)).sum +
        ((fs.filter fun f => !isHeavyFactor B t f).map (facCard B)).sum ∧
      fs.length =
        (fs.filter (isHeavyFactor B t)).length +
        (fs.filter fun f => !isHeavyFactor B t f).length ∧
      16 * ((fs.filter fun f => !isHeavyFactor B t f).map (facCard B)).sum ≤
        (fs.filter fun f => !isHeavyFactor B t f).length * t
  | [] => by simp
  | f :: tl => by
      obtain ⟨h1, h2, h3⟩ := split_heavy_light_facCard B t tl
      by_cases hh : isHeavyFactor B t f = true
      · simp only [List.filter_cons, hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, List.length_cons]
        omega
      · have hhf : isHeavyFactor B t f = false := Bool.eq_false_iff.mpr hh
        have hle : 16 * facCard B f ≤ t := by
          have hnot : ¬ t < 16 * facCard B f := by simpa [isHeavyFactor] using hh
          omega
        simp only [List.filter_cons, hhf, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega

/-- **Mandatory Erratum `[KOS19-E7]` (`Lemma 6.1` Case 1/Case 2 Threshold Drop):**
for EVERY `t ≥ 1` and balanced gate `g : Fin B.numGates` with `t < |Var(g)|`, replacing `.inl g` by
any product term `term.2` (`∈ B.gates g`) decreases additive potential `Φ` by at least `t`. -/
theorem kos19_e7_phi_drop {F : Type} {n : Nat} (B : BalancedSumProdDAG F n)
    {t : Nat} (ht : 1 ≤ t) {g : Fin B.numGates} (hg : t < varCard (B.varsVec g))
    {term : F × List (Fin B.numGates ⊕ Fin n)} (hterm : term ∈ B.gates g) :
    phiList B t term.2 + t ≤ phiAtom B t (.inl g) := by
  let V := varCard (B.varsVec g)
  have hVg2 : 2 ≤ V := by omega
  have hvg := (B.valid g).2.2 term hterm
  have hlen5 : term.2.length ≤ 5 := hvg.1
  have hsum_le : (term.2.map (facCard B)).sum ≤ V :=
    sum_facCard_le_of_varLe B term.2 (B.varsVec g) hvg.2.1
  have hphi_fs := phiList_add_heavy_mul B t term.2
  have hg_heavy : isHeavyFactor B t (.inl g) = true :=
    decide_eq_true (by simp only [facCard]; change t < 16 * V; omega)
  have hphi_g : phiAtom B t (.inl g) = 20 * V - t := by simp [phiAtom, hg_heavy, facCard, V]
  obtain ⟨hsum_split, hlen_split, hlight_16⟩ := split_heavy_light_facCard B t term.2
  let H := term.2.filter (isHeavyFactor B t)
  let c' := H.length
  let S := (H.map (facCard B)).sum
  let L_list := term.2.filter fun f => !isHeavyFactor B t f
  let L := (L_list.map (facCard B)).sum
  change (term.2.map (facCard B)).sum = S + L at hsum_split
  change term.2.length = c' + L_list.length at hlen_split
  change 16 * L ≤ L_list.length * t at hlight_16
  have hc'5 : c' ≤ 5 := by omega
  have hL_16_no_sub : 16 * L + c' * t ≤ 5 * t := by
    have hmul : (L_list.length + c') * t ≤ 5 * t := Nat.mul_le_mul_right t (by omega)
    rw [Nat.add_mul] at hmul
    omega
  have hmain : 20 * (S + L) + 2 * t ≤ 20 * V + c' * t := by
    by_cases hc0 : c' = 0
    · have hH0 : H = [] := List.eq_nil_of_length_eq_zero hc0
      have hS0 : S = 0 := by simp [S, hH0]
      omega
    · by_cases hc1 : c' = 1
      · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hc1
        have hx_mem : x ∈ term.2 := (List.mem_filter.mp (hx ▸ List.mem_cons_self)).1
        have hx_half : 2 * facCard B x ≤ V := by
          rw [facCard_eq_varCard]
          have hx_h := (B.factor_spec g hterm hx_mem).2 hVg2
          change varCard (B.factorVar x) ≤ V / 2 at hx_h
          omega
        have hS_eq : S = facCard B x := by simp [S, hx]
        omega
      · have hc2 : 2 ≤ c' := by omega
        by_cases hcase1 : 4 * S + t < 4 * V
        · -- Repaired Case 1 (`[KOS19-E7]`): `4 * S + t < 4 * V`
          have h1 : 320 * (S + L) + 32 * t + 20 * (c' * t) ≤
              320 * S + 100 * t + 32 * t := by omega
          have h2 : 80 * t + 80 ≤ 320 * V - 320 * S := by omega
          have h3 : 72 * t ≤ 36 * (c' * t) := by
            have hmul : 2 * t ≤ c' * t := Nat.mul_le_mul_right t hc2
            omega
          omega
        · -- Repaired Case 2 (`[KOS19-E7]`): `4 * V ≤ 4 * S + t` directly gives `2 * t ≤ c' * t`
          have hc_mul : 2 * t ≤ c' * t := Nat.mul_le_mul_right t hc2
          omega
  have ht_20V : t ≤ 20 * V := by omega
  have hphi_eq : phiList B t term.2 + c' * t = 20 * (S + L) := by
    rw [← hsum_split]
    exact hphi_fs
  rw [hphi_g]
  change phiList B t term.2 + t ≤ 20 * V - t
  omega

/-- Split a factor list at its first heavy non-leaf gate `.inl u` with `t < |Var(u)|`. -/
def splitFirstHeavy {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat) :
    List (Fin B.numGates ⊕ Fin n) →
      Option (List (Fin B.numGates ⊕ Fin n) × Fin B.numGates × List (Fin B.numGates ⊕ Fin n))
  | [] => none
  | .inl u :: fs =>
      if t < varCard (B.varsVec u) then some ([], u, fs)
      else (splitFirstHeavy B t fs).map fun (pre, v, post) => (.inl u :: pre, v, post)
  | .inr j :: fs =>
      (splitFirstHeavy B t fs).map fun (pre, v, post) => (.inr j :: pre, v, post)

/-- Recursive parse-tree unrolling of a factor list `(c, fs)` down to leaves `|Var(h)| ≤ t`. -/
def unrollFactorsFuel {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t : Nat) :
    Nat → F → List (Fin B.numGates ⊕ Fin n) → List (F × List (Fin B.numGates ⊕ Fin n))
  | 0, c, fs => [(c, fs)]
  | fuel + 1, c, fs =>
      match splitFirstHeavy B t fs with
      | none => [(c, fs)]
      | some (pre, u, post) =>
          (B.gates u).flatMap fun term =>
            unrollFactorsFuel B t fuel (c * term.1) (pre ++ term.2 ++ post)

/-- `Lemma 6.1` unrolling entry point for balanced gate `g` at threshold `t ≥ 1`. -/
def unrollGateToThreshold {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t : Nat) (g : Fin B.numGates) :
    List (F × List (Fin B.numGates ⊕ Fin n)) :=
  unrollFactorsFuel B t (20 * varCard (B.varsVec g) / t) 1 [.inl g]

private theorem splitFirstHeavy_none_spec {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat) :
    ∀ fs : List (Fin B.numGates ⊕ Fin n), splitFirstHeavy B t fs = none →
      ∀ f ∈ fs, match f with
        | .inl h => varCard (B.varsVec h) ≤ t
        | .inr _ => True
  | [], _, _, h => nomatch h
  | .inl u :: tl, hs, f, hf => by
      simp only [splitFirstHeavy] at hs
      split_ifs at hs with hu
      cases hm : splitFirstHeavy B t tl <;> rw [hm] at hs <;> simp at hs
      rcases List.mem_cons.mp hf with rfl | htl
      · exact Nat.le_of_not_lt hu
      · exact splitFirstHeavy_none_spec B t tl hm f htl
  | .inr j :: tl, hs, f, hf => by
      simp only [splitFirstHeavy] at hs
      cases hm : splitFirstHeavy B t tl <;> rw [hm] at hs <;> simp at hs
      rcases List.mem_cons.mp hf with rfl | htl
      · trivial
      · exact splitFirstHeavy_none_spec B t tl hm f htl

private theorem splitFirstHeavy_some_spec {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat) :
    ∀ (fs pre post : List (Fin B.numGates ⊕ Fin n)) (u : Fin B.numGates),
      splitFirstHeavy B t fs = some (pre, u, post) →
      fs = pre ++ [.inl u] ++ post ∧ t < varCard (B.varsVec u)
  | [], _, _, _, hs => by simp [splitFirstHeavy] at hs
  | .inl v :: tl, pre, post, u, hs => by
      simp only [splitFirstHeavy] at hs
      split_ifs at hs with hv
      · cases hs; exact ⟨rfl, hv⟩
      · cases hm : splitFirstHeavy B t tl with
        | none => rw [hm] at hs; simp at hs
        | some p =>
            rcases p with ⟨pre', w, post'⟩
            rw [hm] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            obtain ⟨heq, hlt⟩ := splitFirstHeavy_some_spec B t tl pre' post' w hm
            exact ⟨by simp [heq], hlt⟩
  | .inr j :: tl, pre, post, u, hs => by
      simp only [splitFirstHeavy] at hs
      cases hm : splitFirstHeavy B t tl with
      | none => rw [hm] at hs; simp at hs
      | some p =>
          rcases p with ⟨pre', w, post'⟩
          rw [hm] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl, rfl⟩
          obtain ⟨heq, hlt⟩ := splitFirstHeavy_some_spec B t tl pre' post' w hm
          exact ⟨by simp [heq], hlt⟩

private theorem phiList_append {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (t : Nat)
    (xs ys : List (Fin B.numGates ⊕ Fin n)) :
    phiList B t (xs ++ ys) = phiList B t xs + phiList B t ys := by
  simp [phiList, List.map_append, List.sum_append]

private theorem unrollFactorsFuel_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {t : Nat} (ht : 1 ≤ t) :
    ∀ (fuel : Nat) (c : F) (fs : List (Fin B.numGates ⊕ Fin n)) (L_cap : Nat),
      phiList B t fs / t ≤ fuel →
      fs.length + 4 * (phiList B t fs / t) ≤ L_cap →
      let res := unrollFactorsFuel B t fuel c fs
      res.length ≤ (max 1 B.sumFaninBound) ^ (phiList B t fs / t) ∧
      (∀ term ∈ res,
        term.2.length ≤ L_cap ∧
        (∀ f ∈ term.2, match f with | .inl h => varCard (B.varsVec h) ≤ t | .inr _ => True) ∧
        varLe (fun i => (term.2.map fun x => B.factorVar x i).sum)
          (fun i => (fs.map fun x => B.factorVar x i).sum)) ∧
      (res.map fun term => MvPolynomial.C term.1 * (term.2.map B.evalFactor).prod).sum =
        MvPolynomial.C c * (fs.map B.evalFactor).prod
  | 0, c, fs, L_cap, hdiv0, hcap => by
      have hphi_lt : phiList B t fs < t := by
        by_contra hge
        have h1 : 1 ≤ phiList B t fs / t := Nat.div_pos (Nat.not_lt.mp hge) ht
        omega
      have hnone : splitFirstHeavy B t fs = none := by
        cases hsp : splitFirstHeavy B t fs with
        | none => rfl
        | some p =>
            rcases p with ⟨pre, u, post⟩
            obtain ⟨heq, hgt⟩ := splitFirstHeavy_some_spec B t fs pre post u hsp
            have hge : t ≤ phiList B t fs := by
              rw [heq, phiList_append, phiList_append]
              have hu_atom : t ≤ phiAtom B t (.inl u) := by
                have hhv : isHeavyFactor B t (.inl u) = true :=
                  decide_eq_true (by simp only [facCard]; omega)
                simp only [phiAtom, hhv, ↓reduceIte, facCard]; omega
              have h1 : phiAtom B t (.inl u) = phiList B t [.inl u] := by simp [phiList]
              omega
            omega
      dsimp only [unrollFactorsFuel]
      refine ⟨by simp; exact Nat.one_le_pow _ _ (by omega), ?_, by simp⟩
      intro term hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨by simpa using (Nat.le_trans (Nat.le_add_right _ _) hcap),
        splitFirstHeavy_none_spec B t fs hnone, varLe_refl _⟩
  | fuel + 1, c, fs, L_cap, hdiv, hcap => by
      dsimp only [unrollFactorsFuel]
      cases hsp : splitFirstHeavy B t fs with
      | none =>
          refine ⟨by simp; exact Nat.one_le_pow _ _ (by omega), ?_, by simp⟩
          intro term hmem
          simp only [List.mem_singleton] at hmem; subst hmem
          exact ⟨by simpa using (Nat.le_trans (Nat.le_add_right _ _) hcap),
            splitFirstHeavy_none_spec B t fs hsp, varLe_refl _⟩
      | some p =>
          rcases p with ⟨pre, u, post⟩
          obtain ⟨hfs_eq, hu_gt⟩ := splitFirstHeavy_some_spec B t fs pre post u hsp
          let S := max 1 B.sumFaninBound
          have hphi_pos : 1 ≤ phiList B t fs / t := by
            have hge : t ≤ phiList B t fs := by
              rw [hfs_eq, phiList_append, phiList_append]
              have hu_atom : t ≤ phiAtom B t (.inl u) := by
                have hhv : isHeavyFactor B t (.inl u) = true :=
                  decide_eq_true (by simp only [facCard]; omega)
                simp only [phiAtom, hhv, ↓reduceIte, facCard]; omega
              have h1 : phiAtom B t (.inl u) = phiList B t [.inl u] := by simp [phiList]
              omega
            exact Nat.div_pos hge ht
          have hstep_props : ∀ term ∈ B.gates u,
              phiList B t (pre ++ term.2 ++ post) + t ≤ phiList B t fs ∧
              phiList B t (pre ++ term.2 ++ post) / t + 1 ≤ phiList B t fs / t ∧
              (pre ++ term.2 ++ post).length + 4 * (phiList B t (pre ++ term.2 ++ post) / t) ≤ L_cap ∧
              varLe (fun i => ((pre ++ term.2 ++ post).map fun x => B.factorVar x i).sum)
                (fun i => (fs.map fun x => B.factorVar x i).sum) := by
            intro term hterm
            have hdrop := kos19_e7_phi_drop B ht hu_gt hterm
            have hphi_le : phiList B t (pre ++ term.2 ++ post) + t ≤ phiList B t fs := by
              rw [hfs_eq, phiList_append, phiList_append, phiList_append, phiList_append]
              have hu1 : phiList B t [.inl u] = phiAtom B t (.inl u) := by simp [phiList]
              rw [hu1]
              omega
            have hdiv_step : phiList B t (pre ++ term.2 ++ post) / t + 1 ≤ phiList B t fs / t := by
              have hq : (phiList B t (pre ++ term.2 ++ post) + t) / t ≤ phiList B t fs / t :=
                Nat.div_le_div_right hphi_le
              rwa [Nat.add_div_right _ (by omega)] at hq
            have hlen5 : term.2.length ≤ 5 := ((B.valid u).2.2 term hterm).1
            have hfs_len : fs.length = pre.length + 1 + post.length := by
              rw [hfs_eq]; simp only [List.length_append, List.length_singleton]
            have hnew_len : (pre ++ term.2 ++ post).length + 4 *
                (phiList B t (pre ++ term.2 ++ post) / t) ≤ L_cap := by
              simp only [List.length_append]
              omega
            have hvar_u := ((B.valid u).2.2 term hterm).2.1
            have hvar_step : varLe (fun i => ((pre ++ term.2 ++ post).map fun x =>
                B.factorVar x i).sum) (fun i => (fs.map fun x => B.factorVar x i).sum) := by
              intro i
              rw [hfs_eq]
              simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]
              have hi := hvar_u i
              change (term.2.map fun x => B.factorVar x i).sum ≤ B.factorVar (.inl u) i at hi
              omega
            exact ⟨hphi_le, hdiv_step, hnew_len, hvar_step⟩
          have hres_len : ((B.gates u).flatMap fun term =>
              unrollFactorsFuel B t fuel (c * term.1) (pre ++ term.2 ++ post)).length ≤
              S ^ (phiList B t fs / t) := by
            rw [List.length_flatMap]
            have hbound : ∀ k ∈ (B.gates u).map (fun term =>
                (unrollFactorsFuel B t fuel (c * term.1) (pre ++ term.2 ++ post)).length),
                k ≤ S ^ (phiList B t fs / t - 1) := by
              intro k hk
              obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hk
              obtain ⟨_, hdiv_s, hcap_s, _⟩ := hstep_props term hterm
              have ih := unrollFactorsFuel_spec B ht fuel (c * term.1) (pre ++ term.2 ++ post) L_cap
                (by omega) hcap_s
              exact ih.1.trans (Nat.pow_le_pow_right (le_max_left 1 B.sumFaninBound) (by omega))
            have hf := List.sum_le_length_nsmul _ (S ^ (phiList B t fs / t - 1)) hbound
            simp only [List.length_map, smul_eq_mul] at hf
            have hgates_le : (B.gates u).length ≤ S :=
              (B.valid u).1.trans (le_max_right 1 B.sumFaninBound)
            have hpow : phiList B t fs / t = (phiList B t fs / t - 1) + 1 := by omega
            calc ((B.gates u).map _).sum
                ≤ (B.gates u).length * S ^ (phiList B t fs / t - 1) := hf
              _ ≤ S * S ^ (phiList B t fs / t - 1) := Nat.mul_le_mul_right _ hgates_le
              _ = S ^ ((phiList B t fs / t - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              _ = S ^ (phiList B t fs / t) := by rw [← hpow]
          refine ⟨hres_len, ?_, ?_⟩
          · intro res_term hmem
            obtain ⟨term, hterm, hres_in⟩ := List.mem_flatMap.mp hmem
            obtain ⟨_, hdiv_s, hcap_s, hvar_s⟩ := hstep_props term hterm
            have ih := unrollFactorsFuel_spec B ht fuel (c * term.1) (pre ++ term.2 ++ post) L_cap
              (by omega) hcap_s
            obtain ⟨hl_c, hlev, hvar_t⟩ := ih.2.1 res_term hres_in
            exact ⟨hl_c, hlev, varLe_trans hvar_t hvar_s⟩
          · have hfm : ∀ xs : List (F × List (Fin B.numGates ⊕ Fin n)),
                (∀ term ∈ xs, term ∈ B.gates u) →
                ((xs.flatMap fun term => unrollFactorsFuel B t fuel (c * term.1)
                    (pre ++ term.2 ++ post)).map fun res_t =>
                  MvPolynomial.C res_t.1 * (res_t.2.map B.evalFactor).prod).sum =
                (xs.map fun term => MvPolynomial.C (c * term.1) *
                  ((pre ++ term.2 ++ post).map B.evalFactor).prod).sum := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons tr tl ihtl =>
                  have htr := hxs tr List.mem_cons_self
                  obtain ⟨_, hdiv_s, hcap_s, _⟩ := hstep_props tr htr
                  have ih1 := unrollFactorsFuel_spec B ht fuel (c * tr.1) (pre ++ tr.2 ++ post)
                    L_cap (by omega) hcap_s
                  rw [List.flatMap_cons, List.map_append, List.sum_append, ih1.2.2,
                    ihtl fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
                  simp only [List.map_cons, List.sum_cons]
            rw [hfm (B.gates u) fun _ h => h]
            have hprod_split : ((B.gates u).map fun term => MvPolynomial.C (c * term.1) *
                ((pre ++ term.2 ++ post).map B.evalFactor).prod).sum =
                ((B.gates u).map fun term => MvPolynomial.C (c * term.1) *
                  ((pre.map B.evalFactor).prod * (term.2.map B.evalFactor).prod *
                    (post.map B.evalFactor).prod)).sum := by
              congr 1; refine List.map_congr_left fun term _ => ?_
              simp only [List.map_append, List.prod_append]
            have hfs_prod : (fs.map B.evalFactor).prod =
                (pre.map B.evalFactor).prod * B.evalFactor (.inl u) * (post.map B.evalFactor).prod := by
              rw [hfs_eq]
              simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
                List.prod_cons, List.prod_nil, mul_one]
            rw [hprod_split, hfs_prod]
            have hev_u : B.evalFactor (.inl u) =
                ((B.gates u).map fun term => MvPolynomial.C term.1 *
                  (term.2.map B.evalFactor).prod).sum := by
              change B.evalGate u = _
              rw [B.evalGate_eq]
              congr 1
            rw [hev_u]
            clear hfm hres_len hstep_props hfs_eq hsp hdiv hcap
            induction (B.gates u) with
            | nil => simp
            | cons tr tl ihtl =>
                simp only [List.map_cons, List.sum_cons, map_mul] at ihtl ⊢
                rw [ihtl]
                ring

/-- **Specification of `unrollGateToThreshold` (`Lemma 6.1`, `[KOS19-E7]`):**
for every `1 ≤ t` and gate `g` with `varCard (B.varsVec g) ≤ V`, `unrollGateToThreshold B t g`
has at most `(max 1 B.sumFaninBound) ^ (20 * V / t)` product terms, each of length
`≤ 1 + 80 * V / t`, containing exclusively leaf gates `|Var(h)| ≤ t` and variables `.inr j`,
preserving `varLe` and `B.evalGate g`. -/
theorem unrollGateToThreshold_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {t V : Nat} (ht : 1 ≤ t) {g : Fin B.numGates}
    (hgV : varCard (B.varsVec g) ≤ V) :
    let res := unrollGateToThreshold B t g
    res.length ≤ (max 1 B.sumFaninBound) ^ (20 * V / t) ∧
    (∀ term ∈ res,
      term.2.length ≤ 1 + 80 * V / t ∧
      (∀ f ∈ term.2, match f with | .inl h => varCard (B.varsVec h) ≤ t | .inr _ => True) ∧
      varLe (fun i => (term.2.map fun x => B.factorVar x i).sum) (B.varsVec g)) ∧
    (res.map fun term => MvPolynomial.C term.1 * (term.2.map B.evalFactor).prod).sum =
      B.evalGate g := by
  have hphi_le : phiList B t [.inl g] ≤ 20 * varCard (B.varsVec g) := by
    simp only [phiList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, phiAtom]
    by_cases hh : isHeavyFactor B t (.inl g) = true
    · simp only [hh, ↓reduceIte, facCard]; omega
    · simp only [hh, Bool.false_eq_true, ↓reduceIte, facCard]; omega
  have hdiv_le : phiList B t [.inl g] / t ≤ 20 * varCard (B.varsVec g) / t :=
    Nat.div_le_div_right hphi_le
  have hdiv_V : 20 * varCard (B.varsVec g) / t ≤ 20 * V / t :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 20 hgV)
  have h4mul : 4 * (phiList B t [.inl g] / t) ≤ 80 * V / t := by
    refine (Nat.le_div_iff_mul_le ht).mpr ?_
    have hmul_div : (phiList B t [.inl g] / t) * t ≤ phiList B t [.inl g] :=
      Nat.div_mul_le_self _ _
    have hle_V : phiList B t [.inl g] ≤ 20 * V := by omega
    calc (4 * (phiList B t [.inl g] / t)) * t
        = 4 * ((phiList B t [.inl g] / t) * t) := by ring
      _ ≤ 4 * phiList B t [.inl g] := Nat.mul_le_mul_left 4 hmul_div
      _ ≤ 4 * (20 * V) := Nat.mul_le_mul_left 4 hle_V
      _ = 80 * V := by ring
  have hspec := unrollFactorsFuel_spec B ht (20 * varCard (B.varsVec g) / t) 1 [.inl g]
    (1 + 80 * V / t) hdiv_le (by simp only [List.length_singleton]; omega)
  refine ⟨hspec.1.trans (Nat.pow_le_pow_right (le_max_left 1 B.sumFaninBound)
      (hdiv_le.trans hdiv_V)), ?_, ?_⟩
  · intro term hmem
    obtain ⟨hl, hf, hv⟩ := hspec.2.1 term hmem
    refine ⟨hl, hf, varLe_trans hv (fun i => ?_)⟩
    simp [BalancedSumProdDAG.factorVar, factorVarVec]
  · simpa [unrollGateToThreshold, BalancedSumProdDAG.evalFactor] using hspec.2.2

/-- Convert one leaf factor (`.inl h` expanded via `boxExps`, `.inr j` singleton) to a `Depth4BotSum`. -/
noncomputable def factorToDepth4BotSum {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) : Fin B.numGates ⊕ Fin n → Depth4BotSum F n
  | .inl h => ⟨0, (expandBoxTerms (B.evalGate h) (B.varsVec h)).map fun p => ⟨p.1, p.2⟩⟩
  | .inr j => ⟨1, [⟨1, [j]⟩]⟩

/-- Compile a balanced `BalancedSumProdDAG F n` at leaf threshold `t ≥ 1` into a `Depth4SPSP F n`
formula (`Lemma 6.1`, `[KOS19-E3, E7]`). -/
noncomputable def kos19Lemma61Depth4SPSP {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t : Nat) : Depth4SPSP F n :=
  ⟨(unrollGateToThreshold B t B.output).map fun term =>
    ⟨term.1, term.2.map (factorToDepth4BotSum B)⟩⟩

private theorem foldr_max_le_bound (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Specification of `kos19Lemma61Depth4SPSP` (`Lemma 6.1`, `[KOS19-E3, E7]`):**
for `1 ≤ t` and `|Var(B.output)| ≤ V`, `kos19Lemma61Depth4SPSP B t` computes `B.toMvPoly`, has top
fan-in `≤ 1 + 80 * V / t`, bottom fan-in `≤ t` (never `k * t`), and size bounded by
`1 + S ^ (20 * V / t) * (2 + (1 + 80 * V / t) * (1 + 2 ^ t))` where `S = max 1 B.sumFaninBound`. -/
theorem kos19Lemma61Depth4SPSP_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {t V : Nat} (ht : 1 ≤ t)
    (hV : varCard (B.varsVec B.output) ≤ V) :
    let D4 := kos19Lemma61Depth4SPSP B t
    let S := max 1 B.sumFaninBound
    D4.toMvPoly = B.toMvPoly ∧
    D4.HasFaninBounds (1 + 80 * V / t) t ∧
    D4.size ≤ 1 + S ^ (20 * V / t) * (2 + (1 + 80 * V / t) * (1 + 2 ^ t)) := by
  obtain ⟨hlen, hterm, hev⟩ := unrollGateToThreshold_spec B ht hV
  let D4 := kos19Lemma61Depth4SPSP B t
  have hpol_bot : ∀ f : Fin B.numGates ⊕ Fin n,
      (match f with | .inl h => varCard (B.varsVec h) ≤ t | .inr _ => True) →
      (factorToDepth4BotSum B f).toMvPoly = B.evalFactor f ∧
      (factorToDepth4BotSum B f).botProdFanin ≤ t ∧
      (factorToDepth4BotSum B f).terms.length ≤ 2 ^ t := by
    intro f hf
    cases f with
    | inl h =>
        obtain ⟨hblen, hbvars, hbsum⟩ :=
          expandBoxTerms_spec (B.evalGate h) (B.varsVec h) (B.evalGate_polyDegLeVec h)
        refine ⟨?_, ?_, ?_⟩
        · simp only [factorToDepth4BotSum, Depth4BotSum.toMvPoly, List.map_map]
          change ((expandBoxTerms (B.evalGate h) (B.varsVec h)).map fun t =>
              Depth4Monom.toMvPoly ⟨t.1, t.2⟩).sum = B.evalGate h
          simpa [Depth4Monom.toMvPoly] using hbsum
        · simp only [factorToDepth4BotSum, Depth4BotSum.botProdFanin, List.map_map]
          refine foldr_max_le_bound _ t fun m hm => ?_
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          exact (hbvars e he).1.trans hf
        · simp only [factorToDepth4BotSum, List.length_map]
          exact hblen.trans (Nat.pow_le_pow_right (by decide) hf)
    | inr j =>
        refine ⟨by simp [factorToDepth4BotSum, Depth4BotSum.toMvPoly, Depth4Monom.toMvPoly,
          BalancedSumProdDAG.evalFactor], by simp [factorToDepth4BotSum, Depth4BotSum.botProdFanin, ht],
          ?_⟩
        have h2p : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        simpa [factorToDepth4BotSum] using h2p
  have hpoly : D4.toMvPoly = B.toMvPoly := by
    rw [BalancedSumProdDAG.toMvPoly, ← hev]
    simp only [D4, kos19Lemma61Depth4SPSP, Depth4SPSP.toMvPoly, List.map_map]
    congr 1; refine List.map_congr_left fun term hterm_in => ?_
    simp only [Function.comp_apply, Depth4TopGate.toMvPoly, List.map_map]
    congr 2; refine List.map_congr_left fun f hf => ?_
    exact (hpol_bot f ((hterm term hterm_in).2.1 f hf)).1
  have hfan : D4.HasFaninBounds (1 + 80 * V / t) t := by
    constructor
    · refine foldr_max_le_bound _ _ fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨term, hterm_in, rfl⟩ := List.mem_map.mp hg
      simpa using (hterm term hterm_in).1
    · refine foldr_max_le_bound _ t fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨term, hterm_in, rfl⟩ := List.mem_map.mp hg
      refine foldr_max_le_bound _ t fun y hy => ?_
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hy
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hS
      exact (hpol_bot f ((hterm term hterm_in).2.1 f hf)).2.1
  have hsz : D4.size ≤ 1 + (max 1 B.sumFaninBound) ^ (20 * V / t) *
      (2 + (1 + 80 * V / t) * (1 + 2 ^ t)) := by
    unfold Depth4SPSP.size
    have hgates_len : D4.gates.length ≤ (max 1 B.sumFaninBound) ^ (20 * V / t) := by
      simpa [D4, kos19Lemma61Depth4SPSP] using hlen
    have hgates_sum : (D4.gates.map fun g =>
        1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum ≤
        (max 1 B.sumFaninBound) ^ (20 * V / t) * (1 + (1 + 80 * V / t) * (1 + 2 ^ t)) := by
      have hterm_b : ∀ k ∈ D4.gates.map (fun g =>
          1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum),
          k ≤ 1 + (1 + 80 * V / t) * (1 + 2 ^ t) := by
        intro k hk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
        obtain ⟨term, hterm_in, rfl⟩ := List.mem_map.mp hg
        have hfl := (hterm term hterm_in).1
        have hsum_terms : (term.2.map fun f => (factorToDepth4BotSum B f).terms.length).sum ≤
            (1 + 80 * V / t) * 2 ^ t := by
          have hb2 := List.sum_le_length_nsmul (term.2.map fun f =>
              (factorToDepth4BotSum B f).terms.length) (max 0 (2 ^ t)) (fun x hx => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact le_trans (hpol_bot f ((hterm term hterm_in).2.1 f hf)).2.2 (le_max_right _ _))
          simp only [List.length_map, Nat.max_eq_right (Nat.zero_le _), smul_eq_mul] at hb2
          exact hb2.trans (Nat.mul_le_mul_right _ hfl)
        simp only [List.length_map, List.map_map, Function.comp_def]
        calc 1 + term.2.length + (term.2.map fun f => (factorToDepth4BotSum B f).terms.length).sum
            ≤ 1 + (1 + 80 * V / t) + (1 + 80 * V / t) * 2 ^ t :=
              Nat.add_le_add (Nat.add_le_add_left hfl 1) hsum_terms
          _ = 1 + (1 + 80 * V / t) * (1 + 2 ^ t) := by ring
      have hf := List.sum_le_length_nsmul _ (1 + (1 + 80 * V / t) * (1 + 2 ^ t)) hterm_b
      simp only [List.length_map, smul_eq_mul] at hf
      exact hf.trans (Nat.mul_le_mul_right _ hgates_len)
    have hmul_comb : (max 1 B.sumFaninBound) ^ (20 * V / t) +
        (max 1 B.sumFaninBound) ^ (20 * V / t) * (1 + (1 + 80 * V / t) * (1 + 2 ^ t)) =
        (max 1 B.sumFaninBound) ^ (20 * V / t) * (2 + (1 + 80 * V / t) * (1 + 2 ^ t)) := by
      ring
    omega
  exact ⟨hpoly, hfan, hsz⟩

/-! ## Section 3: Level-by-Level `MultiKicAC0Circuit` Compiler (`Theorem 1.8`, `Theorem 1.7`, `Corollary 1.9`) -/

/-- Unindexed intermediate gate kind over `Nat` node indices used before closing a dynamic
gate list into a `Fin N`-indexed `AC0Gate F n N`. -/
inductive SpecGateKind (F : Type) (n : Nat)
  | const (c : F)
  | var (i : Fin n)
  | sum (terms : List (F × Nat))
  | prod (c : F) (factors : List Nat)

/-- Fan-in (number of incoming wires) of a single `SpecGateKind`. -/
def SpecGateKind.fanIn {F : Type} {n : Nat} : SpecGateKind F n → Nat
  | .const _ => 0
  | .var _ => 0
  | .sum ts => ts.length
  | .prod _ fs => fs.length

/-- Whether a `SpecGateKind` is a `.sum` gate. -/
def SpecGateKind.isSum {F : Type} {n : Nat} : SpecGateKind F n → Bool
  | .sum _ => true
  | _ => false

/-- Convert a `SpecGateKind F n` to an `AC0Gate F n N` by mapping `Nat` child indices via `φ`. -/
def SpecGateKind.toAC0Gate {F : Type} {n N : Nat} (φ : Nat → Fin N) :
    SpecGateKind F n → AC0Gate F n N
  | .const c => .const c
  | .var i => .var i
  | .sum ts => .sum (ts.map fun p => (p.1, φ p.2))
  | .prod c fs => .prod c (fs.map φ)

private theorem toAC0Gate_fanIn {F : Type} {n N : Nat} (φ : Nat → Fin N)
    (g : SpecGateKind F n) : (g.toAC0Gate φ).fanIn = g.fanIn := by
  cases g <;> simp [SpecGateKind.toAC0Gate, SpecGateKind.fanIn, AC0Gate.fanIn]

private theorem toAC0Gate_isSum {F : Type} {n N : Nat} (φ : Nat → Fin N)
    (g : SpecGateKind F n) : (g.toAC0Gate φ).isSum = g.isSum := by
  cases g <;> simp [SpecGateKind.toAC0Gate, SpecGateKind.isSum, AC0Gate.isSum]

/-- Dynamic `Nat`-indexed alternating circuit gate record used to construct `MultiKicAC0Circuit`
incrementally across levels without `Fin` cast overhead. -/
structure AC0SpecGate (F : Type) (n : Nat) where
  -- Underlying `SpecGateKind` storing `Nat` child references.
  gate : SpecGateKind F n
  -- Syntactic variable degree vector for this gate.
  varsVec : Fin n → Nat
  -- Acyclic gate depth annotation.
  depth : Nat
  -- Multiplicative product-depth annotation.
  prodDepth : Nat

/-- Local syntactic validity of a `AC0SpecGate` against ambient gate list `gs`. -/
def AC0SpecGate.validAt {F : Type} {n : Nat} (gs : List (AC0SpecGate F n))
    (g : AC0SpecGate F n) : Prop :=
  match g.gate with
  | .const _ => g.varsVec = fun _ => 0
  | .var i => g.varsVec = varSingle i
  | .sum ts =>
      ∀ p ∈ ts, ∃ c, gs[p.2]? = some c ∧ c.depth < g.depth ∧ c.prodDepth ≤ g.prodDepth ∧
        varLe c.varsVec g.varsVec ∧ c.gate.isSum = false
  | .prod _ fs =>
      1 ≤ g.prodDepth ∧
      (∀ u ∈ fs, ∃ c, gs[u]? = some c ∧ c.depth < g.depth ∧ c.prodDepth + 1 ≤ g.prodDepth) ∧
      varLe (fun i => (fs.map fun u => match gs[u]? with
        | some c => c.varsVec i
        | none => 0).sum) g.varsVec

/-- Global validity invariant on a dynamic gate list `gs : List (AC0SpecGate F n)`. -/
def SpecGatesValid {F : Type} {n : Nat} (gs : List (AC0SpecGate F n)) : Prop :=
  ∀ i : Nat, ∀ g, gs[i]? = some g → AC0SpecGate.validAt gs g

/-- Syntactic wire-plus-gate size `(gs.map fun g => 1 + g.gate.fanIn).sum` of `gs`. -/
def specSize {F : Type} {n : Nat} (gs : List (AC0SpecGate F n)) : Nat :=
  (gs.map fun g => 1 + g.gate.fanIn).sum

private theorem specSize_append {F : Type} {n : Nat} (gs ext : List (AC0SpecGate F n)) :
    specSize (gs ++ ext) = specSize gs + specSize ext := by
  simp [specSize, List.map_append, List.sum_append]

/-- Bounded-fuel polynomial evaluator `specEvalAt gs d i` on a `Nat`-indexed `AC0SpecGate` list. -/
noncomputable def specEvalAt {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) : Nat → Nat → MvPolynomial (Fin n) F
  | 0, _ => 0
  | d + 1, i =>
      match gs[i]? with
      | none => 0
      | some g =>
          match g.gate with
          | .const c => MvPolynomial.C c
          | .var j => MvPolynomial.X j
          | .sum ts => (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs d p.2).sum
          | .prod c fs => MvPolynomial.C c * (fs.map (specEvalAt gs d)).prod

private theorem validAt_append {F : Type} {n : Nat} (gs ext : List (AC0SpecGate F n))
    (g : AC0SpecGate F n) (hg : AC0SpecGate.validAt gs g) :
    AC0SpecGate.validAt (gs ++ ext) g := by
  cases hgate : g.gate with
  | const c => simpa [AC0SpecGate.validAt, hgate] using hg
  | var i => simpa [AC0SpecGate.validAt, hgate] using hg
  | sum ts =>
      simp only [AC0SpecGate.validAt, hgate] at hg ⊢
      intro p hp
      obtain ⟨c, hgc, h1, h2, h3, h4⟩ := hg p hp
      have hlt : p.2 < gs.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgc
        cases hgc
      refine ⟨c, ?_, h1, h2, h3, h4⟩
      rwa [List.getElem?_append_left hlt]
  | prod c fs =>
      simp only [AC0SpecGate.validAt, hgate] at hg ⊢
      refine ⟨hg.1, fun u hu => ?_, fun i => ?_⟩
      · obtain ⟨ch, hch, h1, h2⟩ := hg.2.1 u hu
        have hlt : u < gs.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hch
          cases hch
        exact ⟨ch, by rwa [List.getElem?_append_left hlt], h1, h2⟩
      · let gse := gs ++ ext
        have hcongr : (fs.map fun u => match gse[u]? with
            | some c => c.varsVec i | none => 0) =
            (fs.map fun u => match gs[u]? with
            | some c => c.varsVec i | none => 0) := by
          refine List.map_congr_left fun u hu => ?_
          obtain ⟨ch, hch, _, _⟩ := hg.2.1 u hu
          have hlt : u < gs.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hch
            cases hch
          dsimp only [gse]
          rw [List.getElem?_append_left hlt]
        change (fs.map fun u => match gse[u]? with
            | some c => c.varsVec i | none => 0).sum ≤ g.varsVec i
        rw [hcongr]
        exact hg.2.2 i

private theorem specGatesValid_snoc {F : Type} {n : Nat} (gs : List (AC0SpecGate F n))
    (g : AC0SpecGate F n) (hval : SpecGatesValid gs) (hg : AC0SpecGate.validAt gs g) :
    SpecGatesValid (gs ++ [g]) := by
  intro i gi hgi
  by_cases hi : i < gs.length
  · rw [List.getElem?_append_left hi] at hgi
    exact validAt_append gs [g] gi (hval i gi hgi)
  · have hieq : i = gs.length := by
      have hlt : i < (gs ++ [g]).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgi
        cases hgi
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    subst hieq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hgi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
    subst hgi
    exact validAt_append gs [g] g hg

private theorem specEvalAt_sum {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) (d i : Nat) (g : AC0SpecGate F n)
    (ts : List (F × Nat)) (hgi : gs[i]? = some g) (hgate : g.gate = .sum ts) :
    specEvalAt gs (d + 1) i = (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs d p.2).sum := by
  simp [specEvalAt, hgi, hgate]

private theorem specEvalAt_prod {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) (d i : Nat) (g : AC0SpecGate F n)
    (c : F) (fs : List Nat) (hgi : gs[i]? = some g) (hgate : g.gate = .prod c fs) :
    specEvalAt gs (d + 1) i = MvPolynomial.C c * (fs.map (specEvalAt gs d)).prod := by
  simp [specEvalAt, hgi, hgate]

private theorem specEvalAt_append_prefix {F : Type} [CommSemiring F] {n : Nat}
    (gs ext : List (AC0SpecGate F n)) (hval : SpecGatesValid gs) :
    ∀ (d i : Nat) (g : AC0SpecGate F n),
      gs[i]? = some g → g.depth < d →
      specEvalAt (gs ++ ext) d i = specEvalAt gs d i
  | 0, _, g, _, hd => by omega
  | d + 1, i, g, hgi, hd => by
      have hilt : i < gs.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgi
        cases hgi
      have hv := hval i g hgi
      simp only [specEvalAt, List.getElem?_append_left hilt, hgi]
      cases hgate : g.gate with
      | const _ | var _ => rfl
      | sum ts =>
          dsimp only
          congr 1; refine List.map_congr_left fun p hp => ?_
          simp only [AC0SpecGate.validAt, hgate] at hv
          obtain ⟨c, hgc, hc_lt, _⟩ := hv p hp
          rw [specEvalAt_append_prefix gs ext hval d p.2 c hgc (by omega)]
      | prod c fs =>
          dsimp only
          congr 2; refine List.map_congr_left fun u hu => ?_
          simp only [AC0SpecGate.validAt, hgate] at hv
          obtain ⟨ch, hch, hc_lt, _⟩ := hv.2.1 u hu
          rw [specEvalAt_append_prefix gs ext hval d u ch hch (by omega)]

private theorem specEvalAt_depth_irrel {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) (hval : SpecGatesValid gs) :
    ∀ (d1 d2 i : Nat) (g : AC0SpecGate F n),
      gs[i]? = some g → g.depth < d1 → g.depth < d2 →
      specEvalAt gs d1 i = specEvalAt gs d2 i
  | 0, _, _, _, _, hd1, _ => by omega
  | _, 0, _, _, _, _, hd2 => by omega
  | d1 + 1, d2 + 1, i, g, hgi, hd1, hd2 => by
      have hv := hval i g hgi
      simp only [specEvalAt, hgi]
      cases hgate : g.gate with
      | const _ | var _ => rfl
      | sum ts =>
          dsimp only
          congr 1; refine List.map_congr_left fun p hp => ?_
          simp only [AC0SpecGate.validAt, hgate] at hv
          obtain ⟨c, hgc, hc_lt, _⟩ := hv p hp
          rw [specEvalAt_depth_irrel gs hval d1 d2 p.2 c hgc (by omega) (by omega)]
      | prod c fs =>
          dsimp only
          congr 2; refine List.map_congr_left fun u hu => ?_
          simp only [AC0SpecGate.validAt, hgate] at hv
          obtain ⟨ch, hch, hc_lt, _⟩ := hv.2.1 u hu
          rw [specEvalAt_depth_irrel gs hval d1 d2 u ch hch (by omega) (by omega)]

private def idxToFin (N out : Nat) (hout : out < N) (u : Nat) : Fin N :=
  if hu : u < N then ⟨u, hu⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le out) hout⟩

/-- Convert a valid dynamic `AC0SpecGate F n` list and output index into a `MultiKicAC0Circuit F n`. -/
def specToMultiKicAC0 {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) (out : Nat)
    (hval : SpecGatesValid gs) (hout : out < gs.length) :
    MultiKicAC0Circuit F n where
  numGates := gs.length
  gates i := gs[i.1].gate.toAC0Gate (idxToFin gs.length out hout)
  output := ⟨out, hout⟩
  varsVec i := gs[i.1].varsVec
  depth i := gs[i.1].depth
  prodDepth i := gs[i.1].prodDepth
  valid i := by
    have hv := hval i.1 gs[i.1] (List.getElem?_eq_getElem i.2)
    cases hgate : gs[i.1].gate with
    | const c =>
        simp only [AC0SpecGate.validAt, hgate] at hv
        simp only [SpecGateKind.toAC0Gate]; exact hv
    | var j =>
        simp only [AC0SpecGate.validAt, hgate] at hv
        simp only [SpecGateKind.toAC0Gate]; exact hv
    | sum ts =>
        simp only [AC0SpecGate.validAt, hgate] at hv
        simp only [SpecGateKind.toAC0Gate]
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨c, hgc, h1, h2, h3, h4⟩ := hv q hq
        have hq_lt : q.2 < gs.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgc; cases hgc
        have hce : gs[q.2] = c := Option.some.inj ((List.getElem?_eq_getElem hq_lt).symm.trans hgc)
        have hgs_c : gs[(idxToFin gs.length out hout q.2).1] = c := by
          simp only [idxToFin, hq_lt]
          exact hce
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hgs_c]; exact h1
        · dsimp only; rw [hgs_c]; exact h2
        · dsimp only; rw [hgs_c]; exact h3
        · dsimp only
          rw [hgs_c]
          change (c.gate.toAC0Gate (idxToFin gs.length out hout)).isSum = false
          rw [toAC0Gate_isSum]
          exact h4
    | prod c fs =>
        simp only [AC0SpecGate.validAt, hgate] at hv
        simp only [SpecGateKind.toAC0Gate]
        refine ⟨hv.1, fun u hu => ?_, fun j => ?_⟩
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
          obtain ⟨ch, hch, h1, h2⟩ := hv.2.1 w hw
          have hw_lt : w < gs.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hch; cases hch
          have hce : gs[w] = ch := Option.some.inj ((List.getElem?_eq_getElem hw_lt).symm.trans hch)
          have hgs_ch : gs[(idxToFin gs.length out hout w).1] = ch := by
            simp only [idxToFin, hw_lt]
            exact hce
          rw [hgs_ch]
          exact ⟨h1, h2⟩
        · have hmap_eq : ((fs.map (idxToFin gs.length out hout)).map fun u => gs[u.1].varsVec j) =
              (fs.map fun w => match gs[w]? with | some c => c.varsVec j | none => 0) := by
            rw [List.map_map]
            refine List.map_congr_left fun w hw => ?_
            obtain ⟨ch, hch, _, _⟩ := hv.2.1 w hw
            have hw_lt : w < gs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hch; cases hch
            have hce : gs[w] = ch := Option.some.inj ((List.getElem?_eq_getElem hw_lt).symm.trans hch)
            have hφ : (idxToFin gs.length out hout w).1 = w := by simp [idxToFin, hw_lt]
            simp only [Function.comp_apply, hφ, hch, hce]
          dsimp only
          rw [hmap_eq]
          exact hv.2.2 j

private theorem specToMultiKicAC0_spec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (AC0SpecGate F n)) (out : Nat)
    (hval : SpecGatesValid gs) (hout : out < gs.length) :
    let C := specToMultiKicAC0 gs out hval hout
    C.size = specSize gs ∧
    C.prodDepth C.output = gs[out].prodDepth ∧
    (∀ k : Nat, (∀ g ∈ gs, IsMultiKicVec k g.varsVec) → C.IsMultiKic k) ∧
    (∀ d (i : Nat) (hi : i < gs.length), gs[i].depth < d →
      C.evalGate ⟨i, hi⟩ = specEvalAt gs d i) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · dsimp only [MultiKicAC0Circuit.size, specSize, specToMultiKicAC0]
    rw [Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [toAC0Gate_fanIn]
  · intro k hmk i
    exact hmk gs[i.1] (List.getElem_mem _)
  · intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
        intro i hi hd
        have hgi := List.getElem?_eq_getElem hi
        have hv := hval i gs[i] hgi
        change (specToMultiKicAC0 gs out hval hout).evalGate ⟨i, hi⟩ = specEvalAt gs (d + 1) i
        simp only [specEvalAt, hgi]
        cases hgate : gs[i].gate with
        | const c =>
            have hcg : (specToMultiKicAC0 gs out hval hout).gates ⟨i, hi⟩ = .const c := by
              change gs[i].gate.toAC0Gate (idxToFin gs.length out hout) = .const c
              rw [hgate]; rfl
            rw [MultiKicAC0Circuit.evalGate_const _ hcg]
        | var j =>
            have hcg : (specToMultiKicAC0 gs out hval hout).gates ⟨i, hi⟩ = .var j := by
              change gs[i].gate.toAC0Gate (idxToFin gs.length out hout) = .var j
              rw [hgate]; rfl
            rw [MultiKicAC0Circuit.evalGate_var _ hcg]
        | sum ts =>
            have hcg : (specToMultiKicAC0 gs out hval hout).gates ⟨i, hi⟩ =
                .sum (ts.map fun p => (p.1, idxToFin gs.length out hout p.2)) := by
              change gs[i].gate.toAC0Gate (idxToFin gs.length out hout) = _
              rw [hgate]; rfl
            have hev_eq : (specToMultiKicAC0 gs out hval hout).evalGate ⟨i, hi⟩ =
                (ts.map fun p => MvPolynomial.C p.1 *
                  (specToMultiKicAC0 gs out hval hout).evalGate (idxToFin gs.length out hout p.2)).sum := by
              rw [MultiKicAC0Circuit.evalGate_sum _ hcg, List.map_map]; rfl
            rw [hev_eq]
            congr 1; refine List.map_congr_left fun p hp => ?_
            simp only [AC0SpecGate.validAt, hgate] at hv
            obtain ⟨c, hgc, hc_lt, _⟩ := hv p hp
            have hplt : p.2 < gs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgc; cases hgc
            have hce : gs[p.2] = c := Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hgc)
            have hφ : idxToFin gs.length out hout p.2 = ⟨p.2, hplt⟩ := by
              ext; simp [idxToFin, hplt]
            rw [hφ]
            congr 1
            exact ih p.2 hplt (by rw [hce]; omega)
        | prod c fs =>
            have hcg : (specToMultiKicAC0 gs out hval hout).gates ⟨i, hi⟩ =
                .prod c (fs.map (idxToFin gs.length out hout)) := by
              change gs[i].gate.toAC0Gate (idxToFin gs.length out hout) = _
              rw [hgate]; rfl
            have hev_eq : (specToMultiKicAC0 gs out hval hout).evalGate ⟨i, hi⟩ =
                MvPolynomial.C c *
                  (fs.map fun u =>
                    (specToMultiKicAC0 gs out hval hout).evalGate (idxToFin gs.length out hout u)).prod := by
              erw [MultiKicAC0Circuit.evalGate_prod _ hcg, List.map_map]; rfl
            rw [hev_eq]
            congr 2; refine List.map_congr_left fun u hu => ?_
            simp only [AC0SpecGate.validAt, hgate] at hv
            obtain ⟨ch, hch, hc_lt, _⟩ := hv.2.1 u hu
            have hult : u < gs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hch; cases hch
            have hce : gs[u] = ch := Option.some.inj ((List.getElem?_eq_getElem hult).symm.trans hch)
            have hφ : idxToFin gs.length out hout u = ⟨u, hult⟩ := by
              ext; simp [idxToFin, hult]
            rw [hφ]
            exact ih u hult (by rw [hce]; omega)

/-- Emit raw `.var j` gates (`depth = 0`, `prodDepth = 0`) for an exponent list `e`. -/
def emitBoxVars {F : Type} {n : Nat} (gs : List (AC0SpecGate F n)) :
    List (Fin n) → List (AC0SpecGate F n) × List Nat
  | [] => (gs, [])
  | j :: tl =>
      let idx := gs.length
      let (gs', rest) := emitBoxVars (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl
      (gs', idx :: rest)

/-- Emit `.prod` monomial gates (`depth = 1`, `prodDepth = 1`) for each `(coeff, e)` term. -/
def emitBoxTerms {F : Type} [One F] {n : Nat} (gs : List (AC0SpecGate F n)) :
    List (F × List (Fin n)) → List (AC0SpecGate F n) × List (F × Nat)
  | [] => (gs, [])
  | (c, e) :: tl =>
      let (gs1, varIdxs) := emitBoxVars gs e
      let prodIdx := gs1.length
      let gs2 := gs1 ++ [⟨.prod c varIdxs, listVarVec e, 1, 1⟩]
      let (gs3, rest) := emitBoxTerms gs2 tl
      (gs3, (1, prodIdx) :: rest)

/-- Emit a shared bottom-layer `ΣΠ` gate (`depth = 2`, `prodDepth = 1`) for `h : Fin B.numGates`. -/
noncomputable def emitBoxGate {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (gs : List (AC0SpecGate F n)) (h : Fin B.numGates) :
    List (AC0SpecGate F n) × Nat :=
  let (gs1, ts) := emitBoxTerms gs (expandBoxTerms (B.evalGate h) (B.varsVec h))
  (gs1 ++ [⟨.sum ts, B.varsVec h, 2, 1⟩], gs1.length)

private theorem emitBoxVars_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (e : List (Fin n)) (gs : List (AC0SpecGate F n)),
      SpecGatesValid gs →
      let (gs', idxs) := emitBoxVars gs e
      (∃ ext, gs' = gs ++ ext ∧ ∀ g ∈ ext, ∃ j ∈ e, g = ⟨.var j, varSingle j, 0, 0⟩) ∧
      SpecGatesValid gs' ∧
      specSize gs' = specSize gs + e.length ∧
      idxs.length = e.length ∧
      (∀ u ∈ idxs, ∃ g, gs'[u]? = some g ∧ g.depth = 0 ∧ g.prodDepth = 0) ∧
      (fun i => (idxs.map fun u => match gs'[u]? with | some g => g.varsVec i | none => 0).sum) =
        listVarVec e ∧
      (idxs.map (specEvalAt gs' 1)).prod = (e.map MvPolynomial.X).prod
  | [], gs, hval => by
      refine ⟨⟨[], by simp, fun _ h => by simp at h⟩, hval, by simp, rfl,
        fun _ h => by simp at h, funext fun _ => by simp [listVarVec], by simp⟩
  | j :: tl, gs, hval => by
      let g0 : AC0SpecGate F n := ⟨.var j, varSingle j, 0, 0⟩
      have hg0_val : AC0SpecGate.validAt gs g0 := by simp [AC0SpecGate.validAt, g0]
      have hval1 : SpecGatesValid (gs ++ [g0]) := specGatesValid_snoc gs g0 hval hg0_val
      have ih := emitBoxVars_spec tl (gs ++ [g0]) hval1
      rcases ih with ⟨⟨ext1, hext1, hext_mem⟩, hval', hsz', hlen', hidx_mem, hvars, hev⟩
      dsimp only [emitBoxVars]
      dsimp only [g0] at hval' hext1 hsz' hlen' hidx_mem hvars hev
      have hgs_eq : (emitBoxVars (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl).1 = gs ++ (g0 :: ext1) := by
        rw [hext1]; simp [g0, List.append_assoc]
      have hget_j : (emitBoxVars (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl).1[gs.length]? =
          some g0 := by
        rw [hgs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      refine ⟨⟨g0 :: ext1, hgs_eq, fun g hg => ?_⟩, hval', ?_, by simp [hlen'], ?_, funext fun i => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | htl
        · exact ⟨j, List.mem_cons_self, rfl⟩
        · obtain ⟨j', hj', rfl⟩ := hext_mem g htl
          exact ⟨j', List.mem_cons_of_mem _ hj', rfl⟩
      · rw [hsz', specSize_append, show specSize [g0] = 1 by simp [specSize, g0, SpecGateKind.fanIn]]
        simp only [List.length_cons]
        omega
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact ⟨g0, hget_j, rfl, rfl⟩
        · exact hidx_mem u htl
      · simp only [List.map_cons, List.sum_cons, hget_j]
        have htail := congrFun hvars i
        dsimp only [g0, listVarVec] at htail ⊢
        rw [htail, List.count_cons]
        by_cases hij : j = i
        · subst hij; simp [varSingle, Nat.add_comm]
        · have hji : i ≠ j := Ne.symm hij; simp [varSingle, hij, hji]
      · simp only [List.map_cons, List.prod_cons, hev]
        congr 1
        simp only [specEvalAt, hget_j, g0]

private theorem emitBoxTerms_spec {F : Type} [CommSemiring F] {n : Nat} (k : Nat)
    (bound : Fin n → Nat) (hk_b : IsMultiKicVec k bound) :
    ∀ (terms : List (F × List (Fin n))) (gs : List (AC0SpecGate F n)),
      SpecGatesValid gs →
      (∀ t ∈ terms, t.2.length ≤ varCard bound ∧ varLe (listVarVec t.2) bound) →
      let (gs', ts) := emitBoxTerms gs terms
      (∃ ext, gs' = gs ++ ext ∧ ∀ g ∈ ext, IsMultiKicVec k g.varsVec) ∧
      SpecGatesValid gs' ∧
      specSize gs' ≤ specSize gs + terms.length * (2 * varCard bound + 1) ∧
      ts.length = terms.length ∧
      (∀ p ∈ ts, ∃ c, gs'[p.2]? = some c ∧ c.depth = 1 ∧ c.prodDepth = 1 ∧
        varLe c.varsVec bound ∧ c.gate.isSum = false) ∧
      (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs' 2 p.2).sum =
        (terms.map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum
  | [], gs, hval, _ => by
      refine ⟨⟨[], by simp, fun _ h => by simp at h⟩, hval, by simp, rfl,
        fun _ h => by simp at h, by simp⟩
  | (c, e) :: tl, gs, hval, hterms => by
      have he_b := hterms (c, e) List.mem_cons_self
      have hbv := emitBoxVars_spec e gs hval
      rcases hbv with ⟨⟨ext1, hext1, hext1_mem⟩, hval1, hsz1, hlen1, hidx1, hvars1, hev1⟩
      let gs1 := (emitBoxVars gs e).1
      let varIdxs := (emitBoxVars gs e).2
      let gp : AC0SpecGate F n := ⟨.prod c varIdxs, listVarVec e, 1, 1⟩
      have hgp_val : AC0SpecGate.validAt gs1 gp := by
        refine ⟨Nat.le_refl 1, fun u hu => ?_, fun i => ?_⟩
        · obtain ⟨g, hg, hd, hpd⟩ := hidx1 u hu
          exact ⟨g, hg, by simp [gp, hd], by simp [gp, hpd]⟩
        · dsimp only [gs1, varIdxs, gp]
          rw [congrFun hvars1 i]
      have hval2 : SpecGatesValid (gs1 ++ [gp]) := specGatesValid_snoc gs1 gp hval1 hgp_val
      have ih := emitBoxTerms_spec k bound hk_b tl (gs1 ++ [gp]) hval2
        (fun t ht => hterms t (List.mem_cons_of_mem _ ht))
      rcases ih with ⟨⟨ext2, hext2, hext2_k⟩, hval3, hsz3, hlen3, hts3, hev3⟩
      dsimp only [emitBoxTerms]
      dsimp only [gs1, varIdxs, gp] at hext2 hval2 hval3 hsz3 hlen3 hts3 hev3
      let gs3 := (emitBoxTerms ((emitBoxVars gs e).1 ++
        [⟨.prod c (emitBoxVars gs e).2, listVarVec e, 1, 1⟩]) tl).1
      have hgs3_eq : gs3 = gs ++ (ext1 ++ [gp] ++ ext2) := by
        dsimp only [gs3]; rw [hext2, hext1]; dsimp only [gp, varIdxs]; simp [List.append_assoc]
      have hget_gp : gs3[gs1.length]? = some gp := by
        have hpref : gs1.length < (gs1 ++ [gp]).length := by simp
        dsimp only [gs3]
        rw [hext2]
        let gs1pe := gs1 ++ [gp] ++ ext2
        change gs1pe[gs1.length]? = some gp
        dsimp only [gs1pe]
        rw [List.getElem?_append_left hpref,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hspec_gp : specEvalAt (gs1 ++ [gp]) 2 gs1.length =
          MvPolynomial.C c * (e.map MvPolynomial.X).prod := by
        let gs1p := gs1 ++ [gp]
        have hgp_at : gs1p[gs1.length]? = some gp := by
          simp only [gs1p]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hmap_eq : (varIdxs.map (specEvalAt gs1p 1)) =
            (varIdxs.map (specEvalAt gs1 1)) := by
          refine List.map_congr_left fun u hu => ?_
          obtain ⟨g, hg, hd, _⟩ := hidx1 u hu
          exact specEvalAt_append_prefix gs1 [gp] hval1 1 u g hg (by simp [hd])
        change specEvalAt gs1p 2 gs1.length = _
        rw [specEvalAt_prod gs1p 1 gs1.length gp c varIdxs hgp_at rfl, hmap_eq]
        dsimp only [gs1, varIdxs]; rw [hev1]
      have hspec_ext : specEvalAt gs3 2 gs1.length =
          specEvalAt (gs1 ++ [gp]) 2 gs1.length := by
        let gs1p := gs1 ++ [gp]
        have hgp_at : gs1p[gs1.length]? = some gp := by
          simp only [gs1p]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        dsimp only [gs3]
        rw [hext2]
        exact specEvalAt_append_prefix gs1p ext2 hval2 2 gs1.length gp hgp_at (by simp [gp])
      refine ⟨⟨ext1 ++ [gp] ++ ext2, hgs3_eq, fun g hg => ?_⟩, hval3, ?_, by simp [hlen3], ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg1 | rfl) | hg2
        · obtain ⟨j, hj, rfl⟩ := hext1_mem g hg1
          intro i
          have hcj : 1 ≤ e.count j := List.count_pos_iff.mpr hj
          have hj_b := he_b.2 j
          have hkb := hk_b j
          dsimp only [listVarVec] at hj_b
          by_cases hij : i = j
          · subst hij; simp [varSingle]; omega
          · simp [varSingle, hij]
        · exact fun i => (he_b.2 i).trans (hk_b i)
        · exact hext2_k g hg2
      · have hgp_sz : specSize [gp] = 1 + e.length := by
          simp [specSize, gp, SpecGateKind.fanIn, varIdxs, hlen1]
        have hlen_e : e.length ≤ varCard bound := he_b.1
        have hsz1' : specSize gs1 = specSize gs + e.length := hsz1
        have hstep : specSize (gs1 ++ [gp]) ≤ specSize gs + (2 * varCard bound + 1) := by
          rw [specSize_append, hgp_sz]; omega
        have hstep' : specSize ((emitBoxVars gs e).1 ++
            [⟨.prod c (emitBoxVars gs e).2, listVarVec e, 1, 1⟩]) ≤
            specSize gs + (2 * varCard bound + 1) := hstep
        have hmul : (tl.length + 1) * (2 * varCard bound + 1) =
            (2 * varCard bound + 1) + tl.length * (2 * varCard bound + 1) := by ring
        simp only [List.length_cons, hmul]
        change specSize gs3 ≤ _
        dsimp only [gs3]
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨gp, hget_gp, rfl, rfl, he_b.2, rfl⟩
        · exact hts3 p htl
      · have hgp_ev : specEvalAt gs3 2 gs1.length =
            MvPolynomial.C c * (e.map MvPolynomial.X).prod := hspec_ext.trans hspec_gp
        dsimp only [gs3, gs1] at hgp_ev
        simp only [List.map_cons, List.sum_cons, map_one, one_mul, hev3, hgp_ev]

private theorem emitBoxGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k : Nat} (hk : B.IsMultiKic k)
    (gs : List (AC0SpecGate F n)) (hval : SpecGatesValid gs) (h : Fin B.numGates) :
    let (gs', out) := emitBoxGate B gs h
    (∃ ext, gs' = gs ++ ext ∧ ∀ g ∈ ext, IsMultiKicVec k g.varsVec) ∧
    SpecGatesValid gs' ∧
    out < gs'.length ∧
    (∃ g, gs'[out]? = some g ∧ g.depth = 2 ∧ g.prodDepth = 1 ∧
      g.varsVec = B.varsVec h ∧ g.gate.isSum = true) ∧
    specSize gs' ≤ specSize gs + (2 * varCard (B.varsVec h) + 3) * 2 ^ varCard (B.varsVec h) ∧
    specEvalAt gs' 3 out = B.evalGate h := by
  have hbt := expandBoxTerms_spec (B.evalGate h) (B.varsVec h) (B.evalGate_polyDegLeVec h)
  have hres := emitBoxTerms_spec k (B.varsVec h) (hk h)
    (expandBoxTerms (B.evalGate h) (B.varsVec h)) gs hval hbt.2.1
  rcases hres with ⟨⟨ext1, hext1, hext1_k⟩, hval1, hsz1, hlen1, hts1, hev1⟩
  let gs1 := (emitBoxTerms gs (expandBoxTerms (B.evalGate h) (B.varsVec h))).1
  let ts := (emitBoxTerms gs (expandBoxTerms (B.evalGate h) (B.varsVec h))).2
  let gsum : AC0SpecGate F n := ⟨.sum ts, B.varsVec h, 2, 1⟩
  have hgsum_val : AC0SpecGate.validAt gs1 gsum := by
    intro p hp
    obtain ⟨c, hgc, hd, hpd, hv, hns⟩ := hts1 p hp
    exact ⟨c, hgc, by dsimp only [gsum]; omega, by dsimp only [gsum]; omega, hv, hns⟩
  have hval2 : SpecGatesValid (gs1 ++ [gsum]) := specGatesValid_snoc gs1 gsum hval1 hgsum_val
  have hgs_eq : gs1 ++ [gsum] = gs ++ (ext1 ++ [gsum]) := by
    dsimp only [gs1]; rw [hext1, List.append_assoc]
  let gs_out := gs1 ++ [gsum]
  have hget_out : gs_out[gs1.length]? = some gsum := by
    simp only [gs_out]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hsev : specEvalAt gs_out 3 gs1.length = B.evalGate h := by
    have hmap_eq : (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs_out 2 p.2) =
        (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs1 2 p.2) := by
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨c, hgc, hd, _⟩ := hts1 p hp
      congr 1
      exact specEvalAt_append_prefix gs1 [gsum] hval1 2 p.2 c hgc (by omega)
    rw [specEvalAt_sum gs_out 2 gs1.length gsum ts hget_out rfl, hmap_eq, hev1, hbt.2.2]
  have hsz_le : specSize (gs1 ++ [gsum]) ≤
      specSize gs + (2 * varCard (B.varsVec h) + 3) * 2 ^ varCard (B.varsVec h) := by
    rw [specSize_append, show specSize [gsum] = 1 + ts.length by simp [specSize, gsum, SpecGateKind.fanIn]]
    dsimp only [gs1, ts] at hsz1 hlen1 ⊢
    have hts_le : (emitBoxTerms gs (expandBoxTerms (B.evalGate h) (B.varsVec h))).2.length ≤
        2 ^ varCard (B.varsVec h) := by
      rw [hlen1]; exact hbt.1
    have hmul1 : (expandBoxTerms (B.evalGate h) (B.varsVec h)).length *
        (2 * varCard (B.varsVec h) + 1) ≤
        2 ^ varCard (B.varsVec h) * (2 * varCard (B.varsVec h) + 1) :=
      Nat.mul_le_mul_right _ hbt.1
    have h1pow : 1 ≤ 2 ^ varCard (B.varsVec h) := Nat.one_le_pow _ _ (by decide)
    have hring : (2 * varCard (B.varsVec h) + 3) * 2 ^ varCard (B.varsVec h) =
        2 ^ varCard (B.varsVec h) * (2 * varCard (B.varsVec h) + 1) +
          2 ^ varCard (B.varsVec h) + 2 ^ varCard (B.varsVec h) := by
      ring
    omega
  refine ⟨⟨ext1 ++ [gsum], hgs_eq, fun g hg => ?_⟩, hval2, by simp,
    ⟨gsum, hget_out, rfl, rfl, rfl, rfl⟩, hsz_le, hsev⟩
  rcases List.mem_append.mp hg with hg1 | hmem
  · exact hext1_k g hg1
  · simp only [List.mem_singleton] at hmem; subst hmem; exact hk h

/-- State invariant for incremental level-by-level `AC0SpecGate` map construction. -/
def LevelMapInv {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (k thresh maxD maxPD : Nat)
    (gs : List (AC0SpecGate F n)) (gmap : Fin B.numGates → Nat) : Prop :=
  SpecGatesValid gs ∧
  (∀ g ∈ gs, IsMultiKicVec k g.varsVec) ∧
  ∀ h : Fin B.numGates, varCard (B.varsVec h) ≤ thresh →
    gmap h < gs.length ∧
    ∃ c, gs[gmap h]? = some c ∧ c.depth ≤ maxD ∧ c.prodDepth ≤ maxPD ∧
      c.varsVec = B.varsVec h ∧ c.gate.isSum = true ∧
      specEvalAt gs (maxD + 1) (gmap h) = B.evalGate h

private theorem emitBoxLayer_aux {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k : Nat} (hk : B.IsMultiKic k) (t1 : Nat) :
    ∀ (hs : List (Fin B.numGates)) (gs : List (AC0SpecGate F n)) (gmap : Fin B.numGates → Nat),
      SpecGatesValid gs → (∀ g ∈ gs, IsMultiKicVec k g.varsVec) →
      (∀ h : Fin B.numGates, h ∉ hs → varCard (B.varsVec h) ≤ t1 →
        gmap h < gs.length ∧ ∃ c, gs[gmap h]? = some c ∧ c.depth ≤ 2 ∧ c.prodDepth ≤ 1 ∧
          c.varsVec = B.varsVec h ∧ c.gate.isSum = true ∧ specEvalAt gs 3 (gmap h) = B.evalGate h) →
      let res := hs.foldl (fun (st : List (AC0SpecGate F n) × (Fin B.numGates → Nat)) h =>
        if varCard (B.varsVec h) ≤ t1 then
          let (gs', out) := emitBoxGate B st.1 h
          (gs', fun x => if x = h then out else st.2 x)
        else st) (gs, gmap)
      SpecGatesValid res.1 ∧
      (∀ g ∈ res.1, IsMultiKicVec k g.varsVec) ∧
      specSize res.1 ≤ specSize gs + hs.length * ((2 * t1 + 3) * 2 ^ t1) ∧
      ∀ h : Fin B.numGates, varCard (B.varsVec h) ≤ t1 →
        res.2 h < res.1.length ∧ ∃ c, res.1[res.2 h]? = some c ∧ c.depth ≤ 2 ∧
          c.prodDepth ≤ 1 ∧ c.varsVec = B.varsVec h ∧ c.gate.isSum = true ∧
          specEvalAt res.1 3 (res.2 h) = B.evalGate h
  | [], gs, gmap, hval, hmk, hprev => by
      refine ⟨hval, hmk, by simp, fun h ht => hprev h (by simp) ht⟩
  | h :: tl, gs, gmap, hval, hmk, hprev => by
      dsimp only [List.foldl_cons]
      by_cases ht1 : varCard (B.varsVec h) ≤ t1
      · simp only [ht1, ↓reduceIte]
        have hbg := emitBoxGate_spec B hk gs hval h
        let gs1 := (emitBoxGate B gs h).1
        let out := (emitBoxGate B gs h).2
        change (∃ ext, gs1 = gs ++ ext ∧ ∀ g ∈ ext, IsMultiKicVec k g.varsVec) ∧
          SpecGatesValid gs1 ∧ out < gs1.length ∧
          (∃ g, gs1[out]? = some g ∧ g.depth = 2 ∧ g.prodDepth = 1 ∧
            g.varsVec = B.varsVec h ∧ g.gate.isSum = true) ∧
          specSize gs1 ≤ specSize gs + (2 * varCard (B.varsVec h) + 3) * 2 ^ varCard (B.varsVec h) ∧
          specEvalAt gs1 3 out = B.evalGate h at hbg
        rcases hbg with ⟨⟨ext, hext, hext_k⟩, hval1, hout1, ⟨c, hgc, hd, hpd, hvv, hsum⟩, hsz1, hev1⟩
        let gmap1 := fun x => if x = h then out else gmap x
        have hmk1 : ∀ g ∈ gs1, IsMultiKicVec k g.varsVec := by
          intro g hg; rw [hext] at hg
          rcases List.mem_append.mp hg with hg0 | hg1
          · exact hmk g hg0
          · exact hext_k g hg1
        have hprev1 : ∀ h' : Fin B.numGates, h' ∉ tl → varCard (B.varsVec h') ≤ t1 →
            gmap1 h' < gs1.length ∧ ∃ c', gs1[gmap1 h']? = some c' ∧ c'.depth ≤ 2 ∧
              c'.prodDepth ≤ 1 ∧ c'.varsVec = B.varsVec h' ∧ c'.gate.isSum = true ∧
              specEvalAt gs1 3 (gmap1 h') = B.evalGate h' := by
          intro h' hh' ht'
          by_cases heq : h' = h
          · subst heq; refine ⟨by simpa [gmap1] using hout1, c, by simpa [gmap1] using hgc,
              by omega, by omega, hvv, hsum, by simpa [gmap1] using hev1⟩
          · obtain ⟨hlt0, c0, hgc0, hd0, hpd0, hv0, hsum0, hev0⟩ :=
              hprev h' (by simp [heq, hh']) ht'
            have hext_get : gs1[gmap h']? = some c0 := by
              rw [hext, List.getElem?_append_left hlt0]; exact hgc0
            have hext_ev : specEvalAt gs1 3 (gmap h') = B.evalGate h' := by
              rw [hext, specEvalAt_append_prefix gs ext hval 3 (gmap h') c0 hgc0 (by omega), hev0]
            refine ⟨by rw [hext]; simp only [gmap1, heq, ↓reduceIte, List.length_append]; omega,
              c0, by simp only [gmap1, heq, ↓reduceIte]; exact hext_get, hd0, hpd0, hv0, hsum0,
              by simp only [gmap1, heq, ↓reduceIte]; exact hext_ev⟩
        have ih := emitBoxLayer_aux B hk t1 tl gs1 gmap1 hval1 hmk1 hprev1
        rcases ih with ⟨hval2, hmk2, hsz2, hmap2⟩
        have hpow_t : (2 * varCard (B.varsVec h) + 3) * 2 ^ varCard (B.varsVec h) ≤
            (2 * t1 + 3) * 2 ^ t1 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) ht1)
        have hmul : (tl.length + 1) * ((2 * t1 + 3) * 2 ^ t1) =
            (2 * t1 + 3) * 2 ^ t1 + tl.length * ((2 * t1 + 3) * 2 ^ t1) := by ring
        dsimp only [gs1, out, gmap1] at hval2 hmk2 hsz2 hmap2 hsz1
        exact ⟨hval2, hmk2, by simp only [List.length_cons, hmul]; omega, hmap2⟩
      · simp only [ht1, ↓reduceIte]
        have hprev1 : ∀ h' : Fin B.numGates, h' ∉ tl → varCard (B.varsVec h') ≤ t1 →
            gmap h' < gs.length ∧ ∃ c, gs[gmap h']? = some c ∧ c.depth ≤ 2 ∧
              c.prodDepth ≤ 1 ∧ c.varsVec = B.varsVec h' ∧ c.gate.isSum = true ∧
              specEvalAt gs 3 (gmap h') = B.evalGate h' := by
          intro h' hh' ht'
          have hne : h' ≠ h := fun heq => ht1 (heq ▸ ht')
          exact hprev h' (by simp [hne, hh']) ht'
        have ih := emitBoxLayer_aux B hk t1 tl gs gmap hval hmk hprev1
        have hmul : (tl.length + 1) * ((2 * t1 + 3) * 2 ^ t1) =
            tl.length * ((2 * t1 + 3) * 2 ^ t1) + (2 * t1 + 3) * 2 ^ t1 := by ring
        exact ⟨ih.1, ih.2.1, ih.2.2.1.trans (by
          simp only [List.length_cons, hmul]
          rw [← Nat.add_assoc]; exact Nat.le_add_right _ _), ih.2.2.2⟩

/-- Build the shared bottom `ΣΠ` layer (`depth ≤ 2`, `prodDepth ≤ 1`) for all `h` with
`|Var(h)| ≤ t1`. -/
noncomputable def emitBoxLayer {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t1 : Nat) : List (AC0SpecGate F n) × (Fin B.numGates → Nat) :=
  (List.finRange B.numGates).foldl (fun (st : List (AC0SpecGate F n) × (Fin B.numGates → Nat)) h =>
    if varCard (B.varsVec h) ≤ t1 then
      let (gs', out) := emitBoxGate B st.1 h
      (gs', fun x => if x = h then out else st.2 x)
    else st) ([], fun _ => 0)

private theorem emitBoxLayer_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k : Nat} (hk : B.IsMultiKic k) (t1 : Nat) :
    let res := emitBoxLayer B t1
    LevelMapInv B k t1 2 1 res.1 res.2 ∧
    specSize res.1 ≤ B.numGates * ((2 * t1 + 3) * 2 ^ t1) := by
  have h := emitBoxLayer_aux B hk t1 (List.finRange B.numGates) [] (fun _ => 0)
    (fun _ _ h0 => by simp at h0) (fun _ h0 => by simp at h0)
    (fun x hx _ => absurd (List.mem_finRange x) hx)
  refine ⟨⟨h.1, h.2.1, h.2.2.2⟩, ?_⟩
  simpa [emitBoxLayer, specSize, List.length_finRange] using h.2.2.1

/-- Emit references for a list of balanced factors `fs`, reusing `prevMap h` for `.inl h` and
emitting `.var j` (`depth = 0`, `prodDepth = 0`) for `.inr j`. -/
def emitFactorRefs {F : Type} {n numGates : Nat} (prevMap : Fin numGates → Nat)
    (gs : List (AC0SpecGate F n)) :
    List (Fin numGates ⊕ Fin n) → List (AC0SpecGate F n) × List Nat
  | [] => (gs, [])
  | .inl h :: tl =>
      let (gs', rest) := emitFactorRefs prevMap gs tl
      (gs', prevMap h :: rest)
  | .inr j :: tl =>
      let idx := gs.length
      let (gs', rest) := emitFactorRefs prevMap (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl
      (gs', idx :: rest)

/-- Emit `.prod` gates (`depth = maxD + 1`, `prodDepth = maxPD + 1`) for unrolled factor lists. -/
def emitUnrollTerms {F : Type} [One F] {n : Nat} (B : BalancedSumProdDAG F n)
    (prevMap : Fin B.numGates → Nat) (maxD maxPD : Nat)
    (gs : List (AC0SpecGate F n)) :
    List (F × List (Fin B.numGates ⊕ Fin n)) → List (AC0SpecGate F n) × List (F × Nat)
  | [] => (gs, [])
  | (c, fs) :: tl =>
      let (gs1, idxs) := emitFactorRefs prevMap gs fs
      let prodIdx := gs1.length
      let vv := fun i => (fs.map fun f => B.factorVar f i).sum
      let gs2 := gs1 ++ [⟨.prod c idxs, vv, maxD + 1, maxPD + 1⟩]
      let (gs3, rest) := emitUnrollTerms B prevMap maxD maxPD gs2 tl
      (gs3, (1, prodIdx) :: rest)

/-- Emit one unrolled `.sum` gate (`depth = maxD + 2`, `prodDepth = maxPD + 1`) for `g`. -/
noncomputable def emitUnrollGate {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (prevMap : Fin B.numGates → Nat)
    (t_prev maxD maxPD : Nat) (gs : List (AC0SpecGate F n)) (g : Fin B.numGates) :
    List (AC0SpecGate F n) × Nat :=
  let (gs1, ts) := emitUnrollTerms B prevMap maxD maxPD gs (unrollGateToThreshold B t_prev g)
  (gs1 ++ [⟨.sum ts, B.varsVec g, maxD + 2, maxPD + 1⟩], gs1.length)

private theorem emitFactorRefs_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k t_prev maxD maxPD : Nat} (hk : B.IsMultiKic k)
    (gs0 : List (AC0SpecGate F n)) (prevMap : Fin B.numGates → Nat)
    (hinv0 : LevelMapInv B k t_prev maxD maxPD gs0 prevMap)
    (bound : Fin n → Nat) (hb_k : IsMultiKicVec k bound) :
    ∀ (fs : List (Fin B.numGates ⊕ Fin n)) (gs : List (AC0SpecGate F n)),
      (∃ ext0, gs = gs0 ++ ext0) → SpecGatesValid gs →
      (∀ f ∈ fs, match f with | .inl h => varCard (B.varsVec h) ≤ t_prev | .inr _ => True) →
      varLe (fun i => (fs.map fun f => B.factorVar f i).sum) bound →
      let (gs', idxs) := emitFactorRefs prevMap gs fs
      (∃ ext, gs' = gs ++ ext ∧ ∀ g ∈ ext, IsMultiKicVec k g.varsVec) ∧
      SpecGatesValid gs' ∧
      specSize gs' ≤ specSize gs + fs.length ∧
      idxs.length = fs.length ∧
      (∀ u ∈ idxs, ∃ c, gs'[u]? = some c ∧ c.depth ≤ maxD ∧ c.prodDepth ≤ maxPD) ∧
      (∀ i, (idxs.map fun u => match gs'[u]? with | some c => c.varsVec i | none => 0).sum =
        (fs.map fun f => B.factorVar f i).sum) ∧
      (idxs.map (specEvalAt gs' (maxD + 1))).prod = (fs.map B.evalFactor).prod
  | [], gs, _, hval, _, _ => by
      refine ⟨⟨[], by simp, fun _ h => by simp at h⟩, hval, by simp, rfl,
        fun _ h => by simp at h, fun _ => rfl, by simp⟩
  | .inl h :: tl, gs, ⟨ext0, hext0⟩, hval, hfs_t, hle => by
      have hh_t : varCard (B.varsVec h) ≤ t_prev := hfs_t (.inl h) List.mem_cons_self
      have htl_t : ∀ f ∈ tl, match f with | .inl h => varCard (B.varsVec h) ≤ t_prev | .inr _ => True :=
        fun f hf => hfs_t f (List.mem_cons_of_mem _ hf)
      have hle_tl : varLe (fun i => (tl.map fun f => B.factorVar f i).sum) bound := fun i =>
        (Nat.le_add_left _ _).trans (by simpa [List.map_cons, List.sum_cons] using hle i)
      have ih := emitFactorRefs_spec B hk gs0 prevMap hinv0 bound hb_k tl gs ⟨ext0, hext0⟩ hval htl_t hle_tl
      rcases ih with ⟨⟨ext1, hext1, hext1_k⟩, hval', hsz', hlen', hidx', hvars', hev'⟩
      obtain ⟨hlt0, c0, hgc0, hd0, hpd0, hv0, _, hev0⟩ := hinv0.2.2 h hh_t
      let gs' := (emitFactorRefs prevMap gs tl).1
      have hget_h : gs'[prevMap h]? = some c0 := by
        dsimp only [gs']
        rw [hext1, hext0, List.append_assoc, List.getElem?_append_left hlt0]; exact hgc0
      have hev_h : specEvalAt gs' (maxD + 1) (prevMap h) = B.evalFactor (.inl h) := by
        change specEvalAt gs' (maxD + 1) (prevMap h) = B.evalGate h
        dsimp only [gs']
        rw [hext1, hext0, List.append_assoc,
          specEvalAt_append_prefix gs0 (ext0 ++ ext1) hinv0.1 (maxD + 1) (prevMap h) c0 hgc0 (by omega),
          hev0]
      dsimp only [emitFactorRefs]
      dsimp only [gs'] at hget_h hev_h
      refine ⟨⟨ext1, hext1, hext1_k⟩, hval', hsz'.trans (by simp), by simp [hlen'], ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact ⟨c0, hget_h, hd0, hpd0⟩
        · exact hidx' u htl
      · intro i
        simp only [List.map_cons, List.sum_cons, hget_h, hv0, hvars' i]
        rfl
      · simp only [List.map_cons, List.prod_cons, hev', hev_h]
  | .inr j :: tl, gs, ⟨ext0, hext0⟩, hval, hfs_t, hle => by
      let g0 : AC0SpecGate F n := ⟨.var j, varSingle j, 0, 0⟩
      have hg0_val : AC0SpecGate.validAt gs g0 := by simp [AC0SpecGate.validAt, g0]
      have hval1 : SpecGatesValid (gs ++ [g0]) := specGatesValid_snoc gs g0 hval hg0_val
      have htl_t : ∀ f ∈ tl, match f with | .inl h => varCard (B.varsVec h) ≤ t_prev | .inr _ => True :=
        fun f hf => hfs_t f (List.mem_cons_of_mem _ hf)
      have hle_tl : varLe (fun i => (tl.map fun f => B.factorVar f i).sum) bound := fun i =>
        (Nat.le_add_left _ _).trans (by simpa [List.map_cons, List.sum_cons] using hle i)
      have ih := emitFactorRefs_spec B hk gs0 prevMap hinv0 bound hb_k tl (gs ++ [g0])
        ⟨ext0 ++ [g0], by rw [hext0, List.append_assoc]⟩ hval1 htl_t hle_tl
      rcases ih with ⟨⟨ext1, hext1, hext1_k⟩, hval', hsz', hlen', hidx', hvars', hev'⟩
      dsimp only [emitFactorRefs]
      dsimp only [g0] at hext1 hval' hsz' hlen' hidx' hvars' hev'
      have hgs_eq : (emitFactorRefs prevMap (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl).1 =
          gs ++ (g0 :: ext1) := by
        rw [hext1]; simp [g0, List.append_assoc]
      have hget_j : (emitFactorRefs prevMap (gs ++ [⟨.var j, varSingle j, 0, 0⟩]) tl).1[gs.length]? =
          some g0 := by
        rw [hgs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      refine ⟨⟨g0 :: ext1, hgs_eq, fun g hg => ?_⟩, hval', ?_, by simp [hlen'], ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | htl
        · intro i
          have h1 := hle i
          simp only [List.map_cons, List.sum_cons, BalancedSumProdDAG.factorVar, factorVarVec] at h1
          exact (Nat.le_add_right _ _).trans (h1.trans (hb_k i))
        · exact hext1_k g htl
      · have hsz1 := hsz'
        rw [specSize_append, show specSize [g0] = 1 by simp [specSize, g0, SpecGateKind.fanIn]] at hsz1
        simp only [List.length_cons]; omega
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact ⟨g0, hget_j, Nat.zero_le _, Nat.zero_le _⟩
        · exact hidx' u htl
      · intro i
        simp only [List.map_cons, List.sum_cons, hget_j, hvars' i]
        rfl
      · simp only [List.map_cons, List.prod_cons, hev']
        congr 1
        simp only [specEvalAt, hget_j, g0, BalancedSumProdDAG.evalFactor]

private theorem emitUnrollTerms_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k t_prev maxD maxPD maxFan : Nat} (hk : B.IsMultiKic k)
    (gs0 : List (AC0SpecGate F n)) (prevMap : Fin B.numGates → Nat)
    (hinv0 : LevelMapInv B k t_prev maxD maxPD gs0 prevMap)
    (bound : Fin n → Nat) (hb_k : IsMultiKicVec k bound) :
    ∀ (terms : List (F × List (Fin B.numGates ⊕ Fin n))) (gs : List (AC0SpecGate F n)),
      (∃ ext0, gs = gs0 ++ ext0) → SpecGatesValid gs →
      (∀ t ∈ terms, t.2.length ≤ maxFan ∧
        (∀ f ∈ t.2, match f with | .inl h => varCard (B.varsVec h) ≤ t_prev | .inr _ => True) ∧
        varLe (fun i => (t.2.map fun f => B.factorVar f i).sum) bound) →
      let (gs', ts) := emitUnrollTerms B prevMap maxD maxPD gs terms
      (∃ ext, gs' = gs ++ ext ∧ ∀ g ∈ ext, IsMultiKicVec k g.varsVec) ∧
      SpecGatesValid gs' ∧
      specSize gs' ≤ specSize gs + terms.length * (2 * maxFan + 1) ∧
      ts.length = terms.length ∧
      (∀ p ∈ ts, ∃ c, gs'[p.2]? = some c ∧ c.depth = maxD + 1 ∧ c.prodDepth = maxPD + 1 ∧
        varLe c.varsVec bound ∧ c.gate.isSum = false) ∧
      (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs' (maxD + 2) p.2).sum =
        (terms.map fun t => MvPolynomial.C t.1 * (t.2.map B.evalFactor).prod).sum
  | [], gs, _, hval, _ => by
      refine ⟨⟨[], by simp, fun _ h => by simp at h⟩, hval, by simp, rfl,
        fun _ h => by simp at h, by simp⟩
  | (c, fs) :: tl, gs, ⟨ext0, hext0⟩, hval, hterms => by
      have hfirst := hterms (c, fs) List.mem_cons_self
      have hfr := emitFactorRefs_spec B hk gs0 prevMap hinv0 bound hb_k fs gs ⟨ext0, hext0⟩ hval
        hfirst.2.1 hfirst.2.2
      rcases hfr with ⟨⟨ext1, hext1, hext1_k⟩, hval1, hsz1, hlen1, hidx1, hvars1, hev1⟩
      let gs1 := (emitFactorRefs prevMap gs fs).1
      let idxs := (emitFactorRefs prevMap gs fs).2
      let vv := fun i => (fs.map fun f => B.factorVar f i).sum
      let gp : AC0SpecGate F n := ⟨.prod c idxs, vv, maxD + 1, maxPD + 1⟩
      have hgp_val : AC0SpecGate.validAt gs1 gp := by
        refine ⟨by simp [gp], fun u hu => ?_, fun i => ?_⟩
        · obtain ⟨ch, hch, hd, hpd⟩ := hidx1 u hu
          exact ⟨ch, hch, by simp [gp]; omega, by simp [gp]; omega⟩
        · dsimp only [gs1, idxs, vv, gp]
          rw [hvars1 i]
      have hval2 : SpecGatesValid (gs1 ++ [gp]) := specGatesValid_snoc gs1 gp hval1 hgp_val
      have ih := emitUnrollTerms_spec B hk gs0 prevMap hinv0 bound hb_k tl (gs1 ++ [gp])
        ⟨ext0 ++ ext1 ++ [gp], by dsimp only [gs1]; rw [hext1, hext0]; simp [List.append_assoc]⟩ hval2
        (fun t ht => hterms t (List.mem_cons_of_mem _ ht))
      rcases ih with ⟨⟨ext2, hext2, hext2_k⟩, hval3, hsz3, hlen3, hts3, hev3⟩
      dsimp only [emitUnrollTerms]
      dsimp only [gs1, idxs, vv, gp] at hext2 hval2 hval3 hsz3 hlen3 hts3 hev3
      let gs3 := (emitUnrollTerms B prevMap maxD maxPD ((emitFactorRefs prevMap gs fs).1 ++
        [⟨.prod c (emitFactorRefs prevMap gs fs).2,
          fun i => (fs.map fun f => B.factorVar f i).sum, maxD + 1, maxPD + 1⟩]) tl).1
      have hgs3_eq : gs3 = gs ++ (ext1 ++ [gp] ++ ext2) := by
        dsimp only [gs3]; rw [hext2, hext1]; dsimp only [gp, idxs, vv]; simp [List.append_assoc]
      have hget_gp : gs3[gs1.length]? = some gp := by
        have hpref : gs1.length < (gs1 ++ [gp]).length := by simp
        dsimp only [gs3]
        rw [hext2]
        let gs1pe := gs1 ++ [gp] ++ ext2
        change gs1pe[gs1.length]? = some gp
        dsimp only [gs1pe]
        rw [List.getElem?_append_left hpref,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hspec_gp : specEvalAt (gs1 ++ [gp]) (maxD + 2) gs1.length =
          MvPolynomial.C c * (fs.map B.evalFactor).prod := by
        let gs1p := gs1 ++ [gp]
        have hgp_at : gs1p[gs1.length]? = some gp := by
          simp only [gs1p]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hmap_eq : (idxs.map (specEvalAt gs1p (maxD + 1))) =
            (idxs.map (specEvalAt gs1 (maxD + 1))) := by
          refine List.map_congr_left fun u hu => ?_
          obtain ⟨ch, hch, hd, _⟩ := hidx1 u hu
          exact specEvalAt_append_prefix gs1 [gp] hval1 (maxD + 1) u ch hch (by omega)
        change specEvalAt gs1p (maxD + 2) gs1.length = _
        rw [specEvalAt_prod gs1p (maxD + 1) gs1.length gp c idxs hgp_at rfl, hmap_eq]
        dsimp only [gs1, idxs]; rw [hev1]
      have hspec_ext : specEvalAt gs3 (maxD + 2) gs1.length =
          specEvalAt (gs1 ++ [gp]) (maxD + 2) gs1.length := by
        let gs1p := gs1 ++ [gp]
        have hgp_at : gs1p[gs1.length]? = some gp := by
          simp only [gs1p]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        dsimp only [gs3]
        rw [hext2]
        exact specEvalAt_append_prefix gs1p ext2 hval2 (maxD + 2) gs1.length gp hgp_at (by simp [gp])
      refine ⟨⟨ext1 ++ [gp] ++ ext2, hgs3_eq, fun g hg => ?_⟩, hval3, ?_, by simp [hlen3], ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg1 | rfl) | hg2
        · exact hext1_k g hg1
        · exact fun i => (hfirst.2.2 i).trans (hb_k i)
        · exact hext2_k g hg2
      · have hgp_sz : specSize [gp] = 1 + fs.length := by
          simp [specSize, gp, SpecGateKind.fanIn, idxs, hlen1]
        have hfl : fs.length ≤ maxFan := hfirst.1
        have hsz1' : specSize gs1 ≤ specSize gs + fs.length := hsz1
        have hstep : specSize (gs1 ++ [gp]) ≤ specSize gs + (2 * maxFan + 1) := by
          rw [specSize_append, hgp_sz]; omega
        have hstep' : specSize ((emitFactorRefs prevMap gs fs).1 ++
            [⟨.prod c (emitFactorRefs prevMap gs fs).2,
              fun i => (fs.map fun f => B.factorVar f i).sum, maxD + 1, maxPD + 1⟩]) ≤
            specSize gs + (2 * maxFan + 1) := hstep
        have hmul : (tl.length + 1) * (2 * maxFan + 1) =
            (2 * maxFan + 1) + tl.length * (2 * maxFan + 1) := by ring
        simp only [List.length_cons, hmul]
        change specSize gs3 ≤ _
        dsimp only [gs3]
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨gp, hget_gp, rfl, rfl, hfirst.2.2, rfl⟩
        · exact hts3 p htl
      · have hgp_ev : specEvalAt gs3 (maxD + 2) gs1.length =
            MvPolynomial.C c * (fs.map B.evalFactor).prod := hspec_ext.trans hspec_gp
        dsimp only [gs3, gs1] at hgp_ev
        simp only [List.map_cons, List.sum_cons, map_one, one_mul, hev3, hgp_ev]

private theorem emitUnrollGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k t_prev t_curr q maxD maxPD : Nat}
    (hk : B.IsMultiKic k) (ht : 1 ≤ t_prev) (hq : t_curr ≤ q * t_prev)
    (gs0 : List (AC0SpecGate F n)) (prevMap : Fin B.numGates → Nat)
    (hinv0 : LevelMapInv B k t_prev maxD maxPD gs0 prevMap)
    (gs : List (AC0SpecGate F n)) (hext0 : ∃ ext0, gs = gs0 ++ ext0)
    (hval : SpecGatesValid gs) (g : Fin B.numGates) (hg_le : varCard (B.varsVec g) ≤ t_curr) :
    let (gs', out) := emitUnrollGate B prevMap t_prev maxD maxPD gs g
    (∃ ext, gs' = gs ++ ext ∧ ∀ a ∈ ext, IsMultiKicVec k a.varsVec) ∧
    SpecGatesValid gs' ∧
    out < gs'.length ∧
    (∃ c, gs'[out]? = some c ∧ c.depth = maxD + 2 ∧ c.prodDepth = maxPD + 1 ∧
      c.varsVec = B.varsVec g ∧ c.gate.isSum = true) ∧
    specSize gs' ≤ specSize gs + (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) ∧
    specEvalAt gs' (maxD + 3) out = B.evalGate g := by
  have hvg_q : varCard (B.varsVec g) ≤ q * t_prev := hg_le.trans hq
  have hunr := unrollGateToThreshold_spec B ht hvg_q
  have hdiv20 : 20 * (q * t_prev) / t_prev = 20 * q := by
    rw [show 20 * (q * t_prev) = (20 * q) * t_prev by ring]
    exact Nat.mul_div_cancel (20 * q) ht
  have hdiv80 : 80 * (q * t_prev) / t_prev = 80 * q := by
    rw [show 80 * (q * t_prev) = (80 * q) * t_prev by ring]
    exact Nat.mul_div_cancel (80 * q) ht
  rw [hdiv20, hdiv80] at hunr
  have hres := emitUnrollTerms_spec B hk gs0 prevMap hinv0 (B.varsVec g) (hk g)
    (unrollGateToThreshold B t_prev g) gs hext0 hval hunr.2.1
  rcases hres with ⟨⟨ext1, hext1, hext1_k⟩, hval1, hsz1, hlen1, hts1, hev1⟩
  let gs1 := (emitUnrollTerms B prevMap maxD maxPD gs (unrollGateToThreshold B t_prev g)).1
  let ts := (emitUnrollTerms B prevMap maxD maxPD gs (unrollGateToThreshold B t_prev g)).2
  let gsum : AC0SpecGate F n := ⟨.sum ts, B.varsVec g, maxD + 2, maxPD + 1⟩
  have hgsum_val : AC0SpecGate.validAt gs1 gsum := by
    intro p hp
    obtain ⟨c, hgc, hd, hpd, hv, hns⟩ := hts1 p hp
    exact ⟨c, hgc, by dsimp only [gsum]; omega, by dsimp only [gsum]; omega, hv, hns⟩
  have hval2 : SpecGatesValid (gs1 ++ [gsum]) := specGatesValid_snoc gs1 gsum hval1 hgsum_val
  have hgs_eq : gs1 ++ [gsum] = gs ++ (ext1 ++ [gsum]) := by
    dsimp only [gs1]; rw [hext1, List.append_assoc]
  let gs_out := gs1 ++ [gsum]
  have hget_out : gs_out[gs1.length]? = some gsum := by
    simp only [gs_out]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hsev : specEvalAt gs_out (maxD + 3) gs1.length = B.evalGate g := by
    have hmap_eq : (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs_out (maxD + 2) p.2) =
        (ts.map fun p => MvPolynomial.C p.1 * specEvalAt gs1 (maxD + 2) p.2) := by
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨c, hgc, hd, _⟩ := hts1 p hp
      congr 1
      exact specEvalAt_append_prefix gs1 [gsum] hval1 (maxD + 2) p.2 c hgc (by omega)
    rw [specEvalAt_sum gs_out (maxD + 2) gs1.length gsum ts hget_out rfl, hmap_eq, hev1, hunr.2.2]
  have hsz_le : specSize (gs1 ++ [gsum]) ≤
      specSize gs + (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) := by
    rw [specSize_append, show specSize [gsum] = 1 + ts.length by simp [specSize, gsum, SpecGateKind.fanIn]]
    dsimp only [gs1, ts] at hsz1 hlen1 ⊢
    have hts_le : (emitUnrollTerms B prevMap maxD maxPD gs
        (unrollGateToThreshold B t_prev g)).2.length ≤ (max 1 B.sumFaninBound) ^ (20 * q) := by
      rw [hlen1]; exact hunr.1
    have hpow_pos : 1 ≤ (max 1 B.sumFaninBound) ^ (20 * q) := Nat.one_le_pow _ _ (by omega)
    have hmul_unr : (unrollGateToThreshold B t_prev g).length * (2 * (1 + 80 * q) + 1) ≤
        (max 1 B.sumFaninBound) ^ (20 * q) * (3 + 160 * q) :=
      Nat.mul_le_mul hunr.1 (by omega)
    have hring : (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) =
        (max 1 B.sumFaninBound) ^ (20 * q) * (3 + 160 * q) +
          (max 1 B.sumFaninBound) ^ (20 * q) + (max 1 B.sumFaninBound) ^ (20 * q) := by
      ring
    omega
  refine ⟨⟨ext1 ++ [gsum], hgs_eq, fun a ha => ?_⟩, hval2, by simp,
    ⟨gsum, hget_out, rfl, rfl, rfl, rfl⟩, hsz_le, hsev⟩
  rcases List.mem_append.mp ha with ha1 | hmem
  · exact hext1_k a ha1
  · simp only [List.mem_singleton] at hmem; subst hmem; exact hk g

private def bMaxVar {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) : Nat :=
  (List.finRange B.numGates).foldr
    (fun g m => max m ((List.finRange n).foldr (fun i a => max a (B.varsVec g i)) 0)) 0

private theorem bMaxVar_isMultiKic {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    B.IsMultiKic (bMaxVar B) := by
  intro g i
  have hmax_row : ∀ (xs : List (Fin n)) (a : Fin n → Nat) (j : Fin n),
      j ∈ xs → a j ≤ xs.foldr (fun x acc => max acc (a x)) 0 := by
    intro xs a j hj
    induction xs with
    | nil => simp at hj
    | cons x tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hj with rfl | htl
        · exact le_max_right _ _
        · exact (ih htl).trans (le_max_left _ _)
  have hmax_col : ∀ (gs : List (Fin B.numGates)) (f : Fin B.numGates → Nat) (u : Fin B.numGates),
      u ∈ gs → f u ≤ gs.foldr (fun g' acc => max acc (f g')) 0 := by
    intro gs f u hu
    induction gs with
    | nil => simp at hu
    | cons x tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hu with rfl | htl
        · exact le_max_right _ _
        · exact (ih htl).trans (le_max_left _ _)
  let rowMax (g' : Fin B.numGates) : Nat :=
    (List.finRange n).foldr (fun i a => max a (B.varsVec g' i)) 0
  have h1 : B.varsVec g i ≤ rowMax g := hmax_row (List.finRange n) (B.varsVec g) i (List.mem_finRange i)
  exact h1.trans (hmax_col (List.finRange B.numGates) rowMax g (List.mem_finRange g))

private theorem kos19Lemma61AC0_valid {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {t : Nat} (ht : 1 ≤ t) :
    let layer1 := emitBoxLayer B t
    let layer2 := emitUnrollGate B layer1.2 t 2 1 layer1.1 B.output
    SpecGatesValid layer2.1 ∧ layer2.2 < layer2.1.length := by
  have hL1 := (emitBoxLayer_spec B (bMaxVar_isMultiKic B) t).1
  let V := varCard (B.varsVec B.output)
  let q := V + 1
  have hq : V ≤ q * t := by
    have hmul : 1 * V ≤ t * V := Nat.mul_le_mul_right V ht
    have hadd : V ≤ q * t := by
      calc V ≤ t * V := by simpa using hmul
        _ ≤ t * q := Nat.mul_le_mul_left t (by omega)
        _ = q * t := Nat.mul_comm t q
    exact hadd
  have hL2 := emitUnrollGate_spec B (bMaxVar_isMultiKic B) ht hq
    (emitBoxLayer B t).1 (emitBoxLayer B t).2 hL1 (emitBoxLayer B t).1 ⟨[], by simp⟩ hL1.1 B.output
    (le_refl V)
  exact ⟨hL2.2.1, hL2.2.2.1⟩

/-- **Single-Step Depth-4 `MultiKicAC0Circuit` Compiler (`kos19Lemma61AC0`, `Lemma 6.1`):**
compiles `B : BalancedSumProdDAG F n` at leaf threshold `t ≥ 1` into an alternating `MultiKicAC0Circuit`
of product-depth `≤ 2` computing `B.toMvPoly` (`[KOS19-E3, E7]`). -/
noncomputable def kos19Lemma61AC0 {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t : Nat) (ht : 1 ≤ t) : MultiKicAC0Circuit F n :=
  let layer1 := emitBoxLayer B t
  let layer2 := emitUnrollGate B layer1.2 t 2 1 layer1.1 B.output
  let h := kos19Lemma61AC0_valid B ht
  specToMultiKicAC0 layer2.1 layer2.2 h.1 h.2

/-- **Specification of `kos19Lemma61AC0` (`Lemma 6.1`, `[KOS19-E3, E7]`):**
for `1 ≤ t`, `t ≤ V`, and `|Var(B.output)| ≤ V`, `kos19Lemma61AC0 B t ht` has product depth `≤ 2`,
computes `B.toMvPoly`, preserves multi-`k`-icity, and has size
`≤ B.numGates * ((2 * t + 3) * 2 ^ t) + (5 + 160 * ((V + t - 1) / t)) * S ^ (20 * ((V + t - 1) / t))`. -/
theorem kos19Lemma61AC0_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {t V : Nat} (ht : 1 ≤ t)
    (hV : varCard (B.varsVec B.output) ≤ V) :
    let C' := kos19Lemma61AC0 B t ht
    let q := (V + t - 1) / t
    let S := max 1 B.sumFaninBound
    C'.prodDepth C'.output ≤ 2 ∧
    C'.eval = B.toMvPoly ∧
    (∀ k : Nat, B.IsMultiKic k → C'.IsMultiKic k) ∧
    C'.size ≤ B.numGates * ((2 * t + 3) * 2 ^ t) + (5 + 160 * q) * S ^ (20 * q) := by
  let q := (V + t - 1) / t
  have hVq : V ≤ q * t := by
    by_cases hV0 : V = 0
    · subst hV0; exact Nat.zero_le _
    · have hlt : V + t - 1 < q * t + t := Nat.lt_div_mul_add (by omega : 0 < t)
      omega
  have hL1 := emitBoxLayer_spec B (bMaxVar_isMultiKic B) t
  have hL2 := emitUnrollGate_spec B (bMaxVar_isMultiKic B) ht hVq
    (emitBoxLayer B t).1 (emitBoxLayer B t).2 hL1.1 (emitBoxLayer B t).1 ⟨[], by simp⟩ hL1.1.1
    B.output hV
  let layer2 := emitUnrollGate B (emitBoxLayer B t).2 t 2 1 (emitBoxLayer B t).1 B.output
  have hvalid := kos19Lemma61AC0_valid B ht
  have hsp := specToMultiKicAC0_spec layer2.1 layer2.2 hvalid.1 hvalid.2
  rcases hL2 with ⟨⟨ext, hext, _⟩, hval2, hout2, ⟨cout, hcout, hdc, hpdc, _, _⟩, hsz2, hev2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hget : layer2.1[layer2.2] = cout :=
      Option.some.inj ((List.getElem?_eq_getElem hvalid.2).symm.trans hcout)
    dsimp only [layer2] at hget hsp
    rw [show (kos19Lemma61AC0 B t ht).prodDepth (kos19Lemma61AC0 B t ht).output =
        (emitUnrollGate B (emitBoxLayer B t).2 t 2 1 (emitBoxLayer B t).1 B.output).1[
          (emitUnrollGate B (emitBoxLayer B t).2 t 2 1 (emitBoxLayer B t).1 B.output).2].prodDepth
        from hsp.2.1,
      hget, hpdc]
  · change (specToMultiKicAC0 layer2.1 layer2.2 hvalid.1 hvalid.2).eval = B.toMvPoly
    unfold MultiKicAC0Circuit.eval BalancedSumProdDAG.toMvPoly
    have hget : layer2.1[layer2.2] = cout :=
      Option.some.inj ((List.getElem?_eq_getElem hvalid.2).symm.trans hcout)
    have heval := hsp.2.2.2 5 layer2.2 hvalid.2 (by erw [hget, hdc]; omega)
    rw [show (specToMultiKicAC0 layer2.1 layer2.2 hvalid.1 hvalid.2).output =
        ⟨layer2.2, hvalid.2⟩ from rfl]
    dsimp only [layer2] at heval ⊢
    rw [heval]
    exact hev2
  · intro k hk
    have hL1k := emitBoxLayer_spec B hk t
    have hL2k := emitUnrollGate_spec B hk ht hVq
      (emitBoxLayer B t).1 (emitBoxLayer B t).2 hL1k.1 (emitBoxLayer B t).1 ⟨[], by simp⟩
      hL1k.1.1 B.output hV
    rcases hL2k.1 with ⟨extk, hextk, hextk_k⟩
    refine hsp.2.2.1 k fun g hg => ?_
    change g ∈ layer2.1 at hg
    dsimp only [layer2, emitUnrollGate] at hg
    rw [hextk] at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact hL1k.1.2.1 g hg1
    · exact hextk_k g hg2
  · rw [show (kos19Lemma61AC0 B t ht).size = specSize layer2.1 from hsp.1]
    exact hsz2.trans (Nat.add_le_add_right hL1.2 _)

/-- Unroll all gates `g` with `|Var(g)| ≤ t_curr` from a shared `t_prev`-layer map. -/
noncomputable def emitUnrollLayer {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (t_prev t_curr maxD maxPD : Nat)
    (st : List (AC0SpecGate F n) × (Fin B.numGates → Nat)) :
    List (AC0SpecGate F n) × (Fin B.numGates → Nat) :=
  let prevMap := st.2
  (List.finRange B.numGates).foldl (fun (cur : List (AC0SpecGate F n) × (Fin B.numGates → Nat)) g =>
    if varCard (B.varsVec g) ≤ t_curr then
      let (gs', out) := emitUnrollGate B prevMap t_prev maxD maxPD cur.1 g
      (gs', fun x => if x = g then out else cur.2 x)
    else cur) (st.1, fun _ => 0)

private theorem emitUnrollLayer_aux {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k t_prev t_curr q maxD maxPD : Nat}
    (hk : B.IsMultiKic k) (ht : 1 ≤ t_prev) (hq : t_curr ≤ q * t_prev)
    (gs0 : List (AC0SpecGate F n)) (prevMap : Fin B.numGates → Nat)
    (hinv0 : LevelMapInv B k t_prev maxD maxPD gs0 prevMap) :
    ∀ (hs : List (Fin B.numGates)) (gs : List (AC0SpecGate F n)) (gmap : Fin B.numGates → Nat),
      (∃ ext0, gs = gs0 ++ ext0) → SpecGatesValid gs → (∀ g ∈ gs, IsMultiKicVec k g.varsVec) →
      (∀ h : Fin B.numGates, h ∉ hs → varCard (B.varsVec h) ≤ t_curr →
        gmap h < gs.length ∧ ∃ c, gs[gmap h]? = some c ∧ c.depth ≤ maxD + 2 ∧
          c.prodDepth ≤ maxPD + 1 ∧ c.varsVec = B.varsVec h ∧ c.gate.isSum = true ∧
          specEvalAt gs (maxD + 3) (gmap h) = B.evalGate h) →
      let res := hs.foldl (fun (cur : List (AC0SpecGate F n) × (Fin B.numGates → Nat)) g =>
        if varCard (B.varsVec g) ≤ t_curr then
          let (gs', out) := emitUnrollGate B prevMap t_prev maxD maxPD cur.1 g
          (gs', fun x => if x = g then out else cur.2 x)
        else cur) (gs, gmap)
      (∃ ext, res.1 = gs ++ ext ∧ ∀ a ∈ ext, IsMultiKicVec k a.varsVec) ∧
      SpecGatesValid res.1 ∧
      (∀ a ∈ res.1, IsMultiKicVec k a.varsVec) ∧
      specSize res.1 ≤ specSize gs +
        hs.length * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) ∧
      ∀ h : Fin B.numGates, varCard (B.varsVec h) ≤ t_curr →
        res.2 h < res.1.length ∧ ∃ c, res.1[res.2 h]? = some c ∧ c.depth ≤ maxD + 2 ∧
          c.prodDepth ≤ maxPD + 1 ∧ c.varsVec = B.varsVec h ∧ c.gate.isSum = true ∧
          specEvalAt res.1 (maxD + 3) (res.2 h) = B.evalGate h
  | [], gs, gmap, _, hval, hmk, hprev => by
      refine ⟨⟨[], by simp, fun _ h => nomatch h⟩, hval, hmk, by simp, fun h ht => hprev h (by simp) ht⟩
  | g :: tl, gs, gmap, ⟨ext0, hext0⟩, hval, hmk, hprev => by
      dsimp only [List.foldl_cons]
      by_cases hgt : varCard (B.varsVec g) ≤ t_curr
      · simp only [hgt, ↓reduceIte]
        have hug := emitUnrollGate_spec B hk ht hq gs0 prevMap hinv0 gs ⟨ext0, hext0⟩ hval g hgt
        let gs1 := (emitUnrollGate B prevMap t_prev maxD maxPD gs g).1
        let out := (emitUnrollGate B prevMap t_prev maxD maxPD gs g).2
        change (∃ ext, gs1 = gs ++ ext ∧ ∀ a ∈ ext, IsMultiKicVec k a.varsVec) ∧
          SpecGatesValid gs1 ∧ out < gs1.length ∧
          (∃ c, gs1[out]? = some c ∧ c.depth = maxD + 2 ∧ c.prodDepth = maxPD + 1 ∧
            c.varsVec = B.varsVec g ∧ c.gate.isSum = true) ∧
          specSize gs1 ≤ specSize gs + (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) ∧
          specEvalAt gs1 (maxD + 3) out = B.evalGate g at hug
        rcases hug with ⟨⟨ext1, hext1, hext1_k⟩, hval1, hout1, ⟨c, hgc, hd, hpd, hvv, hsum⟩, hsz1, hev1⟩
        let gmap1 := fun x => if x = g then out else gmap x
        have hmk1 : ∀ a ∈ gs1, IsMultiKicVec k a.varsVec := by
          intro a ha; rw [hext1] at ha
          rcases List.mem_append.mp ha with ha0 | ha1
          · exact hmk a ha0
          · exact hext1_k a ha1
        have hprev1 : ∀ h' : Fin B.numGates, h' ∉ tl → varCard (B.varsVec h') ≤ t_curr →
            gmap1 h' < gs1.length ∧ ∃ c', gs1[gmap1 h']? = some c' ∧ c'.depth ≤ maxD + 2 ∧
              c'.prodDepth ≤ maxPD + 1 ∧ c'.varsVec = B.varsVec h' ∧ c'.gate.isSum = true ∧
              specEvalAt gs1 (maxD + 3) (gmap1 h') = B.evalGate h' := by
          intro h' hh' ht'
          by_cases heq : h' = g
          · subst heq; refine ⟨by simpa [gmap1] using hout1, c, by simpa [gmap1] using hgc,
              by omega, by omega, hvv, hsum, by simpa [gmap1] using hev1⟩
          · obtain ⟨hlt0, c0, hgc0, hd0, hpd0, hv0, hsum0, hev0⟩ :=
              hprev h' (by simp [heq, hh']) ht'
            have hext_get : gs1[gmap h']? = some c0 := by
              rw [hext1, List.getElem?_append_left hlt0]; exact hgc0
            have hext_ev : specEvalAt gs1 (maxD + 3) (gmap h') = B.evalGate h' := by
              rw [hext1, specEvalAt_append_prefix gs ext1 hval (maxD + 3) (gmap h') c0 hgc0 (by omega),
                hev0]
            refine ⟨by rw [hext1]; simp only [gmap1, heq, ↓reduceIte, List.length_append]; omega,
              c0, by simp only [gmap1, heq, ↓reduceIte]; exact hext_get, hd0, hpd0, hv0, hsum0,
              by simp only [gmap1, heq, ↓reduceIte]; exact hext_ev⟩
        have ih := emitUnrollLayer_aux B hk ht hq gs0 prevMap hinv0 tl gs1 gmap1
          ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩ hval1 hmk1 hprev1
        rcases ih with ⟨⟨ext2, hext2, hext2_k⟩, hval2, hmk2, hsz2, hmap2⟩
        have hmul : (tl.length + 1) * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) =
            (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) +
              tl.length * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) := by ring
        dsimp only [gs1, out, gmap1] at hval2 hmk2 hsz2 hmap2 hsz1
        refine ⟨⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc], fun a ha => ?_⟩,
          hval2, hmk2, by simp only [List.length_cons, hmul]; omega, hmap2⟩
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hext1_k a ha1
        · exact hext2_k a ha2
      · simp only [hgt, ↓reduceIte]
        have hprev1 : ∀ h' : Fin B.numGates, h' ∉ tl → varCard (B.varsVec h') ≤ t_curr →
            gmap h' < gs.length ∧ ∃ c, gs[gmap h']? = some c ∧ c.depth ≤ maxD + 2 ∧
              c.prodDepth ≤ maxPD + 1 ∧ c.varsVec = B.varsVec h' ∧ c.gate.isSum = true ∧
              specEvalAt gs (maxD + 3) (gmap h') = B.evalGate h' := by
          intro h' hh' ht'
          have hne : h' ≠ g := fun heq => hgt (heq ▸ ht')
          exact hprev h' (by simp [hne, hh']) ht'
        have ih := emitUnrollLayer_aux B hk ht hq gs0 prevMap hinv0 tl gs gmap ⟨ext0, hext0⟩
          hval hmk hprev1
        have hmul : (tl.length + 1) * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) =
            tl.length * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) +
              (5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q) := by ring
        exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans (by
          simp only [List.length_cons, hmul]
          rw [← Nat.add_assoc]; exact Nat.le_add_right _ _), ih.2.2.2.2⟩

private theorem emitUnrollLayer_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k t_prev t_curr q maxD maxPD : Nat}
    (hk : B.IsMultiKic k) (ht : 1 ≤ t_prev) (hq : t_curr ≤ q * t_prev)
    (st : List (AC0SpecGate F n) × (Fin B.numGates → Nat))
    (hinv : LevelMapInv B k t_prev maxD maxPD st.1 st.2) :
    let st' := emitUnrollLayer B t_prev t_curr maxD maxPD st
    LevelMapInv B k t_curr (maxD + 2) (maxPD + 1) st'.1 st'.2 ∧
    specSize st'.1 ≤ specSize st.1 +
      B.numGates * ((5 + 160 * q) * (max 1 B.sumFaninBound) ^ (20 * q)) := by
  have h := emitUnrollLayer_aux B hk ht hq st.1 st.2 hinv (List.finRange B.numGates)
    st.1 (fun _ => 0) ⟨[], by simp⟩ hinv.1 hinv.2.1
    (fun x hx _ => absurd (List.mem_finRange x) hx)
  refine ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, ?_⟩
  simpa [emitUnrollLayer, List.length_finRange] using h.2.2.2.1

/-- Ceiling integer division `⌈a / b⌉` (`(a + b - 1) / b`). -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Integer ceiling `Δ`-th root `⌈q^{1/Δ}⌉` (least `r ≥ 1` with `q ≤ r ^ Δ`). -/
def ceilRoot (Δ q : Nat) : Nat :=
  ((List.range (q + 2)).find? fun x => decide (1 ≤ x ∧ q ≤ x ^ Δ)).getD 1

private theorem mul_ceilDiv_ge {a b : Nat} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hlt : a + b - 1 < b * ceilDiv a b + b := by
      simpa [ceilDiv, Nat.mul_comm] using Nat.lt_div_mul_add (by omega : 0 < b)
    omega

private theorem ceilRoot_spec {Δ q : Nat} (hΔ : 1 ≤ Δ) :
    1 ≤ ceilRoot Δ q ∧ q ≤ (ceilRoot Δ q) ^ Δ := by
  have hpow : q ≤ (q + 1) ^ Δ := by
    calc q ≤ q + 1 := Nat.le_succ q
      _ = (q + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (q + 1) ^ Δ := Nat.pow_le_pow_right (by omega) hΔ
  cases hx : ((List.range (q + 2)).find? fun x => decide (1 ≤ x ∧ q ≤ x ^ Δ)) with
  | none =>
      exfalso
      have hne : ((List.range (q + 2)).find? fun x => decide (1 ≤ x ∧ q ≤ x ^ Δ)).isSome = true :=
        List.find?_isSome.mpr ⟨q + 1, List.mem_range.mpr (by omega), by simp [hpow]⟩
      rw [hx] at hne
      cases hne
  | some x =>
      have hp := List.find?_some hx
      simp only [decide_eq_true_eq] at hp
      rw [ceilRoot, hx]
      exact hp

private theorem ceilRoot_le_of_pow {Δ q z : Nat} (hΔ : 1 ≤ Δ) (hz1 : 1 ≤ z) (hqz : q ≤ z ^ Δ) :
    ceilRoot Δ q ≤ z := by
  have hpow : q ≤ (q + 1) ^ Δ := by
    calc q ≤ q + 1 := Nat.le_succ q
      _ = (q + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (q + 1) ^ Δ := Nat.pow_le_pow_right (by omega) hΔ
  cases hx : ((List.range (q + 2)).find? fun x => decide (1 ≤ x ∧ q ≤ x ^ Δ)) with
  | none =>
      exfalso
      have hne : ((List.range (q + 2)).find? fun x => decide (1 ≤ x ∧ q ≤ x ^ Δ)).isSome = true :=
        List.find?_isSome.mpr ⟨q + 1, List.mem_range.mpr (by omega), by simp [hpow]⟩
      rw [hx] at hne
      cases hne
  | some x =>
      rw [show ceilRoot Δ q = x by rw [ceilRoot, hx]; rfl]
      obtain ⟨_, i, hi, heq, hfalse⟩ := List.find?_eq_some_iff_getElem.mp hx
      have hi_eq : x = i := by simpa [List.getElem_range] using heq.symm
      rw [List.length_range] at hi
      by_cases hzm : q + 1 < z
      · omega
      · have hpz : decide (1 ≤ z ∧ q ≤ z ^ Δ) = true := by simp [hz1, hqz]
        by_contra hgt
        have hxz : z < i := by omega
        have hget_z := hfalse z hxz
        simp only [List.getElem_range] at hget_z
        rw [hpz] at hget_z
        cases hget_z

/-- Geometric degree threshold schedule at level index `idx` for `Δ` product layers. -/
def kos19ThresholdAt (Δ V L r idx : Nat) : Nat :=
  if idx + 1 = Δ then max 1 V else max 1 (min V (L * r ^ (idx + 1)))

private theorem kos19ThresholdAt_ge_one (Δ V L r idx : Nat) :
    1 ≤ kos19ThresholdAt Δ V L r idx := by
  unfold kos19ThresholdAt
  split_ifs <;> exact le_max_left 1 _

private theorem kos19ThresholdAt_first_le (Δ V L r : Nat) (_hΔ : 1 ≤ Δ) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hV : V ≤ L * r) :
    kos19ThresholdAt Δ V L r 0 ≤ L * r := by
  have h1Lr : 1 ≤ L * r := by nlinarith
  unfold kos19ThresholdAt
  rw [zero_add, pow_one]
  split_ifs
  · exact max_le h1Lr hV
  · exact max_le h1Lr (min_le_right _ _)

private theorem kos19ThresholdAt_step {Δ V L r idx : Nat}
    (hidx : idx + 1 < Δ) (hL : 1 ≤ L) (hr : 1 ≤ r) (hV : V ≤ L * r ^ Δ) :
    kos19ThresholdAt Δ V L r (idx + 1) ≤ r * kos19ThresholdAt Δ V L r idx := by
  have hpow_ge1 : ∀ m, 1 ≤ L * r ^ m := fun m => by
    have hp : 1 ≤ r ^ m := Nat.one_le_pow m r hr
    nlinarith
  unfold kos19ThresholdAt
  have hne0 : idx + 1 ≠ Δ := by omega
  simp only [hne0, ↓reduceIte]
  by_cases hVle : V ≤ L * r ^ (idx + 1)
  · have hprev : max 1 (min V (L * r ^ (idx + 1))) = max 1 V := by rw [min_eq_left hVle]
    rw [hprev]
    have hle : (if idx + 1 + 1 = Δ then max 1 V else max 1 (min V (L * r ^ (idx + 1 + 1)))) ≤
        max 1 V := by
      split_ifs
      · exact le_refl _
      · exact max_le (le_max_left 1 V) ((min_le_left _ _).trans (le_max_right 1 V))
    exact hle.trans (Nat.le_mul_of_pos_left _ hr)
  · have hVgt : L * r ^ (idx + 1) ≤ V := by omega
    have hprev : max 1 (min V (L * r ^ (idx + 1))) = L * r ^ (idx + 1) := by
      rw [min_eq_right hVgt]
      exact max_eq_right (hpow_ge1 (idx + 1))
    rw [hprev]
    have hrmul : r * (L * r ^ (idx + 1)) = L * r ^ (idx + 1 + 1) := by
      rw [Nat.pow_succ]; ring
    rw [hrmul]
    split_ifs with hlast
    · rw [hlast]
      exact max_le (hpow_ge1 Δ) hV
    · exact max_le (hpow_ge1 (idx + 1 + 1)) (min_le_right _ _)

/-- Recursive multi-level unrolling driver for `Theorem 1.8`. -/
noncomputable def runUnrollLayers {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (Δ V L r : Nat) :
    Nat → Nat → List (AC0SpecGate F n) × (Fin B.numGates → Nat) →
      List (AC0SpecGate F n) × (Fin B.numGates → Nat)
  | 0, _, st => st
  | rem + 1, idx, st =>
      let st' := emitUnrollLayer B (kos19ThresholdAt Δ V L r idx)
        (kos19ThresholdAt Δ V L r (idx + 1)) (2 * (idx + 1)) (idx + 1) st
      runUnrollLayers B Δ V L r rem (idx + 1) st'

private theorem runUnrollLayers_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) {k Δ V L r : Nat} (hk : B.IsMultiKic k)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hV : V ≤ L * r ^ Δ) :
    ∀ (rem idx : Nat) (st : List (AC0SpecGate F n) × (Fin B.numGates → Nat)),
      idx + rem + 1 = Δ →
      LevelMapInv B k (kos19ThresholdAt Δ V L r idx) (2 * (idx + 1)) (idx + 1) st.1 st.2 →
      let st' := runUnrollLayers B Δ V L r rem idx st
      LevelMapInv B k (kos19ThresholdAt Δ V L r (idx + rem))
        (2 * (idx + 1 + rem)) (idx + 1 + rem) st'.1 st'.2 ∧
      specSize st'.1 ≤ specSize st.1 +
        rem * (B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r)))
  | 0, idx, st, _, hinv => by
      simpa [runUnrollLayers] using hinv
  | rem + 1, idx, st, hsum, hinv => by
      have hidx : idx + 1 < Δ := by omega
      have ht1 := kos19ThresholdAt_ge_one Δ V L r idx
      have hstep := kos19ThresholdAt_step hidx hL hr hV
      have hLnext := emitUnrollLayer_spec B hk ht1 hstep st hinv
      let st1 := emitUnrollLayer B (kos19ThresholdAt Δ V L r idx)
        (kos19ThresholdAt Δ V L r (idx + 1)) (2 * (idx + 1)) (idx + 1) st
      have hinv1 : LevelMapInv B k (kos19ThresholdAt Δ V L r (idx + 1))
          (2 * (idx + 1 + 1)) (idx + 1 + 1) st1.1 st1.2 := by
        dsimp only [st1]
        simpa [Nat.mul_add, Nat.add_assoc] using hLnext.1
      have ih := runUnrollLayers_spec B hk hL hr hV rem (idx + 1) st1 (by omega) hinv1
      dsimp only [runUnrollLayers]
      refine ⟨?_, ?_⟩
      · dsimp only [st1] at ih
        rw [show idx + (rem + 1) = idx + 1 + rem by omega,
          show idx + 1 + (rem + 1) = idx + 1 + 1 + rem by omega]
        exact ih.1
      · have hsz1 := hLnext.2
        have hsz2 := ih.2
        dsimp only [st1] at hsz2
        have hring : (rem + 1) * (B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r))) =
            B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r)) +
              rem * (B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r))) := by ring
        omega

private theorem kos19DepthDeltaReduce_valid {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) {Δ V : Nat} (hΔ : 1 ≤ Δ)
    (hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ V) :
    let B := kos19BalanceDAG C hWF
    let s := max 2 C.wireSize
    let L := Nat.log 2 s
    let r := ceilRoot Δ (ceilDiv V L)
    let st := runUnrollLayers B Δ V L r (Δ - 1) 0 (emitBoxLayer B (kos19ThresholdAt Δ V L r 0))
    SpecGatesValid st.1 ∧ st.2 B.output < st.1.length := by
  let B := kos19BalanceDAG C hWF
  let s := max 2 C.wireSize
  let L := Nat.log 2 s
  let r := ceilRoot Δ (ceilDiv V L)
  have hL : 1 ≤ L := Nat.log_pos (by decide) (le_max_left 2 C.wireSize)
  obtain ⟨hr1, hqr⟩ := ceilRoot_spec (Δ := Δ) (q := ceilDiv V L) hΔ
  have hV_le : V ≤ L * r ^ Δ :=
    (mul_ceilDiv_ge hL).trans (Nat.mul_le_mul_left L hqr)
  have hL1 := emitBoxLayer_spec B (bMaxVar_isMultiKic B) (kos19ThresholdAt Δ V L r 0)
  have hrun := runUnrollLayers_spec B (bMaxVar_isMultiKic B) hL hr1 hV_le (Δ - 1) 0
    (emitBoxLayer B (kos19ThresholdAt Δ V L r 0)) (by omega) hL1.1
  have hB_out : varCard (B.varsVec B.output) ≤ kos19ThresholdAt Δ V L r (0 + (Δ - 1)) := by
    have heq : Δ - 1 + 1 = Δ := by omega
    have htlast : kos19ThresholdAt Δ V L r (0 + (Δ - 1)) = max 1 V := by
      simp [kos19ThresholdAt, heq]
    rw [htlast, kos19BalanceDAG_output_varsVec C hWF]
    exact hV.trans (le_max_right 1 V)
  exact ⟨hrun.1.1, (hrun.1.2.2 B.output hB_out).1⟩

/-- **Main Depth-`2Δ` Multilinear / Multi-`k`-ic Circuit Compiler (`kos19DepthDeltaReduce`,
`Theorem 1.8`, `[KOS19-E4]`):** compiles any well-formed `UnboundedDAG F n` (`|Var(C.output)| ≤ V`)
via `kos19BalanceDAG` and `Δ - 1` shared threshold unrolling layers into an alternating
`MultiKicAC0Circuit F n` of product depth `≤ Δ`. -/
noncomputable def kos19DepthDeltaReduce {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) (Δ V : Nat) (hΔ : 1 ≤ Δ)
    (hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ V) :
    MultiKicAC0Circuit F n :=
  let B := kos19BalanceDAG C hWF
  let s := max 2 C.wireSize
  let L := Nat.log 2 s
  let r := ceilRoot Δ (ceilDiv V L)
  let st := runUnrollLayers B Δ V L r (Δ - 1) 0 (emitBoxLayer B (kos19ThresholdAt Δ V L r 0))
  let hv := kos19DepthDeltaReduce_valid C hWF hΔ hV
  specToMultiKicAC0 st.1 (st.2 B.output) hv.1 hv.2

private theorem kos19_two_mul_add_three_le_pow (t : Nat) : (2 * t + 3) * 2 ^ t ≤ 2 ^ (2 * t + 3) := by
  have hlin : 2 * t + 3 ≤ 2 ^ (t + 3) := by
    induction t with
    | zero => decide
    | succ m ih =>
        have hp : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
        omega
  have hmul := Nat.mul_le_mul_right (2 ^ t) hlin
  have hpow : 2 ^ (t + 3) * 2 ^ t = 2 ^ (2 * t + 3) := by rw [← Nat.pow_add]; ring_nf
  exact hmul.trans (le_of_eq hpow)

private theorem kos19_165_mul_le_pow (r : Nat) (hr : 1 ≤ r) : 5 + 160 * r ≤ 2 ^ (8 * r) := by
  have hlin : 165 * r ≤ 2 ^ (8 * r) := by
    induction r with
    | zero => omega
    | succ m ih =>
        by_cases hm : m = 0
        · subst hm; decide
        · have ih1 := ih (by omega)
          have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
            rw [Nat.mul_add, Nat.pow_add]; ring
          omega
  omega

/-- **`KOS '19` Theorem 1.8 (`kos19_theorem18_depth_delta_reduction`, `[KOS19-E4]`):**
Every well-formed `UnboundedDAG F n` `C` with output variable-degree budget `|Var(C)| ≤ V` and
`Δ ≥ 1` compiles to a `MultiKicAC0Circuit F n` `C'` of product depth `≤ Δ` computing `C.toMvPoly`,
preserving syntactic multi-`k`-icity, with size `≤ s ^ (160 * Δ * ceilRoot Δ (ceilDiv V L))` where
`s = max 2 C.wireSize` and `L = Nat.log 2 s` (uniform constant `160` independent of `Δ`, `V`, `n`). -/
theorem kos19_theorem18_depth_delta_reduction {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) {Δ V : Nat} (hΔ : 1 ≤ Δ)
    (hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ V) :
    let s := max 2 C.wireSize
    let L := Nat.log 2 s
    let C' := kos19DepthDeltaReduce C hWF Δ V hΔ hV
    C'.prodDepth C'.output ≤ Δ ∧
    C'.eval = C.toMvPoly ∧
    (∀ k : Nat, C.IsMultiKic k → C'.IsMultiKic k) ∧
    C'.size ≤ s ^ (160 * Δ * ceilRoot Δ (ceilDiv V L)) := by
  let B := kos19BalanceDAG C hWF
  let s := max 2 C.wireSize
  let L := Nat.log 2 s
  let r := ceilRoot Δ (ceilDiv V L)
  have hs2 : 2 ≤ s := le_max_left 2 C.wireSize
  have hL1 : 1 ≤ L := Nat.log_pos (by decide) hs2
  have h2L_le_s : 2 ^ L ≤ s := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨hr1, hqr⟩ := ceilRoot_spec (Δ := Δ) (q := ceilDiv V L) hΔ
  have hV_le : V ≤ L * r ^ Δ := (mul_ceilDiv_ge hL1).trans (Nat.mul_le_mul_left L hqr)
  have hB_spec := kos19_theorem51_balance C hWF
  have hC_le_s : C.wireSize ≤ s := le_max_right 2 C.wireSize
  have hBng_s5 : B.numGates ≤ s ^ 5 := by
    have h1 : B.numGates ≤ 2 * s + 4 * s ^ 2 := by
      have hc2 : C.wireSize ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hC_le_s 2
      exact hB_spec.1.trans (by omega)
    have h2 : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
    have hsq : s * s = s ^ 2 := by ring
    have h3 : 5 ≤ s ^ 3 := by
      calc 5 ≤ 8 := by decide
        _ = 2 ^ 3 := by decide
        _ ≤ s ^ 3 := Nat.pow_le_pow_left hs2 3
    calc B.numGates ≤ 5 * s ^ 2 := by omega
      _ ≤ s ^ 3 * s ^ 2 := Nat.mul_le_mul_right _ h3
      _ = s ^ 5 := by rw [← Nat.pow_add]
  have hS_s7 : max 1 B.sumFaninBound ≤ s ^ 7 := by
    have h1 : B.sumFaninBound ≤ 16 * s ^ 2 + 4 * s := by
      have hc2 : C.wireSize ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hC_le_s 2
      exact hB_spec.2.1.trans (by omega)
    have h2 : 4 * s ≤ 2 * s ^ 2 := by nlinarith
    have h3 : 18 ≤ s ^ 5 := by
      calc 18 ≤ 32 := by decide
        _ = 2 ^ 5 := by decide
        _ ≤ s ^ 5 := Nat.pow_le_pow_left hs2 5
    have h4 : 1 ≤ s ^ 7 := Nat.one_le_pow 7 s (by omega)
    refine max_le h4 ?_
    calc B.sumFaninBound ≤ 18 * s ^ 2 := by omega
      _ ≤ s ^ 5 * s ^ 2 := Nat.mul_le_mul_right _ h3
      _ = s ^ 7 := by rw [← Nat.pow_add]
  have hB_out_le : varCard (B.varsVec B.output) ≤ kos19ThresholdAt Δ V L r (0 + (Δ - 1)) := by
    have heq : Δ - 1 + 1 = Δ := by omega
    have htlast : kos19ThresholdAt Δ V L r (0 + (Δ - 1)) = max 1 V := by
      simp [kos19ThresholdAt, heq]
    rw [htlast, kos19BalanceDAG_output_varsVec C hWF]
    exact hV.trans (le_max_right 1 V)
  have hval_r := kos19DepthDeltaReduce_valid C hWF hΔ hV
  let st := runUnrollLayers B Δ V L r (Δ - 1) 0 (emitBoxLayer B (kos19ThresholdAt Δ V L r 0))
  have hL1_b := emitBoxLayer_spec B (bMaxVar_isMultiKic B) (kos19ThresholdAt Δ V L r 0)
  have hrun_b := runUnrollLayers_spec B (bMaxVar_isMultiKic B) hL1 hr1 hV_le (Δ - 1) 0
    (emitBoxLayer B (kos19ThresholdAt Δ V L r 0)) (by omega) hL1_b.1
  have hsp := specToMultiKicAC0_spec st.1 (st.2 B.output) hval_r.1 hval_r.2
  obtain ⟨hlt_out, cout, hcout, hdc, hpdc, _, _, hev_out⟩ := hrun_b.1.2.2 B.output hB_out_le
  have hget : st.1[st.2 B.output] = cout :=
    Option.some.inj ((List.getElem?_eq_getElem hval_r.2).symm.trans hcout)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (kos19DepthDeltaReduce C hWF Δ V hΔ hV).prodDepth
        (kos19DepthDeltaReduce C hWF Δ V hΔ hV).output = st.1[st.2 B.output].prodDepth from hsp.2.1,
      hget]
    omega
  · change (specToMultiKicAC0 st.1 (st.2 B.output) hval_r.1 hval_r.2).eval = C.toMvPoly
    unfold MultiKicAC0Circuit.eval
    rw [show (specToMultiKicAC0 st.1 (st.2 B.output) hval_r.1 hval_r.2).output =
        ⟨st.2 B.output, hval_r.2⟩ from rfl,
      hsp.2.2.2 (2 * (0 + 1 + (Δ - 1)) + 1) (st.2 B.output) hval_r.2 (by rw [hget]; omega),
      hev_out]
    exact hB_spec.2.2.1
  · intro k hk
    have hL1k := emitBoxLayer_spec B (hB_spec.2.2.2.1 k hk) (kos19ThresholdAt Δ V L r 0)
    have hrunk := runUnrollLayers_spec B (hB_spec.2.2.2.1 k hk) hL1 hr1 hV_le (Δ - 1) 0
      (emitBoxLayer B (kos19ThresholdAt Δ V L r 0)) (by omega) hL1k.1
    exact hsp.2.2.1 k hrunk.1.2.1
  · rw [show (kos19DepthDeltaReduce C hWF Δ V hΔ hV).size = specSize st.1 from hsp.1]
    have ht0_le : kos19ThresholdAt Δ V L r 0 ≤ L * r := by
      unfold kos19ThresholdAt
      rw [zero_add, pow_one]
      have h1Lr : 1 ≤ L * r := by nlinarith
      split_ifs with h1
      · have hVr : V ≤ L * r := by have h := hV_le; rw [← h1, pow_one] at h; exact h
        exact max_le h1Lr hVr
      · exact max_le h1Lr (min_le_right _ _)
    have hbox_sz : specSize (emitBoxLayer B (kos19ThresholdAt Δ V L r 0)).1 ≤ s ^ (10 * r) := by
      have h1 := hL1_b.2
      have h2 := kos19_two_mul_add_three_le_pow (kos19ThresholdAt Δ V L r 0)
      have h3 : 2 * kos19ThresholdAt Δ V L r 0 + 3 ≤ 5 * (L * r) := by
        have h1Lr : 1 ≤ L * r := by nlinarith
        omega
      have h4 : 2 ^ (5 * (L * r)) ≤ s ^ (5 * r) := by
        have hp : 2 ^ (5 * (L * r)) = (2 ^ L) ^ (5 * r) := by
          rw [show 5 * (L * r) = L * (5 * r) by ring, Nat.pow_mul]
        rw [hp]
        exact Nat.pow_le_pow_left h2L_le_s _
      have hpow_le : (2 * kos19ThresholdAt Δ V L r 0 + 3) *
          2 ^ kos19ThresholdAt Δ V L r 0 ≤ s ^ (5 * r) :=
        h2.trans ((Nat.pow_le_pow_right (by decide) h3).trans h4)
      have h5 : B.numGates * ((2 * kos19ThresholdAt Δ V L r 0 + 3) *
          2 ^ kos19ThresholdAt Δ V L r 0) ≤ s ^ 5 * s ^ (5 * r) :=
        Nat.mul_le_mul hBng_s5 hpow_le
      have h6 : s ^ 5 * s ^ (5 * r) ≤ s ^ (10 * r) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact h1.trans (h5.trans h6)
    have hstep_sz : B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r)) ≤
        s ^ (153 * r) := by
      have hfan : 5 + 160 * r ≤ s ^ (8 * r) := by
        have h1 := kos19_165_mul_le_pow r hr1
        have h2 : 2 ^ (8 * r) ≤ 2 ^ (L * (8 * r)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hL1)
        have h3 : 2 ^ (L * (8 * r)) = (2 ^ L) ^ (8 * r) := Nat.pow_mul 2 L (8 * r)
        have h4 : (2 ^ L) ^ (8 * r) ≤ s ^ (8 * r) := Nat.pow_le_pow_left h2L_le_s _
        exact h1.trans (h2.trans (h3 ▸ h4))
      have hS20 : (max 1 B.sumFaninBound) ^ (20 * r) ≤ s ^ (140 * r) := by
        have h1 := Nat.pow_le_pow_left hS_s7 (20 * r)
        rw [← Nat.pow_mul] at h1
        simpa [show 7 * (20 * r) = 140 * r by ring] using h1
      calc B.numGates * ((5 + 160 * r) * (max 1 B.sumFaninBound) ^ (20 * r))
          ≤ s ^ 5 * (s ^ (8 * r) * s ^ (140 * r)) :=
            Nat.mul_le_mul hBng_s5 (Nat.mul_le_mul hfan hS20)
        _ = s ^ (5 + 8 * r + 140 * r) := by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
        _ ≤ s ^ (153 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    have hΔ_pow : Δ ≤ s ^ (Δ * r) := by
      have h1 : Δ ≤ 2 ^ Δ := (kos19DD_succ_le_two_pow Δ).trans' (Nat.le_succ Δ)
      have h2 : 2 ^ Δ ≤ s ^ Δ := Nat.pow_le_pow_left hs2 Δ
      exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right Δ hr1)))
    have htotal : specSize st.1 ≤ Δ * s ^ (153 * r) := by
      have hbox_le : s ^ (10 * r) ≤ s ^ (153 * r) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : specSize st.1 ≤ s ^ (10 * r) + (Δ - 1) * s ^ (153 * r) :=
        hrun_b.2.trans (Nat.add_le_add hbox_sz (Nat.mul_le_mul_left _ hstep_sz))
      have h2 : s ^ (10 * r) + (Δ - 1) * s ^ (153 * r) ≤ (1 + (Δ - 1)) * s ^ (153 * r) := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right hbox_le _
      have h3 : 1 + (Δ - 1) = Δ := by omega
      rw [h3] at h2
      exact h1.trans h2
    calc specSize st.1 ≤ Δ * s ^ (153 * r) := htotal
      _ ≤ s ^ (Δ * r) * s ^ (153 * r) := Nat.mul_le_mul_right _ hΔ_pow
      _ = s ^ (Δ * r + 153 * r) := (Nat.pow_add _ _ _).symm
      _ ≤ s ^ (160 * Δ * r) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have h153 : 153 * r ≤ 153 * (Δ * r) := Nat.mul_le_mul_left 153 (Nat.le_mul_of_pos_left r hΔ)
          have hring : Δ * r + 153 * (Δ * r) ≤ 160 * Δ * r := by nlinarith
          omega

private theorem unboundedDAG_varWires_length {F : Type} {n : Nat} (gs : List (UnboundedGate F n)) :
    (UnboundedDAG.varWires gs).length = gs.length := by
  simpa [UnboundedDAG.varWires] using
    foldl_snoc_len_gen (UnboundedDAG.varStep (F := F) (n := n)) gs []

/-- Multi-`k`-ic specialization of `Theorem 1.8` using `V := k * n`. -/
theorem kos19_theorem18_multikic {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) {k Δ : Nat} (hk : C.IsMultiKic k) (hΔ : 1 ≤ Δ) :
    have hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ k * n := by
      refine varCard_le_of_isMultiKicVec (hk.2 _ ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      · exact List.getElem_mem _
      · simpa [unboundedDAG_varWires_length] using hWF.2
    let s := max 2 C.wireSize
    let L := Nat.log 2 s
    let C' := kos19DepthDeltaReduce C hWF Δ (k * n) hΔ hV
    C'.prodDepth C'.output ≤ Δ ∧
    C'.eval = C.toMvPoly ∧
    C'.IsMultiKic k ∧
    C'.size ≤ s ^ (160 * Δ * ceilRoot Δ (ceilDiv (k * n) L)) := by
  intro hV
  have h := kos19_theorem18_depth_delta_reduction C hWF hΔ hV
  exact ⟨h.1, h.2.1, h.2.2.1 k hk, h.2.2.2⟩

/-- **`KOS '19` Theorem 1.7 (`kos19_theorem17_depth4_reduction`, `[KOS19-E1..E7]`):**
Every well-formed multi-`k`-ic `UnboundedDAG F n` compiles to:
1. A depth-4 alternating `MultiKicAC0Circuit F n` (`prodDepth ≤ 2`, `IsMultiKic k`) of size
   `≤ s ^ (320 * ceilRoot 2 (ceilDiv (k * n) L))`; and
2. A depth-4 `Depth4SPSP F n` formula with fan-ins `(1 + 80 * r, t)` (`1 ≤ t`, `2^t`) and size
   `≤ s ^ (160 * r)` where `r = ceilRoot 2 (ceilDiv (k * n) L)`. -/
theorem kos19_theorem17_depth4_reduction {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) {k : Nat} (hk : C.IsMultiKic k) :
    have hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ k * n := by
      refine varCard_le_of_isMultiKicVec (hk.2 _ ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      · exact List.getElem_mem _
      · simpa [unboundedDAG_varWires_length] using hWF.2
    let s := max 2 C.wireSize
    let L := Nat.log 2 s
    let r := ceilRoot 2 (ceilDiv (k * n) L)
    let t := max 1 (min (k * n) (L * r))
    let C' := kos19DepthDeltaReduce C hWF 2 (k * n) (by decide) hV
    let D4 := kos19Lemma61Depth4SPSP (kos19BalanceDAG C hWF) t
    (C'.prodDepth C'.output ≤ 2 ∧ C'.eval = C.toMvPoly ∧ C'.IsMultiKic k ∧
      C'.size ≤ s ^ (320 * r)) ∧
    (D4.toMvPoly = C.toMvPoly ∧ D4.HasFaninBounds (1 + 80 * r) t ∧ D4.size ≤ s ^ (160 * r)) := by
  intro hV
  have h18 := kos19_theorem18_multikic C hWF hk (Δ := 2) (by decide)
  let s := max 2 C.wireSize
  let L := Nat.log 2 s
  let r := ceilRoot 2 (ceilDiv (k * n) L)
  let t := max 1 (min (k * n) (L * r))
  have hs2 : 2 ≤ s := le_max_left 2 C.wireSize
  have hL1 : 1 ≤ L := Nat.log_pos (by decide) hs2
  have h2L_le_s : 2 ^ L ≤ s := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨hr1, hqr⟩ := ceilRoot_spec (Δ := 2) (q := ceilDiv (k * n) L) (by decide)
  have hkn_le : k * n ≤ L * r ^ 2 := (mul_ceilDiv_ge hL1).trans (Nat.mul_le_mul_left L hqr)
  have ht1 : 1 ≤ t := le_max_left 1 _
  have ht_le_Lr : t ≤ L * r := max_le (by nlinarith : 1 ≤ L * r) (min_le_right _ _)
  have hB_spec := kos19_theorem51_balance C hWF
  have hB_out : varCard ((kos19BalanceDAG C hWF).varsVec (kos19BalanceDAG C hWF).output) ≤ r * t := by
    rw [kos19BalanceDAG_output_varsVec C hWF]
    by_cases hle : k * n ≤ L * r
    · have hteq : t = max 1 (k * n) := by simp [t, min_eq_left hle]
      exact hV.trans (by rw [hteq]; exact (le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ hr1))
    · have hLr_le : L * r ≤ k * n := by omega
      have hteq : t = L * r := by
        dsimp only [t]
        rw [min_eq_right hLr_le]
        exact max_eq_right (by nlinarith : 1 ≤ L * r)
      rw [hteq]
      calc varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0))
          ≤ k * n := hV
        _ ≤ L * r ^ 2 := hkn_le
        _ = r * (L * r) := by ring
  have h61 := kos19Lemma61Depth4SPSP_spec (kos19BalanceDAG C hWF) ht1 hB_out
  have hdiv20 : 20 * (r * t) / t = 20 * r := by
    rw [show 20 * (r * t) = (20 * r) * t by ring]; exact Nat.mul_div_cancel _ ht1
  have hdiv80 : 80 * (r * t) / t = 80 * r := by
    rw [show 80 * (r * t) = (80 * r) * t by ring]; exact Nat.mul_div_cancel _ ht1
  rw [hdiv20, hdiv80] at h61
  have hS_s7 : max 1 (kos19BalanceDAG C hWF).sumFaninBound ≤ s ^ 7 := by
    have hC_le_s : C.wireSize ≤ s := le_max_right 2 C.wireSize
    have h1 : (kos19BalanceDAG C hWF).sumFaninBound ≤ 16 * s ^ 2 + 4 * s := by
      have hc2 : C.wireSize ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hC_le_s 2
      exact hB_spec.2.1.trans (by omega)
    have h2 : 4 * s ≤ 2 * s ^ 2 := by nlinarith
    have h3 : 18 ≤ s ^ 5 := by
      calc 18 ≤ 32 := by decide
        _ = 2 ^ 5 := by decide
        _ ≤ s ^ 5 := Nat.pow_le_pow_left hs2 5
    refine max_le (Nat.one_le_pow 7 s (by omega)) ?_
    calc (kos19BalanceDAG C hWF).sumFaninBound ≤ 18 * s ^ 2 := by omega
      _ ≤ s ^ 5 * s ^ 2 := Nat.mul_le_mul_right _ h3
      _ = s ^ 7 := by rw [← Nat.pow_add]
  have hS20 : (max 1 (kos19BalanceDAG C hWF).sumFaninBound) ^ (20 * r) ≤ s ^ (140 * r) := by
    have h1 := Nat.pow_le_pow_left hS_s7 (20 * r)
    rw [← Nat.pow_mul] at h1
    simpa [show 7 * (20 * r) = 140 * r by ring] using h1
  have h2t : 2 ^ t ≤ s ^ r := by
    calc 2 ^ t ≤ 2 ^ (L * r) := Nat.pow_le_pow_right (by decide) ht_le_Lr
      _ = (2 ^ L) ^ r := Nat.pow_mul 2 L r
      _ ≤ s ^ r := Nat.pow_le_pow_left h2L_le_s r
  have hrest : 2 + (1 + 80 * r) * (1 + 2 ^ t) ≤ s ^ (11 * r) := by
    have h81 : 1 + 80 * r ≤ s ^ (8 * r) := by
      have h1 := kos19_165_mul_le_pow r hr1
      have h2 : 2 ^ (8 * r) ≤ (2 ^ L) ^ (8 * r) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (8 * r) hL1)
      have h3 := Nat.pow_le_pow_left h2L_le_s (8 * r)
      omega
    have h2t1 : 1 + 2 ^ t ≤ s ^ (r + 1) := by
      have h1 : 1 ≤ s ^ r := Nat.one_le_pow r s (by omega)
      calc 1 + 2 ^ t ≤ 2 * s ^ r := by omega
        _ ≤ s * s ^ r := Nat.mul_le_mul_right _ hs2
        _ = s ^ (r + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hprod : (1 + 80 * r) * (1 + 2 ^ t) ≤ s ^ (9 * r + 1) := by
      calc (1 + 80 * r) * (1 + 2 ^ t) ≤ s ^ (8 * r) * s ^ (r + 1) := Nat.mul_le_mul h81 h2t1
        _ = s ^ (8 * r + (r + 1)) := (Nat.pow_add _ _ _).symm
        _ = s ^ (9 * r + 1) := by ring_nf
    have h2_le : 2 + s ^ (9 * r + 1) ≤ s ^ (11 * r) := by
      have h2p : 2 ≤ s ^ (9 * r + 1) := le_trans hs2 (Nat.le_self_pow (by omega) s)
      have hdoub : 2 + s ^ (9 * r + 1) ≤ 2 * s ^ (9 * r + 1) := by omega
      have hstep : 2 * s ^ (9 * r + 1) ≤ s * s ^ (9 * r + 1) := Nat.mul_le_mul_right _ hs2
      have hpow1 : s * s ^ (9 * r + 1) = s ^ (9 * r + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have hpow2 : s ^ (9 * r + 2) ≤ s ^ (11 * r) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact hdoub.trans (hstep.trans (hpow1 ▸ hpow2))
    exact (Nat.add_le_add_left hprod 2).trans h2_le
  have hD4_sz : (kos19Lemma61Depth4SPSP (kos19BalanceDAG C hWF) t).size ≤ s ^ (160 * r) := by
    have h1 := h61.2.2
    have hprod : (max 1 (kos19BalanceDAG C hWF).sumFaninBound) ^ (20 * r) *
        (2 + (1 + 80 * r) * (1 + 2 ^ t)) ≤ s ^ (140 * r) * s ^ (11 * r) :=
      Nat.mul_le_mul hS20 hrest
    have hadd : 1 + s ^ (140 * r) * s ^ (11 * r) ≤ s ^ (160 * r) := by
      rw [← Nat.pow_add]
      have h1p : 1 ≤ s ^ (140 * r + 11 * r) := Nat.one_le_pow _ s (by omega)
      have h2m : 1 + s ^ (140 * r + 11 * r) ≤ 2 * s ^ (140 * r + 11 * r) := by omega
      have hsm : 2 * s ^ (140 * r + 11 * r) ≤ s * s ^ (140 * r + 11 * r) := Nat.mul_le_mul_right _ hs2
      have hsucc : s * s ^ (140 * r + 11 * r) = s ^ (140 * r + 11 * r + 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      exact h2m.trans (hsm.trans (hsucc ▸ Nat.pow_le_pow_right (by omega) (by omega)))
    exact h1.trans ((Nat.add_le_add_left hprod 1).trans hadd)
  exact ⟨⟨h18.1, h18.2.1, h18.2.2.1, h18.2.2.2⟩,
    ⟨h61.1.trans hB_spec.2.2.1, h61.2.1, hD4_sz⟩⟩

private theorem log2_lt_of_lt_pow {s k : Nat} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    Nat.log 2 s < k := by
  by_contra hge
  have hle : k ≤ Nat.log 2 s := Nat.le_of_not_lt hge
  have hpow : 2 ^ k ≤ 2 ^ Nat.log 2 s := Nat.pow_le_pow_right (by decide) hle
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    simp only [Nat.log_zero_right] at hle
    omega
  have hlog_le : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 hs0
  omega

private theorem kos19_cor19_exp_lt
    {c' M0 K α ln nN dN L q r : Nat}
    (hM0 : M0 = 2 * c' + 4 * c' ^ 2)
    (hK : K = 4 * (1280 * α + α + 1) ^ 2 * M0 + 4)
    (hc' : 1 ≤ c') (hα : 1 ≤ α) (hln1 : 1 ≤ ln) (hln_lt_n : ln < nN)
    (hL_le : L ≤ 2 * c' * ln) (hq_le : L * q ≤ nN + L) (hr_sqrt : r ≤ Nat.sqrt q + 1)
    (hd_bnd : K * nN ≤ dN * ln) :
    640 * (L * r) < ln * (Nat.sqrt dN / α) := by
  have h4c2 : 4 * c' ^ 2 ≤ M0 := by rw [hM0]; exact Nat.le_add_left _ _
  have hLsq : (L * Nat.sqrt q) ^ 2 ≤ M0 * ln * nN := by
    have h1 : (L * Nat.sqrt q) ^ 2 = L * (L * (Nat.sqrt q * Nat.sqrt q)) := by ring
    have h2 : Nat.sqrt q * Nat.sqrt q ≤ q := by simpa [Nat.pow_two] using Nat.sqrt_le' q
    have h3 : L * (L * q) ≤ L * (nN + L) := Nat.mul_le_mul_left L hq_le
    have h4 : L * (nN + L) ≤ (2 * c' * ln) * (nN + 2 * c' * ln) :=
      Nat.mul_le_mul hL_le (Nat.add_le_add_left hL_le _)
    have h5 : (2 * c' * ln) * (nN + 2 * c' * ln) = 2 * c' * ln * nN + 4 * c' ^ 2 * (ln * ln) := by
      ring
    have h6 : ln * ln ≤ ln * nN := Nat.mul_le_mul_left ln (Nat.le_of_lt hln_lt_n)
    calc (L * Nat.sqrt q) ^ 2
        ≤ L * (L * q) := by
          rw [h1]; exact Nat.mul_le_mul_left L (Nat.mul_le_mul_left L h2)
      _ ≤ 2 * c' * ln * nN + 4 * c' ^ 2 * (ln * ln) := h3.trans (h4.trans (le_of_eq h5))
      _ ≤ 2 * c' * ln * nN + 4 * c' ^ 2 * (ln * nN) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h6) _
      _ = M0 * ln * nN := by simp only [hM0]; ring
  have hrt1 : L * Nat.sqrt q ≤ Nat.sqrt (M0 * ln * nN) :=
    Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using hLsq)
  have hrt2 : L ≤ Nat.sqrt (M0 * ln * nN) := by
    refine Nat.le_sqrt.mpr ?_
    have h1 : L * L ≤ (2 * c' * ln) * (2 * c' * ln) := Nat.mul_le_mul hL_le hL_le
    have h2 : (2 * c' * ln) * (2 * c' * ln) = 4 * c' ^ 2 * (ln * ln) := by ring
    have h3 : ln * ln ≤ ln * nN := Nat.mul_le_mul_left ln (Nat.le_of_lt hln_lt_n)
    have h4 : 4 * c' ^ 2 * (ln * nN) ≤ M0 * (ln * nN) := Nat.mul_le_mul_right _ h4c2
    have h5 : M0 * (ln * nN) = M0 * ln * nN := by ring
    exact h1.trans (h2 ▸ ((Nat.mul_le_mul_left _ h3).trans (h4.trans (le_of_eq h5))))
  have hLr_ub : L * r ≤ 2 * Nat.sqrt (M0 * ln * nN) := by
    calc L * r ≤ L * (Nat.sqrt q + 1) := Nat.mul_le_mul_left L hr_sqrt
      _ = L * Nat.sqrt q + L := by ring
      _ ≤ 2 * Nat.sqrt (M0 * ln * nN) := by omega
  have h640 : 640 * (L * r) ≤ 1280 * Nat.sqrt (M0 * ln * nN) := by omega
  have hd_pos : 1 ≤ dN := by
    have hK4 : 4 ≤ K := by rw [hK]; exact Nat.le_add_left 4 _
    have hkn_pos : 4 ≤ K * nN := by
      calc 4 ≤ K := hK4
        _ = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * nN := Nat.mul_le_mul_left K (by omega)
    by_contra hd0
    have hd_eq : dN = 0 := by omega
    rw [hd_eq, Nat.zero_mul] at hd_bnd
    omega
  have hsq_d : 1 ≤ Nat.sqrt dN := Nat.sqrt_pos.mpr hd_pos
  have hd_lt_4sq : dN < 4 * (Nat.sqrt dN) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt dN
    have h2 : Nat.sqrt dN + 1 ≤ 2 * Nat.sqrt dN := by omega
    calc dN < (Nat.sqrt dN + 1) * (Nat.sqrt dN + 1) := h1
      _ ≤ (2 * Nat.sqrt dN) * (2 * Nat.sqrt dN) := Nat.mul_le_mul h2 h2
      _ = 4 * (Nat.sqrt dN) ^ 2 := by ring
  have hsq_cmp : ((1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN)) ^ 2 < (ln * Nat.sqrt dN) ^ 2 := by
    have hnsq : (Nat.sqrt (M0 * ln * nN)) ^ 2 ≤ M0 * ln * nN := by
      simpa [Nat.pow_two] using Nat.sqrt_le' (M0 * ln * nN)
    have hmul : 4 * ((1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN)) ^ 2 ≤
        4 * (1280 * α + α + 1) ^ 2 * (M0 * ln * nN) := by
      calc 4 * ((1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN)) ^ 2
          = 4 * (1280 * α + α + 1) ^ 2 * (Nat.sqrt (M0 * ln * nN)) ^ 2 := by ring
        _ ≤ 4 * (1280 * α + α + 1) ^ 2 * (M0 * ln * nN) := Nat.mul_le_mul_left _ hnsq
    have hK_le : 4 * (1280 * α + α + 1) ^ 2 * (M0 * ln * nN) ≤ K * nN * ln := by
      have hring : 4 * (1280 * α + α + 1) ^ 2 * (M0 * ln * nN) =
          (4 * (1280 * α + α + 1) ^ 2 * M0) * nN * ln := by ring
      have hK_gt : 4 * (1280 * α + α + 1) ^ 2 * M0 ≤ K := by
        rw [hK]; exact Nat.le_add_right _ 4
      rw [hring]
      exact Nat.mul_le_mul_right ln (Nat.mul_le_mul_right nN hK_gt)
    have hdl : K * nN * ln ≤ dN * ln ^ 2 := by
      calc K * nN * ln ≤ (dN * ln) * ln := Nat.mul_le_mul_right ln hd_bnd
        _ = dN * ln ^ 2 := by ring
    have h4l : dN * ln ^ 2 < 4 * (ln * Nat.sqrt dN) ^ 2 := by
      have h1 : dN * ln ^ 2 < (4 * (Nat.sqrt dN) ^ 2) * ln ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hd_lt_4sq (Nat.pow_pos hln1)
      simpa [show (4 * (Nat.sqrt dN) ^ 2) * ln ^ 2 = 4 * (ln * Nat.sqrt dN) ^ 2 by ring] using h1
    have hlt4 : 4 * ((1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN)) ^ 2 <
        4 * (ln * Nat.sqrt dN) ^ 2 :=
      lt_of_le_of_lt (hmul.trans (hK_le.trans hdl)) h4l
    omega
  have hlin_cmp : (1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN) < ln * Nat.sqrt dN := by
    by_contra hge
    have hle : ln * Nat.sqrt dN ≤ (1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN) :=
      Nat.le_of_not_lt hge
    have hsq_le : (ln * Nat.sqrt dN) ^ 2 ≤
        ((1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN)) ^ 2 :=
      Nat.pow_le_pow_left hle 2
    omega
  have hln_le_sq : ln ≤ Nat.sqrt (M0 * ln * nN) := by
    refine Nat.le_sqrt.mpr ?_
    have hc2 : 1 ≤ c' ^ 2 := Nat.one_le_pow 2 c' hc'
    have hM0_pos : 1 ≤ M0 := by rw [hM0]; omega
    have h1 : ln * ln ≤ ln * nN := Nat.mul_le_mul_left ln (Nat.le_of_lt hln_lt_n)
    have h2 : ln * nN ≤ M0 * (ln * nN) := Nat.le_mul_of_pos_left _ hM0_pos
    simpa [Nat.mul_assoc] using h1.trans h2
  have hdiv_d : Nat.sqrt dN < α * (Nat.sqrt dN / α) + α := by
    simpa [Nat.mul_comm] using Nat.lt_div_mul_add (by omega : 0 < α)
  have hexp_lt : 1280 * Nat.sqrt (M0 * ln * nN) < ln * (Nat.sqrt dN / α) := by
    have hα_mul : α * (1280 * Nat.sqrt (M0 * ln * nN)) < α * (ln * (Nat.sqrt dN / α)) := by
      have h1 : ln * Nat.sqrt dN < ln * (α * (Nat.sqrt dN / α) + α) :=
        Nat.mul_lt_mul_of_pos_left hdiv_d hln1
      have h2 : α * (1280 * Nat.sqrt (M0 * ln * nN)) + ln * α ≤
          (1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN) := by
        have hln_α : ln * α ≤ α * Nat.sqrt (M0 * ln * nN) := by
          rw [Nat.mul_comm ln α]; exact Nat.mul_le_mul_left α hln_le_sq
        have hring : (1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN) =
            α * (1280 * Nat.sqrt (M0 * ln * nN)) + α * Nat.sqrt (M0 * ln * nN) +
              Nat.sqrt (M0 * ln * nN) := by ring
        rw [hring]; omega
      have h3 : α * (1280 * Nat.sqrt (M0 * ln * nN)) + ln * α <
          α * (ln * (Nat.sqrt dN / α)) + ln * α := by
        calc α * (1280 * Nat.sqrt (M0 * ln * nN)) + ln * α
            ≤ (1280 * α + α + 1) * Nat.sqrt (M0 * ln * nN) := h2
          _ < ln * Nat.sqrt dN := hlin_cmp
          _ < ln * (α * (Nat.sqrt dN / α) + α) := h1
          _ = α * (ln * (Nat.sqrt dN / α)) + ln * α := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hα_mul
  exact Nat.lt_of_le_of_lt h640 hexp_lt

/-- **`KOS '19` Corollary 1.9 (`kos19_corollary19_multilin_lb`):**
If an explicit polynomial family `{evalN N}` over `n N ≥ 2` variables has degree `d = ω(n / log n)`
and requires `n ^ (√(d N) / α)` size for every depth-4 alternating multilinear circuit
(`MultilinAC0Circuit`, `prodDepth ≤ 2`), then `{evalN N}` requires superpolynomial size
syntactically multilinear `UnboundedDAG` circuits. -/
theorem kos19_corollary19_multilin_lb {F : Type} [CommSemiring F]
    (n d : Nat → Nat) (hn : ∀ N : Nat, 2 ≤ n N)
    (evalN : ∀ N : Nat, MvPolynomial (Fin (n N)) F)
    (hd_omega : ∀ K : Nat, ∃ N0 : Nat, ∀ N ≥ N0, K * n N ≤ d N * Nat.log 2 (n N))
    (α : Nat) (hα : 1 ≤ α) (N1 : Nat)
    (hlb : ∀ N ≥ N1, ∀ M : PNP.ConstDepthMultilinearCircuitCore.MultilinAC0Circuit F (n N),
      M.prodDepth M.output ≤ 2 → M.eval = evalN N →
      (n N) ^ (Nat.sqrt (d N) / α) ≤ M.size) :
    ∀ c : Nat, ∃ N0 : Nat, ∀ N ≥ N0, ∀ C : UnboundedDAG F (n N),
      C.WellFormed → C.IsMultiKic 1 → C.toMvPoly = evalN N →
      (n N) ^ c < C.wireSize := by
  intro c
  let c' := max 1 c
  let M0 := 2 * c' + 4 * c' ^ 2
  let K := 4 * (1280 * α + α + 1) ^ 2 * M0 + 4
  obtain ⟨N2, hN2⟩ := hd_omega K
  refine ⟨max N1 N2, fun N hN C hWF hmk hpol => ?_⟩
  by_contra hle_sz
  have hC_le : C.wireSize ≤ (n N) ^ c := Nat.le_of_not_lt hle_sz
  have hC_le' : C.wireSize ≤ (n N) ^ c' :=
    hC_le.trans (Nat.pow_le_pow_right (by have := hn N; omega) (le_max_right 1 c))
  let s := max 2 C.wireSize
  have hs_le : s ≤ (n N) ^ c' := max_le
    (le_trans (hn N) (Nat.le_self_pow (by have := le_max_left 1 c; omega) (n N))) hC_le'
  have hs2 : 2 ≤ s := le_max_left 2 C.wireSize
  let ln := Nat.log 2 (n N)
  have hln1 : 1 ≤ ln := Nat.log_pos (by decide) (hn N)
  have h2ln_le : 2 ^ ln ≤ n N := Nat.pow_log_le_self 2 (by have := hn N; omega)
  have hn_lt_2ln1 : n N < 2 ^ (ln + 1) := Nat.lt_pow_succ_log_self (by decide) (n N)
  have hln_lt_n : ln < n N := by
    have : ln < 2 ^ ln := Nat.lt_two_pow_self
    omega
  let L := Nat.log 2 s
  have hL1 : 1 ≤ L := Nat.log_pos (by decide) hs2
  have hs_lt_2L1 : s < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have h2L1_le : 2 ^ (L + 1) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_lt_pow : s < 2 ^ (c' * (ln + 1)) := by
    calc s ≤ (n N) ^ c' := hs_le
      _ < (2 ^ (ln + 1)) ^ c' := Nat.pow_lt_pow_left hn_lt_2ln1 (by have := le_max_left 1 c; omega)
      _ = 2 ^ (c' * (ln + 1)) := by rw [← Nat.pow_mul]; ring_nf
  have hL_lt : L < c' * (ln + 1) :=
    log2_lt_of_lt_pow (Nat.le_trans (le_max_left 1 c) (Nat.le_mul_of_pos_right c' (by omega)))
      hs_lt_pow
  have hL_le : L ≤ 2 * c' * ln := by
    have hmul_le : c' * (ln + 1) ≤ c' * (2 * ln) := Nat.mul_le_mul_left c' (by omega)
    have hcomm : c' * (2 * ln) = 2 * c' * ln := by ring
    omega
  obtain ⟨⟨hpd, hev, hmk_c', hsz_c'⟩, _⟩ := kos19_theorem17_depth4_reduction C hWF hmk
  let r := ceilRoot 2 (ceilDiv (1 * n N) L)
  let hV : varCard ((UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)) ≤ 1 * n N := by
    refine varCard_le_of_isMultiKicVec (hmk.2 _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    · exact List.getElem_mem _
    · simpa [unboundedDAG_varWires_length] using hWF.2
  let C' := kos19DepthDeltaReduce C hWF 2 (1 * n N) (by decide) hV
  let M := C'.toMultilinAC0Circuit hmk_c'
  have hM_sp := C'.toMultilinAC0Circuit_spec hmk_c'
  have hM_eval : M.eval = evalN N := hM_sp.2.2.trans (hev.trans hpol)
  have hM_pd : M.prodDepth M.output ≤ 2 := hM_sp.2.1.symm ▸ hpd
  have hM_lb := hlb N (le_trans (le_max_left N1 N2) hN) M hM_pd hM_eval
  have hM_ub : M.size ≤ 2 ^ (640 * (L * r)) := by
    rw [hM_sp.1]
    have h1 : C'.size ≤ s ^ (320 * r) := hsz_c'
    have h2 : s ≤ 2 ^ (2 * L) := (Nat.le_of_lt hs_lt_2L1).trans h2L1_le
    calc C'.size ≤ s ^ (320 * r) := h1
      _ ≤ (2 ^ (2 * L)) ^ (320 * r) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ (640 * (L * r)) := by rw [← Nat.pow_mul]; ring_nf
  have hr_sqrt : r ≤ Nat.sqrt (ceilDiv (1 * n N) L) + 1 := by
    refine ceilRoot_le_of_pow (by decide) (by omega) ?_
    have hlt := Nat.lt_succ_sqrt (ceilDiv (1 * n N) L)
    rw [← Nat.pow_two] at hlt
    exact Nat.le_of_lt hlt
  have hLQ : L * ceilDiv (1 * n N) L ≤ n N + L := by
    have h1 : ceilDiv (1 * n N) L * L ≤ 1 * n N + L - 1 := Nat.div_mul_le_self _ L
    have hcomm : L * ceilDiv (1 * n N) L = ceilDiv (1 * n N) L * L := Nat.mul_comm _ _
    omega
  have hd_bnd := hN2 N (le_trans (le_max_right N1 N2) hN)
  have hexp_lt : 640 * (L * r) < ln * (Nat.sqrt (d N) / α) :=
    kos19_cor19_exp_lt rfl rfl (le_max_left 1 c) hα hln1 hln_lt_n hL_le
      (by simpa [Nat.one_mul] using hLQ) (by simpa [Nat.one_mul] using hr_sqrt) hd_bnd
  have hM_lb2 : 2 ^ (ln * (Nat.sqrt (d N) / α)) ≤ M.size := by
    calc 2 ^ (ln * (Nat.sqrt (d N) / α)) = (2 ^ ln) ^ (Nat.sqrt (d N) / α) :=
          Nat.pow_mul 2 ln (Nat.sqrt (d N) / α)
      _ ≤ (n N) ^ (Nat.sqrt (d N) / α) := Nat.pow_le_pow_left h2ln_le _
      _ ≤ M.size := hM_lb
  have hpow_lt : 2 ^ (640 * (L * r)) < 2 ^ (ln * (Nat.sqrt (d N) / α)) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  omega

/-! ## Section 4: Kernel-Checked Witnesses for `[KOS19-E7]` and `[KOS19-E3]` -/

/-- **`[KOS19-E7]` Kernel-Checked Witness (`|Var(g)| = 10t`, `|Var(g_1)| = 5t`):**
demonstrates directly on a concrete `2`-gate balanced `BalancedSumProdDAG ℚ 40` (`t = 4`, `V = 40`,
single balanced child `|Var(g_0)| = 20 = V / 2`) why the original `3t/4` Case 2 threshold fails:
`3 * t / 4 = 3 ≤ 20` enters Case 2 falsely while `20 > t / 2 = 2` violates the paper's Case 2
factor bound and zero additional factors exist; whereas repaired `[KOS19-E7]` (`4 * S + t = 84 < 160`)
routes cleanly to Case 1 and preserves `phiList B 4 [.inl 0] + 4 ≤ phiAtom B 4 (.inl 1)`. -/
theorem kos19_erratum_e7_case2_witness :
    let v0 : Fin 40 → Nat := fun i => if i.1 < 20 then 1 else 0
    let v1 : Fin 40 → Nat := fun _ => 1
    let B : BalancedSumProdDAG ℚ 40 :=
      { numGates := 2
        gates := fun g => if g.1 = 0 then [] else [(1, [.inl ⟨0, by decide⟩])]
        output := ⟨1, by decide⟩
        varsVec := fun g => if g.1 = 0 then v0 else v1
        rank := fun g => if g.1 = 0 then 1 else 2
        sumFaninBound := 1
        valid := fun g => by
          by_cases hg : g.1 = 0
          · simp [hg]
          · have hg1 : g.1 = 1 := by omega
            simp only [hg1, one_ne_zero, ↓reduceIte]
            refine ⟨by decide, by decide, fun term ht => ?_⟩
            simp only [List.mem_singleton] at ht; subst ht
            refine ⟨by decide, fun i => ?_, fun h1 => ?_, fun f hf => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                factorVarVec, ↓reduceIte, v0, v1]
              by_cases hi : i.1 < 20 <;> simp [hi]
            · exfalso
              have hvc : varCard v1 = 40 := by simp [varCard, v1]
              omega
            · simp only [List.mem_singleton] at hf; subst hf
              refine ⟨by decide, fun _ => ?_⟩
              simp only [↓reduceIte]
              have h0 : varCard v0 = 20 := by
                simp only [varCard, v0]
                have hfilt : (Finset.univ.filter fun i : Fin 40 => i.1 < 20).card = 20 := by decide
                calc ∑ i : Fin 40, (if i.1 < 20 then 1 else 0)
                    = ∑ _i ∈ Finset.univ.filter (fun i : Fin 40 => i.1 < 20), 1 := by
                      rw [Finset.sum_filter]
                  _ = 20 := by simp [hfilt]
              have h1 : varCard v1 = 40 := by simp [varCard, v1]
              rw [h0, h1] }
    let t := 4
    let S := varCard (B.varsVec ⟨0, by decide⟩)
    let V := varCard (B.varsVec ⟨1, by decide⟩)
    (V = 10 * t ∧ S = 5 * t ∧ 3 * t / 4 ≤ S ∧ ¬ S ≤ t / 2) ∧
    (4 * S + t < 4 * V ∧ phiList B t [.inl ⟨0, by decide⟩] + t ≤ phiAtom B t (.inl ⟨1, by decide⟩)) := by
  intro v0 v1 B t S V
  have hS : S = 20 := by
    have hfilt : (Finset.univ.filter fun i : Fin 40 => i.1 < 20).card = 20 := by decide
    change varCard v0 = 20
    calc ∑ i : Fin 40, (if i.1 < 20 then 1 else 0)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin 40 => i.1 < 20), 1 := by rw [Finset.sum_filter]
      _ = 20 := by simp [hfilt]
  have hV : V = 40 := by
    change varCard v1 = 40
    simp [varCard, v1]
  have hgt4 : 4 < varCard (B.varsVec ⟨1, by decide⟩) := by change 4 < V; omega
  have hphi := kos19_e7_phi_drop B (t := 4) (by decide) (g := ⟨1, by decide⟩) hgt4
    (term := (1, [.inl ⟨0, by decide⟩])) (by simp [B])
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, hphi⟩⟩

/-- **`[KOS19-E3]` Kernel-Checked Tight Box Witness (`2^t` vs `2^{k*t}`):**
on `k = 2, n = 5, v = fun _ => 1` (`t = 5`), `IsMultiKicVec 2 v` and `varCard v = 5`, while
`(boxExps v).length = 32 = 2^5 < 2^(2*5) = 1024`; on `v' = fun _ => 2` (`t = 10`),
`(boxExps v').length = 243 ≤ 1024 = 2^10 < 2^(2*10)`. -/
theorem kos19_erratum_e3_tight_box_witness :
    let v1 : Fin 5 → Nat := fun _ => 1
    let v2 : Fin 5 → Nat := fun _ => 2
    (IsMultiKicVec 2 v1 ∧ varCard v1 = 5 ∧ (boxExps v1).length = 32 ∧ 32 < 2 ^ (2 * 5)) ∧
    (IsMultiKicVec 2 v2 ∧ varCard v2 = 10 ∧ (boxExps v2).length = 243 ∧
      243 ≤ 2 ^ 10 ∧ 2 ^ 10 < 2 ^ (2 * 10)) := by
  intro v1 v2
  have hv1_len : (boxExps v1).length = 32 := by
    unfold boxExps activeVars
    rw [boxExpsOn_length]
    decide
  have hv2_len : (boxExps v2).length = 243 := by
    unfold boxExps activeVars
    rw [boxExpsOn_length]
    decide
  refine ⟨⟨fun _ => by decide, by simp [varCard, v1], hv1_len, by decide⟩,
    ⟨fun _ => by decide, by simp [varCard, v2], hv2_len, by decide, by decide⟩⟩

end PNP.KOS19DepthDeltaReductionCore
