/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.GHKK16StabilityGadgetsAndBoundsTheorem
import PNP.NaturalProofsBarrier

/-!
# Explicit `5`-Bit `1`-Stable `g_1^{st}`, `§5` Tightness, & `§4` Gate-Elimination Natural Proofs Bridge
Module 3 of the 0-BB formalization of Golovnev–Hirsch–Knop–Kulikov (*MFCS '16*, `10.4230/LIPIcs.MFCS.2016.46`;
*JCSS '18*, `10.1016/j.jcss.2018.04.005`; ECCC TR16-119):
1. Kernel-checked 11-gate `5`-input `1`-stable function `g_1^{st}` (`Lemma 4` & `Cor 3`, `[GHKK16-E5]`).
2. Sharp `§5` `\sqrt{cN}/2`-vs-`\lceil N/2\rceil` trivialization tightness
   (`MAJ_{2t+1}` vs Petrov 2-case UB, `[GHKK16-E6]`).
3. `§4` effective gate-elimination → `NaturalProofsBarrier` bridge via syntactic `OracleCircuit` → `B_2` compilation.
-/

set_option autoImplicit false
namespace PNP.GHKK16
open PNP.NearMaxCircuitAndLinearBounds PNP.NaturalProofsBarrier PNP.ConstructiveKarpLipton

/-! ## Section 1: Kernel-Checked 11-Gate `5`-Input `1`-Stable `g_1^{st}` (`Lemma 4` & `Cor 3`, `[GHKK16-E5]`) -/
/-- Explicit `32`-entry truth table (`x₀ + 2*x₁ + 4*x₂ + 8*x₃ + 16*x₄`) of `g_1^{st}` (Appendix A). -/
def g1stBits : List Bool :=
  [false, false, false, false, false, false, true, true,
   false, true, false, true, true, true, true, false,
   false, true, true, true, false, true, true, false,
   false, true, true, false, true, false, false, false]
/-- Pack a `5`-bit Boolean vector into `Fin 32` (LSB first). -/
def pack5Fin (x : Fin 5 → Bool) : Fin 32 :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat, by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide⟩
/-- Unpack `Fin 32` to a `5`-bit Boolean vector (LSB first). -/
def unpack5Fin (idx : Fin 32) (k : Fin 5) : Bool := (idx.val / 2 ^ k.val) % 2 == 1
private theorem pack5Fin_unpack5Fin (idx : Fin 32) : pack5Fin (unpack5Fin idx) = idx := by
  revert idx; decide
private theorem unpack5Fin_pack5Fin (x : Fin 5 → Bool) : unpack5Fin (pack5Fin x) = x := by
  have hdec : ∀ a b c d e : Bool, ∀ k : Fin 5,
      unpack5Fin (pack5Fin fun i : Fin 5 => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e) k =
        (match k.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e) := by decide
  have hx : x = fun i : Fin 5 =>
      match i.val with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | _ => x 4 := by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  funext k; conv_lhs => rw [hx]
  rw [hdec (x 0) (x 1) (x 2) (x 3) (x 4) k]
  match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
/-- Explicit `5`-input `1`-stable Boolean function `g_1^{st}` from GHKK16 Appendix A. -/
def g1stFn : BoolFn 5 := fun x => g1stBits.getD (pack5Fin x).val false
/-- Explicit `11`-gate `B_2` circuit computing `g_1^{st}` (gates `g₁..g₁₁` on wires `5..15`). -/
def g1stB2Circuit : B2Circuit :=
  let andNot := B2Op.mk false false true false
  ⟨5, [⟨.xorOp, 1, 2⟩, ⟨.xorOp, 2, 3⟩, ⟨.xorOp, 0, 2⟩, ⟨.xorOp, 1, 4⟩,
       ⟨.orOp, 6, 8⟩, ⟨.orOp, 3, 4⟩, ⟨.andOp, 3, 8⟩,
       ⟨andNot, 5, 11⟩, ⟨andNot, 10, 7⟩, ⟨andNot, 9, 13⟩, ⟨.xorOp, 12, 14⟩], .wire 15 false⟩
/-- `g1stB2Circuit` has exact gate size `11`. -/
theorem g1stB2Circuit_size : g1stB2Circuit.size = 11 := rfl
/-- Decidable truth-table match checker between `g1stB2Circuit` and `g1stFn` across all `32` inputs. -/
def g1stCircuitMatchesFnOk : Bool :=
  (List.finRange 32).all fun idx => g1stB2Circuit.eval (wordOfVec (unpack5Fin idx)) == g1stFn (unpack5Fin idx)
/-- Kernel `decide` proof that `g1stB2Circuit` matches `g1stFn` on all `32` inputs. -/
theorem g1stCircuitMatchesFnOk_true : g1stCircuitMatchesFnOk = true := by decide
/-- `g1stB2Circuit` is well-formed and computes `g1stFn`. -/
theorem g1stB2Circuit_computes : ComputesB2Vec g1stB2Circuit g1stFn := by
  refine ⟨B2Circuit.wellFormed_of_forall rfl (by decide), rfl, fun x => ?_⟩
  have hmem : pack5Fin x ∈ List.finRange 32 := List.mem_finRange _
  have hok := List.all_eq_true.mp g1stCircuitMatchesFnOk_true (pack5Fin x) hmem
  rw [beq_iff_eq] at hok; simpa [unpack5Fin_pack5Fin] using hok
/-- Explicit `20`-entry `(y₀, j) ↦ (c₁, c₂, c₃)` witness table on complement `Fin 5 \ {y₀, j}` (`v₁ < v₂ < v₃`). -/
def g1stWitnessVals (y₀ j : Fin 5) : Bool × Bool × Bool :=
  match y₀.val, j.val with
  | 0, 1 => (false, true, false)  | 0, 2 => (false, false, true)
  | 0, 3 => (false, false, true)  | 0, 4 => (false, false, true)
  | 1, 0 => (true, false, false)  | 1, 2 => (false, false, true)
  | 1, 3 => (false, false, true)  | 1, 4 => (false, true, false)
  | 2, 0 => (true, false, false)  | 2, 1 => (false, true, false)
  | 2, 3 => (false, true, false)  | 2, 4 => (false, false, true)
  | 3, 0 => (false, true, false)  | 3, 1 => (true, false, false)
  | 3, 2 => (true, false, false)  | 3, 4 => (false, false, true)
  | 4, 0 => (true, false, false)  | 4, 1 => (true, false, false)
  | 4, 2 => (true, false, false)  | 4, 3 => (false, true, false)
  | _, _ => (false, false, false)
/-- Construct `5`-bit input setting `y₀ ↦ b0`, `j ↦ b1`, and sorted `{0..4} \ {y₀, j}` to `c`. -/
def assignWith3Witness (y₀ j : Fin 5) (b0 b1 : Bool) (c : Bool × Bool × Bool) (k : Fin 5) : Bool :=
  if k = y₀ then b0 else if k = j then b1
  else match ((List.finRange 5).filter fun r => r.val < k.val && r != y₀ && r != j).length with
    | 0 => c.1 | 1 => c.2.1 | _ => c.2.2
/-- Decidable `20`-pair `(80`-case) verifier certifying `g1stFn` equals `x_{y₀}` on all pairs `y₀ ≠ j`. -/
def g1st20PairTableOk : Bool :=
  (List.finRange 5).all fun y₀ => (List.finRange 5).all fun j =>
    !(y₀ != j) || ([false, true].all fun b0 => [false, true].all fun b1 =>
      g1stFn (assignWith3Witness y₀ j b0 b1 (g1stWitnessVals y₀ j)) == b0)
/-- Kernel `decide` proof verifying the full `20`-pair Appendix A table for `g1stFn`. -/
theorem g1st20PairTableOk_true : g1st20PairTableOk = true := by decide
/-- `g1stFn` is `1`-stable (`MStable 1 g1stFn`). -/
theorem g1stFn_mStable : MStable 1 g1stFn := by
  intro Y y₀ hY hy₀
  have hex : ∃ j : Fin 5, j ≠ y₀ ∧ ∀ k ∈ Y, k = y₀ ∨ k = j := by
    by_cases h1 : (Y.erase y₀).Nonempty
    · obtain ⟨j, hj⟩ := h1; have hne : j ≠ y₀ := (Finset.mem_erase.mp hj).1
      have hjY : j ∈ Y := (Finset.mem_erase.mp hj).2
      have hsub : ({y₀, j} : Finset (Fin 5)) ⊆ Y := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hy₀
        · rcases Finset.mem_singleton.mp hz' with rfl; exact hjY
      have hcard2 : ({y₀, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hne.symm
      have heqY : ({y₀, j} : Finset (Fin 5)) = Y := Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨j, hne, fun k hk => ?_⟩
      rw [← heqY, Finset.mem_insert, Finset.mem_singleton] at hk; exact hk
    · refine ⟨⟨(y₀.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, fun he => by
        have hv := congrArg Fin.val he; simp only at hv; omega, fun k hk => Or.inl ?_⟩
      by_contra hne; exact h1 ⟨k, Finset.mem_erase.mpr ⟨hne, hk⟩⟩
  obtain ⟨j, hne, hcov⟩ := hex
  let τ : {k : Fin 5 // k ∉ Y} → Bool :=
    fun k => assignWith3Witness y₀ j false false (g1stWitnessVals y₀ j) k.val
  refine ⟨τ, false, fun y => ?_⟩
  have hpatch : patchSubset Y τ y =
      assignWith3Witness y₀ j (y ⟨y₀, hy₀⟩) (patchSubset Y τ y j) (g1stWitnessVals y₀ j) := by
    funext k; by_cases hky : k = y₀
    · subst hky; simp [patchSubset, assignWith3Witness, hy₀]
    · by_cases hkj : k = j
      · subst hkj; simp [assignWith3Witness, hne]
      · have hkY : k ∉ Y := fun hm => (hcov k hm).elim hky hkj
        simp [patchSubset, assignWith3Witness, τ, hkY, hky, hkj]
  rw [hpatch]
  have hy0m := List.all_eq_true.mp g1st20PairTableOk_true y₀ (List.mem_finRange y₀)
  have hjm := List.all_eq_true.mp hy0m j (List.mem_finRange j)
  have hne_b : (y₀ != j) = true := bne_iff_ne.mpr hne.symm
  simp only [hne_b, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hjm
  rcases Bool.eq_false_or_eq_true (y ⟨y₀, hy₀⟩) with hb0 | hb0 <;>
    rcases Bool.eq_false_or_eq_true (patchSubset Y τ y j) with hb1 | hb1 <;>
    rw [hb0, hb1, Bool.xor_false]
  · exact hjm.2.2
  · exact hjm.2.1
  · exact hjm.1.2
  · exact hjm.1.1
/-- **Lemma 4 (GHKK16, Kernel-Checked 11-Gate `1`-Stable `g_1^{st}`, `[GHKK16-E5]`):**
`g1stFn` on `5` inputs is `1`-stable with `minB2Gates g1stFn ≤ 11`. -/
theorem ghkk16_lemma4 : MStable 1 g1stFn ∧ minB2Gates g1stFn ≤ 11 :=
  ⟨g1stFn_mStable, le_trans (minB2Gates_le_size g1stB2Circuit_computes) (le_of_eq g1stB2Circuit_size)⟩
/-- **Corollary 3 (GHKK16, `11n` / `11 + α` Explicit `1`-Substitution Barrier, `[GHKK16-E5]`):**
For any `h : BoolFn n`, `f = h ⋄ g1stFn` satisfies `gates(h) ≤ gates(f) ≤ gates(h) + 11*n` and
for every `1`-substitution `ρ` and `α ≥ 0`, `μ_α(f) - μ_α(f|_ρ) ≤ 11 + α`. -/
theorem ghkk16_corollary3 {n : Nat} (h : BoolFn n) :
    let f := gadgetComp h g1stFn
    (minB2Gates h ≤ minB2Gates f ∧ minB2Gates f ≤ minB2Gates h + 11 * n) ∧
    ∀ {α : ℝ}, 0 ≤ α → ∀ ρ : Subst (n * 5), ρ.R.card ≤ 1 →
      fnMuAlpha α f - fnMuAlpha α (restrictFn f ρ) ≤ 11 + α := by
  have hsand := gates_gadgetComp_sandwich h (mStable_surj (by decide) g1stFn_mStable)
  have h11 : minB2Gates g1stFn ≤ 11 := ghkk16_lemma4.2
  refine ⟨⟨hsand.1, le_trans hsand.2 (Nat.add_le_add_left (Nat.mul_le_mul_right n h11) _)⟩,
    fun hα ρ hR => ?_⟩
  have ht2 := ghkk16_theorem2_repaired (by decide : 1 + 1 ≤ 5) hα h g1stFn_mStable ρ hR
  simp only [Nat.cast_one, one_mul] at ht2
  have h11r : (minB2Gates g1stFn : ℝ) ≤ 11 := by exact_mod_cast h11
  linarith

/-! ## Section 2: Sharp `§5` `\sqrt{cN}/2`-vs-`\lceil N/2\rceil` Trivialization Tightness (`[GHKK16-E6]`) -/
/-- Predicate that `f|_ρ` is constant on all surviving-variable assignments. -/
noncomputable def ConstOnSubst {N : Nat} (f : BoolFn N) (ρ : Subst N) : Prop :=
  ∃ c : Bool, ∀ y : Fin (N - ρ.R.card) → Bool, restrictFn f ρ y = c
/-- **Petrov's Constructive `⌈N/2⌉`-Substitution Trivialization (`§5`, `[GHKK16-E6]`):**
Every `BoolFn N` admits a substitution `ρ` of at most `(N + 1) / 2` variables forcing `f|_ρ` constant. -/
theorem petrov_trivialize_ub {N : Nat} (f : BoolFn N) :
    ∃ ρ : Subst N, ρ.R.card ≤ (N + 1) / 2 ∧ ConstOnSubst f ρ := by
  classical
  let h := N / 2
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < h
  let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N => h ≤ i.val
  have hA_card : A.card = h := by
    have hbij : A.card = (Finset.univ : Finset (Fin h)).card :=
      Finset.card_bij (fun i _ => ⟨i.val, by simp [A] at *; omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => Fin.ext (by simpa using congrArg (@Fin.val h) he))
        (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.div_le_self N 2)⟩, by simp [A, j.isLt], Fin.ext rfl⟩)
    simpa using hbij
  have hB_card : B.card = N - h := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ ha hb => by omega
    have hun : A ∪ B = Finset.univ := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.lt_or_ge i.val h)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hA_card] at hsum; omega
  by_cases hfix : ∃ (a : {i : Fin N // i ∈ A} → Bool) (c : Bool),
      ∀ (b : {i : Fin N // i ∉ A} → Bool), f (patchSubset A b a) = c
  · obtain ⟨a₀, c, hc⟩ := hfix
    refine ⟨⟨A, fun i _ => if hi : i ∈ A then a₀ ⟨i, hi⟩ else false⟩,
      by simp only [hA_card]; omega, c, fun y => ?_⟩
    have heq : evalSubst ⟨A, fun i _ => if hi : i ∈ A then a₀ ⟨i, hi⟩ else false⟩
        (fun j => y (survEquiv A j)) =
        patchSubset A (fun j => y (survEquiv A j)) a₀ := by
      funext i; dsimp only [evalSubst, patchSubset]; by_cases hi : i ∈ A <;> simp [hi]
    dsimp only [restrictFn]; rw [heq]; exact hc _
  · push Not at hfix
    have htrue : ∀ a : {i : Fin N // i ∉ B} → Bool,
        ∃ b : {i : Fin N // i ∈ B} → Bool, f (patchSubset B a b) = true := by
      intro a
      let a' : {i : Fin N // i ∈ A} → Bool := fun i => a ⟨i.val, fun hm => by
        have h1 := (Finset.mem_filter.mp i.property).2
        have h2 := (Finset.mem_filter.mp hm).2; omega⟩
      obtain ⟨b, hb⟩ := hfix a' false
      refine ⟨fun i => b ⟨i.val, fun hm => by
        have h1 := (Finset.mem_filter.mp i.property).2
        have h2 := (Finset.mem_filter.mp hm).2; omega⟩, ?_⟩
      have heq : patchSubset B a (fun i => b ⟨i.val, fun hm => by
          have h1 := (Finset.mem_filter.mp i.property).2
          have h2 := (Finset.mem_filter.mp hm).2; omega⟩) = patchSubset A b a' := by
        funext i; dsimp only [patchSubset, a']; by_cases hi : i.val < h
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hiB : i ∉ B := fun hm => by have := (Finset.mem_filter.mp hm).2; omega
          simp [hiA, hiB]
        · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hiA : i ∉ A := fun hm => by have := (Finset.mem_filter.mp hm).2; omega
          simp [hiA, hiB]
      rw [heq]; exact Bool.eq_true_of_not_eq_false hb
    let bChoice : ({i : Fin N // i ∉ B} → Bool) → ({i : Fin N // i ∈ B} → Bool) :=
      fun a => Classical.choose (htrue a)
    refine ⟨⟨B, fun i a => if hi : i ∈ B then bChoice a ⟨i, hi⟩ else false⟩,
      by simp only [hB_card]; omega, true, fun y => ?_⟩
    have heq : evalSubst ⟨B, fun i a => if hi : i ∈ B then bChoice a ⟨i, hi⟩ else false⟩
        (fun j => y (survEquiv B j)) =
        patchSubset B (fun j => y (survEquiv B j)) (bChoice fun j => y (survEquiv B j)) := by
      funext i; dsimp only [evalSubst, patchSubset]; by_cases hi : i ∈ B <;> simp [hi]
    dsimp only [restrictFn]; rw [heq]; exact Classical.choose_spec (htrue _)
/-- **Lower Tightness of Petrov's Bound (`§5`, `[GHKK16-E6]`):**
`MAJ_{2t+1}` is NEVER trivialized by any substitution `ρ` of at most `t` variables (`⌈(2t+1)/2⌉ - 1`). -/
theorem majOddFn_not_trivialized_le (t : Nat) (ρ : Subst (2 * t + 1)) (hR : ρ.R.card ≤ t) :
    ¬ ConstOnSubst (majOddFn t) ρ := by
  rintro ⟨c, hc⟩
  have h0 := hc (fun _ => false); have h1 := hc (fun _ => true)
  have hf : restrictFn (majOddFn t) ρ (fun _ => false) = false := by
    dsimp only [restrictFn, majOddFn]; apply decide_eq_false; intro hle
    have hsub : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalSubst ρ (fun _ => false) i = true) ⊆ ρ.R := by
      intro i hi; by_contra hiR
      have := (Finset.mem_filter.mp hi).2; simp [evalSubst, hiR] at this
    have hc0 := Finset.card_le_card hsub; omega
  have ht : restrictFn (majOddFn t) ρ (fun _ => true) = true := by
    dsimp only [restrictFn, majOddFn]; apply decide_eq_true
    have hsub : Finset.univ \ ρ.R ⊆ Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalSubst ρ (fun _ => true) i = true := by
      intro i hi; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hi ⊢
      simp [evalSubst, hi]
    have hc1 := Finset.card_le_card hsub
    have hds := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * t + 1))) ρ.R
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hds; omega
  rw [hf] at h0; rw [ht] at h1; rw [← h0] at h1; exact Bool.false_ne_true h1.symm
/-- **§5 `\sqrt{cN}/2` vs `\lceil N/2\rceil` Trivialization Tightness (`[GHKK16-E6]`):**
For `d, t ≥ 1` (`c = 1/d`, `m = t`, `n = 2*d*t`, `N = n*(2m+1)`), `f = h ⋄ MAJ_{2t+1}` resists any
`m`-substitution with `O(N)` gate loss while `m = Θ(\sqrt{N/d}/2)`, whereas Petrov trivializes every `f`
in `≤ ⌈N/2⌉` substitutions (`MAJ_{2t+1}` tightly proves `⌈N/2⌉` is optimal). -/
theorem ghkk16_sec5_sqrt_scaling_gap {d t : Nat} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (h : BoolFn (2 * d * t)) :
    let m := t; let N := (2 * d * t) * (2 * m + 1); let f := gadgetComp h (majOddFn m)
    (4 * d * m ^ 2 ≤ N ∧ N ≤ 6 * d * m ^ 2) ∧
    (Real.sqrt ((N : ℝ) / d) / 3 ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.sqrt ((N : ℝ) / d) / 2) ∧
    (∀ ρ : Subst N, ρ.R.card ≤ m →
      (minB2Gates f : ℝ) - (minB2Gates (restrictFn f ρ) : ℝ) ≤ 27 * (N : ℝ)) ∧
    (∀ g : BoolFn N, ∃ ρ : Subst N, ρ.R.card ≤ (N + 1) / 2 ∧ ConstOnSubst g ρ) ∧
    (∀ u : Nat, ∀ ρ : Subst (2 * u + 1), ρ.R.card ≤ u → ¬ ConstOnSubst (majOddFn u) ρ) := by
  dsimp only
  let N := (2 * d * t) * (2 * t + 1); let f := gadgetComp h (majOddFn t)
  have hm_pos : 0 < t := ht
  have hl1 := ghkk16_lemma1 hm_pos h
  have hlo : 4 * d * t ^ 2 ≤ N := by
    have hmul : 2 * t ≤ 2 * t + 1 := by omega
    calc 4 * d * t ^ 2 = (2 * d * t) * (2 * t) := by ring
      _ ≤ (2 * d * t) * (2 * t + 1) := Nat.mul_le_mul_left _ hmul
  have hhi : N ≤ 6 * d * t ^ 2 := by
    have hmul : 2 * t + 1 ≤ 3 * t := by omega
    calc N = (2 * d * t) * (2 * t + 1) := rfl
      _ ≤ (2 * d * t) * (3 * t) := Nat.mul_le_mul_left _ hmul
      _ = 6 * d * t ^ 2 := by ring
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hmr : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hsq_lo : 4 * (t : ℝ) ^ 2 ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ hdr]; have h1 : ((4 * d * t ^ 2 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
    push_cast at h1; linarith
  have hsq_hi : (N : ℝ) / d ≤ 9 * (t : ℝ) ^ 2 := by
    rw [div_le_iff₀ hdr]; have h2 : (N : ℝ) ≤ (6 : ℝ) * d * (t : ℝ) ^ 2 := by exact_mod_cast hhi
    nlinarith [sq_nonneg (t : ℝ)]
  have hrt_lo : Real.sqrt ((N : ℝ) / d) ≤ 3 * (t : ℝ) := by
    have hs := Real.sqrt_le_sqrt hsq_hi
    rw [show 9 * (t : ℝ) ^ 2 = (3 * (t : ℝ)) ^ 2 by ring, Real.sqrt_sq (by linarith)] at hs; exact hs
  have hrt_hi : 2 * (t : ℝ) ≤ Real.sqrt ((N : ℝ) / d) := by
    have hs := Real.sqrt_le_sqrt hsq_lo
    rw [show 4 * (t : ℝ) ^ 2 = (2 * (t : ℝ)) ^ 2 by ring, Real.sqrt_sq (by linarith)] at hs; exact hs
  refine ⟨⟨hlo, hhi⟩, ⟨by linarith, by linarith⟩, fun ρ hR => ?_, fun g => petrov_trivialize_ub g,
    fun u ρ hRu => majOddFn_not_trivialized_le u ρ hRu⟩
  have hdrop := hl1.2.2.2 ρ hR
  have hclog : Nat.clog 2 (2 * t + 1) ≤ 2 * t + 1 := by
    have hp : Nat.clog 2 (2 * t + 1) < 2 ^ Nat.clog 2 (2 * t + 1) := Nat.lt_pow_self (by omega : 1 < 2)
    by_contra hgt
    have hbig : 2 * t + 1 < Nat.clog 2 (2 * t + 1) := by omega
    have hm1 : 2 ≤ 2 * t + 1 := by omega
    have hprev := Nat.pow_pred_clog_lt_self (b := 2) (by omega) (x := 2 * t + 1) hm1
    rw [Nat.pred_eq_sub_one] at hprev
    have hge : 2 * t + 1 ≤ Nat.clog 2 (2 * t + 1) - 1 := by omega
    have hpow : 2 * t + 1 < 2 ^ (Nat.clog 2 (2 * t + 1) - 1) :=
      lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (Nat.pow_le_pow_right (by omega) hge)
    omega
  have hbm : (5 * (2 * t + 1) + 4 * Nat.clog 2 (2 * t + 1)) * t ≤ 27 * N := by
    have h1 : 5 * (2 * t + 1) + 4 * Nat.clog 2 (2 * t + 1) ≤ 9 * (2 * t + 1) := by omega
    have h2 : (5 * (2 * t + 1) + 4 * Nat.clog 2 (2 * t + 1)) * t ≤ 9 * (2 * t + 1) * t :=
      Nat.mul_le_mul_right t h1
    have h3 : 9 * (2 * t + 1) * t ≤ 27 * t ^ 2 := by
      have : 2 * t + 1 ≤ 3 * t := by omega
      calc 9 * (2 * t + 1) * t ≤ 9 * (3 * t) * t := by nlinarith
        _ = 27 * t ^ 2 := by ring
    have h4 : t ^ 2 ≤ 4 * d * t ^ 2 := by nlinarith [Nat.one_le_iff_ne_zero.mpr (by omega : d ≠ 0)]
    omega
  have hbm_r : ((5 * (2 * t + 1) + 4 * Nat.clog 2 (2 * t + 1) : Nat) : ℝ) * (t : ℝ) ≤ 27 * (N : ℝ) := by
    exact_mod_cast hbm
  exact le_trans hdrop hbm_r

/-! ## Section 3: `§4` Effective Gate-Elimination → `NaturalProofsBarrier` Bridge -/
/-- Sequential compiler from pure `OracleCircuit.Gate`s to `B2Circuit` preserving `emptyOracle` semantics. -/
def compileOracleGates (n : Nat) :
    List OracleCircuit.Gate → List B2Gate → List B2Out → List B2Gate × List B2Out
  | [], gs, outs => (gs, outs)
  | g :: rest, gs, outs =>
      match g with
      | .falsum => compileOracleGates n rest gs (outs ++ [.const false])
      | .verum => compileOracleGates n rest gs (outs ++ [.const true])
      | .input i => compileOracleGates n rest gs (outs ++ [.wire i false])
      | .neg i => compileOracleGates n rest gs (outs ++ [(outs.getD i (.const false)).applyNeg true])
      | .oracle _ => compileOracleGates n rest gs (outs ++ [.const false])
      | .conj i j =>
          let r := mkGateFromOut .andOp (outs.getD i (.const false)) (outs.getD j (.const false)) (n + gs.length)
          compileOracleGates n rest (gs ++ r.1) (outs ++ [r.2])
/-- Compile a pure `OracleCircuit.Circuit` to a `B2Circuit` with `≤ C.gates.length` gates. -/
def oracleCircuitToB2 (C : OracleCircuit.Circuit) : B2Circuit :=
  let res := compileOracleGates C.varCount C.gates [] []
  ⟨C.varCount, res.1, res.2.getD C.output (.const false)⟩
private theorem compileOracleGates_spec (n : Nat) (z : OracleCircuit.Word) (hz : z.length = n) :
    ∀ (rest : List OracleCircuit.Gate) (gs : List B2Gate) (outs : List B2Out) (prevVals : OracleCircuit.Word),
    (∀ i : Fin rest.length, (rest[i.val]).valid n (outs.length + i.val) = true) →
    GatesValid n gs → outs.length = prevVals.length → (∀ o ∈ outs, o.valid (n + gs.length) = true) →
    (∀ k : Nat, (outs.getD k (.const false)).eval (evalB2Gates gs (padInput n z)) =
      OracleCircuit.lookup prevVals k) →
    let res := compileOracleGates n rest gs outs
    res.1.length ≤ gs.length + rest.length ∧ GatesValid n res.1 ∧
    res.2.length = prevVals.length + rest.length ∧ (∀ o ∈ res.2, o.valid (n + res.1.length) = true) ∧
    ∀ k : Nat, (res.2.getD k (.const false)).eval (evalB2Gates res.1 (padInput n z)) =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rest prevVals) k
  | [], gs, outs, prevVals, _, hgv, hlen, hov, hev =>
      ⟨Nat.le_refl _, hgv, by simp [compileOracleGates, hlen], hov,
        fun k => by simpa [compileOracleGates, OracleCircuit.evalGates] using hev k⟩
  | g :: rest, gs, outs, prevVals, hval, hgv, hlen, hov, hev => by
      have hg0 : g.valid n outs.length = true := by simpa using hval ⟨0, by simp⟩
      have hrest_v : ∀ i : Fin rest.length, (rest[i.val]).valid n ((outs.length + 1) + i.val) = true := fun i => by
        rw [Nat.add_right_comm]; exact hval ⟨i.val + 1, by simp [i.isLt]⟩
      set vals := evalB2Gates gs (padInput n z)
      have hvals : vals.length = n + gs.length := by dsimp [vals]; rw [evalB2Gates_length, padInput_length]
      have hstep_append : ∀ (added : List B2Gate) (newOut : B2Out),
          added.length ≤ 1 → GatesValid (n + gs.length) added →
          newOut.valid (n + (gs ++ added).length) = true →
          newOut.eval (evalB2Gates (gs ++ added) (padInput n z)) = g.eval emptyOracle z prevVals →
          let res := compileOracleGates n rest (gs ++ added) (outs ++ [newOut])
          res.1.length ≤ gs.length + (g :: rest).length ∧ GatesValid n res.1 ∧
          res.2.length = prevVals.length + (g :: rest).length ∧
          (∀ o ∈ res.2, o.valid (n + res.1.length) = true) ∧
          ∀ k : Nat, (res.2.getD k (.const false)).eval (evalB2Gates res.1 (padInput n z)) =
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (g :: rest) prevVals) k := by
        intro added newOut had_l had_gv hno_v hno_ev
        have hov' : ∀ o ∈ outs ++ [newOut], o.valid (n + (gs ++ added).length) = true := fun o ho => by
          rcases List.mem_append.mp ho with h1 | h1
          · exact b2Out_valid_mono (by rw [List.length_append]; omega) (hov o h1)
          · rcases List.mem_singleton.mp h1 with rfl; exact hno_v
        have hev' : ∀ k : Nat, ((outs ++ [newOut]).getD k (.const false)).eval
            (evalB2Gates (gs ++ added) (padInput n z)) =
            OracleCircuit.lookup (prevVals ++ [g.eval emptyOracle z prevVals]) k := fun k => by
          rw [evalB2Gates_append]
          rcases lt_trichotomy k outs.length with hk | rfl | hk
          · have h1 : (outs ++ [newOut]).getD k (.const false) = outs.getD k (.const false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
            have h2 : outs.getD k (.const false) ∈ outs := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
              exact List.getElem_mem hk
            rw [h1, b2Out_eval_prefix (hvals ▸ hov _ h2) added vals le_rfl, hev k,
              lookup_append_left_lt (hlen ▸ hk)]
          · have h1 : (outs ++ [newOut]).getD outs.length (.const false) = newOut := by
              simp [List.getD_eq_getElem?_getD]
            rw [h1, ← evalB2Gates_append, hno_ev, lookup_append_singleton_eq hlen.symm]
          · have h1 : (outs ++ [newOut]).getD k (.const false) = .const false := by
              have hge : (outs ++ [newOut]).length ≤ k := by rw [List.length_append, List.length_singleton]; omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
            have hge2 : (prevVals ++ [g.eval emptyOracle z prevVals]).length ≤ k := by
              rw [List.length_append, List.length_singleton]; omega
            rw [h1]; simp only [B2Out.eval, OracleCircuit.lookup, List.getElem?_eq_none hge2]; rfl
        have hih := compileOracleGates_spec n z hz rest (gs ++ added) (outs ++ [newOut])
          (prevVals ++ [g.eval emptyOracle z prevVals])
          (fun i => by rw [List.length_append, List.length_singleton]; exact hrest_v i)
          (gatesValid_append hgv had_gv)
          (by rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton, hlen])
          hov' hev'
        refine ⟨by rw [List.length_cons]; have := hih.1; rw [List.length_append] at this; omega, hih.2.1,
          by rw [List.length_cons]; have := hih.2.2.1
             rw [List.length_append, List.length_singleton] at this; omega, hih.2.2.2.1, hih.2.2.2.2⟩
      cases g with
      | falsum =>
          dsimp only [compileOracleGates]
          simpa only [List.append_nil] using hstep_append [] (.const false) (by simp) (fun _ hi => by cases hi) rfl rfl
      | verum =>
          dsimp only [compileOracleGates]
          simpa only [List.append_nil] using hstep_append [] (.const true) (by simp) (fun _ hi => by cases hi) rfl rfl
      | input i =>
          have hi : i < n := by simpa [OracleCircuit.Gate.valid] using hg0
          have hp : (B2Out.wire i false).eval (evalB2Gates (gs ++ []) (padInput n z)) =
              (OracleCircuit.Gate.input i).eval emptyOracle z prevVals := by
            rw [List.append_nil]; dsimp only [B2Out.eval, OracleCircuit.Gate.eval]
            rw [evalB2Gates_prefix gs (padInput n z) (by rw [padInput_length]; exact hi),
              lookup_padInput z hi, Bool.xor_false]
          dsimp only [compileOracleGates]
          simpa only [List.append_nil] using hstep_append [] (.wire i false) (by simp)
            (fun _ hi => by cases hi) (by simp [B2Out.valid]; omega) hp
      | neg i =>
          have hi : i < outs.length := by simpa [OracleCircuit.Gate.valid] using hg0
          let oi := outs.getD i (.const false)
          have hoi_mem : oi ∈ outs := by
            simp only [oi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact List.getElem_mem hi
          have hp : (oi.applyNeg true).eval (evalB2Gates (gs ++ []) (padInput n z)) =
              (OracleCircuit.Gate.neg i).eval emptyOracle z prevVals := by
            rw [List.append_nil, b2Out_eval_applyNeg, hev i]; dsimp only [OracleCircuit.Gate.eval]
            cases OracleCircuit.lookup prevVals i <;> rfl
          dsimp only [compileOracleGates]
          simpa only [List.append_nil] using hstep_append [] (oi.applyNeg true) (by simp)
            (fun _ h => by cases h) (by rw [List.append_nil]; exact b2Out_applyNeg_valid true (hov oi hoi_mem)) hp
      | oracle _ =>
          dsimp only [compileOracleGates]
          simpa only [List.append_nil] using hstep_append [] (.const false) (by simp) (fun _ h => by cases h) rfl rfl
      | conj i j =>
          have hij : i < outs.length ∧ j < outs.length := by simpa [OracleCircuit.Gate.valid] using hg0
          let oi := outs.getD i (.const false); let oj := outs.getD j (.const false)
          have hoi_m : oi ∈ outs := by
            simp only [oi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij.1, Option.getD_some]
            exact List.getElem_mem hij.1
          have hoj_m : oj ∈ outs := by
            simp only [oj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij.2, Option.getD_some]
            exact List.getElem_mem hij.2
          have hoi_v := hvals ▸ hov oi hoi_m; have hoj_v := hvals ▸ hov oj hoj_m
          set r := mkGateFromOut .andOp oi oj (n + gs.length)
          have hrg := hvals ▸ mkGateFromOut_gates_valid (op := .andOp) hoi_v hoj_v
          have hro := hvals ▸ mkGateFromOut_out_valid .andOp hoi_v hoj_v
          have hre := mkGateFromOut_eval .andOp oi oj vals
          rw [hvals] at hre
          refine hstep_append r.1 r.2 (mkGateFromOut_length_le _ _ _ _) hrg
            (by rw [List.length_append, ← Nat.add_assoc]; exact hro) ?_
          rw [evalB2Gates_append]; change r.2.eval (evalB2Gates r.1 vals) = _; rw [hre]
          dsimp only [oi, oj]; rw [hev i, hev j]; dsimp only [OracleCircuit.Gate.eval]
          cases OracleCircuit.lookup prevVals i <;> cases OracleCircuit.lookup prevVals j <;> rfl
/-- Correctness and exact gate bound `(oracleCircuitToB2 C).size ≤ C.gates.length` for pure circuits. -/
theorem oracleCircuitToB2_spec {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (oracleCircuitToB2 C).WellFormed ∧ (oracleCircuitToB2 C).varCount = C.varCount ∧
    (oracleCircuitToB2 C).size ≤ C.gates.length ∧
    ∀ z : OracleCircuit.Word, z.length = C.varCount → (oracleCircuitToB2 C).eval z = evalPure C z := by
  have h0 := compileOracleGates_spec C.varCount (List.replicate C.varCount false) (List.length_replicate)
    C.gates [] [] [] (fun i => by simpa using hwf.2 i) (fun _ hi => by cases hi) rfl
    (fun _ h => by cases h) (fun _ => by simp [B2Out.eval, OracleCircuit.lookup])
  set res := compileOracleGates C.varCount C.gates [] []
  have hout_m : res.2.getD C.output (.const false) ∈ res.2 := by
    have hk : C.output < res.2.length := by rw [h0.2.2.1]; simpa using hwf.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk
  refine ⟨B2Circuit.wellFormed_of_forall (h0.2.2.2.1 _ hout_m) (fun i hi => h0.2.1 i hi), rfl,
    by simpa [oracleCircuitToB2, B2Circuit.size] using h0.1, fun z hz => ?_⟩
  have hz' := compileOracleGates_spec C.varCount z hz C.gates [] [] []
    (fun i => by simpa using hwf.2 i) (fun _ hi => by cases hi) rfl (fun _ h => by cases h)
    (fun _ => by simp [B2Out.eval, OracleCircuit.lookup])
  exact hz'.2.2.2.2 C.output
/-- Strict bound `(oracleCircuitToB2 C).size < (OracleCircuit.encode C).length`. -/
theorem oracleCircuitToB2_size_lt_encode {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (oracleCircuitToB2 C).size < (OracleCircuit.encode C).length := by
  have h1 := (oracleCircuitToB2_spec hwf).2.2.1
  have h2 : C.gates.length < (OracleCircuit.encode C).length := by
    simp [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]; omega
  exact lt_of_le_of_lt h1 h2
/-- Encode a `BoolFn n` as a canonical `2^n`-bit truth-table word matching `circuitTable`. -/
def fnToTruthTable {n : Nat} (f : BoolFn n) : OracleCircuit.Word :=
  (wordsOfLen n).map fun z => f (vecOfWord z)
/-- On any `n`-input `C`, `fnToTruthTable` of `(oracleCircuitToB2 C).eval ∘ wordOfVec` equals `circuitTable n C`. -/
theorem fnToTruthTable_oracleB2_eq_circuitTable {n : Nat} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) :
    fnToTruthTable (fun x : Fin n → Bool => (oracleCircuitToB2 C).eval (wordOfVec x)) = circuitTable n C := by
  dsimp only [fnToTruthTable, circuitTable]
  refine List.map_congr_left fun z hz => ?_
  have hlen : z.length = n := (mem_wordsOfLen_iff n z).mp hz
  rw [wordOfVec_vecOfWord hlen]
  exact (oracleCircuitToB2_spec hwf).2.2.2 z (hvc ▸ hlen)
/-- Usefulness of `P` against `B_2` circuits of size `≤ G n`: `P` rejects every truth table with `minB2Gates ≤ G n`. -/
def UsefulAgainstB2Gates (P : TruthTableProperty) (G : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : BoolFn n, minB2Gates f ≤ G n → P n (fnToTruthTable f) = false
/-- Lower-bound usefulness (`≤ S n` `B_2` gates) implies `UsefulAgainstBitSize P S` for `OracleCircuit`. -/
theorem usefulAgainstBitSize_of_b2LB {P : TruthTableProperty} {S : Nat → Nat}
    (hB2 : UsefulAgainstB2Gates P S) : UsefulAgainstBitSize P S := by
  obtain ⟨n₀, hn₀⟩ := hB2
  refine ⟨n₀, fun n hn C hwf hvc hsz => ?_⟩
  let f : BoolFn n := fun x => (oracleCircuitToB2 C).eval (wordOfVec x)
  have hspec := oracleCircuitToB2_spec hwf
  have hcomp : ComputesB2Vec (oracleCircuitToB2 C) f := ⟨hspec.1, hspec.2.1.trans hvc, fun _ => rfl⟩
  have hle : minB2Gates f ≤ S n :=
    le_trans (minB2Gates_le_size hcomp) (le_of_lt (lt_of_lt_of_le (oracleCircuitToB2_size_lt_encode hwf) hsz))
  have hP := hn₀ n hn f hle
  rwa [fnToTruthTable_oracleB2_eq_circuitTable hwf hvc] at hP
/-- Effective `2^{O(n)}`-time measure threshold specification for `§4` gate elimination. -/
def EffectiveMeasureSpec (μ : Nat → OracleCircuit.Word → Nat) (thr : Nat → Nat) : Prop :=
  ∃ (decideThreshold : BinaryMachine.Program) (c_d k_d : Nat),
    ∀ (n : Nat) (T : OracleCircuit.Word), T.length = 2 ^ n →
      BinaryMachine.evaluate decideThreshold T (c_d * (T.length + 1) ^ k_d) =
        some (decide (thr n ≤ μ n T))
/-- Any property `P n T = decide (thr n ≤ μ n T)` backed by `EffectiveMeasureSpec` is `ConstructiveProperty`. -/
theorem constructiveProperty_of_effectiveMeasure {μ : Nat → OracleCircuit.Word → Nat} {thr : Nat → Nat}
    (hSpec : EffectiveMeasureSpec μ thr) :
    ConstructiveProperty (fun n T => decide (thr n ≤ μ n T)) :=
  hSpec
private theorem list_filter_nil_of_forall_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: tl, h => by
      have ha := h a List.mem_cons_self
      simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
      exact list_filter_nil_of_forall_false p tl fun b hb => h b (List.mem_cons_of_mem a hb)
/-- **§4 Barrier (Direct `NaturalProofsBarrier` Bridge):**
No large `ConstructiveProperty P` can prove `minB2Gates` lower bounds `> S n` when `PRFSecure F invDenom` holds. -/
theorem ghkk16_effective_gate_elim_natural_proofs_barrier
    {S invDenom : Nat → Nat} (F : PRFEnsemble S) (hSec : PRFSecure F invDenom) (P : TruthTableProperty) :
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstB2Gates P S) := by
  rintro ⟨hCons, hLarge, hB2⟩
  exact razborov_rudich_natural_proofs_barrier F hSec P ⟨hCons, hLarge, usefulAgainstBitSize_of_b2LB hB2⟩
/-- **§4 Linear-Gate PRF Barrier (`minB2Gates` threshold `G n`, e.g. `O(n)`):**
If `F : PRFEnsemble S` has `PRFSecure F invDenom` and its compiled `B_2` circuits have size `≤ G n`,
then no large constructive (`2^{O(n)}`-time) gate-elimination proof can prove `> G n` `B_2`-gate lower bounds. -/
theorem ghkk16_effective_gate_elim_linear_prf_barrier
    {S G invDenom : Nat → Nat} (F : PRFEnsemble S) (hSec : PRFSecure F invDenom)
    (hB2F : ∀ n s, (oracleCircuitToB2 (F.fn n s)).size ≤ G n) (P : TruthTableProperty) :
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstB2Gates P G) := by
  rintro ⟨⟨p_dist, c_d, k_d, hCons⟩, hLarge, ⟨n₀, hn₀⟩⟩
  apply hSec p_dist c_d k_d
  refine ⟨n₀, fun n hn => ?_⟩
  have hzero : prfHits F P n = 0 := by
    have hfa : ∀ s ∈ List.finRange (F.seedCount n), P n (circuitTable n (F.fn n s)) = false := fun s _ => by
      have hwf := F.wellFormed n s; have hvc := F.varCount_eq n s
      let f : BoolFn n := fun x => (oracleCircuitToB2 (F.fn n s)).eval (wordOfVec x)
      have hspec := oracleCircuitToB2_spec hwf
      have hcomp : ComputesB2Vec (oracleCircuitToB2 (F.fn n s)) f := ⟨hspec.1, hspec.2.1.trans hvc, fun _ => rfl⟩
      have hP := hn₀ n hn f (le_trans (minB2Gates_le_size hcomp) (hB2F n s))
      rwa [fnToTruthTable_oracleB2_eq_circuitTable hwf hvc] at hP
    simp only [prfHits, list_filter_nil_of_forall_false _ _ hfa, List.length_nil]
  have hgap : DistinguishesPRFWithInvAdvantage F P invDenom n := by
    unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap; dsimp only
    simp only [hzero, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hmul := Nat.mul_le_mul_right (F.seedCount n) (hLarge n)
    rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul; exact hmul
  have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits P n := by
    unfold uniformHits evalMachineProp; congr 1; refine List.filter_congr fun T hT => ?_
    rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hagree_prf : prfHits F (evalMachineProp p_dist c_d k_d) n = prfHits F P n := by
    unfold prfHits evalMachineProp; congr 1; refine List.filter_congr fun s _ => ?_
    rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hgap ⊢
  dsimp only at hgap ⊢; rwa [hagree_uni, hagree_prf]
/-- Unified Module 3 Capstone bundling `Lemma 4` / `Cor 3` (`g1st`), `§5` tightness, and `§4` barriers. -/
theorem ghkk16_module3_capstone :
    (MStable 1 g1stFn ∧ g1stB2Circuit.size = 11 ∧ ComputesB2Vec g1stB2Circuit g1stFn) ∧
    (∀ {n : Nat} (h : BoolFn n),
      minB2Gates h ≤ minB2Gates (gadgetComp h g1stFn) ∧
      minB2Gates (gadgetComp h g1stFn) ≤ minB2Gates h + 11 * n ∧
      ∀ {α : ℝ}, 0 ≤ α → ∀ ρ : Subst (n * 5), ρ.R.card ≤ 1 →
        fnMuAlpha α (gadgetComp h g1stFn) - fnMuAlpha α (restrictFn (gadgetComp h g1stFn) ρ) ≤ 11 + α) ∧
    (∀ {N : Nat} (g : BoolFn N), ∃ ρ : Subst N, ρ.R.card ≤ (N + 1) / 2 ∧ ConstOnSubst g ρ) ∧
    (∀ (u : Nat) (ρ : Subst (2 * u + 1)), ρ.R.card ≤ u → ¬ ConstOnSubst (majOddFn u) ρ) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty, ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstB2Gates P S)) :=
  ⟨⟨g1stFn_mStable, g1stB2Circuit_size, g1stB2Circuit_computes⟩,
   fun h => let hc := ghkk16_corollary3 h; ⟨hc.1.1, hc.1.2, hc.2⟩,
   fun g => petrov_trivialize_ub g,
   fun u ρ hu => majOddFn_not_trivialized_le u ρ hu,
   fun F hSec P => ghkk16_effective_gate_elim_natural_proofs_barrier F hSec P⟩

end PNP.GHKK16
