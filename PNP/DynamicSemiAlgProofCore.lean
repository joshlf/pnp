/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.AlgebraicProofCore

/-!
# Dynamic Semi-Algebraic Proof Systems (`LS_d`): Soundness & Composable DAG Gadgets

This module formalizes dynamic Lovász–Schrijver semi-algebraic proof systems `LS_d`
(`DynamicSemiAlgProof d`, `DynamicSemiAlgCNFProof d`, and `dynamicSemiAlgSystem d`) over
`MvPolynomial (Fin N) ℚ` following Atserias (*A Note on Semi-Algebraic Proofs and Gaussian
Elimination over Prime Fields*, `https://arxiv.org/abs/1502.03974`) and Grigoriev–Hirsch–Pasechnik
(*Complexity of Semi-Algebraic Proofs*, *Moscow Math. J.* 2(4):647–679, 2002,
`https://edwardahirsch.github.io/edwardahirsch/papers/02mmj.pdf`):

1. **Polynomial Size & Degree Measures (`Section 1`):**
   - Defines monomial-degree-weighted polynomial size `polyTermSize p := ∑ m ∈ p.support, (deg m + 1)`,
     proving subadditivity, submultiplicativity, and the degree-bounded monomial cap
     `polySize p ≤ (N + 1) ^ polyDeg p`.
2. **Dynamic `LS_d` Proof System (`Section 2`):**
   - `SemiAlgStep N`: input axioms `ax idx`, `{0, 1}` box/Boolean axioms (`x_v ≥ 0`, `1 - x_v ≥ 0`,
     `x_v² - x_v ≥ 0`, `x_v - x_v² ≥ 0`), `1 ≥ 0` (`axiomOne`), nonnegative rational combinations
     `a • P + b • Q ≥ 0` (`a, b ≥ 0`), and lifting steps `P · x_v ≥ 0` and `P · (1 - x_v) ≥ 0`.
   - Proves unconditional soundness over `{0, 1}^N` (`dynamicSemiAlgProof_sound`) and wraps CNF
     refutations into `dynamicSemiAlgSystem d : CNFProofSystem`, plus `semiAlg_one_from_var` showing
     `1 ≥ 0` is derivable from `{x_0 ≥ 0, 1 - x_0 ≥ 0}` whenever `1 ≤ N`.
3. **Composable DAG Builder & Equality Multiplier Gadgets (`Section 3`):**
   - `SemiAlgState axioms d` with step-preserving combinators (`extPush`, `extAdd`, `extScale`,
     `extAddList`, `extLinCombList`, `extMulEqByVar`, `extMulEqByRat`, `extMulEqByVarList`,
     `extMulEqByPoly`, `extRatLinCombEqList`) tracking step length and cumulative `polyTermSize`.
-/

namespace PNP.DynamicSemiAlgProofCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.AlgebraicProofCore (polySize polyDeg polySize_add_le polySize_mul_le
  polySize_smul_le polySize_neg polySize_C_le polySize_X_le polySize_sum_le
  polyDeg_X_le polyDeg_neg polyDeg_sum_le polyDeg_bind₁_le boolAssign)

/-! ## Section 1: Polynomial Size & Degree Measures over `MvPolynomial (Fin N) ℚ` -/

private theorem finset_sum_union_le {α : Type} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    ∑ m ∈ s ∪ t, f m ≤ (∑ m ∈ s, f m) + ∑ m ∈ t, f m := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.insert_union, Finset.sum_insert ha]
      by_cases hat : a ∈ s' ∪ t
      · rw [Finset.insert_eq_of_mem hat]
        omega
      · rw [Finset.sum_insert hat]
        omega

private theorem finset_sum_biUnion_le {α β : Type} [DecidableEq β]
    (s : Finset α) (g : α → Finset β) (f : β → Nat) :
    ∑ m ∈ s.biUnion g, f m ≤ ∑ a ∈ s, ∑ m ∈ g a, f m := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (finset_sum_union_le (g a) (s'.biUnion g) f) (Nat.add_le_add_left ih _)

/-- Total monomial degree of exponent vector `m : Fin N →₀ Nat`. -/
noncomputable def monoDeg {N : Nat} (m : Fin N →₀ Nat) : Nat :=
  m.sum (fun _ e => e)

/-- Degree-weighted polynomial size `∑ m ∈ p.support, (deg m + 1)`. -/
noncomputable def polyTermSize {N : Nat} (p : MvPolynomial (Fin N) ℚ) : Nat :=
  ∑ m ∈ p.support, (monoDeg m + 1)

/-- Monomial count `polySize p` never exceeds `polyTermSize p`. -/
theorem polySize_le_polyTermSize {N : Nat} (p : MvPolynomial (Fin N) ℚ) :
    polySize p ≤ polyTermSize p := by
  dsimp only [polySize, polyTermSize]
  calc
    p.support.card = ∑ _m ∈ p.support, (1 : Nat) := by simp
    _ ≤ ∑ m ∈ p.support, (monoDeg m + 1) :=
      Finset.sum_le_sum fun m _ => Nat.le_add_left 1 (monoDeg m)

/-- Every monomial `m ∈ p.support` satisfies `monoDeg m ≤ polyDeg p`. -/
theorem monoDeg_le_polyDeg {N : Nat} {p : MvPolynomial (Fin N) ℚ} {m : Fin N →₀ Nat}
    (hm : m ∈ p.support) : monoDeg m ≤ polyDeg p :=
  Finset.le_sup (f := monoDeg) hm

/-- `polyTermSize p ≤ (polyDeg p + 1) * polySize p`. -/
theorem polyTermSize_le_deg_mul_size {N : Nat} (p : MvPolynomial (Fin N) ℚ) :
    polyTermSize p ≤ (polyDeg p + 1) * polySize p := by
  dsimp only [polyTermSize, polySize]
  calc
    ∑ m ∈ p.support, (monoDeg m + 1)
        ≤ ∑ _m ∈ p.support, (polyDeg p + 1) :=
      Finset.sum_le_sum fun m hm => Nat.succ_le_succ (monoDeg_le_polyDeg hm)
    _ = p.support.card * (polyDeg p + 1) := by simp
    _ = (polyDeg p + 1) * p.support.card := Nat.mul_comm _ _

/-- `polyTermSize` of `0` is `0`. -/
@[simp] theorem polyTermSize_zero {N : Nat} :
    polyTermSize (0 : MvPolynomial (Fin N) ℚ) = 0 := by
  simp [polyTermSize]

/-- `polyTermSize` of `-1` is `1`. -/
@[simp] theorem polyTermSize_neg_one {N : Nat} :
    polyTermSize (-1 : MvPolynomial (Fin N) ℚ) = 1 := by
  have h1 : (-1 : MvPolynomial (Fin N) ℚ) = MvPolynomial.C (-1) := by simp
  rw [h1, polyTermSize]
  have hs : (MvPolynomial.C (-1 : ℚ) : MvPolynomial (Fin N) ℚ).support = {0} := by
    rw [MvPolynomial.support_C]
    simp
  rw [hs, Finset.sum_singleton]
  simp [monoDeg]

/-- `polyTermSize` of any scalar constant `MvPolynomial.C c` is at most `1`. -/
theorem polyTermSize_C_le {N : Nat} (c : ℚ) :
    polyTermSize (MvPolynomial.C c : MvPolynomial (Fin N) ℚ) ≤ 1 := by
  have h : polyDeg (MvPolynomial.C c : MvPolynomial (Fin N) ℚ) = 0 := MvPolynomial.totalDegree_C c
  have hs := polySize_C_le (R := ℚ) (n := N) c
  calc
    polyTermSize (MvPolynomial.C c : MvPolynomial (Fin N) ℚ)
        ≤ (0 + 1) * polySize (MvPolynomial.C c : MvPolynomial (Fin N) ℚ) := by
          simpa [h] using polyTermSize_le_deg_mul_size (MvPolynomial.C c : MvPolynomial (Fin N) ℚ)
    _ ≤ 1 := by omega

/-- `polyTermSize` of `1` is `1`. -/
@[simp] theorem polyTermSize_one {N : Nat} :
    polyTermSize (1 : MvPolynomial (Fin N) ℚ) = 1 := by
  have h1 : (1 : MvPolynomial (Fin N) ℚ) = -(-1) := by ring
  have hneg : ∀ p : MvPolynomial (Fin N) ℚ, polyTermSize (-p) = polyTermSize p := by
    intro p
    have hsupp : (-p).support = p.support := by ext m; simp [MvPolynomial.mem_support_iff]
    dsimp only [polyTermSize]
    rw [hsupp]
  rw [h1, hneg, polyTermSize_neg_one]

/-- `polyTermSize` of `MvPolynomial.X v` is at most `2`. -/
theorem polyTermSize_X_le {N : Nat} (v : Fin N) :
    polyTermSize (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 2 := by
  have hd : polyDeg (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 1 := polyDeg_X_le v
  have hs : polySize (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 1 := polySize_X_le v
  have h := polyTermSize_le_deg_mul_size (MvPolynomial.X v : MvPolynomial (Fin N) ℚ)
  nlinarith

/-- Negation preserves `polyTermSize`. -/
@[simp] theorem polyTermSize_neg {N : Nat} (p : MvPolynomial (Fin N) ℚ) :
    polyTermSize (-p) = polyTermSize p := by
  have hsupp : (-p).support = p.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  dsimp only [polyTermSize]
  rw [hsupp]

/-- `polyTermSize` is subadditive: `polyTermSize (p + q) ≤ polyTermSize p + polyTermSize q`. -/
theorem polyTermSize_add_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyTermSize (p + q) ≤ polyTermSize p + polyTermSize q := by
  dsimp only [polyTermSize]
  calc
    ∑ m ∈ (p + q).support, (monoDeg m + 1)
        ≤ ∑ m ∈ p.support ∪ q.support, (monoDeg m + 1) :=
      Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ (∑ m ∈ p.support, (monoDeg m + 1)) + ∑ m ∈ q.support, (monoDeg m + 1) :=
      finset_sum_union_le p.support q.support _

/-- `polyTermSize (p - q) ≤ polyTermSize p + polyTermSize q`. -/
theorem polyTermSize_sub_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyTermSize (p - q) ≤ polyTermSize p + polyTermSize q := by
  rw [sub_eq_add_neg]
  simpa [polyTermSize_neg] using polyTermSize_add_le p (-q)

/-- Scalar multiplication never increases `polyTermSize`. -/
theorem polyTermSize_smul_le {N : Nat} (a : ℚ) (p : MvPolynomial (Fin N) ℚ) :
    polyTermSize (a • p) ≤ polyTermSize p := by
  dsimp only [polyTermSize]
  exact Finset.sum_le_sum_of_subset MvPolynomial.support_smul

/-- `monoDeg` is additive on exponent vectors. -/
theorem monoDeg_add {N : Nat} (m₁ m₂ : Fin N →₀ Nat) :
    monoDeg (m₁ + m₂) = monoDeg m₁ + monoDeg m₂ := by
  dsimp only [monoDeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- `polyTermSize` is submultiplicative: `polyTermSize (p * q) ≤ polyTermSize p * polyTermSize q`. -/
theorem polyTermSize_mul_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyTermSize (p * q) ≤ polyTermSize p * polyTermSize q := by
  dsimp only [polyTermSize]
  have hsub : (p * q).support ⊆
      p.support.biUnion fun a => q.support.biUnion fun b => {a + b} := by
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
    exact Finset.mem_biUnion.mpr
      ⟨m₁, hm₁, Finset.mem_biUnion.mpr ⟨m₂, hm₂, Finset.mem_singleton.mpr hm_eq.symm⟩⟩
  calc
    ∑ m ∈ (p * q).support, (monoDeg m + 1)
        ≤ ∑ m ∈ p.support.biUnion (fun a => q.support.biUnion fun b => {a + b}),
            (monoDeg m + 1) :=
      Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ m₁ ∈ p.support, ∑ m₂ ∈ q.support, (monoDeg (m₁ + m₂) + 1) := by
      refine le_trans (finset_sum_biUnion_le p.support _ _) ?_
      apply Finset.sum_le_sum
      intro m₁ _
      refine le_trans (finset_sum_biUnion_le q.support _ _) ?_
      apply Finset.sum_le_sum
      intro m₂ _
      simp
    _ ≤ ∑ m₁ ∈ p.support, ∑ m₂ ∈ q.support, (monoDeg m₁ + 1) * (monoDeg m₂ + 1) := by
      apply Finset.sum_le_sum
      intro m₁ _
      apply Finset.sum_le_sum
      intro m₂ _
      rw [monoDeg_add]
      nlinarith
    _ = (∑ m₁ ∈ p.support, (monoDeg m₁ + 1)) * ∑ m₂ ∈ q.support, (monoDeg m₂ + 1) := by
      rw [Finset.sum_mul_sum]

/-- `polyTermSize` of a finite sum is at most the sum of its summands' sizes. -/
theorem polyTermSize_sum_le {ι : Type} {N : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℚ) :
    polyTermSize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyTermSize (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (polyTermSize_add_le (f a) _) (Nat.add_le_add_left ih _)

/-- `polyTermSize` of a finite list sum is at most the sum of its elements' sizes. -/
theorem polyTermSize_list_sum_le {N : Nat} (ps : List (MvPolynomial (Fin N) ℚ)) :
    polyTermSize ps.sum ≤ (ps.map polyTermSize).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.sum_cons, List.map_cons]
      exact le_trans (polyTermSize_add_le p ps.sum) (Nat.add_le_add_left ih _)

/-- `polyTermSize` of a single monomial `c • MvPolynomial.monomial m 1` is at most `monoDeg m + 1`. -/
theorem polyTermSize_smul_monomial_le {N : Nat} (c : ℚ) (m : Fin N →₀ Nat) :
    polyTermSize (c • MvPolynomial.monomial m (1 : ℚ)) ≤ monoDeg m + 1 := by
  refine le_trans (polyTermSize_smul_le c _) ?_
  dsimp only [polyTermSize]
  have hsub : (MvPolynomial.monomial m (1 : ℚ)).support ⊆ {m} := MvPolynomial.support_monomial_subset
  exact le_trans (Finset.sum_le_sum_of_subset hsub) (by simp)

/-- Total degree of `p + q` is at most `max (polyDeg p) (polyDeg q)`. -/
theorem polyDeg_add_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

/-- Total degree of `p - q` is at most `max (polyDeg p) (polyDeg q)`. -/
theorem polyDeg_sub_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg, ← polyDeg_neg q]
  exact polyDeg_add_le p (-q)

/-- Total degree of `p * q` is at most `polyDeg p + polyDeg q`. -/
theorem polyDeg_mul_le {N : Nat} (p q : MvPolynomial (Fin N) ℚ) :
    polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

/-- Total degree of `a • p` is at most `polyDeg p`. -/
theorem polyDeg_smul_le {N : Nat} (a : ℚ) (p : MvPolynomial (Fin N) ℚ) :
    polyDeg (a • p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  exact Finset.sup_le fun _ hm =>
    Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) (MvPolynomial.support_smul hm)

/-- Total degree of `MvPolynomial.C c` is `0`. -/
@[simp] theorem polyDeg_C {N : Nat} (c : ℚ) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin N) ℚ) = 0 :=
  MvPolynomial.totalDegree_C c

/-- Total degree of `0` is `0`. -/
@[simp] theorem polyDeg_zero {N : Nat} :
    polyDeg (0 : MvPolynomial (Fin N) ℚ) = 0 :=
  MvPolynomial.totalDegree_zero

/-- Total degree of `1` is `0`. -/
@[simp] theorem polyDeg_one {N : Nat} :
    polyDeg (1 : MvPolynomial (Fin N) ℚ) = 0 :=
  MvPolynomial.totalDegree_one

/-- Total degree of `1 - MvPolynomial.X v` is at most `1`. -/
theorem polyDeg_one_sub_X_le {N : Nat} (v : Fin N) :
    polyDeg (1 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 1 := by
  refine le_trans (polyDeg_sub_le 1 (MvPolynomial.X v)) ?_
  rw [polyDeg_one]
  exact max_le (Nat.zero_le 1) (polyDeg_X_le v)

/-- Total degree of `MvPolynomial.X v ^ 2 - MvPolynomial.X v` is at most `2`. -/
theorem polyDeg_varSqSub_le {N : Nat} (v : Fin N) :
    polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 2 := by
  refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (le_trans (polyDeg_X_le v) (by decide)))
  rw [sq]
  refine le_trans (polyDeg_mul_le _ _) ?_
  have hx : polyDeg (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 1 := polyDeg_X_le v
  have hm := polyDeg_mul_le (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
  omega

/-- Total degree of `MvPolynomial.X v - MvPolynomial.X v ^ 2` is at most `2`. -/
theorem polyDeg_varSubSq_le {N : Nat} (v : Fin N) :
    polyDeg (MvPolynomial.X v - MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 2 := by
  have h : (MvPolynomial.X v - MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) =
      -(MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by ring
  rw [h, polyDeg_neg]
  exact polyDeg_varSqSub_le v

/-- Total degree of a finite list sum is bounded by the maximum degree of its elements. -/
theorem polyDeg_list_sum_le {N : Nat} (ps : List (MvPolynomial (Fin N) ℚ)) (d : Nat)
    (h : ∀ p ∈ ps, polyDeg p ≤ d) : polyDeg ps.sum ≤ d := by
  induction ps with
  | nil => rw [List.sum_nil, polyDeg_zero]; exact Nat.zero_le d
  | cons p ps ih =>
      rw [List.sum_cons]
      exact le_trans (polyDeg_add_le p ps.sum)
        (max_le (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Total degree of a finite product is at most the sum of its factors' degrees. -/
theorem polyDeg_finset_prod_le {ι : Type} {N : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℚ) :
    polyDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, polyDeg (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (polyDeg_mul_le (f a) _) (Nat.add_le_add_left ih _)

private noncomputable def monoToVarListAux {N : Nat} (m : Fin N →₀ Nat) :
    List (Fin N) → List (Fin N)
  | [] => []
  | v :: vs => List.replicate (m v) v ++ monoToVarListAux m vs

private theorem monoToVarListAux_length {N : Nat} (m : Fin N →₀ Nat) (vs : List (Fin N)) :
    (monoToVarListAux m vs).length = (vs.map fun v => m v).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [monoToVarListAux, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih]

private noncomputable def varListToMono {N : Nat} : List (Fin N) → (Fin N →₀ Nat)
  | [] => 0
  | v :: vs => Finsupp.single v 1 + varListToMono vs

private theorem varListToMono_append {N : Nat} (xs ys : List (Fin N)) :
    varListToMono (xs ++ ys) = varListToMono xs + varListToMono ys := by
  induction xs with
  | nil => simp [varListToMono]
  | cons x xs ih => simp only [List.cons_append, varListToMono, ih, add_assoc]

private theorem varListToMono_replicate {N : Nat} (k : Nat) (v : Fin N) :
    varListToMono (List.replicate k v) = Finsupp.single v k := by
  induction k with
  | zero => simp [varListToMono]
  | succ k ih =>
      simp only [List.replicate_succ, varListToMono, ih]
      rw [← Finsupp.single_add]
      congr 1
      omega

private theorem varListToMono_monoToVarListAux {N : Nat} (m : Fin N →₀ Nat)
    (vs : List (Fin N)) (hnd : vs.Nodup) (hsub : ∀ v ∈ m.support, v ∈ vs) :
    varListToMono (monoToVarListAux m vs) = m := by
  ext u
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (varListToMono (monoToVarListAux m l)) u = if u ∈ l then m u else 0 := by
    intro l hl
    induction l with
    | nil => simp [monoToVarListAux, varListToMono]
    | cons v vs ih =>
        obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hl
        rw [monoToVarListAux, varListToMono_append, varListToMono_replicate, Finsupp.add_apply,
          ih hvs_nd]
        by_cases huv : u = v
        · subst huv
          simp [Finsupp.single_eq_same, hv_nin]
        · have hne : u ≠ v := huv
          rw [Finsupp.single_eq_of_ne hne]
          simp [huv]
  rw [hgen vs hnd]
  by_cases hu : u ∈ vs
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    exact Eq.symm (Finsupp.notMem_support_iff.mp fun hm => hu (hsub u hm))

private noncomputable def encodeDegTuple {N d : Nat} (f : Fin d → Option (Fin N)) :
    Fin N →₀ Nat :=
  ∑ k : Fin d, match f k with | none => 0 | some v => Finsupp.single v 1

private theorem exists_encodeDegTuple_eq_varListToMono {N : Nat} :
    ∀ (d : Nat) (xs : List (Fin N)), xs.length ≤ d →
      ∃ f : Fin d → Option (Fin N), encodeDegTuple f = varListToMono xs
  | 0, xs, hlen => by
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      exact ⟨Fin.elim0, by simp [encodeDegTuple, varListToMono]⟩
  | d + 1, [], _ => by
      refine ⟨fun _ => none, ?_⟩
      simp [encodeDegTuple, varListToMono]
  | d + 1, v :: vs, hlen => by
      have hlen' : vs.length ≤ d := by simpa using hlen
      obtain ⟨f', hf'⟩ := exists_encodeDegTuple_eq_varListToMono d vs hlen'
      refine ⟨Fin.cons (some v) f', ?_⟩
      dsimp only [encodeDegTuple]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change Finsupp.single v 1 + encodeDegTuple f' = varListToMono (v :: vs)
      rw [hf', varListToMono]

/-- **Degree-Bounded Monomial Support Cap (`polySize_le_pow_of_polyDeg_le`):**
Any polynomial `p : MvPolynomial (Fin N) ℚ` of total degree at most `d` has at most
`(N + 1) ^ d` nonzero monomials. -/
theorem polySize_le_pow_of_polyDeg_le {N d : Nat} (p : MvPolynomial (Fin N) ℚ)
    (hd : polyDeg p ≤ d) : polySize p ≤ (N + 1) ^ d := by
  dsimp only [polySize]
  have hsub : p.support ⊆ (Finset.univ : Finset (Fin d → Option (Fin N))).image encodeDegTuple := by
    intro m hm
    let xs := monoToVarListAux m (List.finRange N)
    have hm_eq : varListToMono xs = m :=
      varListToMono_monoToVarListAux m (List.finRange N) (List.nodup_finRange N)
        (fun v _ => List.mem_finRange v)
    have hxs_len : xs.length ≤ d := by
      dsimp only [xs]
      rw [monoToVarListAux_length]
      have hm_sum : ((List.finRange N).map fun v => m v).sum = monoDeg m := by
        dsimp only [monoDeg, Finsupp.sum]
        have heq : (∑ v ∈ m.support, m v) = (∑ v : Fin N, m v) :=
          Finset.sum_subset (Finset.subset_univ _) fun v _ hvn =>
            Finsupp.notMem_support_iff.mp hvn
        rw [heq, Fin.sum_univ_def]
      rw [hm_sum]
      exact le_trans (monoDeg_le_polyDeg hm) hd
    obtain ⟨f, hf⟩ := exists_encodeDegTuple_eq_varListToMono d xs hxs_len
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf.trans hm_eq⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  simp [Fintype.card_option, Fintype.card_fin]

/-- Any polynomial `p : MvPolynomial (Fin N) ℚ` of total degree at most `d` has
`polyTermSize p ≤ (d + 1) * (N + 1) ^ d`. -/
theorem polyTermSize_le_of_polyDeg_le {N d : Nat} (p : MvPolynomial (Fin N) ℚ)
    (hd : polyDeg p ≤ d) : polyTermSize p ≤ (d + 1) * (N + 1) ^ d :=
  le_trans (polyTermSize_le_deg_mul_size p)
    (Nat.mul_le_mul (Nat.succ_le_succ hd) (polySize_le_pow_of_polyDeg_le p hd))

/-- Equivalence between `MvPolynomial.monomial (varListToMono xs) 1` and `(xs.map MvPolynomial.X).prod`. -/
theorem monomial_varListToMono_eq_prod {N : Nat} (xs : List (Fin N)) :
    (MvPolynomial.monomial (varListToMono xs) (1 : ℚ) : MvPolynomial (Fin N) ℚ) =
      (xs.map MvPolynomial.X).prod := by
  induction xs with
  | nil => simp [varListToMono]
  | cons v vs ih =>
      simp only [varListToMono, List.map_cons, List.prod_cons, ← ih]
      have hx : (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) =
          MvPolynomial.monomial (Finsupp.single v 1) (1 : ℚ) := rfl
      rw [hx, MvPolynomial.monomial_mul_monomial, one_mul]

/-- List of variables representing monomial `m : Fin N →₀ Nat` (`length = monoDeg m`). -/
noncomputable def monoVarList {N : Nat} (m : Fin N →₀ Nat) : List (Fin N) :=
  monoToVarListAux m (List.finRange N)

/-- `monoVarList m` has length `monoDeg m` and product `MvPolynomial.monomial m 1`. -/
theorem monoVarList_spec {N : Nat} (m : Fin N →₀ Nat) :
    (monoVarList m).length = monoDeg m ∧
    ((monoVarList m).map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℚ)).prod =
      MvPolynomial.monomial m (1 : ℚ) := by
  constructor
  · dsimp only [monoVarList]
    rw [monoToVarListAux_length]
    dsimp only [monoDeg, Finsupp.sum]
    have heq : (∑ v ∈ m.support, m v) = (∑ v : Fin N, m v) :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hvn =>
        Finsupp.notMem_support_iff.mp hvn
    rw [heq, Fin.sum_univ_def]
  · rw [← monomial_varListToMono_eq_prod]
    exact congrArg (fun k => MvPolynomial.monomial k (1 : ℚ))
      (varListToMono_monoToVarListAux m (List.finRange N) (List.nodup_finRange N)
        (fun v _ => List.mem_finRange v))

/-! ## Section 2: Dynamic Semi-Algebraic Proof System (`LS_d`) & Soundness -/

/-- A single step in a dynamic Lovász–Schrijver semi-algebraic derivation (`LS_d`) over
`MvPolynomial (Fin N) ℚ` representing polynomial inequalities `P(x) ≥ 0`. -/
inductive SemiAlgStep (N : Nat) where
  -- Introduce input axiom `axioms[idx] ≥ 0`.
  | ax (idx : Nat)
  -- Variable non-negativity axiom `x_v ≥ 0`.
  | varNonneg (v : Fin N)
  -- Variable upper-bound axiom `1 - x_v ≥ 0`.
  | varOneSub (v : Fin N)
  -- Boolean axiom `x_v² - x_v ≥ 0`.
  | varSqSub (v : Fin N)
  -- Boolean axiom `x_v - x_v² ≥ 0`.
  | varSubSq (v : Fin N)
  -- Constant tautology `1 ≥ 0` (derivable in 3 steps whenever `1 ≤ N`).
  | axiomOne
  -- Positive linear combination `a • line_i + b • line_j ≥ 0` (`0 ≤ a, 0 ≤ b`).
  | linComb (a b : ℚ) (i j : Nat)
  -- Positive variable lifting rule `line_i · x_v ≥ 0`.
  | mulVar (i : Nat) (v : Fin N)
  -- Negative variable lifting rule `line_i · (1 - x_v) ≥ 0`.
  | mulOneSub (i : Nat) (v : Fin N)
  deriving DecidableEq

/-- Evaluate the polynomial derived by one `SemiAlgStep`. -/
noncomputable def SemiAlgStep.eval {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ))
    (prev : List (MvPolynomial (Fin N) ℚ)) : SemiAlgStep N → MvPolynomial (Fin N) ℚ
  | .ax idx => axioms.getD idx 0
  | .varNonneg v => MvPolynomial.X v
  | .varOneSub v => 1 - MvPolynomial.X v
  | .varSqSub v => MvPolynomial.X v ^ 2 - MvPolynomial.X v
  | .varSubSq v => MvPolynomial.X v - MvPolynomial.X v ^ 2
  | .axiomOne => 1
  | .linComb a b i j => a • prev.getD i 0 + b • prev.getD j 0
  | .mulVar i v => prev.getD i 0 * MvPolynomial.X v
  | .mulOneSub i v => prev.getD i 0 * (1 - MvPolynomial.X v)

/-- Accumulate derived polynomials across a list of `SemiAlgStep`s. -/
noncomputable def semiAlgLinesAux {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ))
    (acc : List (MvPolynomial (Fin N) ℚ)) :
    List (SemiAlgStep N) → List (MvPolynomial (Fin N) ℚ)
  | [] => acc
  | s :: ss => semiAlgLinesAux axioms (acc ++ [s.eval axioms acc]) ss

/-- Full list of derived polynomials for a step sequence starting from `[]`. -/
noncomputable def semiAlgLines {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ))
    (steps : List (SemiAlgStep N)) : List (MvPolynomial (Fin N) ℚ) :=
  semiAlgLinesAux axioms [] steps

/-- Computable local well-formedness check for a single `SemiAlgStep`. -/
def SemiAlgStep.isWellFormed {N : Nat} (axiomsLen prevLen : Nat) : SemiAlgStep N → Bool
  | .ax idx => decide (idx < axiomsLen)
  | .varNonneg _ => true
  | .varOneSub _ => true
  | .varSqSub _ => true
  | .varSubSq _ => true
  | .axiomOne => true
  | .linComb a b i j =>
      decide (0 ≤ a) && decide (0 ≤ b) && decide (i < prevLen) && decide (j < prevLen)
  | .mulVar i _ => decide (i < prevLen)
  | .mulOneSub i _ => decide (i < prevLen)

/-- Sequential computable well-formedness check for a list of `SemiAlgStep`s. -/
def semiAlgStepsValid {N : Nat} (axiomsLen prevLen : Nat) : List (SemiAlgStep N) → Bool
  | [] => true
  | s :: ss => s.isWellFormed axiomsLen prevLen && semiAlgStepsValid axiomsLen (prevLen + 1) ss

/-- Length of `semiAlgLinesAux axioms acc ss` equals `acc.length + ss.length`. -/
theorem semiAlgLinesAux_length {N : Nat} (axioms acc : List (MvPolynomial (Fin N) ℚ))
    (ss : List (SemiAlgStep N)) :
    (semiAlgLinesAux axioms acc ss).length = acc.length + ss.length := by
  induction ss generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [semiAlgLinesAux, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Length of `semiAlgLines axioms steps` equals `steps.length`. -/
theorem semiAlgLines_length {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ))
    (steps : List (SemiAlgStep N)) :
    (semiAlgLines axioms steps).length = steps.length := by
  simpa [semiAlgLines] using semiAlgLinesAux_length axioms [] steps

/-- Concatenation compatibility of `semiAlgLinesAux`. -/
theorem semiAlgLinesAux_append {N : Nat} (axioms acc : List (MvPolynomial (Fin N) ℚ))
    (s₁ s₂ : List (SemiAlgStep N)) :
    semiAlgLinesAux axioms acc (s₁ ++ s₂) =
      semiAlgLinesAux axioms (semiAlgLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, semiAlgLinesAux, ih]

/-- Concatenation compatibility of `semiAlgStepsValid`. -/
theorem semiAlgStepsValid_append {N : Nat} (axiomsLen prevLen : Nat)
    (s₁ s₂ : List (SemiAlgStep N)) :
    semiAlgStepsValid axiomsLen prevLen (s₁ ++ s₂) =
      (semiAlgStepsValid axiomsLen prevLen s₁ &&
        semiAlgStepsValid axiomsLen (prevLen + s₁.length) s₂) := by
  induction s₁ generalizing prevLen with
  | nil => simp [semiAlgStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, semiAlgStepsValid, ih, List.length_cons,
        Nat.add_assoc, Bool.and_assoc]
      rw [Nat.add_comm 1 ss.length]

/-- Prefix invariance of `semiAlgLinesAux`: appending extra steps never changes earlier lines. -/
theorem semiAlgLinesAux_prefix_getD {N : Nat} (axioms acc : List (MvPolynomial (Fin N) ℚ))
    (ss : List (SemiAlgStep N)) {i : Nat} (hi : i < acc.length) :
    (semiAlgLinesAux axioms acc ss).getD i 0 = acc.getD i 0 := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (acc ++ [s.eval axioms acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [semiAlgLinesAux, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Final entry after appending one step `s` to `ss`. -/
theorem semiAlgLinesAux_append_singleton_getD {N : Nat}
    (axioms acc : List (MvPolynomial (Fin N) ℚ))
    (ss : List (SemiAlgStep N)) (s : SemiAlgStep N) :
    (semiAlgLinesAux axioms acc (ss ++ [s])).getD (acc.length + ss.length) 0 =
      s.eval axioms (semiAlgLinesAux axioms acc ss) := by
  rw [semiAlgLinesAux_append, semiAlgLinesAux, semiAlgLinesAux,
    ← semiAlgLinesAux_length axioms acc ss]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Dynamic `LS_d` semi-algebraic refutation of polynomial inequality system `axioms` (meaning
`∀ f ∈ axioms, f ≥ 0`), deriving `-1 ≥ 0` with every intermediate polynomial of degree `≤ d`. -/
structure DynamicSemiAlgProof {N : Nat} (d : Nat)
    (axioms : List (MvPolynomial (Fin N) ℚ)) where
  -- Sequence of dynamic semi-algebraic inference steps.
  steps : List (SemiAlgStep N)
  -- Well-formedness of step indices and nonnegative multipliers.
  valid : semiAlgStepsValid axioms.length 0 steps = true
  -- Non-emptiness of derivation.
  nonempty : steps ≠ []
  -- Degree bound `≤ d` on every derived polynomial.
  deg_le : ∀ p ∈ semiAlgLines axioms steps, polyDeg p ≤ d
  -- Final derived polynomial is the refutation target `-1` (`-1 ≥ 0`).
  last_neg_one : (semiAlgLines axioms steps).getLast? = some (-1)

/-- Degree monotonicity for `DynamicSemiAlgProof`: every `LS_{d₁}` proof is also an `LS_{d₂}`
proof whenever `d₁ ≤ d₂`. -/
def DynamicSemiAlgProof.monoDeg {N d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d₁ axioms) :
    DynamicSemiAlgProof d₂ axioms where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  deg_le := fun p hp => le_trans (π.deg_le p hp) hle
  last_neg_one := π.last_neg_one

/-- Number of derivation steps (proof length) of a `DynamicSemiAlgProof`. -/
def DynamicSemiAlgProof.length {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (π : DynamicSemiAlgProof d axioms) : Nat :=
  π.steps.length

/-- Sum of monomial counts (`polySize`) across all lines of a `DynamicSemiAlgProof`. -/
noncomputable def DynamicSemiAlgProof.monomialSize {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d axioms) : Nat :=
  ((semiAlgLines axioms π.steps).map polySize).sum

/-- Total degree-weighted polynomial size (`∑ (polyTermSize p + 1)`) of a `DynamicSemiAlgProof`. -/
noncomputable def DynamicSemiAlgProof.size {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d axioms) : Nat :=
  ((semiAlgLines axioms π.steps).map fun p => polyTermSize p + 1).sum

/-- Every `DynamicSemiAlgProof` satisfies `π.length ≤ π.size`, `π.monomialSize ≤ π.size`, and
`1 ≤ π.size`. -/
theorem DynamicSemiAlgProof.size_bounds {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d axioms) :
    π.length ≤ π.size ∧ π.monomialSize ≤ π.size ∧ 1 ≤ π.size := by
  have hlen : π.length ≤ π.size := by
    dsimp only [DynamicSemiAlgProof.length, DynamicSemiAlgProof.size]
    rw [← semiAlgLines_length axioms π.steps]
    have h1 : ∀ ls : List (MvPolynomial (Fin N) ℚ),
        ls.length ≤ (ls.map fun p => polyTermSize p + 1).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons p ps ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
    exact h1 (semiAlgLines axioms π.steps)
  have hmono : π.monomialSize ≤ π.size := by
    dsimp only [DynamicSemiAlgProof.monomialSize, DynamicSemiAlgProof.size]
    have h1 : ∀ ls : List (MvPolynomial (Fin N) ℚ),
        (ls.map polySize).sum ≤ (ls.map fun p => polyTermSize p + 1).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp := polySize_le_polyTermSize p
          omega
    exact h1 (semiAlgLines axioms π.steps)
  have hpos : 1 ≤ π.length := List.length_pos_of_ne_nil π.nonempty
  exact ⟨hlen, hmono, le_trans hpos hlen⟩

private theorem semiAlgStep_sound {N : Nat} {axioms prev : List (MvPolynomial (Fin N) ℚ)}
    {s : SemiAlgStep N} {x : Fin N → ℚ}
    (hs : s.isWellFormed axioms.length prev.length = true)
    (hbox : ∀ v : Fin N, 0 ≤ x v ∧ x v ≤ 1 ∧ x v ^ 2 = x v)
    (hax : ∀ f ∈ axioms, 0 ≤ MvPolynomial.eval x f)
    (hprev : ∀ p ∈ prev, 0 ≤ MvPolynomial.eval x p) :
    0 ≤ MvPolynomial.eval x (s.eval axioms prev) := by
  cases s with
  | ax idx =>
      have hlt : idx < axioms.length := of_decide_eq_true hs
      exact hax (axioms.getD idx 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt)
  | varNonneg v =>
      simpa [SemiAlgStep.eval] using (hbox v).1
  | varOneSub v =>
      simp only [SemiAlgStep.eval, map_sub, map_one, MvPolynomial.eval_X]
      linarith [(hbox v).2.1]
  | varSqSub v =>
      simp only [SemiAlgStep.eval, map_sub, map_pow, MvPolynomial.eval_X, (hbox v).2.2, sub_self]
      exact le_refl 0
  | varSubSq v =>
      simp only [SemiAlgStep.eval, map_sub, map_pow, MvPolynomial.eval_X, (hbox v).2.2, sub_self]
      exact le_refl 0
  | axiomOne =>
      simp [SemiAlgStep.eval]
  | linComb a b i j =>
      simp only [SemiAlgStep.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨ha, hb⟩, hi⟩, hj⟩ := hs
      simp only [SemiAlgStep.eval, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      have hpi : 0 ≤ MvPolynomial.eval x (prev.getD i 0) := hprev _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      have hpj : 0 ≤ MvPolynomial.eval x (prev.getD j 0) := hprev _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj)
      exact add_nonneg (mul_nonneg ha hpi) (mul_nonneg hb hpj)
  | mulVar i v =>
      have hi : i < prev.length := of_decide_eq_true hs
      simp only [SemiAlgStep.eval, map_mul, MvPolynomial.eval_X]
      have hpi : 0 ≤ MvPolynomial.eval x (prev.getD i 0) := hprev _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact mul_nonneg hpi (hbox v).1
  | mulOneSub i v =>
      have hi : i < prev.length := of_decide_eq_true hs
      simp only [SemiAlgStep.eval, map_mul, map_sub, map_one, MvPolynomial.eval_X]
      have hpi : 0 ≤ MvPolynomial.eval x (prev.getD i 0) := hprev _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact mul_nonneg hpi (sub_nonneg.mpr (hbox v).2.1)

private theorem semiAlgSteps_sound_inv {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ))
    (steps : List (SemiAlgStep N)) (acc : List (MvPolynomial (Fin N) ℚ))
    (x : Fin N → ℚ) (hbox : ∀ v : Fin N, 0 ≤ x v ∧ x v ≤ 1 ∧ x v ^ 2 = x v)
    (hax : ∀ f ∈ axioms, 0 ≤ MvPolynomial.eval x f)
    (hv : semiAlgStepsValid axioms.length acc.length steps = true)
    (hacc : ∀ p ∈ acc, 0 ≤ MvPolynomial.eval x p) :
    ∀ p ∈ semiAlgLinesAux axioms acc steps, 0 ≤ MvPolynomial.eval x p := by
  induction steps generalizing acc with
  | nil => exact hacc
  | cons s ss ih =>
      simp only [semiAlgStepsValid, Bool.and_eq_true] at hv
      have hs_nn := semiAlgStep_sound hv.1 hbox hax hacc
      refine ih (acc ++ [s.eval axioms acc]) (by
        rw [List.length_append, List.length_singleton]; exact hv.2) ?_
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hacc p h1
      · obtain rfl := List.mem_singleton.mp h2
        exact hs_nn

/-- **Soundness of Dynamic `LS_d` Over `{0, 1}^N` Points:**
If `x : Fin N → ℚ` satisfies `x_v ∈ {0, 1}` and `0 ≤ eval x f` for every `f ∈ axioms`, then no
`DynamicSemiAlgProof d axioms` exists. -/
theorem dynamicSemiAlgProof_sound_of_point {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d axioms)
    (x : Fin N → ℚ) (hbox : ∀ v : Fin N, 0 ≤ x v ∧ x v ≤ 1 ∧ x v ^ 2 = x v)
    (hax : ∀ f ∈ axioms, 0 ≤ MvPolynomial.eval x f) : False := by
  have hinv := semiAlgSteps_sound_inv axioms π.steps [] x hbox hax π.valid
    (fun _ h => nomatch h)
  have hmem : (-1 : MvPolynomial (Fin N) ℚ) ∈ semiAlgLines axioms π.steps :=
    List.mem_of_getLast? π.last_neg_one
  have hneg := hinv (-1) hmem
  simp only [map_neg, map_one] at hneg
  linarith

/-- **Boolean Soundness of `DynamicSemiAlgProof`:**
If `α : Fin N → Bool` satisfies `0 ≤ eval (boolAssign ℚ α) f` for all `f ∈ axioms`, then no
`DynamicSemiAlgProof d axioms` exists. -/
theorem dynamicSemiAlgProof_sound {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (π : DynamicSemiAlgProof d axioms)
    (α : Fin N → Bool) (hax : ∀ f ∈ axioms, 0 ≤ MvPolynomial.eval (boolAssign ℚ α) f) :
    False :=
  dynamicSemiAlgProof_sound_of_point π (boolAssign ℚ α) (fun v => by
    dsimp only [boolAssign]
    cases α v <;> norm_num) hax

/-- Standard linear semi-algebraic encoding of a CNF clause `c : Clause n`:
`∑_{l ∈ c} (if l.sign then x_{l.var} else 1 - x_{l.var}) - 1 ≥ 0`. -/
noncomputable def clauseToSemiAlgPoly {n : Nat} (c : Clause n) : MvPolynomial (Fin n) ℚ :=
  (c.map fun l => if l.sign then MvPolynomial.X l.var else 1 - MvPolynomial.X l.var).sum - 1

/-- Boolean evaluation of `clauseToSemiAlgPoly c`: nonnegative iff `c.eval a = true`. -/
theorem clauseToSemiAlgPoly_nonneg_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    0 ≤ MvPolynomial.eval (boolAssign ℚ a) (clauseToSemiAlgPoly c) ↔ c.eval a = true := by
  have hsum : MvPolynomial.eval (boolAssign ℚ a) (clauseToSemiAlgPoly c) =
      ((c.map fun l => if l.eval a then (1 : ℚ) else 0).sum) - 1 := by
    dsimp only [clauseToSemiAlgPoly]
    rw [map_sub, map_one]
    congr 1
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons, map_add, ih]
        congr 1
        dsimp only [PigeonholeTreeResolution.Lit.eval, boolAssign]
        by_cases hs : l.sign = true <;> by_cases ha : a l.var = true <;>
          simp [boolAssign, hs, ha, Bool.beq_eq_decide_eq]
  have hge1 : (1 : ℚ) ≤ (c.map fun l => if l.eval a then (1 : ℚ) else 0).sum ↔
      c.eval a = true := by
    have hnn_list : ∀ ls : Clause n, 0 ≤ (ls.map fun l => if l.eval a then (1 : ℚ) else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons u us ihu =>
          simp only [List.map_cons, List.sum_cons]
          cases u.eval a <;> simp <;> linarith
    clear hsum
    induction c with
    | nil => simp [PigeonholeTreeResolution.Clause.eval]
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons, PigeonholeTreeResolution.Clause.eval_cons,
          Bool.or_eq_true]
        have hnn := hnn_list ls
        cases hl : l.eval a with
        | true => simp; linarith
        | false => simp [ih]
  rw [hsum, sub_nonneg]
  exact hge1

/-- `clauseToSemiAlgPoly c` has total degree at most `1`. -/
theorem clauseToSemiAlgPoly_deg_le {n : Nat} (c : Clause n) :
    polyDeg (clauseToSemiAlgPoly c) ≤ 1 := by
  dsimp only [clauseToSemiAlgPoly]
  refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by simp))
  refine polyDeg_list_sum_le _ 1 fun p hp => ?_
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
  cases l.sign <;> simp [polyDeg_X_le, polyDeg_one_sub_X_le]

/-- `polyTermSize (clauseToSemiAlgPoly c) ≤ 3 * c.length + 1`. -/
theorem clauseToSemiAlgPoly_termSize_le {n : Nat} (c : Clause n) :
    polyTermSize (clauseToSemiAlgPoly c) ≤ 3 * c.length + 1 := by
  dsimp only [clauseToSemiAlgPoly]
  refine le_trans (polyTermSize_sub_le _ _) ?_
  have h1 : polyTermSize (1 : MvPolynomial (Fin n) ℚ) = 1 := polyTermSize_one
  have hsum : polyTermSize (c.map fun l =>
      if l.sign then MvPolynomial.X l.var else (1 : MvPolynomial (Fin n) ℚ) - MvPolynomial.X l.var).sum ≤
      3 * c.length := by
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhd : polyTermSize (if l.sign = true then (MvPolynomial.X l.var : MvPolynomial (Fin n) ℚ)
            else 1 - MvPolynomial.X l.var) ≤ 3 := by
          cases l.sign
          · exact le_trans (polyTermSize_sub_le 1 (MvPolynomial.X l.var))
              (by have := polyTermSize_X_le l.var; rw [polyTermSize_one]; omega)
          · exact le_trans (polyTermSize_X_le l.var) (by decide)
        have htot := le_trans (polyTermSize_add_le _ _) (Nat.add_le_add hhd ih)
        omega
  omega

/-- Translate a CNF formula `cnf : CNF n` into the list of semi-algebraic linear inequalities
`cnfToSemiAlgAxioms cnf`. -/
noncomputable def cnfToSemiAlgAxioms {n : Nat} (cnf : CNF n) : List (MvPolynomial (Fin n) ℚ) :=
  cnf.map clauseToSemiAlgPoly

/-- Dynamic `LS_d` refutation of a propositional `CNF n`. -/
abbrev DynamicSemiAlgCNFProof (d : Nat) {n : Nat} (cnf : CNF n) :=
  DynamicSemiAlgProof d (cnfToSemiAlgAxioms cnf)

/-- Unconditional soundness of `DynamicSemiAlgCNFProof d cnf`. -/
theorem dynamicSemiAlgCNFProof_sound {d n : Nat} {cnf : CNF n}
    (π : DynamicSemiAlgCNFProof d cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      apply dynamicSemiAlgProof_sound π a
      intro f hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      exact (clauseToSemiAlgPoly_nonneg_iff c a).mpr
        ((PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf a).mp ha c hc)

/-- Dynamic `LS_d` packaged as a sound `CNFProofSystem` (measured by `DynamicSemiAlgProof.size`). -/
noncomputable def dynamicSemiAlgSystem (d : Nat) : CNFProofSystem where
  Proof := fun cnf => DynamicSemiAlgCNFProof d cnf
  size := fun π => π.size
  sound := fun π => dynamicSemiAlgCNFProof_sound π

/-- Whenever `1 ≤ N`, the tautology `1 ≥ 0` is derivable in `3` steps from `{x_0 ≥ 0, 1 - x_0 ≥ 0}`
alone without invoking `SemiAlgStep.axiomOne`. -/
theorem semiAlg_one_from_var {N : Nat} (hN : 1 ≤ N)
    (axioms : List (MvPolynomial (Fin N) ℚ)) :
    let v0 : Fin N := ⟨0, hN⟩
    let steps : List (SemiAlgStep N) := [.varNonneg v0, .varOneSub v0, .linComb 1 1 0 1]
    semiAlgStepsValid axioms.length 0 steps = true ∧
    steps.length = 3 ∧
    (semiAlgLines axioms steps).getLast? = some 1 ∧
    (∀ p ∈ semiAlgLines axioms steps, polyDeg p ≤ 1) := by
  intro v0 steps
  have hv : semiAlgStepsValid axioms.length 0 steps = true := by
    simp [steps, semiAlgStepsValid, SemiAlgStep.isWellFormed]
  have hlines : semiAlgLines axioms steps =
      [MvPolynomial.X v0, 1 - MvPolynomial.X v0, 1] := by
    simp only [steps, semiAlgLines, semiAlgLinesAux, SemiAlgStep.eval,
      List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.cons_append, Option.getD_some, one_smul]
    congr 1
    congr 1
    congr 1
    ring
  refine ⟨hv, rfl, by rw [hlines]; rfl, ?_⟩
  rw [hlines]
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact polyDeg_X_le v0
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact polyDeg_one_sub_X_le v0
    · rcases List.mem_singleton.mp hp with rfl
      simp

/-! ## Section 3: Composable DAG Builder & Equality Multiplier Gadgets -/

/-- Valid, degree-`≤ d` prefix state for constructing dynamic `LS_d` DAG derivations incrementally. -/
structure SemiAlgState {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ)) (d : Nat) where
  -- Accumulated inference steps.
  steps : List (SemiAlgStep N)
  -- Sequential well-formedness certificate.
  valid : semiAlgStepsValid axioms.length 0 steps = true
  -- Total degree bound `≤ d` across all derived lines.
  deg_le : ∀ p ∈ semiAlgLines axioms steps, polyDeg p ≤ d

/-- Read derived polynomial at index `i` (returning `0` if out of bounds). -/
noncomputable def SemiAlgState.line {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (i : Nat) : MvPolynomial (Fin N) ℚ :=
  (semiAlgLines axioms S.steps).getD i 0

/-- Cumulative degree-weighted polynomial size across all lines in `S`. -/
noncomputable def SemiAlgState.totalSize {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) : Nat :=
  ((semiAlgLines axioms S.steps).map fun p => polyTermSize p + 1).sum

/-- Empty initial derivation state. -/
def SemiAlgState.empty {N : Nat} (axioms : List (MvPolynomial (Fin N) ℚ)) (d : Nat) :
    SemiAlgState axioms d where
  steps := []
  valid := rfl
  deg_le := fun _ h => nomatch h

/-- Every in-bounds line of `S` has degree at most `d`. -/
theorem SemiAlgState.line_deg_le {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {i : Nat} (hi : i < S.steps.length) :
    polyDeg (S.line i) ≤ d := by
  apply S.deg_le
  dsimp only [SemiAlgState.line]
  have hi' : i < (semiAlgLines axioms S.steps).length := by rwa [semiAlgLines_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact List.getElem_mem hi'

/-- Finalize a `SemiAlgState` ending on `-1` into a `DynamicSemiAlgProof`. -/
def SemiAlgState.toProof {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {idx : Nat} (hi : idx < S.steps.length)
    (hlast : idx + 1 = S.steps.length) (hval : S.line idx = -1) :
    DynamicSemiAlgProof d axioms where
  steps := S.steps
  valid := S.valid
  nonempty := fun h => by rw [h] at hi; simp at hi
  deg_le := S.deg_le
  last_neg_one := by
    have hne : semiAlgLines axioms S.steps ≠ [] := by
      intro h
      have hl := semiAlgLines_length axioms S.steps
      rw [h, List.length_nil] at hl
      omega
    have hget : (semiAlgLines axioms S.steps).getLast hne = S.line idx := by
      rw [List.getLast_eq_getElem hne]
      dsimp only [SemiAlgState.line]
      have hlen := semiAlgLines_length axioms S.steps
      have hi_lt : idx < (semiAlgLines axioms S.steps).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      congr 1
      omega
    rw [List.getLast?_eq_some_getLast hne, hget, hval]

/-- Append one valid, degree-`≤ d` step `s` to `S`. -/
noncomputable def SemiAlgState.push {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d) :
    SemiAlgState axioms d where
  steps := S.steps ++ [s]
  valid := by
    rw [semiAlgStepsValid_append, S.valid, Bool.true_and, Nat.zero_add,
      semiAlgStepsValid, hwf, semiAlgStepsValid]
    rfl
  deg_le := by
    intro p hp
    rw [semiAlgLines, semiAlgLinesAux_append] at hp
    change p ∈ semiAlgLines axioms S.steps ++
      [s.eval axioms (semiAlgLines axioms S.steps)] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact S.deg_le p h1
    · obtain rfl := List.mem_singleton.mp h2
      exact hdeg

/-- Step count of `S.push` increases by `1`. -/
theorem SemiAlgState.push_length {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d) :
    (S.push s hwf hdeg).steps.length = S.steps.length + 1 :=
  List.length_append ..

/-- Prefix lines `< S.steps.length` are preserved identically by `S.push`. -/
theorem SemiAlgState.push_line_old {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d)
    {i : Nat} (hi : i < S.steps.length) :
    (S.push s hwf hdeg).line i = S.line i := by
  dsimp only [SemiAlgState.line, SemiAlgState.push]
  rw [semiAlgLines, semiAlgLinesAux_append]
  change (semiAlgLines axioms S.steps ++ [s.eval axioms (semiAlgLines axioms S.steps)]).getD i 0 =
    (semiAlgLines axioms S.steps).getD i 0
  have hi' : i < (semiAlgLines axioms S.steps).length := by rwa [semiAlgLines_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]

/-- Newly appended line at index `S.steps.length` equals `s.eval axioms (semiAlgLines axioms S.steps)`. -/
theorem SemiAlgState.push_line_new {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d) :
    (S.push s hwf hdeg).line S.steps.length = s.eval axioms (semiAlgLines axioms S.steps) := by
  dsimp only [SemiAlgState.line, SemiAlgState.push]
  rw [semiAlgLines, ← Nat.zero_add S.steps.length]
  exact semiAlgLinesAux_append_singleton_getD axioms [] S.steps s

/-- Total size increase of `S.push`. -/
theorem SemiAlgState.push_totalSize {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d) :
    (S.push s hwf hdeg).totalSize =
      S.totalSize + (polyTermSize (s.eval axioms (semiAlgLines axioms S.steps)) + 1) := by
  dsimp only [SemiAlgState.totalSize, SemiAlgState.push]
  rw [semiAlgLines, semiAlgLinesAux_append]
  change ((semiAlgLines axioms S.steps ++ [s.eval axioms (semiAlgLines axioms S.steps)]).map
    fun p => polyTermSize p + 1).sum = _
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Bundled extension of `S : SemiAlgState axioms d` producing a line equal to `P` with exact
step-length and cumulative-size bounds while preserving all earlier lines. -/
structure SemiAlgExt {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (P : MvPolynomial (Fin N) ℚ)
    (maxSteps maxSize : Nat) where
  state : SemiAlgState axioms d
  idx : Nat
  idx_lt : idx < state.steps.length
  line_eq : state.line idx = P
  len_le : S.steps.length ≤ state.steps.length
  steps_le : state.steps.length ≤ S.steps.length + maxSteps
  size_le : state.totalSize ≤ S.totalSize + maxSize
  preserves : ∀ i < S.steps.length, state.line i = S.line i

/-- Bundled extension deriving an equation `P = 0` (`idxPos` for `P ≥ 0` and `idxNeg` for
`-P ≥ 0`) from `S`. -/
structure SemiAlgEqExt {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (P : MvPolynomial (Fin N) ℚ)
    (maxSteps maxSize : Nat) where
  state : SemiAlgState axioms d
  idxPos : Nat
  idxNeg : Nat
  pos_lt : idxPos < state.steps.length
  neg_lt : idxNeg < state.steps.length
  pos_eq : state.line idxPos = P
  neg_eq : state.line idxNeg = -P
  len_le : S.steps.length ≤ state.steps.length
  steps_le : state.steps.length ≤ S.steps.length + maxSteps
  size_le : state.totalSize ≤ S.totalSize + maxSize
  preserves : ∀ i < S.steps.length, state.line i = S.line i

/-- Trivial zero-step extension pointing to an existing line `idx` of `S`. -/
def SemiAlgExt.ofExisting {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {idx : Nat} (hi : idx < S.steps.length) :
    SemiAlgExt S (S.line idx) 0 0 where
  state := S
  idx := idx
  idx_lt := hi
  line_eq := rfl
  len_le := le_refl _
  steps_le := by omega
  size_le := by omega
  preserves := fun _ _ => rfl

/-- Push a single valid step `s` yielding `SemiAlgExt`. -/
noncomputable def SemiAlgState.extPush {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (s : SemiAlgStep N)
    (hwf : s.isWellFormed axioms.length S.steps.length = true)
    (hdeg : polyDeg (s.eval axioms (semiAlgLines axioms S.steps)) ≤ d) :
    SemiAlgExt S (s.eval axioms (semiAlgLines axioms S.steps)) 1
      (polyTermSize (s.eval axioms (semiAlgLines axioms S.steps)) + 1) where
  state := S.push s hwf hdeg
  idx := S.steps.length
  idx_lt := by rw [S.push_length]; omega
  line_eq := S.push_line_new s hwf hdeg
  len_le := by rw [S.push_length]; omega
  steps_le := by rw [S.push_length]
  size_le := by rw [S.push_totalSize]
  preserves := fun i hi => S.push_line_old s hwf hdeg hi

/-- Cast the target polynomial and weaken step/size bounds of a `SemiAlgExt`. -/
def SemiAlgExt.cast {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    {S : SemiAlgState axioms d} {P Q : MvPolynomial (Fin N) ℚ} {ms₁ ms₂ sz₁ sz₂ : Nat}
    (E : SemiAlgExt S P ms₁ sz₁) (hPQ : P = Q) (hms : ms₁ ≤ ms₂) (hsz : sz₁ ≤ sz₂) :
    SemiAlgExt S Q ms₂ sz₂ where
  state := E.state
  idx := E.idx
  idx_lt := E.idx_lt
  line_eq := E.line_eq.trans hPQ
  len_le := E.len_le
  steps_le := by have := E.steps_le; omega
  size_le := by have := E.size_le; omega
  preserves := E.preserves

/-- Cast the target polynomial and weaken step/size bounds of a `SemiAlgEqExt`. -/
def SemiAlgEqExt.cast {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    {S : SemiAlgState axioms d} {P Q : MvPolynomial (Fin N) ℚ} {ms₁ ms₂ sz₁ sz₂ : Nat}
    (E : SemiAlgEqExt S P ms₁ sz₁) (hPQ : P = Q) (hms : ms₁ ≤ ms₂) (hsz : sz₁ ≤ sz₂) :
    SemiAlgEqExt S Q ms₂ sz₂ where
  state := E.state
  idxPos := E.idxPos
  idxNeg := E.idxNeg
  pos_lt := E.pos_lt
  neg_lt := E.neg_lt
  pos_eq := E.pos_eq.trans hPQ
  neg_eq := E.neg_eq.trans (congrArg Neg.neg hPQ)
  len_le := E.len_le
  steps_le := by have := E.steps_le; omega
  size_le := by have := E.size_le; omega
  preserves := E.preserves

/-- Compose two `SemiAlgExt`s sequentially (`S ↦ E₁.state ↦ E₂.state`), combining bounds cleanly. -/
def SemiAlgExt.comp {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    {S : SemiAlgState axioms d} {P Q : MvPolynomial (Fin N) ℚ} {ms₁ sz₁ ms₂ sz₂ : Nat}
    (E₁ : SemiAlgExt S P ms₁ sz₁) (E₂ : SemiAlgExt E₁.state Q ms₂ sz₂) :
    SemiAlgExt S Q (ms₁ + ms₂) (sz₁ + sz₂) where
  state := E₂.state
  idx := E₂.idx
  idx_lt := E₂.idx_lt
  line_eq := E₂.line_eq
  len_le := le_trans E₁.len_le E₂.len_le
  steps_le := by have h1 := E₁.steps_le; have h2 := E₂.steps_le; omega
  size_le := by have h1 := E₁.size_le; have h2 := E₂.size_le; omega
  preserves := fun i hi =>
    (E₂.preserves i (lt_of_lt_of_le hi E₁.len_le)).trans (E₁.preserves i hi)

/-- Add two existing lines `i` and `j` of `S` in `1` step. -/
noncomputable def SemiAlgState.extAdd {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {i j : Nat}
    (hi : i < S.steps.length) (hj : j < S.steps.length) :
    SemiAlgExt S (S.line i + S.line j) 1 (polyTermSize (S.line i + S.line j) + 1) :=
  (S.extPush (.linComb 1 1 i j)
    (by simp [SemiAlgStep.isWellFormed, hi, hj])
    (by
      change polyDeg ((1 : ℚ) • S.line i + (1 : ℚ) • S.line j) ≤ d
      rw [one_smul, one_smul]
      exact le_trans (polyDeg_add_le _ _) (max_le (S.line_deg_le hi) (S.line_deg_le hj)))).cast
    (by change (1 : ℚ) • S.line i + (1 : ℚ) • S.line j = S.line i + S.line j; rw [one_smul, one_smul])
    (le_refl _)
    (by change polyTermSize ((1 : ℚ) • S.line i + (1 : ℚ) • S.line j) + 1 ≤ _; rw [one_smul, one_smul])

/-- Scale existing line `i` by `c ≥ 0` in `1` step. -/
noncomputable def SemiAlgState.extScale {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (c : ℚ) (hc : 0 ≤ c) {i : Nat} (hi : i < S.steps.length) :
    SemiAlgExt S (c • S.line i) 1 (polyTermSize (c • S.line i) + 1) :=
  (S.extPush (.linComb c 0 i i)
    (by simp [SemiAlgStep.isWellFormed, hc, hi])
    (by
      change polyDeg (c • S.line i + (0 : ℚ) • S.line i) ≤ d
      rw [zero_smul, add_zero]
      exact le_trans (polyDeg_smul_le c _) (S.line_deg_le hi))).cast
    (by change c • S.line i + (0 : ℚ) • S.line i = c • S.line i; rw [zero_smul, add_zero])
    (le_refl _)
    (by change polyTermSize (c • S.line i + (0 : ℚ) • S.line i) + 1 ≤ _; rw [zero_smul, add_zero])

/-- Multiply existing line `i` by `X v` in `1` step. -/
noncomputable def SemiAlgState.extMulVar {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {i : Nat} (hi : i < S.steps.length) (v : Fin N)
    (hdeg : polyDeg (S.line i) + 1 ≤ d) :
    SemiAlgExt S (S.line i * MvPolynomial.X v) 1
      (polyTermSize (S.line i * MvPolynomial.X v) + 1) :=
  S.extPush (.mulVar i v) (by simp [SemiAlgStep.isWellFormed, hi]) (by
    change polyDeg (S.line i * MvPolynomial.X v) ≤ d
    exact le_trans (polyDeg_mul_le _ _) (Nat.add_le_add_left (polyDeg_X_le v) _ |>.trans (by omega)))

/-- Multiply existing line `i` by `1 - X v` in `1` step. -/
noncomputable def SemiAlgState.extMulOneSub {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {i : Nat} (hi : i < S.steps.length) (v : Fin N)
    (hdeg : polyDeg (S.line i) + 1 ≤ d) :
    SemiAlgExt S (S.line i * (1 - MvPolynomial.X v)) 1
      (polyTermSize (S.line i * (1 - MvPolynomial.X v)) + 1) :=
  S.extPush (.mulOneSub i v) (by simp [SemiAlgStep.isWellFormed, hi]) (by
    change polyDeg (S.line i * (1 - MvPolynomial.X v)) ≤ d
    exact le_trans (polyDeg_mul_le _ _)
      (Nat.add_le_add_left (polyDeg_one_sub_X_le v) _ |>.trans (by omega)))

/-- Derive `0 ≥ 0` in at most `2` steps (`axiomOne` + `0 • 1`). -/
noncomputable def SemiAlgState.extZero {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) : SemiAlgExt S 0 2 3 :=
  let e1 := S.extPush .axiomOne rfl (by change polyDeg (1 : MvPolynomial (Fin N) ℚ) ≤ d; simp)
  let e2 := e1.state.extScale 0 (le_refl 0) e1.idx_lt
  ((e1.comp e2).cast (by rw [zero_smul]) (by omega) (by
    have h2 : polyTermSize ((0 : ℚ) • e1.state.line e1.idx) = 0 := by rw [zero_smul, polyTermSize_zero]
    change (polyTermSize (1 : MvPolynomial (Fin N) ℚ) + 1) +
      (polyTermSize ((0 : ℚ) • e1.state.line e1.idx) + 1) ≤ 3
    rw [polyTermSize_one, h2])).cast rfl (le_refl _) (le_refl _)

/-- Sum a list of existing line indices `idxs` in `S` into `∑ i ∈ idxs, S.line i`. -/
noncomputable def SemiAlgState.extAddList {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (idxs : List Nat)
    (hidxs : ∀ i ∈ idxs, i < S.steps.length)
    (B : Nat) (hB : ∀ i ∈ idxs, polyTermSize (S.line i) ≤ B) :
    SemiAlgExt S (idxs.map S.line).sum (idxs.length + 2)
      ((idxs.length + 2) * (idxs.length * B + 2)) := by
  induction idxs generalizing S with
  | nil =>
      exact S.extZero.cast rfl (by simp) (by simp)
  | cons i rest ih =>
      have hi : i < S.steps.length := hidxs i List.mem_cons_self
      have hrest : ∀ j ∈ rest, j < S.steps.length := fun j hj => hidxs j (List.mem_cons_of_mem _ hj)
      have hB_i : polyTermSize (S.line i) ≤ B := hB i List.mem_cons_self
      have hB_rest : ∀ j ∈ rest, polyTermSize (S.line j) ≤ B :=
        fun j hj => hB j (List.mem_cons_of_mem _ hj)
      let eTail := ih S hrest hB_rest
      have hi' : i < eTail.state.steps.length := lt_of_lt_of_le hi eTail.len_le
      let eSum := eTail.state.extAdd hi' eTail.idx_lt
      have hpres_i : eTail.state.line i = S.line i := eTail.preserves i hi
      have hsum_eq : eTail.state.line i + eTail.state.line eTail.idx =
          ((i :: rest).map S.line).sum := by
        rw [hpres_i, eTail.line_eq, List.map_cons, List.sum_cons]
      have hsum_sz : polyTermSize (eTail.state.line i + eTail.state.line eTail.idx) ≤
          (rest.length + 1) * B := by
        rw [hsum_eq]
        have hlist_sz : ∀ (l : List Nat), (∀ j ∈ l, polyTermSize (S.line j) ≤ B) →
            polyTermSize (l.map S.line).sum ≤ l.length * B := by
          intro l hl
          induction l with
          | nil => simp
          | cons u us ihu =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hu := hl u List.mem_cons_self
              have hus := ihu fun v hv => hl v (List.mem_cons_of_mem _ hv)
              have had := polyTermSize_add_le (S.line u) (us.map S.line).sum
              rw [Nat.succ_mul]
              omega
        exact hlist_sz (i :: rest) hB
      refine (eTail.comp eSum).cast hsum_eq (by simp) ?_
      have hs1 := Nat.add_le_add eTail.size_le (le_refl (polyTermSize (eTail.state.line i +
        eTail.state.line eTail.idx) + 1))
      have hbound1 : (rest.length + 2) * (rest.length * B + 2) +
          (polyTermSize (eTail.state.line i + eTail.state.line eTail.idx) + 1) ≤
          ((i :: rest).length + 2) * ((i :: rest).length * B + 2) := by
        simp only [List.length_cons]
        have hle_b : rest.length * B + 2 ≤ (rest.length + 1) * B + 2 := by
          rw [Nat.succ_mul]; omega
        have hle_mul := Nat.mul_le_mul_left (rest.length + 2) hle_b
        have hstep : (rest.length + 2) * ((rest.length + 1) * B + 2) + ((rest.length + 1) * B + 2) =
            (rest.length + 1 + 2) * ((rest.length + 1) * B + 2) := by ring
        omega
      exact le_trans (by omega) hbound1

/-- Linear combination of `terms : List (ℚ × Nat)` (`∀ t ∈ terms, 0 ≤ t.1 ∧ t.2 < S.steps.length`)
into `∑ t ∈ terms, t.1 • S.line t.2` in `≤ 2 * terms.length + 2` steps. -/
noncomputable def SemiAlgState.extLinCombList {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (terms : List (ℚ × Nat))
    (hterms : ∀ t ∈ terms, 0 ≤ t.1 ∧ t.2 < S.steps.length)
    (B : Nat) (hB : ∀ t ∈ terms, polyTermSize (S.line t.2) ≤ B) :
    SemiAlgExt S (terms.map fun t => t.1 • S.line t.2).sum
      (2 * terms.length + 2) ((2 * terms.length + 2) * (terms.length * B + 2)) := by
  induction terms generalizing S with
  | nil => exact S.extZero.cast rfl (by simp) (by simp)
  | cons t rest ih =>
      have ht := hterms t List.mem_cons_self
      have hrest : ∀ u ∈ rest, 0 ≤ u.1 ∧ u.2 < S.steps.length :=
        fun u hu => hterms u (List.mem_cons_of_mem _ hu)
      have hB_t : polyTermSize (S.line t.2) ≤ B := hB t List.mem_cons_self
      have hB_rest : ∀ u ∈ rest, polyTermSize (S.line u.2) ≤ B :=
        fun u hu => hB u (List.mem_cons_of_mem _ hu)
      let eSc := S.extScale t.1 ht.1 ht.2
      have hrest' : ∀ u ∈ rest, 0 ≤ u.1 ∧ u.2 < eSc.state.steps.length :=
        fun u hu => ⟨(hrest u hu).1, lt_of_lt_of_le (hrest u hu).2 eSc.len_le⟩
      have hB_rest' : ∀ u ∈ rest, polyTermSize (eSc.state.line u.2) ≤ B := fun u hu => by
        rw [eSc.preserves u.2 (hrest u hu).2]; exact hB_rest u hu
      let eTail := ih eSc.state hrest' hB_rest'
      have hsc_lt' : eSc.idx < eTail.state.steps.length := lt_of_lt_of_le eSc.idx_lt eTail.len_le
      let eSum := eTail.state.extAdd hsc_lt' eTail.idx_lt
      have hsc_eq : eTail.state.line eSc.idx = t.1 • S.line t.2 := by
        rw [eTail.preserves eSc.idx eSc.idx_lt, eSc.line_eq]
      have htail_eq : eTail.state.line eTail.idx = (rest.map fun u => u.1 • S.line u.2).sum := by
        rw [eTail.line_eq]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        rw [eSc.preserves u.2 (hrest u hu).2]
      have hsum_eq : eTail.state.line eSc.idx + eTail.state.line eTail.idx =
          ((t :: rest).map fun u => u.1 • S.line u.2).sum := by
        rw [hsc_eq, htail_eq, List.map_cons, List.sum_cons]
      have hsc_sz : polyTermSize (t.1 • S.line t.2) ≤ B :=
        le_trans (polyTermSize_smul_le _ _) hB_t
      have hsum_sz : polyTermSize (eTail.state.line eSc.idx + eTail.state.line eTail.idx) ≤
          (rest.length + 1) * B := by
        rw [hsum_eq]
        have hlist_sz : ∀ (l : List (ℚ × Nat)), (∀ u ∈ l, polyTermSize (S.line u.2) ≤ B) →
            polyTermSize (l.map fun u => u.1 • S.line u.2).sum ≤ l.length * B := by
          intro l hl
          induction l with
          | nil => simp
          | cons u us ihu =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hu := le_trans (polyTermSize_smul_le u.1 (S.line u.2)) (hl u List.mem_cons_self)
              have hus := ihu fun v hv => hl v (List.mem_cons_of_mem _ hv)
              have had := polyTermSize_add_le (u.1 • S.line u.2)
                (us.map fun w => w.1 • S.line w.2).sum
              rw [Nat.succ_mul]; omega
        exact hlist_sz (t :: rest) hB
      refine (eSc.comp (eTail.comp eSum)).cast hsum_eq (by simp; omega) ?_
      simp only [List.length_cons]
      have hsc_s : polyTermSize (t.1 • S.line t.2) + 1 ≤ (rest.length + 1) * B + 2 := by
        nlinarith
      have htail_s : (2 * rest.length + 2) * (rest.length * B + 2) ≤
          (2 * rest.length + 2) * ((rest.length + 1) * B + 2) :=
        Nat.mul_le_mul_left _ (by rw [Nat.succ_mul]; omega)
      have hadd_s : polyTermSize (eTail.state.line eSc.idx + eTail.state.line eTail.idx) + 1 ≤
          (rest.length + 1) * B + 2 := by omega
      have htot : (polyTermSize (t.1 • S.line t.2) + 1) +
          ((2 * rest.length + 2) * (rest.length * B + 2) +
            (polyTermSize (eTail.state.line eSc.idx + eTail.state.line eTail.idx) + 1)) ≤
          (2 * (rest.length + 1) + 2) * ((rest.length + 1) * B + 2) := by
        have hm : (2 * rest.length + 2) * ((rest.length + 1) * B + 2) +
            2 * ((rest.length + 1) * B + 2) =
            (2 * (rest.length + 1) + 2) * ((rest.length + 1) * B + 2) := by ring
        omega
      exact le_trans (by omega) htot

/-- Multiply a derived equation `P = 0` (`idxPos` for `P`, `idxNeg` for `-P`) by `X v`. -/
noncomputable def SemiAlgState.extMulEqByVar {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P) (hN : S.line idxNeg = -P)
    (v : Fin N) (hdeg : polyDeg P + 1 ≤ d) :
    SemiAlgEqExt S (P * MvPolynomial.X v) 2 (2 * (2 * polyTermSize P + 1)) :=
  have hx : polyDeg (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 1 := polyDeg_X_le v
  have hdeg_pos : polyDeg (S.line idxPos * MvPolynomial.X v) ≤ d := by
    rw [hP]
    exact le_trans (polyDeg_mul_le _ _) (by omega)
  have hdeg_neg : polyDeg (S.line idxNeg * MvPolynomial.X v) ≤ d := by
    rw [hN, neg_mul, polyDeg_neg]
    exact le_trans (polyDeg_mul_le _ _) (by omega)
  let e1 := S.extPush (.mulVar idxPos v) (by simp [SemiAlgStep.isWellFormed, hPos]) hdeg_pos
  have hNeg' : idxNeg < e1.state.steps.length := lt_of_lt_of_le hNeg e1.len_le
  let e2 := e1.state.extPush (.mulVar idxNeg v)
    (by simp [SemiAlgStep.isWellFormed, hNeg'])
    (by change polyDeg (e1.state.line idxNeg * MvPolynomial.X v) ≤ d
        rw [e1.preserves idxNeg hNeg]; exact hdeg_neg)
  { state := e2.state
    idxPos := e1.idx
    idxNeg := e2.idx
    pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
    neg_lt := e2.idx_lt
    pos_eq := by
      rw [e2.preserves e1.idx e1.idx_lt, e1.line_eq]
      change S.line idxPos * MvPolynomial.X v = _; rw [hP]
    neg_eq := by
      rw [e2.line_eq]; change e1.state.line idxNeg * MvPolynomial.X v = -(P * MvPolynomial.X v)
      rw [e1.preserves idxNeg hNeg, hN, neg_mul]
    len_le := le_trans e1.len_le e2.len_le
    steps_le := by have := e1.steps_le; have := e2.steps_le; omega
    size_le := by
      have hsz1 : polyTermSize (S.line idxPos * MvPolynomial.X v) ≤ 2 * polyTermSize P := by
        rw [hP]
        have hm := polyTermSize_mul_le P (MvPolynomial.X v)
        have hx := polyTermSize_X_le v
        nlinarith
      have hsz2 : polyTermSize (e1.state.line idxNeg * MvPolynomial.X v) ≤ 2 * polyTermSize P := by
        rw [e1.preserves idxNeg hNeg, hN, neg_mul, polyTermSize_neg]
        have hm := polyTermSize_mul_le P (MvPolynomial.X v)
        have hx := polyTermSize_X_le v
        nlinarith
      have ha1 := e1.size_le
      have ha2 := e2.size_le
      change e1.state.totalSize ≤ S.totalSize + (polyTermSize (S.line idxPos * MvPolynomial.X v) + 1) at ha1
      change e2.state.totalSize ≤ e1.state.totalSize +
        (polyTermSize (e1.state.line idxNeg * MvPolynomial.X v) + 1) at ha2
      omega
    preserves := fun i hi =>
      (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }

/-- Multiply a derived equation `P = 0` (`idxPos`, `idxNeg`) by an arbitrary scalar `c : ℚ`
(positive, zero, or negative). -/
noncomputable def SemiAlgState.extMulEqByRat {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P) (hN : S.line idxNeg = -P) (c : ℚ) :
    SemiAlgEqExt S (c • P) 2 (2 * (polyTermSize P + 1)) :=
  if hc : 0 ≤ c then
    let e1 := S.extScale c hc hPos
    let e2 := e1.state.extScale c hc (lt_of_lt_of_le hNeg e1.len_le)
    { state := e2.state
      idxPos := e1.idx
      idxNeg := e2.idx
      pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
      neg_lt := e2.idx_lt
      pos_eq := by rw [e2.preserves e1.idx e1.idx_lt, e1.line_eq, hP]
      neg_eq := by rw [e2.line_eq, e1.preserves idxNeg hNeg, hN, smul_neg]
      len_le := le_trans e1.len_le e2.len_le
      steps_le := by have := e1.steps_le; have := e2.steps_le; omega
      size_le := by
        have h1 : polyTermSize (c • S.line idxPos) ≤ polyTermSize P := by
          rw [hP]; exact polyTermSize_smul_le c P
        have h2 : polyTermSize (c • e1.state.line idxNeg) ≤ polyTermSize P := by
          rw [e1.preserves idxNeg hNeg, hN, smul_neg, polyTermSize_neg]
          exact polyTermSize_smul_le c P
        have ha1 := e1.size_le; have ha2 := e2.size_le
        omega
      preserves := fun i hi =>
        (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }
  else
    have hc_neg : 0 ≤ -c := by linarith
    let e1 := S.extScale (-c) hc_neg hNeg
    let e2 := e1.state.extScale (-c) hc_neg (lt_of_lt_of_le hPos e1.len_le)
    { state := e2.state
      idxPos := e1.idx
      idxNeg := e2.idx
      pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
      neg_lt := e2.idx_lt
      pos_eq := by rw [e2.preserves e1.idx e1.idx_lt, e1.line_eq, hN, neg_smul, smul_neg, neg_neg]
      neg_eq := by rw [e2.line_eq, e1.preserves idxPos hPos, hP, neg_smul]
      len_le := le_trans e1.len_le e2.len_le
      steps_le := by have := e1.steps_le; have := e2.steps_le; omega
      size_le := by
        have h1 : polyTermSize ((-c) • S.line idxNeg) ≤ polyTermSize P := by
          rw [hN, neg_smul, smul_neg, neg_neg]; exact polyTermSize_smul_le c P
        have h2 : polyTermSize ((-c) • e1.state.line idxPos) ≤ polyTermSize P := by
          rw [e1.preserves idxPos hPos, hP, neg_smul, polyTermSize_neg]
          exact polyTermSize_smul_le c P
        have ha1 := e1.size_le; have ha2 := e2.size_le
        omega
      preserves := fun i hi =>
        (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }

/-- Multiply a derived equation `P = 0` by a monomial variable list `(vs.map X).prod` with
polynomial size overhead `O(vs.length^2 * polyTermSize P)`. -/
noncomputable def SemiAlgState.extMulEqByVarList {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P) (hN : S.line idxNeg = -P)
    (vs : List (Fin N)) (hdeg : polyDeg P + vs.length ≤ d) :
    SemiAlgEqExt S (P * (vs.map MvPolynomial.X).prod)
      (2 * vs.length) (2 * vs.length * (2 * (vs.length + 1) * polyTermSize P + 1)) := by
  have hgen : ∀ (rem pref : List (Fin N)) (Scur : SemiAlgState axioms d)
      (iPos iNeg : Nat) (hiPos : iPos < Scur.steps.length) (hiNeg : iNeg < Scur.steps.length)
      (hPosEq : Scur.line iPos = P * (pref.map MvPolynomial.X).prod)
      (hNegEq : Scur.line iNeg = -(P * (pref.map MvPolynomial.X).prod))
      (hrem : polyDeg P + pref.length + rem.length ≤ d),
      SemiAlgEqExt Scur (P * ((pref ++ rem).map MvPolynomial.X).prod)
        (2 * rem.length)
        (2 * rem.length * (2 * (pref.length + rem.length + 1) * polyTermSize P + 1)) := by
    intro rem
    induction rem with
    | nil =>
        intro pref Scur iPos iNeg hiPos hiNeg hPosEq hNegEq _
        exact
          { state := Scur
            idxPos := iPos
            idxNeg := iNeg
            pos_lt := hiPos
            neg_lt := hiNeg
            pos_eq := by simpa using hPosEq
            neg_eq := by simpa using hNegEq
            len_le := le_refl _
            steps_le := by simp
            size_le := by simp
            preserves := fun _ _ => rfl }
    | cons v rest ih =>
        intro pref Scur iPos iNeg hiPos hiNeg hPosEq hNegEq hrem
        have hdeg_step : polyDeg (P * (pref.map MvPolynomial.X).prod) + 1 ≤ d := by
          have hpr : polyDeg (P * (pref.map MvPolynomial.X).prod) ≤ polyDeg P + pref.length := by
            rw [← monomial_varListToMono_eq_prod]
            refine le_trans (polyDeg_mul_le _ _) (Nat.add_le_add_left ?_ _)
            have hpl : polyDeg (MvPolynomial.monomial (varListToMono pref) (1 : ℚ)) ≤ pref.length := by
              rw [monomial_varListToMono_eq_prod]
              clear hPosEq hNegEq hrem hiPos hiNeg
              induction pref with
              | nil => simp
              | cons u us ihu =>
                  simp only [List.map_cons, List.prod_cons, List.length_cons]
                  have hxu : polyDeg (MvPolynomial.X u : MvPolynomial (Fin N) ℚ) ≤ 1 := polyDeg_X_le u
                  have hm := polyDeg_mul_le (MvPolynomial.X u : MvPolynomial (Fin N) ℚ)
                    (us.map MvPolynomial.X).prod
                  omega
            exact hpl
          simp only [List.length_cons] at hrem
          omega
        let e1 := Scur.extMulEqByVar hiPos hiNeg hPosEq hNegEq v hdeg_step
        have hpref_next_eq : (P * (pref.map MvPolynomial.X).prod) * MvPolynomial.X v =
            P * ((pref ++ [v]).map MvPolynomial.X).prod := by
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            mul_assoc]
        have hlen_next : (pref ++ [v]).length = pref.length + 1 := by simp
        have hrem_next : polyDeg P + (pref ++ [v]).length + rest.length ≤ d := by
          have hrc : (v :: rest).length = rest.length + 1 := List.length_cons
          omega
        let e2 := ih (pref ++ [v]) e1.state e1.idxPos e1.idxNeg e1.pos_lt e1.neg_lt
          (e1.pos_eq.trans hpref_next_eq)
          (e1.neg_eq.trans (congrArg Neg.neg hpref_next_eq)) hrem_next
        have hpref_assoc : (pref ++ [v]) ++ rest = pref ++ (v :: rest) := by simp
        refine
          { state := e2.state
            idxPos := e2.idxPos
            idxNeg := e2.idxNeg
            pos_lt := e2.pos_lt
            neg_lt := e2.neg_lt
            pos_eq := by rw [e2.pos_eq, hpref_assoc]
            neg_eq := by rw [e2.neg_eq, hpref_assoc]
            len_le := le_trans e1.len_le e2.len_le
            steps_le := by
              have ha := e1.steps_le; have hb := e2.steps_le
              simp only [List.length_cons]; omega
            size_le := ?_
            preserves := fun i hi =>
              (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }
        have hsz_pref : polyTermSize (P * (pref.map MvPolynomial.X).prod) ≤
            (pref.length + 1) * polyTermSize P := by
          have hpr : polyTermSize ((pref.map MvPolynomial.X).prod : MvPolynomial (Fin N) ℚ) ≤
              pref.length + 1 := by
            rw [← monomial_varListToMono_eq_prod]
            have hdeg_m : monoDeg (varListToMono pref) ≤ pref.length := by
              clear hPosEq hNegEq hrem hiPos hiNeg hdeg_step e1 e2 hpref_next_eq hlen_next
                hrem_next hpref_assoc
              induction pref with
              | nil => simp [varListToMono, monoDeg]
              | cons u us ihu =>
                  simp only [varListToMono, monoDeg_add]
                  have hu : monoDeg (Finsupp.single u 1) ≤ 1 := by
                    dsimp only [monoDeg]
                    rw [Finsupp.sum_single_index (by rfl)]
                  rw [List.length_cons, Nat.add_comm us.length 1]
                  exact Nat.add_le_add hu ihu
            rw [← one_smul ℚ (MvPolynomial.monomial (varListToMono pref) (1 : ℚ))]
            exact le_trans (polyTermSize_smul_monomial_le 1 _) (Nat.succ_le_succ hdeg_m)
          calc
            polyTermSize (P * (pref.map MvPolynomial.X).prod)
                ≤ polyTermSize P * polyTermSize ((pref.map MvPolynomial.X).prod) :=
              polyTermSize_mul_le _ _
            _ ≤ polyTermSize P * (pref.length + 1) := Nat.mul_le_mul_left _ hpr
            _ = (pref.length + 1) * polyTermSize P := Nat.mul_comm _ _
        have ha1 := e1.size_le
        have ha2 := e2.size_le
        have hpref_len : pref.length + 1 ≤ pref.length + (v :: rest).length + 1 := by
          simp only [List.length_cons]; omega
        have hsub1 : 2 * (2 * polyTermSize (P * (pref.map MvPolynomial.X).prod) + 1) ≤
            2 * (2 * (pref.length + (v :: rest).length + 1) * polyTermSize P + 1) := by
          have := Nat.mul_le_mul_right (polyTermSize P) hpref_len
          nlinarith
        have hlen_eq : (pref ++ [v]).length + rest.length + 1 = pref.length + (v :: rest).length + 1 := by
          simp; omega
        have ha2 : e2.state.totalSize ≤ e1.state.totalSize +
            2 * rest.length * (2 * (pref.length + (v :: rest).length + 1) * polyTermSize P + 1) := by
          simpa only [hlen_eq] using e2.size_le
        have htot : 2 * (2 * (pref.length + (v :: rest).length + 1) * polyTermSize P + 1) +
            2 * rest.length * (2 * (pref.length + (v :: rest).length + 1) * polyTermSize P + 1) =
            2 * (v :: rest).length * (2 * (pref.length + (v :: rest).length + 1) * polyTermSize P + 1) := by
          simp only [List.length_cons]; ring
        omega
  simpa using hgen vs [] S idxPos idxNeg hPos hNeg (by simpa using hP) (by simpa using hN)
    (by simpa using hdeg)

private theorem extMulPoly_steps_arith (d w_r : Nat) :
    2 * d + 2 + (4 * w_r + 2) + 1 + 1 ≤ 4 * (d + 1 + w_r) + 2 := by omega

private theorem extMulPoly_size_arith (d w_r Psz S0 S1 S2 S3 S4 S5 : Nat)
    (h1 : S1 ≤ S0 + 2 * d * (2 * (d + 1 + w_r) * Psz + 2))
    (h2 : S2 ≤ S1 + (2 * (d + 1 + w_r) * Psz + 2))
    (h3 : S3 ≤ S2 + (4 * w_r + 2) * (2 * (d + 1 + w_r) * Psz + 2))
    (h4 : S4 ≤ S3 + ((d + 1 + w_r) * Psz + 1))
    (h5 : S5 ≤ S4 + ((d + 1 + w_r) * Psz + 1)) :
    S5 ≤ S0 + (4 * (d + 1 + w_r) + 2) * (2 * (d + 1 + w_r) * Psz + 2) := by
  let B := 2 * (d + 1 + w_r) * Psz + 2
  have hB : (d + 1 + w_r) * Psz + 1 + ((d + 1 + w_r) * Psz + 1) = B := by ring
  have hc : 2 * d * B + B + (4 * w_r + 2) * B + B = (2 * d + 4 * w_r + 4) * B := by ring
  have hm : (2 * d + 4 * w_r + 4) * B ≤ (4 * (d + 1 + w_r) + 2) * B :=
    Nat.mul_le_mul_right B (by omega)
  change S1 ≤ S0 + 2 * d * B at h1
  change S2 ≤ S1 + B at h2
  change S3 ≤ S2 + (4 * w_r + 2) * B at h3
  change S5 ≤ S0 + (4 * (d + 1 + w_r) + 2) * B
  omega

/-- Multiply a derived equation `P = 0` by an arbitrary polynomial `M : MvPolynomial (Fin N) ℚ`. -/
noncomputable def SemiAlgState.extMulEqByPoly {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P) (hN : S.line idxNeg = -P)
    (M : MvPolynomial (Fin N) ℚ) (hdeg : polyDeg P + polyDeg M ≤ d) :
    SemiAlgEqExt S (M * P)
      (4 * polyTermSize M + 2)
      ((4 * polyTermSize M + 2) * (2 * polyTermSize M * polyTermSize P + 2)) := by
  have hgen : ∀ (ms : List (Fin N →₀ Nat)) (Scur : SemiAlgState axioms d)
      (iPos iNeg : Nat) (hiPos : iPos < Scur.steps.length) (hiNeg : iNeg < Scur.steps.length)
      (hPosEq : Scur.line iPos = P) (hNegEq : Scur.line iNeg = -P)
      (hms_nd : ms.Nodup) (hms_sub : ∀ m ∈ ms, m ∈ M.support),
      let Msub : MvPolynomial (Fin N) ℚ := (ms.map fun m => M.coeff m • MvPolynomial.monomial m 1).sum
      SemiAlgEqExt Scur (Msub * P)
        (4 * ((ms.map fun m => monoDeg m + 1).sum) + 2)
        ((4 * ((ms.map fun m => monoDeg m + 1).sum) + 2) *
          (2 * ((ms.map fun m => monoDeg m + 1).sum) * polyTermSize P + 2)) := by
    intro ms
    induction ms with
    | nil =>
        intro Scur iPos iNeg _ _ _ _ _ _
        dsimp only [List.map_nil, List.sum_nil, zero_mul]
        have ez := Scur.extZero
        exact
          { state := ez.state
            idxPos := ez.idx
            idxNeg := ez.idx
            pos_lt := ez.idx_lt
            neg_lt := ez.idx_lt
            pos_eq := ez.line_eq
            neg_eq := by simp [ez.line_eq]
            len_le := ez.len_le
            steps_le := by have := ez.steps_le; omega
            size_le := by simp only [List.map_nil, List.sum_nil]; have := ez.size_le; omega
            preserves := ez.preserves }
    | cons m rest ih =>
        intro Scur iPos iNeg hiPos hiNeg hPosEq hNegEq hms_nd hms_sub
        obtain ⟨_, hrest_nd⟩ := List.nodup_cons.mp hms_nd
        have hm_in : m ∈ M.support := hms_sub m List.mem_cons_self
        have hrest_sub : ∀ m' ∈ rest, m' ∈ M.support :=
          fun m' hm' => hms_sub m' (List.mem_cons_of_mem _ hm')
        have hm_deg : monoDeg m ≤ polyDeg M := monoDeg_le_polyDeg hm_in
        have hdeg_m : polyDeg P + (monoVarList m).length ≤ d := by
          rw [(monoVarList_spec m).1]; omega
        let eVars := Scur.extMulEqByVarList hiPos hiNeg hPosEq hNegEq (monoVarList m) hdeg_m
        have hmono_eq : P * ((monoVarList m).map MvPolynomial.X).prod =
            P * MvPolynomial.monomial m 1 := by
          rw [(monoVarList_spec m).2]
        let eScal := eVars.state.extMulEqByRat eVars.pos_lt eVars.neg_lt
          (eVars.pos_eq.trans hmono_eq)
          (eVars.neg_eq.trans (congrArg Neg.neg hmono_eq)) (M.coeff m)
        have hterm_eq : M.coeff m • (P * MvPolynomial.monomial m 1) =
            (M.coeff m • MvPolynomial.monomial m 1) * P := by
          rw [smul_mul_assoc, mul_comm P _]
        have hiPos' : iPos < eScal.state.steps.length :=
          lt_of_lt_of_le (lt_of_lt_of_le hiPos eVars.len_le) eScal.len_le
        have hiNeg' : iNeg < eScal.state.steps.length :=
          lt_of_lt_of_le (lt_of_lt_of_le hiNeg eVars.len_le) eScal.len_le
        have hPosEq' : eScal.state.line iPos = P := by
          rw [eScal.preserves iPos (lt_of_lt_of_le hiPos eVars.len_le), eVars.preserves iPos hiPos, hPosEq]
        have hNegEq' : eScal.state.line iNeg = -P := by
          rw [eScal.preserves iNeg (lt_of_lt_of_le hiNeg eVars.len_le), eVars.preserves iNeg hiNeg, hNegEq]
        let eRest := ih eScal.state iPos iNeg hiPos' hiNeg' hPosEq' hNegEq' hrest_nd hrest_sub
        let eAddPos := eRest.state.extAdd (lt_of_lt_of_le eScal.pos_lt eRest.len_le) eRest.pos_lt
        let eAddNeg := eAddPos.state.extAdd
          (lt_of_lt_of_le (lt_of_lt_of_le eScal.neg_lt eRest.len_le) eAddPos.len_le)
          (lt_of_lt_of_le eRest.neg_lt eAddPos.len_le)
        let Mrest : MvPolynomial (Fin N) ℚ :=
          (rest.map fun m' => M.coeff m' • MvPolynomial.monomial m' 1).sum
        let Mall : MvPolynomial (Fin N) ℚ :=
          ((m :: rest).map fun m' => M.coeff m' • MvPolynomial.monomial m' 1).sum
        have hMall_split : Mall = M.coeff m • MvPolynomial.monomial m 1 + Mrest := by
          dsimp only [Mall, Mrest]
          rw [List.map_cons, List.sum_cons]
        have hscal_pos : eRest.state.line eScal.idxPos =
            (M.coeff m • MvPolynomial.monomial m 1) * P := by
          rw [eRest.preserves eScal.idxPos eScal.pos_lt, eScal.pos_eq, hterm_eq]
        have hscal_neg : eRest.state.line eScal.idxNeg =
            -((M.coeff m • MvPolynomial.monomial m 1) * P) := by
          rw [eRest.preserves eScal.idxNeg eScal.neg_lt, eScal.neg_eq, hterm_eq]
        have hpos_val : eRest.state.line eScal.idxPos + eRest.state.line eRest.idxPos = Mall * P := by
          rw [hscal_pos, eRest.pos_eq, ← add_mul, ← hMall_split]
        have hneg_val : eAddPos.state.line eScal.idxNeg + eAddPos.state.line eRest.idxNeg =
            -(Mall * P) := by
          rw [eAddPos.preserves eScal.idxNeg (lt_of_lt_of_le eScal.neg_lt eRest.len_le),
            eAddPos.preserves eRest.idxNeg eRest.neg_lt, hscal_neg, eRest.neg_eq,
            ← neg_add, ← add_mul, ← hMall_split]
        have hpos_eq : eAddNeg.state.line eAddPos.idx = Mall * P := by
          rw [eAddNeg.preserves eAddPos.idx eAddPos.idx_lt, eAddPos.line_eq, hpos_val]
        have hneg_eq : eAddNeg.state.line eAddNeg.idx = -(Mall * P) := by
          rw [eAddNeg.line_eq, hneg_val]
        let w_r : Nat := (rest.map fun m' => monoDeg m' + 1).sum
        have hW_eq : ((m :: rest).map fun m' => monoDeg m' + 1).sum = monoDeg m + 1 + w_r := by
          dsimp only [w_r]; rw [List.map_cons, List.sum_cons, Nat.add_assoc]
        have hm_len : (monoVarList m).length = monoDeg m := (monoVarList_spec m).1
        refine
          { state := eAddNeg.state
            idxPos := eAddPos.idx
            idxNeg := eAddNeg.idx
            pos_lt := lt_of_lt_of_le eAddPos.idx_lt eAddNeg.len_le
            neg_lt := eAddNeg.idx_lt
            pos_eq := hpos_eq
            neg_eq := hneg_eq
            len_le := le_trans eVars.len_le (le_trans eScal.len_le
              (le_trans eRest.len_le (le_trans eAddPos.len_le eAddNeg.len_le)))
            steps_le := by
              have hs1 : eVars.state.steps.length ≤ Scur.steps.length + 2 * monoDeg m := by
                simpa only [hm_len] using eVars.steps_le
              have hs2 := eScal.steps_le
              have hs3 : eRest.state.steps.length ≤ eScal.state.steps.length + (4 * w_r + 2) :=
                eRest.steps_le
              have hs4 := eAddPos.steps_le
              have hs5 := eAddNeg.steps_le
              have ha := extMulPoly_steps_arith (monoDeg m) w_r
              rw [hW_eq]
              omega
            size_le := by
              have hVars_sz : eVars.state.totalSize ≤
                  Scur.totalSize + 2 * monoDeg m *
                    (2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2) := by
                have ha : eVars.state.totalSize ≤ Scur.totalSize +
                    2 * monoDeg m * (2 * (monoDeg m + 1) * polyTermSize P + 1) := by
                  simpa only [hm_len] using eVars.size_le
                have hle_b : 2 * (monoDeg m + 1) * polyTermSize P + 1 ≤
                    2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2 := by
                  rw [Nat.mul_assoc 2 (monoDeg m + 1) (polyTermSize P),
                    Nat.mul_assoc 2 (monoDeg m + 1 + w_r) (polyTermSize P)]
                  have := Nat.mul_le_mul_left 2
                    (Nat.mul_le_mul_right (polyTermSize P)
                      (by omega : monoDeg m + 1 ≤ monoDeg m + 1 + w_r))
                  omega
                exact le_trans ha (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle_b) _)
              have hmono_sz : polyTermSize (P * MvPolynomial.monomial m (1 : ℚ)) ≤
                  (monoDeg m + 1 + w_r) * polyTermSize P := by
                have hm1 : polyTermSize (MvPolynomial.monomial m (1 : ℚ)) ≤ monoDeg m + 1 := by
                  rw [← one_smul ℚ (MvPolynomial.monomial m (1 : ℚ))]
                  exact polyTermSize_smul_monomial_le 1 m
                have hm2 := le_trans (polyTermSize_mul_le P (MvPolynomial.monomial m 1))
                  (Nat.mul_le_mul_left _ hm1)
                have hm3 := Nat.mul_le_mul_left (polyTermSize P)
                  (by omega : monoDeg m + 1 ≤ monoDeg m + 1 + w_r)
                rw [Nat.mul_comm (monoDeg m + 1 + w_r) (polyTermSize P)]
                exact le_trans hm2 hm3
              have hScal_sz : eScal.state.totalSize ≤
                  eVars.state.totalSize + (2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2) := by
                have ha := eScal.size_le
                have h2 : 2 * (polyTermSize (P * MvPolynomial.monomial m (1 : ℚ)) + 1) ≤
                    2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2 := by
                  rw [Nat.mul_assoc 2 (monoDeg m + 1 + w_r) (polyTermSize P)]
                  exact by omega
                exact le_trans ha (Nat.add_le_add_left h2 _)
              have hRest_sz : eRest.state.totalSize ≤
                  eScal.state.totalSize +
                    (4 * w_r + 2) * (2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2) := by
                have ha : eRest.state.totalSize ≤ eScal.state.totalSize +
                    (4 * w_r + 2) * (2 * w_r * polyTermSize P + 2) := eRest.size_le
                have hle_b : 2 * w_r * polyTermSize P + 2 ≤
                    2 * (monoDeg m + 1 + w_r) * polyTermSize P + 2 := by
                  rw [Nat.mul_assoc 2 w_r (polyTermSize P),
                    Nat.mul_assoc 2 (monoDeg m + 1 + w_r) (polyTermSize P)]
                  have := Nat.mul_le_mul_left 2
                    (Nat.mul_le_mul_right (polyTermSize P) (by omega : w_r ≤ monoDeg m + 1 + w_r))
                  omega
                exact le_trans ha (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle_b) _)
              have hMall_sz : polyTermSize (Mall * P) ≤ (monoDeg m + 1 + w_r) * polyTermSize P := by
                have hsz_M : polyTermSize Mall ≤ monoDeg m + 1 + w_r := by
                  dsimp only [Mall]
                  rw [← hW_eq]
                  refine le_trans (polyTermSize_list_sum_le _) ?_
                  rw [List.map_map]
                  have hlist : ∀ (ls : List (Fin N →₀ Nat)),
                      (ls.map ((fun p => polyTermSize p) ∘
                        fun m' => M.coeff m' • MvPolynomial.monomial m' (1 : ℚ))).sum ≤
                        (ls.map fun m' => monoDeg m' + 1).sum := by
                    intro ls
                    induction ls with
                    | nil => simp
                    | cons u us ihu =>
                        simp only [List.map_cons, Function.comp_apply, List.sum_cons]
                        exact Nat.add_le_add (polyTermSize_smul_monomial_le (M.coeff u) u) ihu
                  exact hlist (m :: rest)
                have hm := polyTermSize_mul_le Mall P
                have hm2 := Nat.mul_le_mul_right (polyTermSize P) hsz_M
                exact le_trans hm hm2
              have hAddPos_sz : eAddPos.state.totalSize ≤
                  eRest.state.totalSize + ((monoDeg m + 1 + w_r) * polyTermSize P + 1) := by
                have ha : eAddPos.state.totalSize ≤
                    eRest.state.totalSize + (polyTermSize (Mall * P) + 1) := by
                  simpa only [hpos_val] using eAddPos.size_le
                exact le_trans ha (by omega)
              have hAddNeg_sz : eAddNeg.state.totalSize ≤
                  eAddPos.state.totalSize + ((monoDeg m + 1 + w_r) * polyTermSize P + 1) := by
                have ha : eAddNeg.state.totalSize ≤
                    eAddPos.state.totalSize + (polyTermSize (-(Mall * P)) + 1) := by
                  simpa only [hneg_val] using eAddNeg.size_le
                rw [polyTermSize_neg] at ha
                exact le_trans ha (by omega)
              rw [hW_eq]
              exact extMulPoly_size_arith (monoDeg m) w_r (polyTermSize P)
                Scur.totalSize eVars.state.totalSize eScal.state.totalSize
                eRest.state.totalSize eAddPos.state.totalSize eAddNeg.state.totalSize
                hVars_sz hScal_sz hRest_sz hAddPos_sz hAddNeg_sz
            preserves := fun i hi => by
              have h1 := eAddNeg.preserves i (lt_of_lt_of_le hi (le_trans eVars.len_le
                (le_trans eScal.len_le (le_trans eRest.len_le eAddPos.len_le))))
              have h2 := eAddPos.preserves i (lt_of_lt_of_le hi (le_trans eVars.len_le
                (le_trans eScal.len_le eRest.len_le)))
              have h3 := eRest.preserves i (lt_of_lt_of_le hi (le_trans eVars.len_le eScal.len_le))
              have h4 := eScal.preserves i (lt_of_lt_of_le hi eVars.len_le)
              have h5 := eVars.preserves i hi
              exact h1.trans (h2.trans (h3.trans (h4.trans h5))) }
  have hfull := hgen M.support.toList S idxPos idxNeg hPos hNeg hP hN
    (Finset.nodup_toList M.support) (fun m hm => Finset.mem_toList.mp hm)
  have hM_eq : (M.support.toList.map fun m => M.coeff m • MvPolynomial.monomial m 1).sum = M := by
    have hsum : (M.support.toList.map fun m => M.coeff m • MvPolynomial.monomial m (1 : ℚ)).sum =
        ∑ m ∈ M.support, M.coeff m • MvPolynomial.monomial m (1 : ℚ) := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList M.support)]
      refine Finset.sum_congr (by ext m; simp) fun _ _ => rfl
    rw [hsum]
    conv_rhs => rw [MvPolynomial.as_sum (p := M)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hW_eq : (M.support.toList.map fun m => monoDeg m + 1).sum = polyTermSize M := by
    dsimp only [polyTermSize]
    rw [← List.sum_toFinset _ (Finset.nodup_toList M.support)]
    exact Finset.sum_congr (by ext m; simp) fun _ _ => rfl
  simpa only [hM_eq, hW_eq] using hfull

/-- Negate a derived equation `P = 0` (`-P = 0`) in zero extra steps. -/
def SemiAlgEqExt.neg {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    {S : SemiAlgState axioms d} {P : MvPolynomial (Fin N) ℚ} {ms sz : Nat}
    (E : SemiAlgEqExt S P ms sz) : SemiAlgEqExt S (-P) ms sz where
  state := E.state
  idxPos := E.idxNeg
  idxNeg := E.idxPos
  pos_lt := E.neg_lt
  neg_lt := E.pos_lt
  pos_eq := E.neg_eq
  neg_eq := by rw [E.pos_eq, neg_neg]
  len_le := E.len_le
  steps_le := E.steps_le
  size_le := E.size_le
  preserves := E.preserves

/-- Derive constant inequality `MvPolynomial.C c ≥ 0` in `2` steps whenever `0 ≤ c`. -/
noncomputable def SemiAlgState.extConst {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (c : ℚ) (hc : 0 ≤ c) :
    SemiAlgExt S (MvPolynomial.C c) 2 4 :=
  let e1 := S.extPush .axiomOne rfl (by change polyDeg (1 : MvPolynomial (Fin N) ℚ) ≤ d; simp)
  let e2 := e1.state.extScale c hc e1.idx_lt
  (e1.comp e2).cast (by
    rw [e1.line_eq]
    change c • (1 : MvPolynomial (Fin N) ℚ) = MvPolynomial.C c
    simp [Algebra.smul_def]) (by omega) (by
      have h1 : polyTermSize (SemiAlgStep.eval axioms (semiAlgLines axioms S.steps) .axiomOne) = 1 :=
        polyTermSize_one
      have h2 : polyTermSize (c • e1.state.line e1.idx) ≤ 1 := by
        rw [e1.line_eq]
        exact le_trans (polyTermSize_smul_le c _) (le_of_eq polyTermSize_one)
      omega)

/-- Add two derived equations `P = 0` and `Q = 0` in `2` steps to obtain `P + Q = 0`. -/
noncomputable def SemiAlgState.extAddEq {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {P Q : MvPolynomial (Fin N) ℚ}
    {iPos iNeg jPos jNeg : Nat}
    (hiPos : iPos < S.steps.length) (hiNeg : iNeg < S.steps.length)
    (hjPos : jPos < S.steps.length) (hjNeg : jNeg < S.steps.length)
    (hPPos : S.line iPos = P) (hPNeg : S.line iNeg = -P)
    (hQPos : S.line jPos = Q) (hQNeg : S.line jNeg = -Q) :
    SemiAlgEqExt S (P + Q) 2 (2 * (polyTermSize P + polyTermSize Q + 1)) :=
  let e1 := S.extAdd hiPos hjPos
  let e2 := e1.state.extAdd (lt_of_lt_of_le hiNeg e1.len_le) (lt_of_lt_of_le hjNeg e1.len_le)
  have h1 : S.line iPos + S.line jPos = P + Q := by rw [hPPos, hQPos]
  have h2 : e1.state.line iNeg + e1.state.line jNeg = -(P + Q) := by
    rw [e1.preserves iNeg hiNeg, e1.preserves jNeg hjNeg, hPNeg, hQNeg, neg_add]
  { state := e2.state
    idxPos := e1.idx
    idxNeg := e2.idx
    pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
    neg_lt := e2.idx_lt
    pos_eq := by rw [e2.preserves e1.idx e1.idx_lt, e1.line_eq, h1]
    neg_eq := by rw [e2.line_eq, h2]
    len_le := le_trans e1.len_le e2.len_le
    steps_le := by have := e1.steps_le; have := e2.steps_le; omega
    size_le := by
      have ha1 : e1.state.totalSize ≤ S.totalSize + (polyTermSize (P + Q) + 1) := by
        simpa only [h1] using e1.size_le
      have ha2 : e2.state.totalSize ≤ e1.state.totalSize + (polyTermSize (-(P + Q)) + 1) := by
        simpa only [h2] using e2.size_le
      rw [polyTermSize_neg] at ha2
      have hadd := polyTermSize_add_le P Q
      omega
    preserves := fun k hk => (e2.preserves k (lt_of_lt_of_le hk e1.len_le)).trans (e1.preserves k hk) }

/-- Subtract two derived equations `P = 0` and `Q = 0` in `2` steps to obtain `P - Q = 0`. -/
noncomputable def SemiAlgState.extSubEq {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) {P Q : MvPolynomial (Fin N) ℚ}
    {iPos iNeg jPos jNeg : Nat}
    (hiPos : iPos < S.steps.length) (hiNeg : iNeg < S.steps.length)
    (hjPos : jPos < S.steps.length) (hjNeg : jNeg < S.steps.length)
    (hPPos : S.line iPos = P) (hPNeg : S.line iNeg = -P)
    (hQPos : S.line jPos = Q) (hQNeg : S.line jNeg = -Q) :
    SemiAlgEqExt S (P - Q) 2 (2 * (polyTermSize P + polyTermSize Q + 1)) :=
  (S.extAddEq hiPos hiNeg hjNeg hjPos hPPos hPNeg hQNeg (by rw [hQPos, neg_neg])).cast
    (sub_eq_add_neg P Q).symm (le_refl _) (by rw [polyTermSize_neg])

/-- Arbitrary-sign rational linear combination of derived equations `P_t = 0`, producing
`(∑ t ∈ terms, c_t • P_t) = 0` in `≤ 4 * terms.length + 4` steps. -/
noncomputable def SemiAlgState.extRatLinCombEqList {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (terms : List (ℚ × MvPolynomial (Fin N) ℚ × Nat × Nat))
    (hterms : ∀ t ∈ terms,
      t.2.2.1 < S.steps.length ∧ t.2.2.2 < S.steps.length ∧
      S.line t.2.2.1 = t.2.1 ∧ S.line t.2.2.2 = -t.2.1)
    (B : Nat) (hB : ∀ t ∈ terms, polyTermSize t.2.1 ≤ B) :
    SemiAlgEqExt S (terms.map fun t => t.1 • t.2.1).sum
      (4 * terms.length + 4) ((4 * terms.length + 4) * (terms.length * B + 2)) := by
  let posTerms : List (ℚ × Nat) :=
    terms.map fun t => if 0 ≤ t.1 then (t.1, t.2.2.1) else (-t.1, t.2.2.2)
  let negTerms : List (ℚ × Nat) :=
    terms.map fun t => if 0 ≤ t.1 then (t.1, t.2.2.2) else (-t.1, t.2.2.1)
  have hpos_valid : ∀ u ∈ posTerms, 0 ≤ u.1 ∧ u.2 < S.steps.length := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hvt := hterms t ht
    split_ifs with hc
    · exact ⟨hc, hvt.1⟩
    · exact ⟨by linarith, hvt.2.1⟩
  have hpos_B : ∀ u ∈ posTerms, polyTermSize (S.line u.2) ≤ B := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hvt := hterms t ht
    have hbt := hB t ht
    split_ifs with hc
    · rw [hvt.2.2.1]; exact hbt
    · rw [hvt.2.2.2, polyTermSize_neg]; exact hbt
  let ePos := S.extLinCombList posTerms hpos_valid B hpos_B
  have hneg_valid : ∀ u ∈ negTerms, 0 ≤ u.1 ∧ u.2 < ePos.state.steps.length := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hvt := hterms t ht
    split_ifs with hc
    · exact ⟨hc, lt_of_lt_of_le hvt.2.1 ePos.len_le⟩
    · exact ⟨by linarith, lt_of_lt_of_le hvt.1 ePos.len_le⟩
  have hneg_B : ∀ u ∈ negTerms, polyTermSize (ePos.state.line u.2) ≤ B := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hvt := hterms t ht
    have hbt := hB t ht
    split_ifs with hc
    · rw [ePos.preserves t.2.2.2 hvt.2.1, hvt.2.2.2, polyTermSize_neg]; exact hbt
    · rw [ePos.preserves t.2.2.1 hvt.1, hvt.2.2.1]; exact hbt
  let eNeg := ePos.state.extLinCombList negTerms hneg_valid B hneg_B
  have hpos_eq : eNeg.state.line ePos.idx = (terms.map fun t => t.1 • t.2.1).sum := by
    rw [eNeg.preserves ePos.idx ePos.idx_lt, ePos.line_eq]
    congr 1
    dsimp only [posTerms]
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have hvt := hterms t ht
    by_cases hc : 0 ≤ t.1
    · simp [hc, hvt.2.2.1]
    · simp [hc, hvt.2.2.2, neg_smul, smul_neg]
  have hneg_eq : eNeg.state.line eNeg.idx = -(terms.map fun t => t.1 • t.2.1).sum := by
    rw [eNeg.line_eq]
    have heq : (negTerms.map fun u => u.1 • ePos.state.line u.2).sum =
        (terms.map fun t => -(t.1 • t.2.1)).sum := by
      congr 1
      dsimp only [negTerms]
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have hvt := hterms t ht
      by_cases hc : 0 ≤ t.1
      · simp only [hc, ↓reduceIte, Function.comp_apply]
        rw [ePos.preserves t.2.2.2 hvt.2.1, hvt.2.2.2, smul_neg]
      · simp only [hc, ↓reduceIte, Function.comp_apply]
        rw [ePos.preserves t.2.2.1 hvt.1, hvt.2.2.1, neg_smul]
    rw [heq]
    have hsum_neg : ∀ l : List (ℚ × MvPolynomial (Fin N) ℚ × Nat × Nat),
        (l.map fun t => -(t.1 • t.2.1)).sum = -(l.map fun t => t.1 • t.2.1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, neg_add]
    exact hsum_neg terms
  have hlen_p : posTerms.length = terms.length := List.length_map _
  have hlen_n : negTerms.length = terms.length := List.length_map _
  exact
    { state := eNeg.state
      idxPos := ePos.idx
      idxNeg := eNeg.idx
      pos_lt := lt_of_lt_of_le ePos.idx_lt eNeg.len_le
      neg_lt := eNeg.idx_lt
      pos_eq := hpos_eq
      neg_eq := hneg_eq
      len_le := le_trans ePos.len_le eNeg.len_le
      steps_le := by
        have h1 : ePos.state.steps.length ≤ S.steps.length + (2 * terms.length + 2) := by
          simpa only [hlen_p] using ePos.steps_le
        have h2 : eNeg.state.steps.length ≤ ePos.state.steps.length + (2 * terms.length + 2) := by
          simpa only [hlen_n] using eNeg.steps_le
        omega
      size_le := by
        have h1 : ePos.state.totalSize ≤
            S.totalSize + (2 * terms.length + 2) * (terms.length * B + 2) := by
          simpa only [hlen_p] using ePos.size_le
        have h2 : eNeg.state.totalSize ≤
            ePos.state.totalSize + (2 * terms.length + 2) * (terms.length * B + 2) := by
          simpa only [hlen_n] using eNeg.size_le
        have hcomb : (2 * terms.length + 2) * (terms.length * B + 2) +
            (2 * terms.length + 2) * (terms.length * B + 2) =
            (4 * terms.length + 4) * (terms.length * B + 2) := by ring
        omega
      preserves := fun k hk =>
        (eNeg.preserves k (lt_of_lt_of_le hk ePos.len_le)).trans (ePos.preserves k hk) }

/-- Universal size bound for any degree-`≤ d` state `S`:
`S.totalSize ≤ S.steps.length * ((d + 1) * (N + 1) ^ d + 1)`. -/
theorem SemiAlgState.totalSize_le_of_steps_le {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d) :
    S.totalSize ≤ S.steps.length * ((d + 1) * (N + 1) ^ d + 1) := by
  dsimp only [SemiAlgState.totalSize]
  rw [← semiAlgLines_length axioms S.steps]
  have h : ∀ ls : List (MvPolynomial (Fin N) ℚ),
      (∀ p ∈ ls, polyDeg p ≤ d) →
      (ls.map fun p => polyTermSize p + 1).sum ≤ ls.length * ((d + 1) * (N + 1) ^ d + 1) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hp := polyTermSize_le_of_polyDeg_le p (hls p List.mem_cons_self)
        have hps := ih fun q hq => hls q (List.mem_cons_of_mem _ hq)
        have hd : (d + 1) * (N + 1) ^ d = d * (N + 1) ^ d + (N + 1) ^ d := Nat.succ_mul d _
        rw [hd] at hp hps
        change polyTermSize p + 1 + (ps.map fun p => polyTermSize p + 1).sum ≤
          ps.length * (d * (N + 1) ^ d + (N + 1) ^ d + 1) +
            (d * (N + 1) ^ d + (N + 1) ^ d + 1)
        omega
  exact h (semiAlgLines axioms S.steps) S.deg_le

end PNP.DynamicSemiAlgProofCore
