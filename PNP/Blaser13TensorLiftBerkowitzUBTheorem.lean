/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blaser13NoncommAlgebraWedderburnCore
import PNP.BerkowitzNC2DeterminantCore
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bläser's `C^{⊗(t+1)}` Tensor-Lifting Upper Bound & Berkowitz `NC²` Determinant Reduction

This module formalizes Markus Bläser's upper-bound algorithm for noncommutative Cayley determinants
(*Noncommutativity Makes Determinants Hard*, *ECCC* `TR12-142`, *ICALP '13* LNCS 7965:156–167,
`doi:10.1007/978-3-642-39206-1_15`, *Inf. Comput.* 243:133–144, 2015,
`doi:10.1016/j.ic.2014.12.010`), plugging directly into `PNP.BerkowitzNC2Determinant.berkowitzDetCirc`
with zero external black boxes:

1. **`Type 0` Iterated Commutative Tensor Algebras `C^{⊗(t+1)}` & Gap Evaluation (`Section 1`):**
   - Defines `TensorPow k C t := C ⊗[k] ... ⊗[k] C` strictly in `Type 0` with recursive `[CommRing]`
     and `[Algebra k]` instances, basis `tensorPowBasis`, exact dimension formula
     `finrank_tensorPow : Module.finrank k (TensorPow k C t) = (Module.finrank k C) ^ (t + 1)`,
     slot algebra homomorphisms `embedSlot k C t : Fin (t + 1) → C →ₐ[k] TensorPow k C t`, and
     the interleaved gap-evaluation linear map `evalGap`.
2. **Exact `[Blaser13-0BB]` Tensor-Lifting → Berkowitz `O(log² n)`-Depth Determinant Identity (`Section 2`):**
   - For any decomposition `M = M_C.map φ + M_J` where `φ : C →ₐ[k] A` has commutative domain `C`
     and every `M_J i j` belongs to a two-sided ideal `J` with `J ^ r = ⊥`, expands `cayleyDet M`
     identically as the `≤ r * (n + 1)^(2r)`-term sum over `t < r`, strictly monotone row tuples
     `rows : Fin t → Fin n`, and injective column tuples `cols : Fin t → Fin n` of
     `evalGap ... ((berkowitzDetCirc (TensorPow k C t) n).evalHom (RingHom.id _) (flatMat ...))`
     (`cayleyDet_eq_sum_tensorLift_berkowitz`), keeping all `n` rows in the `n × n` matrix so signs
     match without submatrix index shifting.
3. **`Theorem 4(2)` (Polynomial-Time Split Algebras) & `Theorem 7` (`n^{O(r)}` Subexponential UB)
   (`Section 3`, `[Blaser13-E1]`):**
   - Over every `[PerfectField k]`, whenever `A ⧸ Ring.jacobson A` is commutative, combines
     `commutative_wedderburn_malcev_splitting` with `cayleyDet_eq_sum_tensorLift_berkowitz` to
     establish `blaser_theorem4_part2_polytime`: polynomial-many `berkowitzDetCirc` evaluations
     over fixed-dimension commutative tensor algebras (`size ≤ 18 * (n + 2)^5`,
     `depth ≤ 10 * (log₂ (n + 2) + 1)^2`).
   - Over **every** `[Field k]`, whenever `IsCompleteNoncommIdeal B J` (`B` commutative, `J ^ r = ⊥`),
     combines `subalgebra_sup_center_commutative` with `cayleyDet_eq_sum_tensorLift_berkowitz` to
     prove `blaser_theorem7_subexp_upper_bound` (`n^{O(r)}`).
-/

set_option autoImplicit false

namespace PNP.Blaser13TensorLiftBerkowitzUBTheorem

open scoped BigOperators TensorProduct
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.IdealProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.Blaser13NoncommAlgebraWedderburnCore

/-! ## Section 1: `Type 0` Iterated Tensor Algebras `C^{⊗(t+1)}`, `embedSlot`, & `evalGap` -/

section TensorAlgebra

private structure TensorPowPack (k : Type) [CommSemiring k] : Type 1 where
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra k carrier]

private noncomputable def tensorPowPack (k C : Type) [Field k] [CommRing C] [Algebra k C] :
    Nat → TensorPowPack k
  | 0 => ⟨C⟩
  | m + 1 =>
    let prev := tensorPowPack k C m
    letI := prev.commRing
    letI := prev.algebra
    ⟨C ⊗[k] prev.carrier⟩

/-- `Type 0` iterated `k`-tensor product algebra `C^{⊗(m+1)}` (`TensorPow k C 0 = C`,
`TensorPow k C (m + 1) = C ⊗[k] TensorPow k C m`). -/
@[reducible] def TensorPow (k C : Type) [Field k] [CommRing C] [Algebra k C] (m : Nat) : Type :=
  (tensorPowPack k C m).carrier

-- Recursive `CommRing` instance on `TensorPow k C m` in `Type 0`.
noncomputable instance tensorPowCommRing (k C : Type) [Field k] [CommRing C] [Algebra k C]
    (m : Nat) : CommRing (TensorPow k C m) :=
  (tensorPowPack k C m).commRing

-- Recursive `Algebra k` instance on `TensorPow k C m` in `Type 0`.
noncomputable instance tensorPowAlgebra (k C : Type) [Field k] [CommRing C] [Algebra k C]
    (m : Nat) : Algebra k (TensorPow k C m) :=
  (tensorPowPack k C m).algebra

/-- Basis index set for `TensorPow k C m` (`(Fin d)^{m + 1}`). -/
def TensorIdx (d : Nat) : Nat → Type
  | 0 => Fin d
  | m + 1 => Fin d × TensorIdx d m

/-- Explicit `Fintype` instance on `TensorIdx d m`. -/
instance tensorIdxFintype (d : Nat) : (m : Nat) → Fintype (TensorIdx d m)
  | 0 => inferInstanceAs (Fintype (Fin d))
  | m + 1 =>
    letI := tensorIdxFintype d m
    inferInstanceAs (Fintype (Fin d × TensorIdx d m))

/-- Cardinality `|TensorIdx d m| = d ^ (m + 1)`. -/
theorem card_tensorIdx (d : Nat) : ∀ m : Nat, Fintype.card (TensorIdx d m) = d ^ (m + 1)
  | 0 => by
    change Fintype.card (Fin d) = d ^ 1
    rw [Fintype.card_fin, pow_one]
  | m + 1 => by
    change Fintype.card (Fin d × TensorIdx d m) = d ^ (m + 2)
    rw [Fintype.card_prod, Fintype.card_fin, card_tensorIdx d m]
    ring

/-- Explicit `k`-basis of `TensorPow k C m` induced from any `k`-basis `b : Basis (Fin d) k C`. -/
noncomputable def tensorPowBasis (k C : Type) [Field k] [CommRing C] [Algebra k C]
    {d : Nat} (b : Module.Basis (Fin d) k C) :
    (m : Nat) → Module.Basis (TensorIdx d m) k (TensorPow k C m)
  | 0 => b
  | m + 1 => b.tensorProduct (tensorPowBasis k C b m)

/-- Exact `k`-vector-space finiteness and dimension formula
`Module.finrank k (TensorPow k C m) = (Module.finrank k C) ^ (m + 1)`. -/
theorem finrank_tensorPow (k C : Type) [Field k] [CommRing C] [Algebra k C]
    [Module.Finite k C] (m : Nat) :
    Module.Finite k (TensorPow k C m) ∧
    Module.finrank k (TensorPow k C m) = (Module.finrank k C) ^ (m + 1) := by
  let b := Module.finBasis k C
  let bm := tensorPowBasis k C b m
  have hfin : Module.Finite k (TensorPow k C m) := Module.Finite.of_basis bm
  refine ⟨hfin, ?_⟩
  rw [Module.finrank_eq_card_basis bm, card_tensorIdx]

/-- Canonical `k`-algebra embedding of `C` into gap slot `s : Fin (m + 1)` of `TensorPow k C m`. -/
noncomputable def embedSlot (k C : Type) [Field k] [CommRing C] [Algebra k C] :
    (m : Nat) → Fin (m + 1) → C →ₐ[k] TensorPow k C m
  | 0, _ => AlgHom.id k C
  | m + 1, s =>
    if _hs : s.val = 0 then
      Algebra.TensorProduct.includeLeft
    else
      (Algebra.TensorProduct.includeRight (R := k) (A := C) (B := TensorPow k C m)).comp
        (embedSlot k C m ⟨s.val - 1, by have := s.isLt; omega⟩)

/-- At slot `0`, `embedSlot (m + 1) 0 c = c ⊗ₜ[k] 1`. -/
theorem embedSlot_zero (k C : Type) [Field k] [CommRing C] [Algebra k C] (m : Nat) (c : C) :
    embedSlot k C (m + 1) 0 c = c ⊗ₜ[k] (1 : TensorPow k C m) := rfl

/-- At successor slot `s.succ`, `embedSlot (m + 1) s.succ c = 1 ⊗ₜ[k] embedSlot m s c`. -/
theorem embedSlot_succ (k C : Type) [Field k] [CommRing C] [Algebra k C] (m : Nat)
    (s : Fin (m + 1)) (c : C) :
    embedSlot k C (m + 1) s.succ c = (1 : C) ⊗ₜ[k] embedSlot k C m s c := by
  dsimp only [embedSlot]
  split_ifs with h0
  · exact absurd h0 (Nat.succ_ne_zero s.val)
  · rfl

private noncomputable def evalGapBilin (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) {R : Type} [AddCommMonoid R] [Module k R]
    (j₀ : A) (tailEval : R →ₗ[k] A) : C →ₗ[k] R →ₗ[k] A where
  toFun c :=
    { toFun := fun y => φ c * j₀ * tailEval y
      map_add' := fun y₁ y₂ => by rw [map_add, mul_add]
      map_smul' := fun r y => by
        rw [map_smul, RingHom.id_apply, Algebra.mul_smul_comm] }
  map_add' c₁ c₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
  map_smul' r c := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, Algebra.smul_mul_assoc]

/-- Interleaved `k`-linear gap evaluation `TensorPow k C m →ₗ[k] A` collapsing
`c₀ ⊗ c₁ ⊗ ... ⊗ c_m` with `m` ideal factors `js : Fin m → A` into
`φ c₀ * js 0 * φ c₁ * js 1 * ... * φ c_m`. -/
noncomputable def evalGap (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) :
    (m : Nat) → (Fin m → A) → TensorPow k C m →ₗ[k] A
  | 0, _ => φ.toLinearMap
  | m + 1, js =>
    TensorProduct.lift (evalGapBilin k C A φ (js 0) (evalGap k C A φ m (Fin.tail js)))

/-- `evalGap` on `m = 0` is simply `φ`. -/
theorem evalGap_zero (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) (js : Fin 0 → A) (c : C) :
    evalGap k C A φ 0 js c = φ c := rfl

-- Embed `C` into the left slot `C ⊗[k] 1` of `TensorPow k C (t + 1)`.
private noncomputable def tensorPowIncludeLeft (k C : Type) [Field k] [CommRing C] [Algebra k C]
    (t : Nat) : C →ₐ[k] TensorPow k C (t + 1) :=
  Algebra.TensorProduct.includeLeft

-- Embed `TensorPow k C t` into the right slot `1 ⊗[k] TensorPow k C t` of `TensorPow k C (t + 1)`.
private noncomputable def tensorPowIncludeRight (k C : Type) [Field k] [CommRing C] [Algebra k C]
    (t : Nat) : TensorPow k C t →ₐ[k] TensorPow k C (t + 1) :=
  Algebra.TensorProduct.includeRight

private theorem tensorPow_tmul_mul (k C : Type) [Field k] [CommRing C] [Algebra k C]
    (t : Nat) (a₁ a₂ : C) (b₁ b₂ : TensorPow k C t) :
    ((a₁ ⊗ₜ[k] b₁ : TensorPow k C (t + 1)) * (a₂ ⊗ₜ[k] b₂)) =
      (a₁ * a₂) ⊗ₜ[k] (b₁ * b₂) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- `evalGap` evaluates pure tensors `c ⊗ₜ y` to `φ c * js 0 * evalGap ... (Fin.tail js) y`. -/
theorem evalGap_tmul (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) (m : Nat) (js : Fin (m + 1) → A)
    (c : C) (y : TensorPow k C m) :
    evalGap k C A φ (m + 1) js (c ⊗ₜ[k] y) =
      φ c * js 0 * evalGap k C A φ m (Fin.tail js) y := rfl

end TensorAlgebra

/-! ## Section 2: `[Blaser13-0BB]` Exact Tensor-Lifting → Berkowitz `O(log² n)` Determinant Identity -/

section TensorLiftIdentity

private theorem ite_l {α : Sort _} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_r {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  split_ifs; rfl

/-- Number of indices `a : Fin t` strictly below `i : Fin n`, mapping row `i` into gap slot
`Fin (t + 1)`. -/
def gapSlot {n t : Nat} (rows : Fin t → Fin n) (i : Fin n) : Fin (t + 1) :=
  open Classical in
  ⟨(Finset.univ.filter fun a : Fin t => rows a < i).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

private theorem gapSlot_lt_first {n t : Nat} (rows : Fin (t + 1) → Fin n)
    (hmono : StrictMono rows) {i : Fin n} (hi : i < rows 0) :
    gapSlot rows i = 0 := by
  classical
  ext
  dsimp only [gapSlot, Fin.val_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  have hle : rows 0 ≤ rows a := hmono.monotone (Fin.zero_le a)
  exact not_lt_of_ge (le_trans (le_of_lt hi) hle)

private theorem gapSlot_gt_first {n t : Nat} (rows : Fin (t + 1) → Fin n)
    {i : Fin n} (hi : rows 0 < i) :
    gapSlot rows i = (gapSlot (fun a : Fin t => rows a.succ) i).succ := by
  classical
  ext
  dsimp only [gapSlot, Fin.val_succ]
  let S := Finset.univ.filter fun a : Fin (t + 1) => rows a < i
  let T := Finset.univ.filter fun a : Fin t => rows a.succ < i
  have hmap : S = insert 0 (T.map ⟨Fin.succ, Fin.succ_injective t⟩) := by
    ext a
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · simp [hi]
    · constructor
      · intro ha; right; exact ⟨a', ha, rfl⟩
      · rintro (h | ⟨b, hb, hba⟩)
        · exact absurd h (Fin.succ_ne_zero _)
        · rwa [← hba]
  have hn0 : (0 : Fin (t + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective t⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨a, _, ha⟩
    exact Fin.succ_ne_zero a ha
  change S.card = T.card + 1
  rw [hmap, Finset.card_insert_of_notMem hn0, Finset.card_map]

private theorem exists_strictMono_choose_zero {n t : Nat} (rows : Fin (t + 1) → Fin n)
    (hmono : StrictMono rows) (h : ∃ a : Fin (t + 1), rows a = rows 0) :
    h.choose = 0 :=
  hmono.injective h.choose_spec

private theorem exists_succ_iff_gt {n t : Nat} (rows : Fin (t + 1) → Fin n)
    {i : Fin n} (hi : rows 0 < i) :
    (∃ a : Fin (t + 1), rows a = i) ↔ (∃ a : Fin t, rows a.succ = i) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · exact absurd (ha ▸ hi) (lt_irrefl _)
    · exact ⟨a', ha⟩
  · rintro ⟨a', ha'⟩
    exact ⟨a'.succ, ha'⟩

private theorem not_exists_of_lt_first {n t : Nat} (rows : Fin (t + 1) → Fin n)
    (hmono : StrictMono rows) {i : Fin n} (hi : i < rows 0) :
    ¬ ∃ a : Fin (t + 1), rows a = i := by
  rintro ⟨a, ha⟩
  have hle : rows 0 ≤ rows a := hmono.monotone (Fin.zero_le a)
  rw [ha] at hle
  exact not_lt_of_ge hle hi

private theorem list_prod_split_at_fin {A : Type*} [Monoid A] {n : Nat}
    (f : Fin n → A) (k : Fin n) :
    ((List.finRange n).map f).prod =
      (((List.finRange n).filter fun i => decide (i < k)).map f).prod *
      f k *
      (((List.finRange n).filter fun i => decide (k < i)).map f).prod := by
  have hfin : (List.finRange n) =
      ((List.finRange n).filter fun i => decide (i < k)) ++
      [k] ++
      ((List.finRange n).filter fun i => decide (k < i)) := by
    have hsplit : ∀ (m : Nat) (hm : m ≤ n),
        (List.finRange m).map (fun x : Fin m => (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin n)) =
          if hk : k.val < m then
            ((List.finRange m).map (fun x : Fin m =>
              (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin n))).filter (fun i => decide (i < k)) ++
            [k] ++
            ((List.finRange m).map (fun x : Fin m =>
              (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin n))).filter (fun i => decide (k < i))
          else
            ((List.finRange m).map (fun x : Fin m =>
              (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin n))).filter (fun i => decide (i < k)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hcons :
            (List.finRange (m + 1)).map
              (fun x : Fin (m + 1) => (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin n)) =
            (List.finRange m).map
              (fun x : Fin m => (⟨x.val, lt_of_lt_of_le x.isLt (Nat.le_of_succ_le hm)⟩ : Fin n)) ++
            [⟨m, hm⟩] := by
          clear ih
          refine List.ext_get (by simp) fun i h1 h2 => ?_
          simp only [List.length_map, List.length_finRange, List.length_append,
            List.length_singleton] at h1 h2
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
            List.getElem_append, List.length_map, List.length_finRange]
          split_ifs with hlt
          · rfl
          · have him : i = m := by omega
            subst him
            simp
        have hih := ih (Nat.le_of_succ_le hm)
        let last : Fin n := ⟨m, hm⟩
        split_ifs with hk1
        · by_cases hkm : k.val < m
          · have hlt_f : decide (last < k) = false := by simp [last, Fin.lt_def]; omega
            have hgt_t : decide (k < last) = true := by simp [last, Fin.lt_def]; exact hkm
            split_ifs at hih
            conv_lhs => rw [hcons, hih]
            rw [hcons, List.filter_append (l₁ := (List.finRange m).map _),
              List.filter_append (l₁ := (List.finRange m).map _),
              List.filter_cons, hlt_f, List.filter_nil,
              List.filter_cons, hgt_t, List.filter_nil]
            simp [List.append_assoc]
          · have hkeq : k.val = m := by omega
            have hlast_eq : last = k := Fin.ext hkeq.symm
            have hlt_f : decide (last < k) = false := by simp [hlast_eq]
            have hgt_f : decide (k < last) = false := by simp [hlast_eq]
            have hk_lt_false : ∀ i ∈ (List.finRange m).map
                (fun x : Fin m => (⟨x.val, lt_of_lt_of_le x.isLt (Nat.le_of_succ_le hm)⟩ : Fin n)),
                ¬ decide (k < i) = true := fun i hi => by
              rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
              simp [Fin.lt_def]; omega
            have hk_gt_true : ∀ i ∈ (List.finRange m).map
                (fun x : Fin m => (⟨x.val, lt_of_lt_of_le x.isLt (Nat.le_of_succ_le hm)⟩ : Fin n)),
                decide (i < k) = true := fun i hi => by
              rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
              simp [Fin.lt_def]; omega
            rw [hcons, List.filter_append, List.filter_append, List.filter_eq_self.mpr hk_gt_true,
              List.filter_cons, hlt_f, List.filter_nil, List.filter_eq_nil_iff.mpr hk_lt_false,
              List.filter_cons, hgt_f, List.filter_nil]
            have hlast_val : (⟨m, hm⟩ : Fin n) = k := hlast_eq
            simp [hlast_val]
        · have hlt_t : decide (last < k) = true := by simp [last, Fin.lt_def]; omega
          have hnkm : ¬ k.val < m := by omega
          split_ifs at hih
          rw [hcons, List.filter_append, ← hih, List.filter_cons, hlt_t, List.filter_nil]
          simp
    have hs := hsplit n (le_refl n)
    split_ifs at hs with hk
    · simpa [List.map_id'] using hs
    · exact absurd k.isLt hk
  conv_lhs => rw [hfin]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, mul_assoc]

private theorem evalGap_prod_embedSlot_by_rows (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) :
    ∀ {n t : Nat} (rows : Fin t → Fin n), StrictMono rows →
      ∀ (js : Fin t → A) (c : Fin n → C),
        ((List.finRange n).map fun i : Fin n =>
          if h : ∃ a : Fin t, rows a = i then js h.choose else φ (c i)).prod =
          evalGap k C A φ t js
            (∏ i : Fin n, if _ : ∃ a : Fin t, rows a = i then (1 : TensorPow k C t)
              else embedSlot k C t (gapSlot rows i) (c i))
  | n, 0, rows, _, js, c => by
    have hnone : ∀ i : Fin n, ¬ ∃ a : Fin 0, rows a = i := fun _ ⟨a, _⟩ => a.elim0
    have hlhs_simp : ((List.finRange n).map fun i : Fin n =>
        if h : ∃ a : Fin 0, rows a = i then js h.choose else φ (c i)) =
        (List.finRange n).map fun i => φ (c i) := by
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact absurd h (hnone i)
      · rfl
    have hrhs_simp : (∏ i : Fin n, if _ : ∃ a : Fin 0, rows a = i then (1 : TensorPow k C 0)
        else embedSlot k C 0 (gapSlot rows i) (c i)) = ∏ i : Fin n, c i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · exact absurd h (hnone i)
      · rfl
    rw [hlhs_simp, hrhs_simp]
    change ((List.finRange n).map fun i => φ (c i)).prod = φ (∏ i : Fin n, c i)
    have hl : ((List.finRange n).map fun i => φ (c i)).prod =
        φ (((List.finRange n).map c).prod) := by
      have hcomp : ((List.finRange n).map fun i => φ (c i)) =
          ((List.finRange n).map c).map φ := by rw [List.map_map]; rfl
      rw [hcomp, ← map_list_prod φ]
    rw [hl, list_finRange_prod_eq_finset_prod]
  | n, t + 1, rows, hmono, js, c => by
    classical
    let r₀ : Fin n := rows 0
    let rows' : Fin t → Fin n := fun a => rows a.succ
    have hmono' : StrictMono rows' := fun a₁ a₂ h => hmono (Fin.strictMono_succ h)
    let c' : Fin n → C := fun i => if r₀ < i then c i else 1
    let gL : Fin n → A := fun i =>
      if h : ∃ a : Fin (t + 1), rows a = i then js h.choose else φ (c i)
    rw [list_prod_split_at_fin gL r₀]
    have hpre_prod :
        (((List.finRange n).filter fun i => decide (i < r₀)).map gL).prod =
          φ (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀), c i) := by
      have hmap : ((List.finRange n).filter fun i => decide (i < r₀)).map gL =
          (((List.finRange n).filter fun i => decide (i < r₀)).map c).map φ := by
        rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        have hilt : i < r₀ := by simpa using (List.mem_filter.mp hi).2
        dsimp only [gL, Function.comp_def]
        split_ifs with hex
        · exact absurd hex (not_exists_of_lt_first rows hmono hilt)
        · rfl
      rw [hmap, ← map_list_prod φ, ← List.prod_toFinset c ((List.nodup_finRange n).filter _)]
      congr 2
      ext i
      simp
    have hmid_val : gL r₀ = js 0 := by
      dsimp only [gL]
      split_ifs with hex
      · rw [exists_strictMono_choose_zero rows hmono hex]
      · exact absurd ⟨0, rfl⟩ hex
    let gR : Fin n → A := fun i =>
      if h : ∃ a : Fin t, rows' a = i then Fin.tail js h.choose else φ (c' i)
    have hpost_eq :
        (((List.finRange n).filter fun i => decide (r₀ < i)).map gL).prod =
          ((List.finRange n).map gR).prod := by
      have hgt_eq : ((List.finRange n).filter fun i => decide (r₀ < i)).map gL =
          ((List.finRange n).filter fun i => decide (r₀ < i)).map gR := by
        refine List.map_congr_left fun i hi => ?_
        have higt : r₀ < i := by simpa using (List.mem_filter.mp hi).2
        dsimp only [gL, gR, c']
        by_cases hex' : ∃ a : Fin t, rows' a = i
        · have hex : ∃ a : Fin (t + 1), rows a = i := (exists_succ_iff_gt rows higt).mpr hex'
          simp only [hex, hex', ↓reduceDIte]
          rcases Fin.eq_zero_or_eq_succ hex.choose with hz | ⟨a', ha'⟩
          · exfalso
            have h0 : rows 0 = i := by rw [← hz, hex.choose_spec]
            exact absurd (h0 ▸ higt) (lt_irrefl _)
          · have hch : a' = hex'.choose := hmono'.injective (by
              change rows a'.succ = rows hex'.choose.succ
              rw [← ha', hex.choose_spec]
              exact hex'.choose_spec.symm)
            rw [ha', hch]
            rfl
        · have hnex : ¬ ∃ a : Fin (t + 1), rows a = i :=
            fun hex => hex' ((exists_succ_iff_gt rows higt).mp hex)
          simp only [hex', hnex, ↓reduceDIte, ite_l higt]
      rw [hgt_eq, list_prod_split_at_fin gR r₀]
      have hpre1 : ((List.finRange n).filter fun i => decide (i < r₀)).map gR =
          List.replicate ((List.finRange n).filter fun i => decide (i < r₀)).length 1 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun y hy => ?_⟩
        rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
        have hilt : i < r₀ := by simpa using (List.mem_filter.mp hi).2
        have hnex' : ¬ ∃ a : Fin t, rows' a = i := fun ⟨a, ha⟩ => by
          have hle : r₀ ≤ rows' a := hmono.monotone (Fin.zero_le a.succ)
          rw [ha] at hle; exact not_lt_of_ge hle hilt
        dsimp only [gR, c']
        simp only [hnex', ↓reduceDIte, ite_r (not_lt_of_gt hilt), map_one]
      have hmid1 : gR r₀ = 1 := by
        have hnex' : ¬ ∃ a : Fin t, rows' a = r₀ := fun ⟨a, ha⟩ =>
          absurd ha (ne_of_gt (hmono (Fin.succ_pos a)))
        dsimp only [gR, c']
        simp only [hnex', ↓reduceDIte, ite_r (lt_irrefl r₀), map_one]
      rw [hpre1, List.prod_replicate, one_pow, hmid1, one_mul, one_mul]
    have hih := evalGap_prod_embedSlot_by_rows k C A φ rows' hmono' (Fin.tail js) c'
    rw [hpre_prod, hmid_val, hpost_eq, hih]
    let pPre : C := ∏ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀), c i
    let pPost : TensorPow k C t :=
      ∏ i : Fin n, if _ : ∃ a : Fin t, rows' a = i then 1 else embedSlot k C t (gapSlot rows' i) (c' i)
    have hfac :
        (∏ i : Fin n, if _ : ∃ a : Fin (t + 1), rows a = i then (1 : TensorPow k C (t + 1))
          else embedSlot k C (t + 1) (gapSlot rows i) (c i)) =
          pPre ⊗ₜ[k] pPost := by
      let F : Fin n → TensorPow k C (t + 1) := fun i =>
        if _ : ∃ a : Fin (t + 1), rows a = i then 1 else embedSlot k C (t + 1) (gapSlot rows i) (c i)
      have hsplit1 :
          (∏ i : Fin n, F i) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀), F i) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i < r₀), F i) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i < r₀) F).symm
      have hpre_tmul :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀), F i) = pPre ⊗ₜ[k] 1 := by
        have hF : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀),
            F i = tensorPowIncludeLeft k C t (c i) := by
          intro i hi
          have hilt : i < r₀ := (Finset.mem_filter.mp hi).2
          have hnex := not_exists_of_lt_first rows hmono hilt
          dsimp only [F]
          simp only [hnex, ↓reduceDIte, gapSlot_lt_first rows hmono hilt]
          exact embedSlot_zero k C t (c i)
        rw [Finset.prod_congr rfl hF, ← map_prod (tensorPowIncludeLeft k C t)]
        rfl
      have hpost_tmul :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i < r₀), F i) = (1 : C) ⊗ₜ[k] pPost := by
        have hinc : ∀ i : Fin n,
            (if _ : ∃ a : Fin t, rows' a = i then (1 : TensorPow k C (t + 1))
              else tensorPowIncludeRight k C t (embedSlot k C t (gapSlot rows' i) (c' i))) =
            tensorPowIncludeRight k C t
              (if _ : ∃ a : Fin t, rows' a = i then (1 : TensorPow k C t)
                else embedSlot k C t (gapSlot rows' i) (c' i)) := fun i => by
          by_cases hex' : ∃ a : Fin t, rows' a = i
          · simp only [hex', ↓reduceDIte, map_one]
          · simp only [hex', ↓reduceDIte]
        have hp_all :
            tensorPowIncludeRight k C t pPost =
              ∏ i : Fin n,
                if _ : ∃ a : Fin t, rows' a = i then (1 : TensorPow k C (t + 1))
                else tensorPowIncludeRight k C t (embedSlot k C t (gapSlot rows' i) (c' i)) := by
          dsimp only [pPost]
          rw [map_prod (tensorPowIncludeRight k C t)]
          exact Finset.prod_congr rfl fun i _ => (hinc i).symm
        have hright_eq : (1 : C) ⊗ₜ[k] pPost = tensorPowIncludeRight k C t pPost := rfl
        rw [hright_eq, hp_all]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i < r₀)]
        have hzero_lt :
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < r₀),
              if _ : ∃ a : Fin t, rows' a = i then (1 : TensorPow k C (t + 1))
              else tensorPowIncludeRight k C t (embedSlot k C t (gapSlot rows' i) (c' i))) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hilt : i < r₀ := (Finset.mem_filter.mp hi).2
          have hnex' : ¬ ∃ a : Fin t, rows' a = i := fun ⟨a, ha⟩ => by
            have hle : r₀ ≤ rows' a := hmono.monotone (Fin.zero_le a.succ)
            rw [ha] at hle; exact not_lt_of_ge hle hilt
          dsimp only [c']
          simp only [hnex', ↓reduceDIte, ite_r (not_lt_of_gt hilt), map_one]
        rw [hzero_lt, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnge : ¬ i < r₀ := (Finset.mem_filter.mp hi).2
        by_cases heq : i = r₀
        · subst heq
          have hex : ∃ a : Fin (t + 1), rows a = r₀ := ⟨0, rfl⟩
          have hnex' : ¬ ∃ a : Fin t, rows' a = r₀ := fun ⟨a, ha⟩ =>
            absurd ha (ne_of_gt (hmono (Fin.succ_pos a)))
          dsimp only [F, c']
          simp only [hnex', hex, ↓reduceDIte, ite_r (lt_irrefl r₀), map_one]
        · have higt : r₀ < i := lt_of_le_of_ne (not_lt.mp hnge) (Ne.symm heq)
          dsimp only [F, c']
          by_cases hex' : ∃ a : Fin t, rows' a = i
          · have hex : ∃ a : Fin (t + 1), rows a = i := (exists_succ_iff_gt rows higt).mpr hex'
            simp only [hex', hex, ↓reduceDIte]
          · have hnex : ¬ ∃ a : Fin (t + 1), rows a = i :=
              fun hex => hex' ((exists_succ_iff_gt rows higt).mp hex)
            simp only [hex', hnex, ↓reduceDIte, ite_l higt, gapSlot_gt_first rows higt]
            exact (embedSlot_succ k C t (gapSlot rows' i) (c i)).symm
      change ∏ i : Fin n, F i = pPre ⊗ₜ[k] pPost
      rw [hsplit1, hpre_tmul, hpost_tmul]
      exact (tensorPow_tmul_mul k C t pPre (1 : C) (1 : TensorPow k C t) pPost).trans
        (by rw [mul_one, one_mul])
    rw [hfac, evalGap_tmul]

/-- Diagonal-pinned `n × n` lifted matrix over `TensorPow k C t` for a given `t`-subset of ideal
rows `rows : Fin t → Fin n` and columns `cols : Fin t → Fin n`. -/
noncomputable def liftedMat (k C : Type) [Field k] [CommRing C] [Algebra k C]
    {n t : Nat} (rows cols : Fin t → Fin n) (M_C : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) (TensorPow k C t) :=
  Matrix.of fun i j =>
    open Classical in
    if h : ∃ a : Fin t, rows a = i then (if cols h.choose = j then 1 else 0)
    else embedSlot k C t (gapSlot rows i) (M_C i j)

/-- Exact evaluation of `berkowitzDetCirc (TensorPow k C t) n` at `flatMat L`. -/
theorem berkowitzDetCirc_eval_flatMat {R : Type} [CommRing R] {n : Nat}
    (L : Matrix (Fin n) (Fin n) R) :
    (berkowitzDetCirc R n).evalHom (RingHom.id R) (flatMat L) = L.det := by
  have hcomp := (berkowitzDetCirc_computes_det R n).2.2.2 (RingHom.id R) (flatMat L)
  have hmat : (Matrix.of fun i j : Fin n => flatMat L (flatMatIdx i j)) = L := by
    ext i j; simp
  dsimp only [AlgCircuit.ComputesAt, PNP.MultilinearCircuitVsFormulaAtlas.detFamily] at hcomp
  rw [hcomp, hmat]

open Classical in
private theorem evalGap_liftedMat_berkowitzDet (k C A : Type) [Field k] [CommRing C] [Algebra k C]
    [Ring A] [Algebra k A] (φ : C →ₐ[k] A) {n t : Nat}
    (rows : Fin t → Fin n) (hmono : StrictMono rows) (cols : Fin t → Fin n)
    (M_C : Matrix (Fin n) (Fin n) C) (M_J : Matrix (Fin n) (Fin n) A) :
    evalGap k C A φ t (fun a => M_J (rows a) (cols a))
        ((berkowitzDetCirc (TensorPow k C t) n).evalHom (RingHom.id _)
          (flatMat (liftedMat k C rows cols M_C))) =
      ∑ σ : Equiv.Perm (Fin n),
        if ∀ a : Fin t, σ (rows a) = cols a then
          (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
            if _ : ∃ a : Fin t, rows a = i then M_J i (σ i) else φ (M_C i (σ i))).prod
        else 0 := by
  rw [berkowitzDetCirc_eval_flatMat]
  let L := liftedMat k C rows cols M_C
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  have hprod_t : (∏ i : Fin n, Lᵀ (σ i) i) = ∏ i : Fin n, L i (σ i) := by
    refine Finset.prod_congr rfl fun i _ => rfl
  rw [hprod_t]
  by_cases hmatch : ∀ a : Fin t, σ (rows a) = cols a
  · rw [ite_l hmatch]
    have hL : (∏ i : Fin n, L i (σ i)) =
        ∏ i : Fin n, if _ : ∃ a : Fin t, rows a = i then (1 : TensorPow k C t)
          else embedSlot k C t (gapSlot rows i) (M_C i (σ i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [L, liftedMat, Matrix.of_apply]
      split_ifs with h1 h2
      · rfl
      · exact absurd ((hmatch h1.choose).symm.trans (congrArg σ h1.choose_spec)) h2
      · rfl
    rw [hL, ← evalGap_prod_embedSlot_by_rows k C A φ rows hmono
      (fun a => M_J (rows a) (cols a)) (fun i => M_C i (σ i))]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    split_ifs with h1
    · congr 1
      · exact h1.choose_spec
      · exact (hmatch h1.choose).symm.trans (congrArg σ h1.choose_spec)
    · rfl
  · rw [ite_r hmatch]
    push Not at hmatch
    rcases hmatch with ⟨a₀, ha₀⟩
    have hzero : ∃ i : Fin n, L i (σ i) = 0 := by
      refine ⟨rows a₀, ?_⟩
      dsimp only [L, liftedMat, Matrix.of_apply]
      have hex : ∃ a : Fin t, rows a = rows a₀ := ⟨a₀, rfl⟩
      simp only [hex, ↓reduceDIte]
      split_ifs with h2
      · have hch : hex.choose = a₀ := hmono.injective hex.choose_spec
        exact absurd (h2.symm.trans (congrArg cols hch)) ha₀
      · rfl
    rcases hzero with ⟨i₀, hi₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, map_zero, smul_zero]

private theorem list_map_add_prod_eq_sum_finset {α A : Type*} [DecidableEq α] [Ring A] :
    ∀ (l : List α), l.Nodup → ∀ (f g : α → A),
      (l.map fun i => f i + g i).prod =
        ∑ S ∈ l.toFinset.powerset,
          (l.map fun i => if i ∈ S then g i else f i).prod
  | [], _, _, _ => by simp
  | a :: l, hnd, f, g => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_notin_l, hnd_l⟩
    have ha_notin_s : a ∉ l.toFinset := by simpa [List.mem_toFinset] using ha_notin_l
    have hpow : (a :: l).toFinset.powerset =
        l.toFinset.powerset ∪ l.toFinset.powerset.image (insert a) := by
      rw [List.toFinset_cons]
      ext T
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hT
        by_cases haT : a ∈ T
        · right
          refine ⟨T.erase a, fun x hx => ?_, Finset.insert_erase haT⟩
          have hxT := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (hT hxT.2) with rfl | hxs
          · exact absurd rfl hxT.1
          · exact hxs
        · left
          intro x hxT
          rcases Finset.mem_insert.mp (hT hxT) with rfl | hxs
          · exact absurd hxT haT
          · exact hxs
      · rintro (hT | ⟨U, hU, rfl⟩)
        · exact fun x hx => Finset.mem_insert_of_mem (hT hx)
        · exact Finset.insert_subset_insert a hU
    have hdisj : Disjoint l.toFinset.powerset (l.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      rintro T hT hU
      rw [Finset.mem_image] at hU
      rcases hU with ⟨U, _, rfl⟩
      exact ha_notin_s ((Finset.mem_powerset.mp hT) (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (l.toFinset.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have haU₁ : a ∉ U₁ := fun h => ha_notin_s ((Finset.mem_powerset.mp hU₁) h)
      have haU₂ : a ∉ U₂ := fun h => ha_notin_s ((Finset.mem_powerset.mp hU₂) h)
      have her := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert haU₁, Finset.erase_insert haU₂] using her
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum1 :
        ∑ S ∈ l.toFinset.powerset,
          ((a :: l).map fun i => if i ∈ S then g i else f i).prod =
        f a * ∑ S ∈ l.toFinset.powerset, (l.map fun i => if i ∈ S then g i else f i).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha_notin_s ((Finset.mem_powerset.mp hS) h)
      rw [List.map_cons, List.prod_cons, ite_r haS]
    have hsum2 :
        ∑ S ∈ l.toFinset.powerset,
          ((a :: l).map fun i => if i ∈ insert a S then g i else f i).prod =
        g a * ∑ S ∈ l.toFinset.powerset, (l.map fun i => if i ∈ S then g i else f i).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [List.map_cons, List.prod_cons, ite_l (Finset.mem_insert_self a S)]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hine : i ≠ a := fun h => ha_notin_l (h ▸ hi)
      simp only [Finset.mem_insert, hine, false_or]
    rw [hsum1, hsum2, ← add_mul, ← list_map_add_prod_eq_sum_finset l hnd_l f g]
    rfl

private theorem list_filter_length_mono {α : Type*} :
    ∀ (l : List α) (p q : α → Bool), (∀ a ∈ l, p a = true → q a = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _, _, _ => by simp
  | a :: l, p, q, hpq => by
    have hrec := list_filter_length_mono l p q (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · have hq : q a = true := hpq a List.mem_cons_self hp
      simp only [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hq]
        exact hrec

/-- Strictly monotone `t`-tuple of row indices in `Fin n`. -/
abbrev StrictMonoRowTuple (n t : Nat) : Type :=
  { rows : Fin t → Fin n // StrictMono rows }

/-- Injective `t`-tuple of column indices in `Fin n`. -/
abbrev InjectiveColTuple (n t : Nat) : Type :=
  { cols : Fin t → Fin n // Function.Injective cols }

private noncomputable def finsetCardEquivStrictMono (n t : Nat) :
    { S : Finset (Fin n) // S.card = t } ≃ StrictMonoRowTuple n t where
  toFun S := ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩
  invFun rows := ⟨Finset.univ.image rows.1, by
    rw [Finset.card_image_of_injective _ rows.2.injective, Finset.card_fin]⟩
  left_inv S := Subtype.ext (Finset.image_orderEmbOfFin_univ S.1 S.2)
  right_inv rows := Subtype.ext (Finset.orderEmbOfFin_unique _
    (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) rows.2).symm

/-- Exact `[Blaser13-0BB]` term-count bound: the total number of lifted `BerkowitzNC2` determinant
calls across `t < r`, strictly monotone row `t`-tuples, and injective column `t`-tuples is at
most `r * (n + 1) ^ (2 * r)`. -/
theorem blaser_tensorLift_term_count_bound (n r : Nat) :
    (∑ t : Fin r,
      (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
        (Finset.univ : Finset (InjectiveColTuple n t.val)).card) ≤
      r * (n + 1) ^ (2 * r) := by
  classical
  calc (∑ t : Fin r,
        (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
          (Finset.univ : Finset (InjectiveColTuple n t.val)).card)
      ≤ ∑ _t : Fin r, (n + 1) ^ (2 * r) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hrows : Fintype.card (StrictMonoRowTuple n t.val) ≤ (n + 1) ^ r := by
          have hinj := Fintype.card_le_of_injective
            (fun rows : StrictMonoRowTuple n t.val => rows.1) Subtype.val_injective
          have hfun : Fintype.card (Fin t.val → Fin n) = n ^ t.val := by simp
          calc Fintype.card (StrictMonoRowTuple n t.val)
              ≤ n ^ t.val := hfun ▸ hinj
            _ ≤ (n + 1) ^ t.val := Nat.pow_le_pow_left (Nat.le_succ n) _
            _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt t.isLt)
        have hcols : Fintype.card (InjectiveColTuple n t.val) ≤ (n + 1) ^ r := by
          have hinj := Fintype.card_le_of_injective
            (fun cols : InjectiveColTuple n t.val => cols.1) Subtype.val_injective
          have hfun : Fintype.card (Fin t.val → Fin n) = n ^ t.val := by simp
          calc Fintype.card (InjectiveColTuple n t.val)
              ≤ n ^ t.val := hfun ▸ hinj
            _ ≤ (n + 1) ^ t.val := Nat.pow_le_pow_left (Nat.le_succ n) _
            _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt t.isLt)
        rw [Finset.card_univ, Finset.card_univ, show 2 * r = r + r by omega, pow_add]
        exact Nat.mul_le_mul hrows hcols
    _ = r * (n + 1) ^ (2 * r) := by simp

private noncomputable def sigmaCardEquivFilter (n r : Nat) :
    ((t : Fin r) × { S : Finset (Fin n) // S.card = t.val }) ≃
      { S : Finset (Fin n) // S.card < r } where
  toFun x := ⟨x.2.1, by rw [x.2.2]; exact x.1.isLt⟩
  invFun S := ⟨⟨S.1.card, S.2⟩, ⟨S.1, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨t, ⟨S, hS⟩⟩
    have hsigma : ∀ (a b : Fin r) (ha : a = b) (u : { T : Finset (Fin n) // T.card = a.val })
        (v : { T : Finset (Fin n) // T.card = b.val }), u.1 = v.1 →
        (⟨a, u⟩ : (t : Fin r) × { T : Finset (Fin n) // T.card = t.val }) = ⟨b, v⟩ := by
      rintro a _ rfl u v huv
      exact congrArg (Sigma.mk a) (Subtype.ext huv)
    exact hsigma _ _ (Fin.ext hS) _ _ rfl
  right_inv S := by
    rcases S with ⟨S, hS⟩
    rfl

/-- **Bläser's Exact `[Blaser13-0BB]` Tensor-Lifting → Berkowitz `O(log² n)` Identity:**
For any matrix decomposition `M = M_C.map φ + M_J` where `φ : C →ₐ[k] A` has commutative domain
`C : Type` and `M_J i j ∈ J` for a nilpotent two-sided ideal `J` (`J ^ r = ⊥`), `cayleyDet M`
equals the sum over all `t < r`, strictly monotone row `t`-tuples, and injective column `t`-tuples
of `evalGap` applied to the exact evaluation of `BerkowitzNC2Determinant.berkowitzDetCirc` over
the commutative iterated tensor algebra `TensorPow k C t`. -/
theorem cayleyDet_eq_sum_tensorLift_berkowitz
    (k C A : Type) [Field k] [CommRing C] [Algebra k C] [Ring A] [Algebra k A]
    (φ : C →ₐ[k] A) (J : Ideal A) [J.IsTwoSided] {r : Nat} (hr : J ^ r = ⊥)
    {n : Nat} (M_C : Matrix (Fin n) (Fin n) C) (M_J : Matrix (Fin n) (Fin n) A)
    (hJ : ∀ i j : Fin n, M_J i j ∈ J) :
    cayleyDet (M_C.map φ + M_J) =
      ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val, ∑ cols : InjectiveColTuple n t.val,
        evalGap k C A φ t.val (fun a => M_J (rows.1 a) (cols.1 a))
          ((berkowitzDetCirc (TensorPow k C t.val) n).evalHom (RingHom.id _)
            (flatMat (liftedMat k C rows.1 cols.1 M_C))) := by
  classical
  let term : Finset (Fin n) → A := fun S =>
    ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
        if i ∈ S then M_J i (σ i) else φ (M_C i (σ i))).prod
  have hlhs : cayleyDet (M_C.map φ + M_J) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < r), term S := by
    unfold cayleyDet
    have hpow_univ : (List.finRange n).toFinset.powerset =
        (Finset.univ : Finset (Finset (Fin n))) := by
      ext S
      simp
    have hstep1 :
        (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
          ((List.finRange n).map fun i => (M_C.map φ + M_J) i (σ i)).prod) =
        ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
          (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
            if i ∈ S then M_J i (σ i) else φ (M_C i (σ i))).prod := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod := list_map_add_prod_eq_sum_finset (List.finRange n) (List.nodup_finRange n)
        (fun i => φ (M_C i (σ i))) (fun i => M_J i (σ i))
      rw [hpow_univ] at hprod
      change (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i =>
        φ (M_C i (σ i)) + M_J i (σ i)).prod = _
      rw [hprod, Finset.smul_sum]
    rw [hstep1, Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card < r)]
    have hvanish :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card < r), term S) = 0 := by
      refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun σ _ => ?_
      have hge : r ≤ S.card := Nat.le_of_not_lt (Finset.mem_filter.mp hS).2
      let f : Fin n → A := fun i => if i ∈ S then M_J i (σ i) else φ (M_C i (σ i))
      let xs : List A := (List.finRange n).map f
      have htofin : ((List.finRange n).filter fun i => decide (i ∈ S)).toFinset = S := by
        ext i; simp
      have hcnt1 : ((List.finRange n).filter fun i => decide (i ∈ S)).length = S.card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), htofin]
      have hcnt2 : ((List.finRange n).filter fun i => decide (i ∈ S)).length ≤
          ((List.finRange n).filter fun i => decide (f i ∈ J)).length :=
        list_filter_length_mono (List.finRange n) _ _ fun i _ hi => by
          have hiS : i ∈ S := of_decide_eq_true hi
          have hfJ : f i ∈ J := by
            dsimp only [f]
            rw [ite_l hiS]
            exact hJ i (σ i)
          exact decide_eq_true hfJ
      have hcnt_xs : (xs.filter fun x => decide (x ∈ J)).length =
          ((List.finRange n).filter fun i => decide (f i ∈ J)).length := by
        dsimp only [xs]
        rw [List.filter_map, List.length_map]
        rfl
      have hzero : xs.prod = 0 :=
        list_prod_eq_zero_of_count_mem_ideal J hr xs (by omega)
      change (Equiv.Perm.sign σ : ℤ) • xs.prod = 0
      rw [hzero, smul_zero]
    rw [hvanish, add_zero]
  have hrhs :
      (∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val, ∑ cols : InjectiveColTuple n t.val,
        evalGap k C A φ t.val (fun a => M_J (rows.1 a) (cols.1 a))
          ((berkowitzDetCirc (TensorPow k C t.val) n).evalHom (RingHom.id _)
            (flatMat (liftedMat k C rows.1 cols.1 M_C)))) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < r), term S := by
    have hstep_cols : ∀ (t : Fin r) (rows : StrictMonoRowTuple n t.val),
        (∑ cols : InjectiveColTuple n t.val,
          evalGap k C A φ t.val (fun a => M_J (rows.1 a) (cols.1 a))
            ((berkowitzDetCirc (TensorPow k C t.val) n).evalHom (RingHom.id _)
              (flatMat (liftedMat k C rows.1 cols.1 M_C)))) =
        ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
            if _ : ∃ a : Fin t.val, rows.1 a = i then M_J i (σ i) else φ (M_C i (σ i))).prod := by
      intro t rows
      simp_rw [evalGap_liftedMat_berkowitzDet k C A φ rows.1 rows.2 _ M_C M_J]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      let cσ : InjectiveColTuple n t.val :=
        ⟨fun a => σ (rows.1 a), σ.injective.comp rows.2.injective⟩
      have hite : ∀ cols : InjectiveColTuple n t.val,
          (if ∀ a : Fin t.val, σ (rows.1 a) = cols.1 a then
            (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
              if _ : ∃ a : Fin t.val, rows.1 a = i then M_J i (σ i) else φ (M_C i (σ i))).prod
          else 0) =
          (if cσ = cols then
            (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
              if _ : ∃ a : Fin t.val, rows.1 a = i then M_J i (σ i) else φ (M_C i (σ i))).prod
          else 0) := fun cols => by
        congr 1
        apply propext
        constructor
        · intro h; exact Subtype.ext (funext fun a => h a)
        · intro h a; exact congrFun (congrArg Subtype.val h) a
      simp_rw [hite]
      rw [Finset.sum_ite_eq Finset.univ cσ]
      simp
    simp_rw [hstep_cols]
    have hstep_rows : ∀ t : Fin r,
        (∑ rows : StrictMonoRowTuple n t.val, ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun i : Fin n =>
            if _ : ∃ a : Fin t.val, rows.1 a = i then M_J i (σ i) else φ (M_C i (σ i))).prod) =
        ∑ S : { S : Finset (Fin n) // S.card = t.val }, term S.1 := fun t => by
      rw [← Equiv.sum_comp (finsetCardEquivStrictMono n t.val)]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 2
      refine List.map_congr_left fun i _ => ?_
      have hex_iff : (∃ a : Fin t.val, S.1.orderEmbOfFin S.2 a = i) ↔ i ∈ S.1 := by
        constructor
        · rintro ⟨a, ha⟩; exact ha ▸ Finset.orderEmbOfFin_mem S.1 S.2 a
        · intro hi
          have hrng : i ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          exact hrng
      dsimp only [finsetCardEquivStrictMono, Equiv.coe_fn_mk]
      by_cases h1 : ∃ a : Fin t.val, (S.1.orderEmbOfFin S.2) a = i
      · simp only [h1, hex_iff.mp h1, ↓reduceDIte, ↓reduceIte]
      · have hni : i ∉ S.1 := fun hi => h1 (hex_iff.mpr hi)
        simp only [h1, hni, ↓reduceDIte, ↓reduceIte]
    simp_rw [hstep_rows]
    rw [← Fintype.sum_sigma (f := fun x : ((t : Fin r) × { S : Finset (Fin n) // S.card = t.val }) =>
      term x.2.1)]
    rw [← Equiv.sum_comp (sigmaCardEquivFilter n r).symm]
    change (∑ S : { S : Finset (Fin n) // S.card < r }, term S.1) = _
    refine Finset.sum_bij (fun S _ => S.1)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  exact hlhs.trans hrhs.symm

end TensorLiftIdentity

/-! ## Section 3: `Theorem 4(2)` (Polynomial-Time Split Algebras) & `Theorem 7` (`n^{O(r)}` UB) -/

section DichotomyUpperBounds

/-- Diamond-free `Type 0` wrapper equipping any commutative `k`-subalgebra `B : Subalgebra k A`
with canonical `CommRing` and `Algebra k` instances compatible with `TensorPow`. -/
structure CommSubalgebraCarrier {k A : Type} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) : Type where
  -- Underlying element of the commutative subalgebra `B`.
  val : B

instance {k A : Type} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    CommRing (CommSubalgebraCarrier B hB) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg CommSubalgebraCarrier.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg CommSubalgebraCarrier.mk (zero_add x.val)
  add_zero x := congrArg CommSubalgebraCarrier.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg CommSubalgebraCarrier.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg CommSubalgebraCarrier.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg CommSubalgebraCarrier.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg CommSubalgebraCarrier.mk
    (by rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n x := congrArg CommSubalgebraCarrier.mk
    (by rw [Int.negSucc_eq, neg_zsmul, ← Nat.cast_succ]; rfl)
  neg_add_cancel x := congrArg CommSubalgebraCarrier.mk (neg_add_cancel x.val)
  add_comm x y := congrArg CommSubalgebraCarrier.mk (add_comm x.val y.val)
  mul x y := ⟨x.val * y.val⟩
  left_distrib x y z := congrArg CommSubalgebraCarrier.mk (mul_add x.val y.val z.val)
  right_distrib x y z := congrArg CommSubalgebraCarrier.mk (add_mul x.val y.val z.val)
  zero_mul x := congrArg CommSubalgebraCarrier.mk (zero_mul x.val)
  mul_zero x := congrArg CommSubalgebraCarrier.mk (mul_zero x.val)
  mul_assoc x y z := congrArg CommSubalgebraCarrier.mk (mul_assoc x.val y.val z.val)
  one := ⟨1⟩
  one_mul x := congrArg CommSubalgebraCarrier.mk (one_mul x.val)
  mul_one x := congrArg CommSubalgebraCarrier.mk (mul_one x.val)
  natCast n := ⟨n⟩
  natCast_zero := congrArg CommSubalgebraCarrier.mk Nat.cast_zero
  natCast_succ n := congrArg CommSubalgebraCarrier.mk (Nat.cast_succ n)
  intCast z := ⟨z⟩
  intCast_ofNat n := congrArg CommSubalgebraCarrier.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg CommSubalgebraCarrier.mk (Int.cast_negSucc n)
  mul_comm x y := congrArg CommSubalgebraCarrier.mk (hB x.val y.val)

instance {k A : Type} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    Algebra k (CommSubalgebraCarrier B hB) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k B c⟩
      map_one' := congrArg CommSubalgebraCarrier.mk (map_one (algebraMap k B))
      map_mul' := fun c₁ c₂ => congrArg CommSubalgebraCarrier.mk (map_mul (algebraMap k B) c₁ c₂)
      map_zero' := congrArg CommSubalgebraCarrier.mk (map_zero (algebraMap k B))
      map_add' := fun c₁ c₂ => congrArg CommSubalgebraCarrier.mk (map_add (algebraMap k B) c₁ c₂) }
  smul c x := ⟨c • x.val⟩
  commutes' c x := congrArg CommSubalgebraCarrier.mk (Algebra.commutes c x.val)
  smul_def' c x := congrArg CommSubalgebraCarrier.mk (Algebra.smul_def c x.val)

/-- Canonical `k`-algebra inclusion `CommSubalgebraCarrier B hB →ₐ[k] A`. -/
def CommSubalgebraCarrier.toAlgHom {k A : Type} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    CommSubalgebraCarrier B hB →ₐ[k] A where
  toFun x := x.val.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change ((algebraMap k B c : B) : A) = algebraMap k A c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

/-- Linear equivalence `CommSubalgebraCarrier B hB ≃ₗ[k] B`. -/
def CommSubalgebraCarrier.linearEquiv {k A : Type} [Field k] [Ring A] [Algebra k A]
    (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    CommSubalgebraCarrier B hB ≃ₗ[k] B where
  toFun x := x.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem subalgebra_finite_and_finrank {k A : Type} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) :
    Module.Finite k (CommSubalgebraCarrier B hB) ∧
      Module.finrank k (CommSubalgebraCarrier B hB) ≤ Module.finrank k A := by
  have hfinB : Module.Finite k B := inferInstanceAs (Module.Finite k B.toSubmodule)
  let e := (CommSubalgebraCarrier.linearEquiv B hB).symm
  have hfinC : Module.Finite k (CommSubalgebraCarrier B hB) := Module.Finite.equiv e
  have hfr : Module.finrank k (CommSubalgebraCarrier B hB) = Module.finrank k B :=
    (CommSubalgebraCarrier.linearEquiv B hB).finrank_eq
  exact ⟨hfinC, hfr.symm ▸ B.toSubmodule.finrank_le⟩

/-- In any finite-dimensional `k`-algebra `A`, every nilpotent ideal `I` (`∃ s, I ^ s = ⊥`)
vanishes by power `Module.finrank k A`: `I ^ (Module.finrank k A) = ⊥`. -/
theorem ideal_pow_finrank_eq_bot {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (I : Ideal A) (hI : ∃ s : Nat, I ^ s = ⊥) :
    I ^ (Module.finrank k A) = ⊥ := by
  rcases hI with ⟨s, hs⟩
  let Ik : Nat → Submodule k A := fun m => (I ^ m).restrictScalars k
  have hdec : ∀ m : Nat, Ik (m + 1) ≤ Ik m := fun m x hx =>
    Ideal.pow_le_pow_right (Nat.le_succ m) hx
  have hconst_bot : ∀ m : Nat, I ^ (m + 1) = I ^ m → I ^ m = ⊥ := fun m hm => by
    have hadd : ∀ t : Nat, I ^ (m + t) = I ^ m := fun t => by
      induction t with
      | zero => rfl
      | succ t ih =>
        have hstep : m + (t + 1) = (m + t) + 1 := Nat.add_assoc m t 1
        rw [hstep, Submodule.pow_succ, ih, ← Submodule.pow_succ, hm]
    rw [← hadd s]
    exact le_bot_iff.mp (hs ▸ Ideal.pow_le_pow_right (Nat.le_add_left s m))
  have hchain : ∀ m : Nat, I ^ m ≠ ⊥ → m + Module.finrank k (Ik m) ≤ Module.finrank k A := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.zero_add]
      exact (Ik 0).finrank_le
    | succ m ih =>
      intro hm1
      have hm : I ^ m ≠ ⊥ := fun h0 =>
        hm1 (le_bot_iff.mp (h0 ▸ Ideal.pow_le_pow_right (Nat.le_succ m)))
      have hne_sub : Ik (m + 1) ≠ Ik m := fun heq => by
        apply hm
        apply hconst_bot m
        ext x
        exact Set.ext_iff.mp (congrArg (fun S : Submodule k A => (S : Set A)) heq) x
      have hlt_fr : Module.finrank k (Ik (m + 1)) < Module.finrank k (Ik m) := by
        by_contra hle
        exact hne_sub (Submodule.eq_of_le_of_finrank_le (hdec m) (Nat.le_of_not_lt hle))
      have hih := ih hm
      omega
  by_contra hne
  have hch := hchain (Module.finrank k A) hne
  have hfr0 : Module.finrank k (Ik (Module.finrank k A)) = 0 := by omega
  have hbot : (⊥ : Submodule k A) = Ik (Module.finrank k A) :=
    Submodule.eq_of_le_of_finrank_le bot_le (by rw [hfr0]; exact Nat.zero_le _)
  apply hne
  ext x
  have hx := Set.ext_iff.mp (congrArg (fun S : Submodule k A => (S : Set A)) hbot.symm) x
  exact hx

/-- **Bläser `Theorem 4(2)` (Polynomial-Time Split Algebras over `[PerfectField k]`):**
Whenever `A ⧸ Ring.jacobson A` is commutative for a finite-dimensional associative `k`-algebra `A`
over a perfect field `k`, `commutative_wedderburn_malcev_splitting` yields a commutative
subalgebra `B` (`dim B ≤ dim A`) and nilpotency bound `r ≤ dim A` such that every `n × n` matrix
`M` over `A` has `cayleyDet M` computed identically as at most `r * (n + 1) ^ (2 * r)`
(polynomial in `n`) evaluations of `BerkowitzNC2Determinant.berkowitzDetCirc`
(`size ≤ 18 * (n + 2) ^ 5`, `depth ≤ 10 * (log₂ (n + 2) + 1) ^ 2`) over finite-dimensional
commutative tensor algebras `TensorPow k (CommSubalgebraCarrier B hB) t`. -/
theorem blaser_theorem4_part2_polytime (k A : Type) [Field k] [PerfectField k]
    [Ring A] [Algebra k A] [Module.Finite k A]
    (hcomm : ∀ x y : A ⧸ Ring.jacobson A, x * y = y * x) :
    ∃ (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) (r : Nat),
      r ≤ Module.finrank k A ∧
      Module.Finite k (CommSubalgebraCarrier B hB) ∧
      Module.finrank k (CommSubalgebraCarrier B hB) ≤ Module.finrank k A ∧
      (∀ t : Nat,
        Module.Finite k (TensorPow k (CommSubalgebraCarrier B hB) t) ∧
        Module.finrank k (TensorPow k (CommSubalgebraCarrier B hB) t) =
          (Module.finrank k (CommSubalgebraCarrier B hB)) ^ (t + 1)) ∧
      (∀ (n : Nat) (M : Matrix (Fin n) (Fin n) A),
        ∃ (M_B : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier B hB))
          (M_J : Matrix (Fin n) (Fin n) A),
          M = M_B.map (CommSubalgebraCarrier.toAlgHom B hB) + M_J ∧
          (∀ i j : Fin n, M_J i j ∈ Ring.jacobson A) ∧
          (∀ t : Fin r,
            (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).size ≤
              18 * (n + 2) ^ 5 ∧
            (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).depth ≤
              10 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
          (∑ t : Fin r,
            (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
              (Finset.univ : Finset (InjectiveColTuple n t.val)).card) ≤
            r * (n + 1) ^ (2 * r) ∧
          cayleyDet M =
            ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val, ∑ cols : InjectiveColTuple n t.val,
              evalGap k (CommSubalgebraCarrier B hB) A (CommSubalgebraCarrier.toAlgHom B hB) t.val
                (fun a => M_J (rows.1 a) (cols.1 a))
                ((berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).evalHom
                  (RingHom.id _)
                  (flatMat (liftedMat k (CommSubalgebraCarrier B hB) rows.1 cols.1 M_B)))) := by
  classical
  obtain ⟨B, r₀, hB, hsplit, _, hr₀⟩ := commutative_wedderburn_malcev_splitting k A hcomm
  have hnilp : (Ring.jacobson A) ^ (Module.finrank k A) = ⊥ :=
    ideal_pow_finrank_eq_bot (Ring.jacobson A) ⟨r₀, hr₀⟩
  obtain ⟨hfinC, hfrC⟩ := subalgebra_finite_and_finrank B hB
  let φ := CommSubalgebraCarrier.toAlgHom B hB
  refine ⟨B, hB, Module.finrank k A, le_rfl, hfinC, hfrC, fun t => ?_, fun n M => ?_⟩
  · exact finrank_tensorPow k (CommSubalgebraCarrier B hB) t
  · let bEnt : (i j : Fin n) → CommSubalgebraCarrier B hB := fun i j =>
      ⟨⟨(hsplit (M i j)).choose, (hsplit (M i j)).choose_spec.1⟩⟩
    let jEnt : (i j : Fin n) → A := fun i j =>
      (hsplit (M i j)).choose_spec.2.choose
    let M_B : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier B hB) := Matrix.of bEnt
    let M_J : Matrix (Fin n) (Fin n) A := Matrix.of jEnt
    have hM : M = M_B.map φ + M_J := by
      ext i j
      dsimp only [M_B, M_J, Matrix.add_apply, Matrix.map_apply, φ, CommSubalgebraCarrier.toAlgHom,
        bEnt, jEnt]
      exact (hsplit (M i j)).choose_spec.2.choose_spec.2
    have hMJ : ∀ i j : Fin n, M_J i j ∈ Ring.jacobson A := fun i j =>
      (hsplit (M i j)).choose_spec.2.choose_spec.1
    refine ⟨M_B, M_J, hM, hMJ, fun t => ?_, blaser_tensorLift_term_count_bound n _, ?_⟩
    · have hc := berkowitzDetCirc_computes_det (TensorPow k (CommSubalgebraCarrier B hB) t.val) n
      exact ⟨hc.1, hc.2.1⟩
    · rw [hM]
      exact cayleyDet_eq_sum_tensorLift_berkowitz k (CommSubalgebraCarrier B hB) A φ
        (Ring.jacobson A) hnilp M_B M_J hMJ

/-- **Bläser `Theorem 7` (`n^{O(r)}` Subexponential Upper Bound for Complete Ideals over EVERY
Field `k`):**
Over **every** field `[Field k]` (including positive characteristic and imperfect fields), whenever
`IsCompleteNoncommIdeal B J` holds for a commutative `k`-subalgebra `B` and nilpotent two-sided
ideal `J` (`J ^ r = ⊥`), setting `C := B ⊔ Subalgebra.center k A` produces a commutative
subalgebra (`dim C ≤ dim A`) such that every `n × n` matrix `M` over `A` has `cayleyDet M`
evaluated identically by at most `r * (n + 1) ^ (2 * r)` calls (`n^{O(r)}`) to
`BerkowitzNC2Determinant.berkowitzDetCirc` (`size ≤ 18 * (n + 2) ^ 5`,
`depth ≤ 10 * (log₂ (n + 2) + 1) ^ 2`) over `TensorPow k (CommSubalgebraCarrier C hC) t`. -/
theorem blaser_theorem7_subexp_upper_bound (k A : Type) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x)
    (J : Ideal A) [J.IsTwoSided] {r : Nat} (hr : J ^ r = ⊥)
    (hcomp : IsCompleteNoncommIdeal B J) :
    let C : Subalgebra k A := B ⊔ Subalgebra.center k A
    let hC : ∀ x y : C, x * y = y * x := subalgebra_sup_center_commutative B hB
    Module.Finite k (CommSubalgebraCarrier C hC) ∧
    Module.finrank k (CommSubalgebraCarrier C hC) ≤ Module.finrank k A ∧
    (∀ t : Nat,
      Module.Finite k (TensorPow k (CommSubalgebraCarrier C hC) t) ∧
      Module.finrank k (TensorPow k (CommSubalgebraCarrier C hC) t) =
        (Module.finrank k (CommSubalgebraCarrier C hC)) ^ (t + 1)) ∧
    ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) A),
      ∃ (M_C : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier C hC))
        (M_J : Matrix (Fin n) (Fin n) A),
        M = M_C.map (CommSubalgebraCarrier.toAlgHom C hC) + M_J ∧
        (∀ i j : Fin n, M_J i j ∈ J) ∧
        (∀ t : Fin r,
          (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).size ≤
            18 * (n + 2) ^ 5 ∧
          (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).depth ≤
            10 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
        (∑ t : Fin r,
          (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
            (Finset.univ : Finset (InjectiveColTuple n t.val)).card) ≤
          r * (n + 1) ^ (2 * r) ∧
        cayleyDet M =
          ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val, ∑ cols : InjectiveColTuple n t.val,
            evalGap k (CommSubalgebraCarrier C hC) A (CommSubalgebraCarrier.toAlgHom C hC) t.val
              (fun a => M_J (rows.1 a) (cols.1 a))
              ((berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).evalHom
                (RingHom.id _)
                (flatMat (liftedMat k (CommSubalgebraCarrier C hC) rows.1 cols.1 M_C))) := by
  classical
  intro C hC
  obtain ⟨hfinC, hfrC⟩ := subalgebra_finite_and_finrank C hC
  let φ := CommSubalgebraCarrier.toAlgHom C hC
  refine ⟨hfinC, hfrC, fun t => finrank_tensorPow k (CommSubalgebraCarrier C hC) t, fun n M => ?_⟩
  let cEnt : (i j : Fin n) → CommSubalgebraCarrier C hC := fun i j =>
    ⟨⟨(hcomp (M i j)).choose, (hcomp (M i j)).choose_spec.1⟩⟩
  let jEnt : (i j : Fin n) → A := fun i j =>
    (hcomp (M i j)).choose_spec.2.choose
  let M_C : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier C hC) := Matrix.of cEnt
  let M_J : Matrix (Fin n) (Fin n) A := Matrix.of jEnt
  have hM : M = M_C.map φ + M_J := by
    ext i j
    dsimp only [M_C, M_J, Matrix.add_apply, Matrix.map_apply, φ, CommSubalgebraCarrier.toAlgHom,
      cEnt, jEnt]
    exact (hcomp (M i j)).choose_spec.2.choose_spec.2
  have hMJ : ∀ i j : Fin n, M_J i j ∈ J := fun i j =>
    (hcomp (M i j)).choose_spec.2.choose_spec.1
  refine ⟨M_C, M_J, hM, hMJ, fun t => ?_, blaser_tensorLift_term_count_bound n r, ?_⟩
  · have hc := berkowitzDetCirc_computes_det (TensorPow k (CommSubalgebraCarrier C hC) t.val) n
    exact ⟨hc.1, hc.2.1⟩
  · rw [hM]
    exact cayleyDet_eq_sum_tensorLift_berkowitz k (CommSubalgebraCarrier C hC) A φ J hr M_C M_J hMJ

end DichotomyUpperBounds

end PNP.Blaser13TensorLiftBerkowitzUBTheorem
