/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Algebraic Circuits, Partial-Derivative Rank Lower Bounds, and Rank Naturalization

This module develops the algebraic circuit and matrix-rank foundations for the
algebraic natural proofs barrier (Nisan 1991; Nisan–Wigderson 1996; Raz 2009;
Grochow–Kumar–Saks–Saraf 2017; Forbes–Shpilka–Volk 2018):

1. **Bounded-Degree Monomial Indexing & Coefficient Vectors (`MonomialBound`, `coeffVec`):**
   Constructs a duplicate-free computable enumeration `allBoundedExps n d` of all
   `n`-variate monomials of total degree at most `d`, proves exact membership,
   positivity, polynomial degree bounds (`monomialDim n d ≤ (n + 1) ^ d`), and
   cube lower bounds, and defines `coeffVec` and `polyOfCoeffVec` with round-trip
   identities on `MvPolynomial (Fin n) F`.
2. **Formal Arithmetic Formulas (`ArithCirc`) and DAG Circuits (`ArithDAG`, `HasAlgCircuitSize`):**
   Formalizes algebraic formulas (`const`, `var`, `add`, `mul`) and directed acyclic
   arithmetic circuits (`ArithDAG`) with syntactic `size`, syntactic `degree`,
   ring/homomorphism evaluation, and `MvPolynomial` interpretation `toMvPoly`.
3. **Division-Free Determinant Circuit (`birdDetDAG`):**
   Compiles Bird's division-free `O(m^4)` determinant recurrence into an explicit
   `ArithDAG F (m * m)` of gate count `≤ 4 * m ^ 4 + 6 * m ^ 3 + m ^ 2 + 4` and
   syntactic degree `≤ m`, proved equal to `Matrix.det` over every commutative ring.
4. **Partial-Derivative & Partition-Matrix Rank Methods (`partitionMatrix`, `partialDerivMatrix`):**
   Formalizes both constructive factor rank (`HasFactorRank`) over arbitrary
   commutative rings and linear-algebraic `Matrix.rank` over fields, proves
   subadditivity (`rank_add_le`), scalar-multiple bounds (`rank_smul_le`), and
   `(r + 1) × (r + 1)` minor vanishing, and shows iterated `MvPolynomial.pderiv`
   evaluated at `0` recovers multilinear partition matrices across all characteristics.
5. **Unconditional Exponential Lower Bounds (`setMultilinear_exp_lower_bound`, `homogeneous_depth3_exp_lower_bound`):**
   Constructs `diagProdPoly` (`∏ i, (1 + xᵢ yᵢ)`) and `blockInnerProdPoly`
   (`∏ i, ∑ b < 8, x_{i,b} y_{i,b}`), proves their partition/partial-derivative
   matrices equal identity matrices of size `2 ^ k` and `8 ^ k`, and derives `2 ^ k`
   size lower bounds against bipartite set-multilinear circuits and bounded-product
   / homogeneous depth-3 `ΣΠΣ` circuits.
6. **Naturalization of Rank Lower Bounds (`rankMethod_is_algebraic_natural_proof`):**
   Proves that minor-determinant distinguishers on coefficient space are non-zero
   (Zariski-dense), computable by `O(N^2)`-gate `ArithDAG` circuits of degree
   `≤ r + 1`, and vanish on every polynomial of partition-matrix rank `≤ r`.
-/

namespace PNP.AlgebraicNaturalProofsCore

open scoped BigOperators
open Matrix

/-! ## Section 1: Bounded-Degree Monomial Enumeration and Coefficient Vectors -/

/-- Sum of exponents `∑ i : Fin n, e i` of an `n`-variate exponent tuple. -/
def expSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, e => e 0 + expSum (Fin.tail e)

/-- `expSum` on `0` variables is `0`. -/
@[simp] theorem expSum_zero (e : Fin 0 → Nat) : expSum e = 0 := rfl

/-- `expSum` on `Fin.cons e0 et` splits into `e0 + expSum et`. -/
@[simp] theorem expSum_cons {n : Nat} (e0 : Nat) (et : Fin n → Nat) :
    expSum (Fin.cons e0 et) = e0 + expSum et := by
  simp [expSum]

/-- `expSum` of the identically zero exponent tuple is `0`. -/
@[simp] theorem expSum_const_zero : ∀ n : Nat, expSum (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
      have htail : Fin.tail (fun _ : Fin (n + 1) => 0) = (fun _ : Fin n => 0) := rfl
      simp [expSum, htail, expSum_const_zero n]

/-- Computable duplicate-free enumeration of all `e : Fin n → Nat` with `expSum e ≤ d`. -/
def allBoundedExps : (n d : Nat) → List (Fin n → Nat)
  | 0, _ => [Fin.elim0]
  | n + 1, d =>
      (List.range (d + 1)).flatMap fun e0 =>
        (allBoundedExps n (d - e0)).map fun et => Fin.cons e0 et

private theorem fin_cons_inj {α : Type} {n : Nat} {a₁ a₂ : α} {t₁ t₂ : Fin n → α}
    (h : (Fin.cons a₁ t₁ : Fin (n + 1) → α) = Fin.cons a₂ t₂) : a₁ = a₂ ∧ t₁ = t₂ :=
  ⟨by simpa using congrFun h 0, funext fun j => by simpa using congrFun h j.succ⟩

private theorem fin_cons_self_tail {α : Type} {n : Nat} (x : Fin (n + 1) → α) :
    Fin.cons (x 0) (Fin.tail x) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Exact characterization: `e ∈ allBoundedExps n d` iff `expSum e ≤ d`. -/
theorem mem_allBoundedExps_iff :
    ∀ {n d : Nat} (e : Fin n → Nat), e ∈ allBoundedExps n d ↔ expSum e ≤ d
  | 0, d, e => by
      have he : e = Fin.elim0 := funext fun i => Fin.elim0 i
      subst he
      simp [allBoundedExps, expSum]
  | n + 1, d, e => by
      simp only [allBoundedExps, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨e0, he0, et, het, rfl⟩
        have het' : expSum et ≤ d - e0 := (mem_allBoundedExps_iff et).mp het
        rw [expSum_cons]
        omega
      · intro hsum
        have heq : Fin.cons (e 0) (Fin.tail e) = e := fin_cons_self_tail e
        have hsum' : e 0 + expSum (Fin.tail e) ≤ d := by simpa [expSum] using hsum
        refine ⟨e 0, by omega, Fin.tail e, (mem_allBoundedExps_iff (Fin.tail e)).mpr (by omega), heq⟩

/-- `allBoundedExps n d` contains no duplicate exponent tuples. -/
theorem allBoundedExps_nodup : ∀ (n d : Nat), (allBoundedExps n d).Nodup
  | 0, _ => List.nodup_singleton _
  | n + 1, d => by
      unfold allBoundedExps
      rw [List.nodup_flatMap]
      refine ⟨fun e0 _ => (allBoundedExps_nodup n (d - e0)).map fun _ _ h => (fin_cons_inj h).2, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, hcons⟩ := List.mem_map.mp hx₂
      exact hab (fin_cons_inj hcons).1.symm

/-- Dimension `N = |MonomialBound n d|` of the space of `n`-variate polynomials of degree `≤ d`. -/
def monomialDim (n d : Nat) : Nat :=
  (allBoundedExps n d).length

/-- Index type for bounded-degree monomials of total degree `≤ d` in `n` variables. -/
abbrev MonomialBound (n d : Nat) : Type :=
  Fin (monomialDim n d)

/-- `monomialDim n d` is strictly positive for all `n, d` (witnessed by the zero monomial). -/
theorem monomialDim_pos (n d : Nat) : 0 < monomialDim n d := by
  have hmem : (fun _ : Fin n => 0) ∈ allBoundedExps n d :=
    (mem_allBoundedExps_iff _).mpr (by simp)
  exact List.length_pos_of_mem hmem

/-- Underlying exponent tuple `Fin n → Nat` of a bounded-degree monomial index. -/
def monomialExp {n d : Nat} (m : MonomialBound n d) : Fin n → Nat :=
  (allBoundedExps n d)[m.val]'m.isLt

/-- Every `monomialExp m` has total degree `expSum (monomialExp m) ≤ d`. -/
theorem monomialExp_sum_le {n d : Nat} (m : MonomialBound n d) :
    expSum (monomialExp m) ≤ d :=
  (mem_allBoundedExps_iff _).mp (List.getElem_mem m.isLt)

/-- `monomialExp` is injective on `MonomialBound n d`. -/
theorem monomialExp_injective (n d : Nat) :
    Function.Injective (monomialExp (n := n) (d := d)) := by
  intro i j hij
  exact Fin.ext ((allBoundedExps_nodup n d).getElem_inj_iff.mp hij)

private def indexOfMem {α : Type} [DecidableEq α] :
    (xs : List α) → (x : α) → x ∈ xs → Fin xs.length
  | [], _, h => nomatch h
  | y :: ys, x, h =>
      if hxy : x = y then
        ⟨0, Nat.succ_pos _⟩
      else
        let sub := indexOfMem ys x ((List.mem_cons.mp h).resolve_left hxy)
        ⟨sub.val + 1, Nat.succ_lt_succ sub.isLt⟩

private theorem getElem_indexOfMem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α) (hx : x ∈ xs), xs[(indexOfMem xs x hx).val]'(indexOfMem xs x hx).isLt = x
  | [], _, h => nomatch h
  | y :: ys, x, h => by
      dsimp only [indexOfMem]
      split_ifs with hxy
      · exact hxy.symm
      · exact getElem_indexOfMem ys x _

/-- Canonical lookup of a bounded-degree exponent tuple `e` (`expSum e ≤ d`) in `MonomialBound n d`. -/
def findMonomialIdx {n d : Nat} (e : Fin n → Nat) (he : expSum e ≤ d) : MonomialBound n d :=
  indexOfMem (allBoundedExps n d) e ((mem_allBoundedExps_iff e).mpr he)

/-- `monomialExp` recovers `e` on `findMonomialIdx e he`. -/
@[simp] theorem monomialExp_findMonomialIdx {n d : Nat} (e : Fin n → Nat) (he : expSum e ≤ d) :
    monomialExp (findMonomialIdx e he) = e :=
  getElem_indexOfMem (allBoundedExps n d) e _

/-- `findMonomialIdx` is left-inverse to `monomialExp`. -/
@[simp] theorem findMonomialIdx_monomialExp {n d : Nat} (m : MonomialBound n d) :
    findMonomialIdx (monomialExp m) (monomialExp_sum_le m) = m :=
  monomialExp_injective n d (monomialExp_findMonomialIdx _ _)

private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseOne a ys

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {l : List α}, b ∈ l → b ∈ eraseOne a l
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [eraseOne]
      by_cases hy : y = a
      · subst hy
        simpa [hne] using h
      · simp only [hy, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_eraseOne_of_ne hne hys)

private theorem length_eraseOne_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [eraseOne]
      by_cases hy : y = a
      · simp [hy]
      · simp only [hy, ↓reduceIte, List.length_cons]
        exact congrArg Nat.succ (length_eraseOne_mem ((List.mem_cons.mp h).resolve_left (Ne.symm hy)))

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hl₁, hs => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl₁
      have ih := nodup_length_le_of_subset tl (eraseOne a l₂) htl_nd fun x hx =>
        mem_eraseOne_of_ne (fun heq => ha_not (by subst heq; exact hx))
          (hs x (List.mem_cons_of_mem a hx))
      have her := length_eraseOne_mem (hs a List.mem_cons_self)
      rw [List.length_cons]
      omega

private theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (hxs : xs.Nodup) (f : α → β)
    (hf : Function.Injective f) (hmem : ∀ a ∈ xs, f a ∈ ys) :
    xs.length ≤ ys.length := by
  have hlen : (xs.map f).length ≤ ys.length :=
    nodup_length_le_of_subset (xs.map f) ys (hxs.map hf) fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hmem a ha
  simpa using hlen

private def decFirstNonzero : {n : Nat} → (Fin n → Nat) → Option (Fin n × (Fin n → Nat))
  | 0, _ => none
  | _ + 1, e =>
      if e 0 > 0 then
        some (0, Fin.cons (e 0 - 1) (Fin.tail e))
      else
        match decFirstNonzero (Fin.tail e) with
        | none => none
        | some (j, et') => some (j.succ, Fin.cons 0 et')

private theorem decFirstNonzero_spec :
    ∀ {n : Nat} (e : Fin n → Nat),
      (decFirstNonzero e = none → e = fun _ => 0) ∧
      (∀ (i : Fin n) (e' : Fin n → Nat), decFirstNonzero e = some (i, e') →
        expSum e = expSum e' + 1 ∧
        ∀ j : Fin n, e j = if j = i then e' j + 1 else e' j)
  | 0, e => ⟨fun _ => funext fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩
  | n + 1, e => by
      constructor
      · intro hnone
        unfold decFirstNonzero at hnone
        split_ifs at hnone with h0
        cases hsub : decFirstNonzero (Fin.tail e) with
        | none =>
            have htl := (decFirstNonzero_spec (Fin.tail e)).1 hsub
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · omega
            · exact congrFun htl j
        | some p => simp [hsub] at hnone
      · intro i e' hsome
        unfold decFirstNonzero at hsome
        split_ifs at hsome with h0
        · cases hsome
          refine ⟨?_, ?_⟩
          · simp only [expSum_cons]
            change e 0 + expSum (Fin.tail e) = (e 0 - 1 + expSum (Fin.tail e)) + 1
            omega
          · intro j
            refine Fin.cases ?_ (fun k => ?_) j
            · simp; omega
            · simp only [Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]; rfl
        · cases hsub : decFirstNonzero (Fin.tail e) with
          | none => simp [hsub] at hsome
          | some p =>
              rcases p with ⟨k, et'⟩
              simp [hsub] at hsome
              rcases hsome with ⟨rfl, rfl⟩
              obtain ⟨hsum, hpt⟩ := (decFirstNonzero_spec (Fin.tail e)).2 k et' hsub
              have he0 : e 0 = 0 := by omega
              refine ⟨?_, ?_⟩
              · change e 0 + expSum (Fin.tail e) = (0 + expSum et') + 1
                omega
              · intro j
                refine Fin.cases ?_ (fun m => ?_) j
                · simp [(Fin.succ_ne_zero k).symm, he0]
                · simp only [Fin.cons_succ, Fin.succ_inj]; exact hpt m

/-- Polynomial dimension bound: for fixed degree `d`, `monomialDim n d ≤ (n + 1) ^ d`. -/
theorem monomialDim_le_pow (n : Nat) : ∀ d : Nat, monomialDim n d ≤ (n + 1) ^ d
  | 0 => by
      have hsub : ∀ e ∈ allBoundedExps n 0, e = fun _ => 0 := by
        intro e he
        have hs : expSum e ≤ 0 := (mem_allBoundedExps_iff e).mp he
        cases hd : decFirstNonzero e with
        | none => exact (decFirstNonzero_spec e).1 hd
        | some p =>
            have h1 := ((decFirstNonzero_spec e).2 p.1 p.2 hd).1
            omega
      have hlen := nodup_length_le_of_inj (allBoundedExps_nodup n 0) id Function.injective_id
        (ys := [fun _ : Fin n => 0]) (fun e he => List.mem_singleton.mpr (hsub e he))
      simpa [monomialDim] using hlen
  | d + 1 => by
      let cands : List (Option (Fin n × MonomialBound n d)) :=
        none :: (List.finRange n).flatMap fun i =>
          (List.finRange (monomialDim n d)).map fun m => some (i, m)
      have hcands_len : cands.length = 1 + n * monomialDim n d := by
        have hconst : ∀ i : Fin n,
            ((List.finRange (monomialDim n d)).map fun m => some (i, m)).length = monomialDim n d :=
          fun _ => by simp
        simp only [cands, List.length_cons, List.length_flatMap, hconst, List.map_const',
          List.length_finRange, List.sum_replicate, smul_eq_mul]
        omega
      let clampIdx : (Fin n → Nat) → MonomialBound n d := fun e' =>
        if hle : expSum e' ≤ d then
          findMonomialIdx e' hle
        else
          findMonomialIdx (fun _ => 0) (by simp)
      let enc : { e : Fin n → Nat // expSum e ≤ d + 1 } → Option (Fin n × MonomialBound n d) :=
        fun ⟨e, _⟩ =>
          match decFirstNonzero e with
          | none => none
          | some (i, e') => some (i, clampIdx e')
      have henc_inj : Function.Injective enc := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
        apply Subtype.ext
        change e₁ = e₂
        dsimp only [enc] at heq
        cases h1 : decFirstNonzero e₁ with
        | none =>
            cases h2 : decFirstNonzero e₂ with
            | none => rw [(decFirstNonzero_spec e₁).1 h1, (decFirstNonzero_spec e₂).1 h2]
            | some p₂ => rw [h1, h2] at heq; cases heq
        | some p₁ =>
            cases h2 : decFirstNonzero e₂ with
            | none => rw [h1, h2] at heq; cases heq
            | some p₂ =>
                rcases p₁ with ⟨i₁, e₁'⟩
                rcases p₂ with ⟨i₂, e₂'⟩
                rw [h1, h2] at heq
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                obtain ⟨rfl, hm⟩ := heq
                have hs₁ := ((decFirstNonzero_spec e₁).2 i₁ e₁' h1).1
                have hs₂ := ((decFirstNonzero_spec e₂).2 i₁ e₂' h2).1
                have hle₁ : expSum e₁' ≤ d := by omega
                have hle₂ : expSum e₂' ≤ d := by omega
                have hc₁ : clampIdx e₁' = findMonomialIdx e₁' hle₁ := by simp [clampIdx, hle₁]
                have hc₂ : clampIdx e₂' = findMonomialIdx e₂' hle₂ := by simp [clampIdx, hle₂]
                rw [hc₁, hc₂] at hm
                have he' : e₁' = e₂' := by
                  have := congrArg monomialExp hm
                  simpa using this
                subst he'
                funext j
                rw [((decFirstNonzero_spec e₁).2 i₁ e₁' h1).2 j,
                    ((decFirstNonzero_spec e₂).2 i₁ e₁' h2).2 j]
      let subList : List { e : Fin n → Nat // expSum e ≤ d + 1 } :=
        (allBoundedExps n (d + 1)).attach.map fun ⟨e, he⟩ =>
          ⟨e, (mem_allBoundedExps_iff e).mp he⟩
      have hsub_nd : subList.Nodup := by
        refine ((allBoundedExps_nodup n (d + 1)).attach).map ?_
        rintro ⟨a, _⟩ ⟨b, _⟩ h
        cases h
        rfl
      have hmem_cands : ∀ x ∈ subList, enc x ∈ cands := by
        rintro ⟨e, he⟩ _
        dsimp only [enc, cands]
        cases decFirstNonzero e with
        | none => exact List.mem_cons_self
        | some p =>
            rcases p with ⟨i, e'⟩
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩)
      have hle1 : subList.length ≤ cands.length :=
        nodup_length_le_of_inj hsub_nd enc henc_inj hmem_cands
      have hsub_len : subList.length = monomialDim n (d + 1) := by
        simp [subList, monomialDim]
      have ih := monomialDim_le_pow n d
      have hpow_pos : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
      calc
        monomialDim n (d + 1) = subList.length := hsub_len.symm
        _ ≤ cands.length := hle1
        _ = 1 + n * monomialDim n d := hcands_len
        _ ≤ (n + 1) ^ d + n * (n + 1) ^ d := Nat.add_le_add hpow_pos (Nat.mul_le_mul_left n ih)
        _ = (n + 1) ^ (d + 1) := by rw [Nat.pow_succ']; ring

/-- Convert an exponent tuple `e : Fin n → Nat` to `Fin n →₀ Nat` for `MvPolynomial` indexing. -/
noncomputable def expToFinsupp {n : Nat} (e : Fin n → Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm e

/-- `expToFinsupp e` evaluates to `e i` at coordinate `i`. -/
@[simp] theorem expToFinsupp_apply {n : Nat} (e : Fin n → Nat) (i : Fin n) :
    expToFinsupp e i = e i := rfl

/-- `expToFinsupp` is a bijection with inverse `(· : Fin n → Nat)`. -/
theorem expToFinsupp_injective (n : Nat) :
    Function.Injective (expToFinsupp (n := n)) :=
  (Finsupp.equivFunOnFinite (α := Fin n) (M := Nat)).symm.injective

private theorem expSum_eq_univ_sum :
    ∀ {n : Nat} (e : Fin n → Nat), expSum e = ∑ i : Fin n, e i
  | 0, _ => by simp [expSum]
  | n + 1, e => by
      rw [Fin.sum_univ_succ, expSum]
      exact congrArg (e 0 + ·) (expSum_eq_univ_sum (Fin.tail e))

private theorem finsupp_sum_eq_expSum {n : Nat} (s : Fin n →₀ Nat) :
    (s.sum fun _ k => k) = expSum (fun i => s i) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), expSum_eq_univ_sum]

/-- Extract the bounded-degree coefficient vector `MonomialBound n d → F` of `P`. -/
noncomputable def coeffVec (n d : Nat) {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin n) F) : MonomialBound n d → F :=
  fun m => P.coeff (expToFinsupp (monomialExp m))

/-- Reconstruct an `MvPolynomial (Fin n) F` from a coefficient vector `c : MonomialBound n d → F`. -/
noncomputable def polyOfCoeffVec (n d : Nat) {F : Type} [CommSemiring F]
    (c : MonomialBound n d → F) : MvPolynomial (Fin n) F :=
  ∑ m : MonomialBound n d, MvPolynomial.monomial (expToFinsupp (monomialExp m)) (c m)

/-- `coeffVec` is left-inverse to `polyOfCoeffVec` on every coefficient vector `c`. -/
@[simp] theorem coeffVec_polyOfCoeffVec (n d : Nat) {F : Type} [CommSemiring F]
    (c : MonomialBound n d → F) :
    coeffVec n d (polyOfCoeffVec n d c) = c := by
  funext m
  classical
  simp only [coeffVec, polyOfCoeffVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    have hne : expToFinsupp (monomialExp m') ≠ expToFinsupp (monomialExp m) := fun h =>
      hm' (monomialExp_injective n d (expToFinsupp_injective n h))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- `polyOfCoeffVec n d` has total degree at most `d`. -/
theorem totalDegree_polyOfCoeffVec_le (n d : Nat) {F : Type} [CommSemiring F]
    (c : MonomialBound n d → F) :
    (polyOfCoeffVec n d c).totalDegree ≤ d := by
  unfold polyOfCoeffVec
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  have hmon := MvPolynomial.totalDegree_monomial_le (expToFinsupp (monomialExp m)) (c m)
  change (MvPolynomial.monomial (expToFinsupp (monomialExp m)) (c m)).totalDegree ≤
    ((expToFinsupp (monomialExp m)).sum fun _ e => e) at hmon
  rw [finsupp_sum_eq_expSum] at hmon
  exact hmon.trans (monomialExp_sum_le m)

/-- Every `P` of `totalDegree ≤ d` is uniquely determined by `coeffVec n d P`. -/
theorem polyOfCoeffVec_coeffVec_of_totalDegree_le {n d : Nat} {F : Type} [CommSemiring F]
    {P : MvPolynomial (Fin n) F} (hd : P.totalDegree ≤ d) :
    polyOfCoeffVec n d (coeffVec n d P) = P := by
  classical
  ext s
  simp only [polyOfCoeffVec, coeffVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : expSum (fun i => s i) ≤ d
  · let m := findMonomialIdx (fun i => s i) hs
    have hms : expToFinsupp (monomialExp m) = s := by
      ext i; simp [m]
    rw [Finset.sum_eq_single m]
    · simp [hms]
    · intro m' _ hm'
      have hne : expToFinsupp (monomialExp m') ≠ s := by
        rw [← hms]
        exact fun h => hm' (monomialExp_injective n d (expToFinsupp_injective n h))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · have hcoeff0 : P.coeff s = 0 := by
      by_contra hnz
      have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
      have hle : (s.sum fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun t : Fin n →₀ Nat => t.sum fun _ e => e) hmem
      rw [finsupp_sum_eq_expSum] at hle
      exact hs (hle.trans hd)
    rw [hcoeff0, Finset.sum_eq_zero]
    intro m _
    have hne : expToFinsupp (monomialExp m) ≠ s := by
      intro heq
      apply hs
      rw [← heq]
      exact monomialExp_sum_le m
    simp [hne]

/-- `coeffVec n d` is linear with respect to addition. -/
@[simp] theorem coeffVec_add (n d : Nat) {F : Type} [CommSemiring F]
    (P Q : MvPolynomial (Fin n) F) :
    coeffVec n d (P + Q) = coeffVec n d P + coeffVec n d Q := by
  funext m; simp [coeffVec]

/-- `coeffVec n d` of `0` is `0`. -/
@[simp] theorem coeffVec_zero (n d : Nat) {F : Type} [CommSemiring F] :
    coeffVec n d (0 : MvPolynomial (Fin n) F) = 0 := by
  funext m; simp [coeffVec]

/-! ## Section 2: Formal Arithmetic Formulas (`ArithCirc`) and DAG Circuits (`ArithDAG`) -/

/-- Formal tree-structured arithmetic formula (`ArithCirc F n`) over coefficient type `F`
in `n` input variables `X₀, ..., X_{n-1}`. -/
inductive ArithCirc (F : Type) (n : Nat) where
  | const : F → ArithCirc F n
  | var   : Fin n → ArithCirc F n
  | add   : ArithCirc F n → ArithCirc F n → ArithCirc F n
  | mul   : ArithCirc F n → ArithCirc F n → ArithCirc F n
  deriving DecidableEq

private theorem totalDegree_X_le_one {F : Type} [CommSemiring F] {n : Nat} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)

namespace ArithCirc

/-- Syntactic node count of an `ArithCirc F n`. -/
def size {F : Type} {n : Nat} : ArithCirc F n → Nat
  | .const _ => 1
  | .var _   => 1
  | .add a b => 1 + a.size + b.size
  | .mul a b => 1 + a.size + b.size

/-- Formal syntactic degree of an `ArithCirc F n` (`0` on constants, `1` on variables). -/
def degree {F : Type} {n : Nat} : ArithCirc F n → Nat
  | .const _ => 0
  | .var _   => 1
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

/-- Evaluate an `ArithCirc F n` in any `CommSemiring R` via homomorphism `φ : F →+* R`. -/
def evalRing {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) : ArithCirc F n → R
  | .const c => φ c
  | .var i   => x i
  | .add a b => a.evalRing φ x + b.evalRing φ x
  | .mul a b => a.evalRing φ x * b.evalRing φ x

/-- Semantic evaluation of `C : ArithCirc F n` at point `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat} (C : ArithCirc F n) (x : Fin n → F) : F :=
  C.evalRing (RingHom.id F) x

/-- Formal multivariate polynomial computed by `C : ArithCirc F n`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithCirc F n) : MvPolynomial (Fin n) F :=
  C.evalRing MvPolynomial.C MvPolynomial.X

/-- Every `ArithCirc` has strictly positive syntactic `size`. -/
theorem size_pos {F : Type} {n : Nat} : ∀ C : ArithCirc F n, 0 < C.size
  | .const _ | .var _ => Nat.one_pos
  | .add _ _ | .mul _ _ => by simp [size]

/-- Evaluating `C.toMvPoly` at `x` equals `C.eval x`. -/
@[simp] theorem eval_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithCirc F n) (x : Fin n → F) :
    MvPolynomial.eval x C.toMvPoly = C.eval x := by
  induction C with
  | const c => simp [toMvPoly, eval, evalRing]
  | var i   => simp [toMvPoly, eval, evalRing]
  | add a b iha ihb =>
      simp only [toMvPoly, eval, evalRing] at iha ihb ⊢
      simp [iha, ihb]
  | mul a b iha ihb =>
      simp only [toMvPoly, eval, evalRing] at iha ihb ⊢
      simp [iha, ihb]

/-- `C.toMvPoly` has total degree bounded above by the formal syntactic degree `C.degree`. -/
theorem totalDegree_toMvPoly_le {F : Type} [CommSemiring F] {n : Nat} :
    ∀ C : ArithCirc F n, C.toMvPoly.totalDegree ≤ C.degree
  | .const c => by simp [toMvPoly, evalRing, degree]
  | .var i   => by simpa [toMvPoly, evalRing, degree] using totalDegree_X_le_one (F := F) i
  | .add a b =>
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le_max (totalDegree_toMvPoly_le a) (totalDegree_toMvPoly_le b))
  | .mul a b =>
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_toMvPoly_le a) (totalDegree_toMvPoly_le b))

end ArithCirc

/-- Gate operation in a directed acyclic arithmetic circuit (`ArithDAG F n`),
referencing strictly earlier wire indices `u, v < gateIdx`. -/
inductive ArithGate (F : Type) (n : Nat) where
  | const : F → ArithGate F n
  | var   : Fin n → ArithGate F n
  | add   : Nat → Nat → ArithGate F n
  | mul   : Nat → Nat → ArithGate F n
  deriving DecidableEq

namespace ArithGate

/-- Acyclicity predicate ensuring a gate at wire position `idx` only reads wires `< idx`. -/
def valid {F : Type} {n : Nat} (idx : Nat) : ArithGate F n → Bool
  | .const _ => true
  | .var _   => true
  | .add u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)

/-- Evaluate one `ArithGate` given previously computed wire values `vals : List R`. -/
def evalStep {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (vals : List R) : ArithGate F n → R
  | .const c => φ c
  | .var i   => x i
  | .add u v => vals.getD u 0 + vals.getD v 0
  | .mul u v => vals.getD u 0 * vals.getD v 0

/-- Formal syntactic degree of one `ArithGate` given wire degrees `degs : List Nat`. -/
def degStep {F : Type} {n : Nat} (degs : List Nat) : ArithGate F n → Nat
  | .const _ => 0
  | .var _   => 1
  | .add u v => max (degs.getD u 0) (degs.getD v 0)
  | .mul u v => degs.getD u 0 + degs.getD v 0

/-- Relabel input variables of an `ArithGate` along `f : Fin m → Fin n`. -/
def reindexVars {F : Type} {m n : Nat} (f : Fin m → Fin n) : ArithGate F m → ArithGate F n
  | .const c => .const c
  | .var i   => .var (f i)
  | .add u v => .add u v
  | .mul u v => .mul u v

end ArithGate

/-- Straight-line / directed acyclic arithmetic circuit (`ArithDAG F n`) over `F` in `n`
variables, modeling Valiant's `VP` circuits with shared subcomputations. -/
structure ArithDAG (F : Type) (n : Nat) where
  gates  : List (ArithGate F n)
  output : Nat
  deriving DecidableEq

namespace ArithDAG

/-- Check whether `gs` is valid starting from initial wire offset `idx`. -/
def gatesValidFrom {F : Type} {n : Nat} : Nat → List (ArithGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && gatesValidFrom (idx + 1) gs

/-- Well-formedness of `C : ArithDAG F n`: every gate references earlier wires and
`output < C.gates.length`. -/
def WellFormed {F : Type} {n : Nat} (C : ArithDAG F n) : Prop :=
  gatesValidFrom 0 C.gates = true ∧ C.output < C.gates.length

/-- Gate count (`size`) of an `ArithDAG F n`. -/
def size {F : Type} {n : Nat} (C : ArithDAG F n) : Nat :=
  C.gates.length

/-- Compute all wire values in `R` sequentially. -/
def evalWires {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) : List R :=
  gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) []

/-- Compute formal syntactic degrees of all wires sequentially. -/
def degWires {F : Type} {n : Nat} (gs : List (ArithGate F n)) : List Nat :=
  gs.foldl (fun degs g => degs ++ [g.degStep degs]) []

/-- Formal syntactic degree of the output wire of `C : ArithDAG F n`. -/
def degree {F : Type} {n : Nat} (C : ArithDAG F n) : Nat :=
  (degWires C.gates).getD C.output 0

/-- Evaluate `C : ArithDAG F n` in any `CommSemiring R` via `φ : F →+* R`. -/
def evalRing {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) : R :=
  (evalWires φ x C.gates).getD C.output 0

/-- Semantic evaluation of `C : ArithDAG F n` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat} (C : ArithDAG F n) (x : Fin n → F) : F :=
  C.evalRing (RingHom.id F) x

/-- Formal multivariate polynomial computed by `C : ArithDAG F n`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) : MvPolynomial (Fin n) F :=
  C.evalRing MvPolynomial.C MvPolynomial.X

/-- Relabel input variables of `C : ArithDAG F m` along `f : Fin m → Fin n`. -/
def reindexVars {F : Type} {m n : Nat} (f : Fin m → Fin n) (C : ArithDAG F m) : ArithDAG F n :=
  ⟨C.gates.map (ArithGate.reindexVars f), C.output⟩

private theorem foldl_snoc_length {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_length step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalWires` produces one value per gate. -/
@[simp] theorem evalWires_length {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) :
    (evalWires φ x gs).length = gs.length := by
  simpa [evalWires] using foldl_snoc_length (ArithGate.evalStep φ x) gs []

/-- `degWires` produces one syntactic degree per gate. -/
@[simp] theorem degWires_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (degWires gs).length = gs.length := by
  simpa [degWires] using foldl_snoc_length ArithGate.degStep gs []

private theorem getD_append_left {α : Type} (xs ys : List α) (d : α) {u : Nat} (hu : u < xs.length) :
    (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem evalWires_append {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs₁ gs₂ : List (ArithGate F n)) :
    ∃ ext : List R, evalWires φ x (gs₁ ++ gs₂) = evalWires φ x gs₁ ++ ext := by
  unfold evalWires
  rw [List.foldl_append]
  suffices h : ∀ (gs : List (ArithGate F n)) (acc : List R),
      ∃ ext : List R, gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc = acc ++ ext from
    h gs₂ _
  intro gs
  induction gs with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons g gs ih =>
      intro acc
      obtain ⟨ext, hext⟩ := ih (acc ++ [g.evalStep φ x acc])
      exact ⟨g.evalStep φ x acc :: ext, by simpa [List.append_assoc] using hext⟩

private theorem degWires_append {F : Type} {n : Nat} (gs₁ gs₂ : List (ArithGate F n)) :
    ∃ ext : List Nat, degWires (gs₁ ++ gs₂) = degWires gs₁ ++ ext := by
  unfold degWires
  rw [List.foldl_append]
  suffices h : ∀ (gs : List (ArithGate F n)) (acc : List Nat),
      ∃ ext : List Nat, gs.foldl (fun degs g => degs ++ [g.degStep degs]) acc = acc ++ ext from
    h gs₂ _
  intro gs
  induction gs with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons g gs ih =>
      intro acc
      obtain ⟨ext, hext⟩ := ih (acc ++ [g.degStep acc])
      exact ⟨g.degStep acc :: ext, by simpa [List.append_assoc] using hext⟩

private theorem gatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (ArithGate F n)) (idx : Nat),
      gatesValidFrom idx (gs₁ ++ gs₂) =
        (gatesValidFrom idx gs₁ && gatesValidFrom (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [gatesValidFrom]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, gatesValidFrom, gatesValidFrom_append gs₁ gs₂ (idx + 1),
        List.length_cons, Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem evalWires_hom {F R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) :
    (evalWires φ x gs).map ψ = evalWires (ψ ∘ φ) (ψ ∘ x) gs := by
  unfold evalWires
  suffices h : ∀ (gs : List (ArithGate F n)) (acc : List R),
      (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc).map ψ =
        gs.foldl (fun vals g => vals ++ [g.evalStep (ψ ∘ φ) (ψ ∘ x) vals]) (acc.map ψ) by
    simpa using h gs []
  intro gs
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
      intro acc
      have hstep : ψ (g.evalStep φ x acc) = g.evalStep (ψ ∘ φ) (ψ ∘ x) (acc.map ψ) := by
        cases g with
        | const c => rfl
        | var i   => rfl
        | add u v =>
            have hu : ψ (acc.getD u 0) = (acc.map ψ).getD u 0 := by
              simp [List.getD_eq_getElem?_getD]; cases acc[u]? <;> simp
            have hv : ψ (acc.getD v 0) = (acc.map ψ).getD v 0 := by
              simp [List.getD_eq_getElem?_getD]; cases acc[v]? <;> simp
            simp only [ArithGate.evalStep, map_add, hu, hv]
        | mul u v =>
            have hu : ψ (acc.getD u 0) = (acc.map ψ).getD u 0 := by
              simp [List.getD_eq_getElem?_getD]; cases acc[u]? <;> simp
            have hv : ψ (acc.getD v 0) = (acc.map ψ).getD v 0 := by
              simp [List.getD_eq_getElem?_getD]; cases acc[v]? <;> simp
            simp only [ArithGate.evalStep, map_mul, hu, hv]
      simp only [List.foldl_cons, ih, List.map_append, List.map_singleton, hstep]

/-- Ring-homomorphism naturality of `ArithDAG.evalRing`: pushing `evalRing` through `ψ : R →+* S`
agrees with `evalRing (ψ.comp φ) (ψ ∘ x)`. -/
theorem map_evalRing {F R S : Type} [CommSemiring F] [CommSemiring R] [CommSemiring S] {n : Nat}
    (C : ArithDAG F n) (ψ : R →+* S) (φ : F →+* R) (x : Fin n → R) :
    ψ (C.evalRing φ x) = C.evalRing (ψ.comp φ) (ψ ∘ x) := by
  unfold evalRing
  rw [RingHom.coe_comp, ← evalWires_hom ψ φ x C.gates]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (evalWires φ x C.gates)[C.output]? <;> simp

/-- Evaluating `C.toMvPoly` at `x` agrees with `C.eval x` for every `ArithDAG`. -/
@[simp] theorem eval_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) (x : Fin n → F) :
    MvPolynomial.eval x C.toMvPoly = C.eval x := by
  have h := map_evalRing C (MvPolynomial.eval x) MvPolynomial.C MvPolynomial.X
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id F := by
    ext c; simp
  have hx : (MvPolynomial.eval x ∘ MvPolynomial.X) = x := by
    funext i; simp
  simpa [toMvPoly, eval, hcomp, hx] using h

/-- Wire-by-wire total-degree bound: every wire of `C.gates` computes a polynomial of
`totalDegree` at most its syntactic `degWires` entry. -/
theorem totalDegree_toMvPoly_le {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) :
    C.toMvPoly.totalDegree ≤ C.degree := by
  suffices h : ∀ (gs : List (ArithGate F n)),
      ∀ u < gs.length,
        ((evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0).totalDegree ≤
          (degWires gs).getD u 0 by
    by_cases hout : C.output < C.gates.length
    · exact h C.gates C.output hout
    · have he : C.output ≥ (evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X C.gates).length := by
        simpa using Nat.le_of_not_lt hout
      simp [toMvPoly, evalRing, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none he]
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro u hu; cases hu
  | append_singleton gs g ih =>
      have hev : evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X (gs ++ [g]) =
          evalWires MvPolynomial.C MvPolynomial.X gs ++
            [g.evalStep MvPolynomial.C MvPolynomial.X (evalWires MvPolynomial.C MvPolynomial.X gs)] := by
        simp [evalWires]
      have hdg : degWires (gs ++ [g]) = degWires gs ++ [g.degStep (degWires gs)] := by
        simp [degWires]
      intro u hu
      rw [List.length_append, List.length_singleton] at hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · rw [hev, hdg,
          getD_append_left _ _ 0 (by simpa using hlt),
          getD_append_left _ _ 0 (by simpa using hlt)]
        exact ih u hlt
      · rw [hev, hdg]
        have hl1 : (evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).length = gs.length :=
          evalWires_length _ _ _
        have hl2 : (degWires gs).length = gs.length := degWires_length _
        rw [← hl1, getD_snoc_self, hl1, ← hl2, getD_snoc_self]
        have hget : ∀ w : Nat,
            ((evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD w 0).totalDegree ≤
              (degWires gs).getD w 0 := by
          intro w
          by_cases hw : w < gs.length
          · exact ih w hw
          · have hge1 : gs.length ≤ w := Nat.le_of_not_lt hw
            have hn1 : (evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs)[w]? = none :=
              List.getElem?_eq_none (by simpa using hge1)
            have hn2 : (degWires gs)[w]? = none :=
              List.getElem?_eq_none (by simpa using hge1)
            simp [List.getD_eq_getElem?_getD, hn1, hn2]
        cases g with
        | const c => simp [ArithGate.evalStep, ArithGate.degStep]
        | var i   => simpa [ArithGate.evalStep, ArithGate.degStep] using totalDegree_X_le_one (F := F) i
        | add a b =>
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hget a) (hget b))
        | mul a b =>
            exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hget a) (hget b))

/-- `reindexVars` preserves `WellFormed`, `size`, and `degree`, and composes inputs with `f`. -/
theorem reindexVars_spec {F : Type} [CommSemiring F] {m n : Nat}
    (f : Fin m → Fin n) (C : ArithDAG F m) :
    (C.WellFormed → (C.reindexVars f).WellFormed) ∧
    (C.reindexVars f).size = C.size ∧
    (C.reindexVars f).degree = C.degree ∧
    (∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
      (C.reindexVars f).evalRing φ x = C.evalRing φ (x ∘ f)) := by
  have hvalid : ∀ (gs : List (ArithGate F m)) (idx : Nat),
      gatesValidFrom idx (gs.map (ArithGate.reindexVars f)) = gatesValidFrom idx gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro idx
        have hg : (g.reindexVars f).valid idx = g.valid idx := by cases g <;> rfl
        simp [gatesValidFrom, hg, ih]
  have hdeg : ∀ (gs : List (ArithGate F m)),
      degWires (gs.map (ArithGate.reindexVars f)) = degWires gs := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        have hstep1 : degWires ((gs ++ [g]).map (ArithGate.reindexVars f)) =
            degWires (gs.map (ArithGate.reindexVars f)) ++
              [(g.reindexVars f).degStep (degWires (gs.map (ArithGate.reindexVars f)))] := by
          simp [degWires]
        have hstep2 : degWires (gs ++ [g]) = degWires gs ++ [g.degStep (degWires gs)] := by
          simp [degWires]
        have hg : (g.reindexVars f).degStep (degWires gs) = g.degStep (degWires gs) := by
          cases g <;> rfl
        rw [hstep1, hstep2, ih, hg]
  have hev : ∀ {R : Type} [CommSemiring R] (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F m)),
      evalWires φ x (gs.map (ArithGate.reindexVars f)) = evalWires φ (x ∘ f) gs := by
    intro R _ φ x gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        have hstep1 : evalWires φ x ((gs ++ [g]).map (ArithGate.reindexVars f)) =
            evalWires φ x (gs.map (ArithGate.reindexVars f)) ++
              [(g.reindexVars f).evalStep φ x (evalWires φ x (gs.map (ArithGate.reindexVars f)))] := by
          simp [evalWires]
        have hstep2 : evalWires φ (x ∘ f) (gs ++ [g]) =
            evalWires φ (x ∘ f) gs ++ [g.evalStep φ (x ∘ f) (evalWires φ (x ∘ f) gs)] := by
          simp [evalWires]
        have hg : (g.reindexVars f).evalStep φ x (evalWires φ (x ∘ f) gs) =
            g.evalStep φ (x ∘ f) (evalWires φ (x ∘ f) gs) := by
          cases g <;> rfl
        rw [hstep1, hstep2, ih, hg]
  refine ⟨?_, by simp [reindexVars, size], by simp [reindexVars, degree, hdeg], ?_⟩
  · rintro ⟨hv, ho⟩
    exact ⟨by simpa [reindexVars, hvalid] using hv, by simpa [reindexVars] using ho⟩
  · intro R _ φ x
    simp [reindexVars, evalRing, hev]

/-- Reindexing variables in `C.toMvPoly` equals `MvPolynomial.rename f C.toMvPoly`. -/
theorem reindexVars_toMvPoly {F : Type} [CommSemiring F] {m n : Nat}
    (f : Fin m → Fin n) (C : ArithDAG F m) :
    (C.reindexVars f).toMvPoly = MvPolynomial.rename f C.toMvPoly := by
  have h1 := (reindexVars_spec f C).2.2.2 MvPolynomial.C (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
  have h2 := map_evalRing C (MvPolynomial.rename f).toRingHom MvPolynomial.C MvPolynomial.X
  have hC : (MvPolynomial.rename f).toRingHom.comp (MvPolynomial.C (R := F)) = MvPolynomial.C := by
    ext c; simp
  have hX : ((MvPolynomial.rename f).toRingHom ∘ (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F)) =
      (MvPolynomial.X ∘ f) := by
    funext i; simp
  rw [toMvPoly, h1, ← hC, ← hX, ← h2]
  rfl

end ArithDAG

/-- Linear-size compilation of a tree formula `ArithCirc F n` into a well-formed `ArithDAG F n`. -/
def ArithCirc.compileAux {F : Type} {n : Nat} :
    ArithCirc F n → List (ArithGate F n) → List (ArithGate F n) × Nat
  | .const c, gs => (gs ++ [.const c], gs.length)
  | .var i,   gs => (gs ++ [.var i], gs.length)
  | .add a b, gs =>
      let (gs₁, u) := a.compileAux gs
      let (gs₂, v) := b.compileAux gs₁
      (gs₂ ++ [.add u v], gs₂.length)
  | .mul a b, gs =>
      let (gs₁, u) := a.compileAux gs
      let (gs₂, v) := b.compileAux gs₁
      (gs₂ ++ [.mul u v], gs₂.length)

/-- Canonical `ArithDAG F n` produced from `C : ArithCirc F n`. -/
def ArithCirc.toDAG {F : Type} {n : Nat} (C : ArithCirc F n) : ArithDAG F n :=
  let (gs, out) := C.compileAux []
  ⟨gs, out⟩

private theorem compileAux_spec {F : Type} [CommSemiring F] {n : Nat} (C : ArithCirc F n) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      ∃ ext : List (ArithGate F n),
        (C.compileAux gs).1 = gs ++ ext ∧
        ext.length = C.size ∧
        (C.compileAux gs).2 < (C.compileAux gs).1.length ∧
        ArithDAG.gatesValidFrom 0 (C.compileAux gs).1 = true ∧
        (ArithDAG.degWires (C.compileAux gs).1).getD (C.compileAux gs).2 0 = C.degree ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x (C.compileAux gs).1).getD (C.compileAux gs).2 0 = C.evalRing φ x := by
  induction C with
  | const c =>
      intro gs hgs
      refine ⟨[.const c], rfl, rfl, by simp [ArithCirc.compileAux], ?_, ?_, ?_⟩
      · simp [ArithCirc.compileAux, ArithDAG.gatesValidFrom_append, hgs,
          ArithDAG.gatesValidFrom, ArithGate.valid]
      · change (ArithDAG.degWires (gs ++ [.const c])).getD gs.length 0 = 0
        have hdg : ArithDAG.degWires (gs ++ [.const c]) = ArithDAG.degWires gs ++ [0] := by
          simp [ArithDAG.degWires, ArithGate.degStep]
        rw [hdg, ← ArithDAG.degWires_length gs, ArithDAG.getD_snoc_self]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x (gs ++ [.const c])).getD gs.length 0 = φ c
        have hev : ArithDAG.evalWires φ x (gs ++ [.const c]) = ArithDAG.evalWires φ x gs ++ [φ c] := by
          simp [ArithDAG.evalWires, ArithGate.evalStep]
        rw [hev, ← ArithDAG.evalWires_length φ x gs, ArithDAG.getD_snoc_self]
  | var i =>
      intro gs hgs
      refine ⟨[.var i], rfl, rfl, by simp [ArithCirc.compileAux], ?_, ?_, ?_⟩
      · simp [ArithCirc.compileAux, ArithDAG.gatesValidFrom_append, hgs,
          ArithDAG.gatesValidFrom, ArithGate.valid]
      · change (ArithDAG.degWires (gs ++ [.var i])).getD gs.length 0 = 1
        have hdg : ArithDAG.degWires (gs ++ [.var i]) = ArithDAG.degWires gs ++ [1] := by
          simp [ArithDAG.degWires, ArithGate.degStep]
        rw [hdg, ← ArithDAG.degWires_length gs, ArithDAG.getD_snoc_self]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x (gs ++ [.var i])).getD gs.length 0 = x i
        have hev : ArithDAG.evalWires φ x (gs ++ [.var i]) = ArithDAG.evalWires φ x gs ++ [x i] := by
          simp [ArithDAG.evalWires, ArithGate.evalStep]
        rw [hev, ← ArithDAG.evalWires_length φ x gs, ArithDAG.getD_snoc_self]
  | add a b iha ihb =>
      intro gs hgs
      obtain ⟨ext₁, heq₁, hlen₁, hu_lt, hval₁, hdeg₁, hev₁⟩ := iha gs hgs
      obtain ⟨ext₂, heq₂, hlen₂, hv_lt, hval₂, hdeg₂, hev₂⟩ := ihb (a.compileAux gs).1 hval₁
      set u := (a.compileAux gs).2
      set gs₁ := (a.compileAux gs).1
      set v := (b.compileAux gs₁).2
      set gs₂ := (b.compileAux gs₁).1
      have hu_lt₂ : u < gs₂.length := by
        rw [heq₂, List.length_append]
        omega
      refine ⟨ext₁ ++ ext₂ ++ [.add u v], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change gs₂ ++ [.add u v] = gs ++ (ext₁ ++ ext₂ ++ [.add u v])
        rw [heq₂, heq₁]
        simp only [List.append_assoc]
      · simp [hlen₁, hlen₂, ArithCirc.size]; omega
      · simp [ArithCirc.compileAux]
      · change ArithDAG.gatesValidFrom 0 (gs₂ ++ [.add u v]) = true
        rw [ArithDAG.gatesValidFrom_append]
        simp [hval₂, ArithDAG.gatesValidFrom, ArithGate.valid, hu_lt₂, hv_lt]
      · change (ArithDAG.degWires (gs₂ ++ [.add u v])).getD gs₂.length 0 = max a.degree b.degree
        have hdg : ArithDAG.degWires (gs₂ ++ [.add u v]) =
            ArithDAG.degWires gs₂ ++ [(ArithGate.add (F := F) (n := n) u v).degStep (ArithDAG.degWires gs₂)] := by
          simp [ArithDAG.degWires]
        obtain ⟨dext, hdext⟩ := ArithDAG.degWires_append gs₁ ext₂
        have hu_deg : (ArithDAG.degWires gs₂).getD u 0 = a.degree := by
          rw [heq₂, hdext, ArithDAG.getD_append_left _ _ 0 (by simpa using hu_lt)]
          exact hdeg₁
        rw [hdg, ← ArithDAG.degWires_length gs₂, ArithDAG.getD_snoc_self]
        simp only [ArithGate.degStep, hu_deg, hdeg₂]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x (gs₂ ++ [.add u v])).getD gs₂.length 0 =
          a.evalRing φ x + b.evalRing φ x
        have hevw : ArithDAG.evalWires φ x (gs₂ ++ [.add u v]) =
            ArithDAG.evalWires φ x gs₂ ++
              [(ArithGate.add (F := F) (n := n) u v).evalStep φ x (ArithDAG.evalWires φ x gs₂)] := by
          simp [ArithDAG.evalWires]
        obtain ⟨vext, hvext⟩ := ArithDAG.evalWires_append φ x gs₁ ext₂
        have hu_ev : (ArithDAG.evalWires φ x gs₂).getD u 0 = a.evalRing φ x := by
          rw [heq₂, hvext, ArithDAG.getD_append_left _ _ 0 (by simpa using hu_lt)]
          exact hev₁ φ x
        rw [hevw, ← ArithDAG.evalWires_length φ x gs₂, ArithDAG.getD_snoc_self]
        simp only [ArithGate.evalStep, hu_ev, hev₂ φ x]
  | mul a b iha ihb =>
      intro gs hgs
      obtain ⟨ext₁, heq₁, hlen₁, hu_lt, hval₁, hdeg₁, hev₁⟩ := iha gs hgs
      obtain ⟨ext₂, heq₂, hlen₂, hv_lt, hval₂, hdeg₂, hev₂⟩ := ihb (a.compileAux gs).1 hval₁
      set u := (a.compileAux gs).2
      set gs₁ := (a.compileAux gs).1
      set v := (b.compileAux gs₁).2
      set gs₂ := (b.compileAux gs₁).1
      have hu_lt₂ : u < gs₂.length := by
        rw [heq₂, List.length_append]
        omega
      refine ⟨ext₁ ++ ext₂ ++ [.mul u v], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change gs₂ ++ [.mul u v] = gs ++ (ext₁ ++ ext₂ ++ [.mul u v])
        rw [heq₂, heq₁]
        simp only [List.append_assoc]
      · simp [hlen₁, hlen₂, ArithCirc.size]; omega
      · simp [ArithCirc.compileAux]
      · change ArithDAG.gatesValidFrom 0 (gs₂ ++ [.mul u v]) = true
        rw [ArithDAG.gatesValidFrom_append]
        simp [hval₂, ArithDAG.gatesValidFrom, ArithGate.valid, hu_lt₂, hv_lt]
      · change (ArithDAG.degWires (gs₂ ++ [.mul u v])).getD gs₂.length 0 = a.degree + b.degree
        have hdg : ArithDAG.degWires (gs₂ ++ [.mul u v]) =
            ArithDAG.degWires gs₂ ++ [(ArithGate.mul (F := F) (n := n) u v).degStep (ArithDAG.degWires gs₂)] := by
          simp [ArithDAG.degWires]
        obtain ⟨dext, hdext⟩ := ArithDAG.degWires_append gs₁ ext₂
        have hu_deg : (ArithDAG.degWires gs₂).getD u 0 = a.degree := by
          rw [heq₂, hdext, ArithDAG.getD_append_left _ _ 0 (by simpa using hu_lt)]
          exact hdeg₁
        rw [hdg, ← ArithDAG.degWires_length gs₂, ArithDAG.getD_snoc_self]
        simp only [ArithGate.degStep, hu_deg, hdeg₂]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x (gs₂ ++ [.mul u v])).getD gs₂.length 0 =
          a.evalRing φ x * b.evalRing φ x
        have hevw : ArithDAG.evalWires φ x (gs₂ ++ [.mul u v]) =
            ArithDAG.evalWires φ x gs₂ ++
              [(ArithGate.mul (F := F) (n := n) u v).evalStep φ x (ArithDAG.evalWires φ x gs₂)] := by
          simp [ArithDAG.evalWires]
        obtain ⟨vext, hvext⟩ := ArithDAG.evalWires_append φ x gs₁ ext₂
        have hu_ev : (ArithDAG.evalWires φ x gs₂).getD u 0 = a.evalRing φ x := by
          rw [heq₂, hvext, ArithDAG.getD_append_left _ _ 0 (by simpa using hu_lt)]
          exact hev₁ φ x
        rw [hevw, ← ArithDAG.evalWires_length φ x gs₂, ArithDAG.getD_snoc_self]
        simp only [ArithGate.evalStep, hu_ev, hev₂ φ x]

/-- Exact preservation of `WellFormed`, `size`, `degree`, and `toMvPoly` by `ArithCirc.toDAG`. -/
theorem ArithCirc.toDAG_spec {F : Type} [CommSemiring F] {n : Nat} (C : ArithCirc F n) :
    C.toDAG.WellFormed ∧
    C.toDAG.size = C.size ∧
    C.toDAG.degree = C.degree ∧
    C.toDAG.toMvPoly = C.toMvPoly := by
  obtain ⟨ext, heq, hlen, hout, hval, hdeg, hev⟩ := compileAux_spec C [] rfl
  refine ⟨⟨hval, hout⟩, ?_, hdeg, hev MvPolynomial.C MvPolynomial.X⟩
  simp [ArithCirc.toDAG, ArithDAG.size, heq, hlen]

/-- General `VP`-style algebraic circuit complexity predicate (`HasAlgCircuitSize`):
`P` is computed by a well-formed `ArithDAG F n` of gate size `≤ S` and syntactic degree `≤ D`. -/
def HasAlgCircuitSize (F : Type) [CommSemiring F] (n : Nat)
    (P : MvPolynomial (Fin n) F) (S D : Nat) : Prop :=
  ∃ C : ArithDAG F n, C.WellFormed ∧ C.size ≤ S ∧ C.degree ≤ D ∧ C.toMvPoly = P

/-- Any polynomial computed by a tree formula `C : ArithCirc F n` satisfies
`HasAlgCircuitSize F n C.toMvPoly C.size C.degree`. -/
theorem ArithCirc.hasAlgCircuitSize {F : Type} [CommSemiring F] {n : Nat} (C : ArithCirc F n) :
    HasAlgCircuitSize F n C.toMvPoly C.size C.degree :=
  let ⟨hwf, hsz, hdg, hpoly⟩ := C.toDAG_spec
  ⟨C.toDAG, hwf, hsz.le, hdg.le, hpoly⟩

/-- Every `P` satisfying `HasAlgCircuitSize F n P S D` has `P.totalDegree ≤ D`. -/
theorem HasAlgCircuitSize.totalDegree_le {F : Type} [CommSemiring F] {n S D : Nat}
    {P : MvPolynomial (Fin n) F} (h : HasAlgCircuitSize F n P S D) :
    P.totalDegree ≤ D := by
  obtain ⟨C, _, _, hdeg, rfl⟩ := h
  exact C.totalDegree_toMvPoly_le.trans hdeg

/-- Class of `n`-variate polynomials over `F` computable by size-`≤ S`, degree-`≤ D` `ArithDAG`s. -/
def AlgCircuitClass (F : Type) [CommSemiring F] (n S D : Nat) : Set (MvPolynomial (Fin n) F) :=
  { P | HasAlgCircuitSize F n P S D }

/-! ## Section 3: Division-Free Bird Determinant Arithmetic DAG Circuit (`birdDetDAG`) -/

/-- Row-major linear index `i * m + j` in `Fin (m * m)` for `i, j : Fin m`. -/
def flatMatIdx {m : Nat} (i j : Fin m) : Fin (m * m) :=
  ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < m := j.isLt
    calc
      i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hi⟩

/-- Flatten a square matrix `A : Matrix (Fin m) (Fin m) R` into row-major vector `Fin (m * m) → R`. -/
def flatMat {R : Type} {m : Nat} (A : Matrix (Fin m) (Fin m) R) : Fin (m * m) → R :=
  match m with
  | 0 => Fin.elim0
  | k + 1 => fun idx =>
      let row : Fin (k + 1) := ⟨idx.val / (k + 1), Nat.div_lt_of_lt_mul idx.isLt⟩
      let col : Fin (k + 1) := ⟨idx.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      A row col

/-- `flatMat A` evaluated at `flatMatIdx i j` recovers `A i j`. -/
@[simp] theorem flatMat_flatMatIdx {R : Type} {m : Nat}
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    flatMat A (flatMatIdx i j) = A i j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
      have hm : 0 < k + 1 := Nat.succ_pos k
      have hdiv : (i.val * (k + 1) + j.val) / (k + 1) = i.val := by
        rw [Nat.mul_comm i.val (k + 1), Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * (k + 1) + j.val) % (k + 1) = j.val := by
        rw [Nat.mul_comm i.val (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [flatMat]
      have hr : (⟨(flatMatIdx i j).val / (k + 1),
          Nat.div_lt_of_lt_mul (flatMatIdx i j).isLt⟩ : Fin (k + 1)) = i :=
        Fin.ext hdiv
      have hc : (⟨(flatMatIdx i j).val % (k + 1), Nat.mod_lt _ hm⟩ : Fin (k + 1)) = j :=
        Fin.ext hmod
      rw [hr, hc]

private def emitGate {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) : List (ArithGate F n) × Nat :=
  (gs ++ [g], gs.length)

private structure EmitGateSpec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) : Prop where
  eq_snoc : (emitGate gs g).1 = gs ++ [g]
  len_eq  : (emitGate gs g).1.length = gs.length + 1
  out_eq  : (emitGate gs g).2 = gs.length
  out_lt  : (emitGate gs g).2 < (emitGate gs g).1.length
  valid   : ArithDAG.gatesValidFrom 0 (emitGate gs g).1 = true
  deg_old : ∀ u < gs.length,
    (ArithDAG.degWires (emitGate gs g).1).getD u 0 = (ArithDAG.degWires gs).getD u 0
  deg_out : (ArithDAG.degWires (emitGate gs g).1).getD (emitGate gs g).2 0 =
    g.degStep (ArithDAG.degWires gs)
  eval_old : ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R) (u : Nat),
    u < gs.length →
    (ArithDAG.evalWires φ x (emitGate gs g).1).getD u 0 = (ArithDAG.evalWires φ x gs).getD u 0
  eval_out : ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
    (ArithDAG.evalWires φ x (emitGate gs g).1).getD (emitGate gs g).2 0 =
      g.evalStep φ x (ArithDAG.evalWires φ x gs)

private theorem emitGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true) (hg : g.valid gs.length = true) :
    EmitGateSpec gs g := by
  have hdg : ArithDAG.degWires (gs ++ [g]) = ArithDAG.degWires gs ++ [g.degStep (ArithDAG.degWires gs)] := by
    simp [ArithDAG.degWires]
  refine ⟨rfl, by simp [emitGate], rfl, by simp [emitGate], ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitGate]
    rw [ArithDAG.gatesValidFrom_append]
    simp [hval, ArithDAG.gatesValidFrom, hg]
  · intro u hu
    dsimp only [emitGate]
    rw [hdg, ArithDAG.getD_append_left _ _ 0 (by simpa using hu)]
  · dsimp only [emitGate]
    rw [hdg, ← ArithDAG.degWires_length gs, ArithDAG.getD_snoc_self]
  · intro R _ φ x u hu
    dsimp only [emitGate]
    have hev : ArithDAG.evalWires φ x (gs ++ [g]) =
        ArithDAG.evalWires φ x gs ++ [g.evalStep φ x (ArithDAG.evalWires φ x gs)] := by
      simp [ArithDAG.evalWires]
    rw [hev, ArithDAG.getD_append_left _ _ 0 (by simpa using hu)]
  · intro R _ φ x
    dsimp only [emitGate]
    have hev : ArithDAG.evalWires φ x (gs ++ [g]) =
        ArithDAG.evalWires φ x gs ++ [g.evalStep φ x (ArithDAG.evalWires φ x gs)] := by
      simp [ArithDAG.evalWires]
    rw [hev, ← ArithDAG.evalWires_length φ x gs, ArithDAG.getD_snoc_self]

private def emitWireSum {F : Type} [Zero F] {n : Nat} :
    List (ArithGate F n) → List Nat → List (ArithGate F n) × Nat
  | gs, [] => emitGate gs (.const 0)
  | gs, w :: ws =>
      let (gs₁, subW) := emitWireSum gs ws
      emitGate gs₁ (.add w subW)

private theorem emitWireSum_spec {F : Type} [CommRing F] {n : Nat}
    (ws : List Nat) (D : Nat) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ w ∈ ws, w < gs.length ∧ (ArithDAG.degWires gs).getD w 0 ≤ D) →
      ∃ ext : List (ArithGate F n),
        (emitWireSum gs ws).1 = gs ++ ext ∧
        ext.length = ws.length + 1 ∧
        (emitWireSum gs ws).2 < (emitWireSum gs ws).1.length ∧
        ArithDAG.gatesValidFrom 0 (emitWireSum gs ws).1 = true ∧
        (ArithDAG.degWires (emitWireSum gs ws).1).getD (emitWireSum gs ws).2 0 ≤ D ∧
        ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x (emitWireSum gs ws).1).getD (emitWireSum gs ws).2 0 =
            (ws.map fun w => (ArithDAG.evalWires φ x gs).getD w 0).sum := by
  induction ws with
  | nil =>
      intro gs hval _
      have hs := emitGate_spec gs (.const 0) hval rfl
      refine ⟨[.const 0], ?_⟩
      dsimp only [emitWireSum]
      refine ⟨hs.eq_snoc, rfl, hs.out_lt, hs.valid, ?_, ?_⟩
      · rw [hs.deg_out]; simp [ArithGate.degStep]
      · intro R _ φ x
        rw [hs.eval_out φ x]; simp [ArithGate.evalStep]
  | cons w ws ih =>
      intro gs hval hws
      have hw := hws w List.mem_cons_self
      obtain ⟨ext₁, heq₁, hlen₁, hout₁, hval₁, hdeg₁, hev₁⟩ :=
        ih gs hval (fun u hu => hws u (List.mem_cons_of_mem w hu))
      set gs₁ := (emitWireSum gs ws).1
      set subW := (emitWireSum gs ws).2
      have hw_lt₁ : w < gs₁.length := by rw [heq₁, List.length_append]; omega
      have hg_val : (ArithGate.add (F := F) (n := n) w subW).valid gs₁.length = true := by
        simp [ArithGate.valid, hw_lt₁, hout₁]
      have hs := emitGate_spec gs₁ (.add w subW) hval₁ hg_val
      obtain ⟨dext₁, hdext₁⟩ := ArithDAG.degWires_append gs ext₁
      have hw_deg₁ : (ArithDAG.degWires gs₁).getD w 0 ≤ D := by
        rw [heq₁, hdext₁, ArithDAG.getD_append_left _ _ 0 (by simpa using hw.1)]
        exact hw.2
      refine ⟨ext₁ ++ [.add w subW], ?_⟩
      dsimp only [emitWireSum]
      refine ⟨by rw [hs.eq_snoc, heq₁, List.append_assoc], by simp [hlen₁],
        hs.out_lt, hs.valid, ?_, ?_⟩
      · rw [hs.deg_out]
        exact max_le hw_deg₁ hdeg₁
      · intro R _ φ x
        obtain ⟨vext₁, hvext₁⟩ := ArithDAG.evalWires_append φ x gs ext₁
        have hw_ev₁ : (ArithDAG.evalWires φ x gs₁).getD w 0 = (ArithDAG.evalWires φ x gs).getD w 0 := by
          rw [heq₁, hvext₁, ArithDAG.getD_append_left _ _ 0 (by simpa using hw.1)]
        rw [hs.eval_out φ x]
        simp only [ArithGate.evalStep, hw_ev₁, hev₁ φ x, List.map_cons, List.sum_cons]

private def emitDotTail {F : Type} {m : Nat} (j : Fin m)
    (fRow : Fin m → Nat) :
    List (ArithGate F (m * m)) → Nat → List (Fin m) → List (ArithGate F (m * m)) × Nat
  | gs, accW, [] => (gs, accW)
  | gs, accW, r :: rs =>
      let (gs₁, aWire) := emitGate gs (.var (flatMatIdx r j))
      let (gs₂, pWire) := emitGate gs₁ (.mul (fRow r) aWire)
      let (gs₃, nextAcc) := emitGate gs₂ (.add accW pWire)
      emitDotTail j fRow gs₃ nextAcc rs

private theorem emitDotTail_spec {F : Type} [CommRing F] {m : Nat} (j : Fin m)
    (fRow : Fin m → Nat) (dF : Nat) (rs : List (Fin m)) :
    ∀ (gs : List (ArithGate F (m * m))) (accW : Nat),
      ArithDAG.gatesValidFrom 0 gs = true →
      accW < gs.length →
      (ArithDAG.degWires gs).getD accW 0 ≤ dF + 1 →
      (∀ r ∈ rs, fRow r < gs.length ∧ (ArithDAG.degWires gs).getD (fRow r) 0 ≤ dF) →
      ∃ ext : List (ArithGate F (m * m)),
        let (gs', out) := emitDotTail j fRow gs accW rs
        gs' = gs ++ ext ∧
        ext.length = 3 * rs.length ∧
        out < gs'.length ∧
        ArithDAG.gatesValidFrom 0 gs' = true ∧
        (ArithDAG.degWires gs').getD out 0 ≤ dF + 1 ∧
        ∀ {R : Type} [CommRing R] (φ : F →+* R) (A : Matrix (Fin m) (Fin m) R),
          (ArithDAG.evalWires φ (flatMat A) gs').getD out 0 =
            (ArithDAG.evalWires φ (flatMat A) gs).getD accW 0 +
              (rs.map fun r => (ArithDAG.evalWires φ (flatMat A) gs).getD (fRow r) 0 * A r j).sum := by
  induction rs with
  | nil =>
      intro gs accW hval hacc hdeg _
      exact ⟨[], by simp, by simp, hacc, hval, hdeg, fun _ _ => by simp⟩
  | cons r rs ih =>
      intro gs accW hval hacc hdeg hrs
      have hr := hrs r List.mem_cons_self
      have hs1 := emitGate_spec gs (.var (flatMatIdx r j)) hval rfl
      set gs₁ := (emitGate gs (.var (flatMatIdx r j))).1
      set aWire := (emitGate gs (.var (flatMatIdx r j))).2
      have h1eq : gs₁ = gs ++ [.var (flatMatIdx r j)] := hs1.eq_snoc
      have h1len : gs₁.length = gs.length + 1 := hs1.len_eq
      have ha₁ : aWire < gs₁.length := hs1.out_lt
      have hfr₁ : fRow r < gs₁.length := by rw [h1len]; omega
      have hs2 := emitGate_spec gs₁ (.mul (fRow r) aWire) hs1.valid
        (by simp [ArithGate.valid, hfr₁, ha₁])
      set gs₂ := (emitGate gs₁ (.mul (fRow r) aWire)).1
      set pWire := (emitGate gs₁ (.mul (fRow r) aWire)).2
      have h2eq : gs₂ = gs₁ ++ [.mul (fRow r) aWire] := hs2.eq_snoc
      have h2len : gs₂.length = gs₁.length + 1 := hs2.len_eq
      have hp₂ : pWire < gs₂.length := hs2.out_lt
      have hacc₂ : accW < gs₂.length := by rw [h2len, h1len]; omega
      have hs3 := emitGate_spec gs₂ (.add accW pWire) hs2.valid
        (by simp [ArithGate.valid, hacc₂, hp₂])
      set gs₃ := (emitGate gs₂ (.add accW pWire)).1
      set nextAcc := (emitGate gs₂ (.add accW pWire)).2
      have h3eq : gs₃ = gs₂ ++ [.add accW pWire] := hs3.eq_snoc
      have h3len : gs₃.length = gs₂.length + 1 := hs3.len_eq
      have hdeg_p : (ArithDAG.degWires gs₂).getD pWire 0 ≤ dF + 1 := by
        have h2o : (ArithDAG.degWires gs₂).getD pWire 0 =
            (ArithGate.mul (F := F) (n := m * m) (fRow r) aWire).degStep (ArithDAG.degWires gs₁) :=
          hs2.deg_out
        have h1f : (ArithDAG.degWires gs₁).getD (fRow r) 0 = (ArithDAG.degWires gs).getD (fRow r) 0 :=
          hs1.deg_old (fRow r) hr.1
        have h1o : (ArithDAG.degWires gs₁).getD aWire 0 =
            (ArithGate.var (F := F) (n := m * m) (flatMatIdx r j)).degStep (ArithDAG.degWires gs) :=
          hs1.deg_out
        rw [h2o]
        simp only [ArithGate.degStep, h1f, h1o]
        exact Nat.add_le_add_right hr.2 1
      have hdeg_next : (ArithDAG.degWires gs₃).getD nextAcc 0 ≤ dF + 1 := by
        have h3o : (ArithDAG.degWires gs₃).getD nextAcc 0 =
            (ArithGate.add (F := F) (n := m * m) accW pWire).degStep (ArithDAG.degWires gs₂) :=
          hs3.deg_out
        have hacc_d₂ : (ArithDAG.degWires gs₂).getD accW 0 = (ArithDAG.degWires gs).getD accW 0 := by
          have h2a : (ArithDAG.degWires gs₂).getD accW 0 = (ArithDAG.degWires gs₁).getD accW 0 :=
            hs2.deg_old accW (by rw [h1len]; omega)
          have h1a : (ArithDAG.degWires gs₁).getD accW 0 = (ArithDAG.degWires gs).getD accW 0 :=
            hs1.deg_old accW hacc
          exact h2a.trans h1a
        rw [h3o]
        simp only [ArithGate.degStep, hacc_d₂]
        exact max_le hdeg hdeg_p
      have hrs₃ : ∀ q ∈ rs, fRow q < gs₃.length ∧ (ArithDAG.degWires gs₃).getD (fRow q) 0 ≤ dF := by
        intro q hq
        have hq0 := hrs q (List.mem_cons_of_mem r hq)
        have h3q : (ArithDAG.degWires gs₃).getD (fRow q) 0 = (ArithDAG.degWires gs₂).getD (fRow q) 0 :=
          hs3.deg_old (fRow q) (by rw [h2len, h1len]; omega)
        have h2q : (ArithDAG.degWires gs₂).getD (fRow q) 0 = (ArithDAG.degWires gs₁).getD (fRow q) 0 :=
          hs2.deg_old (fRow q) (by rw [h1len]; omega)
        have h1q : (ArithDAG.degWires gs₁).getD (fRow q) 0 = (ArithDAG.degWires gs).getD (fRow q) 0 :=
          hs1.deg_old (fRow q) hq0.1
        refine ⟨by rw [h3len, h2len, h1len]; omega, by rw [h3q, h2q, h1q]; exact hq0.2⟩
      obtain ⟨ext_tl, heq_tl, hlen_tl, hout_tl, hval_tl, hdeg_tl, hev_tl⟩ :=
        ih gs₃ nextAcc hs3.valid hs3.out_lt hdeg_next hrs₃
      refine ⟨[.var (flatMatIdx r j), .mul (fRow r) aWire, .add accW pWire] ++ ext_tl, ?_⟩
      dsimp only [emitDotTail]
      refine ⟨?_, by simp [hlen_tl]; omega, hout_tl, hval_tl, hdeg_tl, ?_⟩
      · rw [heq_tl, h3eq, h2eq, h1eq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · intro R _ φ A
        rw [hev_tl φ A]
        have h3o : (ArithDAG.evalWires φ (flatMat A) gs₃).getD nextAcc 0 =
            (ArithGate.add (F := F) (n := m * m) accW pWire).evalStep φ (flatMat A)
              (ArithDAG.evalWires φ (flatMat A) gs₂) := hs3.eval_out φ (flatMat A)
        have h2o : (ArithDAG.evalWires φ (flatMat A) gs₂).getD pWire 0 =
            (ArithGate.mul (F := F) (n := m * m) (fRow r) aWire).evalStep φ (flatMat A)
              (ArithDAG.evalWires φ (flatMat A) gs₁) := hs2.eval_out φ (flatMat A)
        have h1o : (ArithDAG.evalWires φ (flatMat A) gs₁).getD aWire 0 =
            (ArithGate.var (F := F) (n := m * m) (flatMatIdx r j)).evalStep φ (flatMat A)
              (ArithDAG.evalWires φ (flatMat A) gs) := hs1.eval_out φ (flatMat A)
        have h2a : (ArithDAG.evalWires φ (flatMat A) gs₂).getD accW 0 =
            (ArithDAG.evalWires φ (flatMat A) gs₁).getD accW 0 :=
          hs2.eval_old φ (flatMat A) accW (by rw [h1len]; omega)
        have h1a : (ArithDAG.evalWires φ (flatMat A) gs₁).getD accW 0 =
            (ArithDAG.evalWires φ (flatMat A) gs).getD accW 0 :=
          hs1.eval_old φ (flatMat A) accW hacc
        have h1r : (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fRow r) 0 =
            (ArithDAG.evalWires φ (flatMat A) gs).getD (fRow r) 0 :=
          hs1.eval_old φ (flatMat A) (fRow r) hr.1
        have hnext_val : (ArithDAG.evalWires φ (flatMat A) gs₃).getD nextAcc 0 =
            (ArithDAG.evalWires φ (flatMat A) gs).getD accW 0 +
              (ArithDAG.evalWires φ (flatMat A) gs).getD (fRow r) 0 * A r j := by
          rw [h3o]
          simp only [ArithGate.evalStep, h2a, h1a, h2o, h1r, h1o, flatMat_flatMatIdx]
        have hmap_eq : (rs.map fun q => (ArithDAG.evalWires φ (flatMat A) gs₃).getD (fRow q) 0 * A q j) =
            (rs.map fun q => (ArithDAG.evalWires φ (flatMat A) gs).getD (fRow q) 0 * A q j) := by
          refine List.map_congr_left fun q hq => ?_
          have hq0 := hrs q (List.mem_cons_of_mem r hq)
          have h3q : (ArithDAG.evalWires φ (flatMat A) gs₃).getD (fRow q) 0 =
              (ArithDAG.evalWires φ (flatMat A) gs₂).getD (fRow q) 0 :=
            hs3.eval_old φ (flatMat A) (fRow q) (by rw [h2len, h1len]; omega)
          have h2q : (ArithDAG.evalWires φ (flatMat A) gs₂).getD (fRow q) 0 =
              (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fRow q) 0 :=
            hs2.eval_old φ (flatMat A) (fRow q) (by rw [h1len]; omega)
          have h1q : (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fRow q) 0 =
              (ArithDAG.evalWires φ (flatMat A) gs).getD (fRow q) 0 :=
            hs1.eval_old φ (flatMat A) (fRow q) hq0.1
          rw [h3q, h2q, h1q]
        rw [hnext_val, hmap_eq, List.map_cons, List.sum_cons, add_assoc]

private def strictUpperFin {m : Nat} (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun r => decide (i < r)

private theorem strictUpperFin_sum_eq {R : Type} [AddCommMonoid R] {m : Nat}
    (i : Fin m) (f : Fin m → R) :
    ((strictUpperFin i).map f).sum = ∑ r ∈ Finset.Ioi i, f r := by
  classical
  have hnd : (strictUpperFin i).Nodup := (List.nodup_finRange m).filter _
  have hto : (strictUpperFin i).toFinset = Finset.Ioi i := by
    ext r
    simp [strictUpperFin]
  rw [← hto, List.sum_toFinset f hnd]

private def emitBirdEntry {F : Type} [CommRing F] {m : Nat}
    (fWires : Fin m → Fin m → Nat) (gs : List (ArithGate F (m * m)))
    (i j : Fin m) : List (ArithGate F (m * m)) × Nat :=
  let rs := strictUpperFin i
  let (gs₁, sDiag) := emitWireSum gs (rs.map fun r => fWires r r)
  let (gs₂, cNeg1) := emitGate gs₁ (.const (-1))
  let (gs₃, negDiag) := emitGate gs₂ (.mul cNeg1 sDiag)
  let (gs₄, aij) := emitGate gs₃ (.var (flatMatIdx i j))
  let (gs₅, term1) := emitGate gs₄ (.mul negDiag aij)
  emitDotTail j (fWires i) gs₅ term1 rs

private theorem emitBirdEntry_spec {F : Type} [CommRing F] {m : Nat}
    (fWires : Fin m → Fin m → Nat) (dF : Nat) (i j : Fin m)
    (gs : List (ArithGate F (m * m)))
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hf : ∀ r c : Fin m, fWires r c < gs.length ∧ (ArithDAG.degWires gs).getD (fWires r c) 0 ≤ dF) :
    ∃ ext : List (ArithGate F (m * m)),
      let (gs', out) := emitBirdEntry fWires gs i j
      gs' = gs ++ ext ∧
      ext.length ≤ 4 * m + 5 ∧
      out < gs'.length ∧
      ArithDAG.gatesValidFrom 0 gs' = true ∧
      (ArithDAG.degWires gs').getD out 0 ≤ dF + 1 ∧
      ∀ {R : Type} [CommRing R] (φ : F →+* R) (A : Matrix (Fin m) (Fin m) R),
        let F_mat : Matrix (Fin m) (Fin m) R :=
          Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs).getD (fWires r c) 0
        (ArithDAG.evalWires φ (flatMat A) gs').getD out 0 =
          BirdDet.Spec.stepEntry A F_mat i j := by
  let rs := strictUpperFin i
  have hrs_len : rs.length ≤ m := by
    exact (List.length_filter_le _ _).trans (by simp)
  have hdiag_in : ∀ w ∈ (rs.map fun r => fWires r r),
      w < gs.length ∧ (ArithDAG.degWires gs).getD w 0 ≤ dF := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact hf r r
  obtain ⟨ext₁, heq₁, hlen₁, hout₁, hval₁, hdeg₁, hev₁⟩ := emitWireSum_spec _ dF gs hval hdiag_in
  set gs₁ := (emitWireSum gs (rs.map fun r => fWires r r)).1
  set sDiag := (emitWireSum gs (rs.map fun r => fWires r r)).2
  have hs2 := emitGate_spec gs₁ (.const (-1)) hval₁ rfl
  set gs₂ := (emitGate gs₁ (.const (-1))).1
  set cNeg1 := (emitGate gs₁ (.const (-1))).2
  have h2eq : gs₂ = gs₁ ++ [.const (-1)] := hs2.eq_snoc
  have h2len : gs₂.length = gs₁.length + 1 := hs2.len_eq
  have hc2 : cNeg1 < gs₂.length := hs2.out_lt
  have hsDiag₂ : sDiag < gs₂.length := by rw [h2len]; omega
  have hs3 := emitGate_spec gs₂ (.mul cNeg1 sDiag) hs2.valid
    (by simp [ArithGate.valid, hc2, hsDiag₂])
  set gs₃ := (emitGate gs₂ (.mul cNeg1 sDiag)).1
  set negDiag := (emitGate gs₂ (.mul cNeg1 sDiag)).2
  have h3eq : gs₃ = gs₂ ++ [.mul cNeg1 sDiag] := hs3.eq_snoc
  have h3len : gs₃.length = gs₂.length + 1 := hs3.len_eq
  have hneg3 : negDiag < gs₃.length := hs3.out_lt
  have hs4 := emitGate_spec gs₃ (.var (flatMatIdx i j)) hs3.valid rfl
  set gs₄ := (emitGate gs₃ (.var (flatMatIdx i j))).1
  set aij := (emitGate gs₃ (.var (flatMatIdx i j))).2
  have h4eq : gs₄ = gs₃ ++ [.var (flatMatIdx i j)] := hs4.eq_snoc
  have h4len : gs₄.length = gs₃.length + 1 := hs4.len_eq
  have ha4 : aij < gs₄.length := hs4.out_lt
  have hneg₄ : negDiag < gs₄.length := by rw [h4len]; omega
  have hs5 := emitGate_spec gs₄ (.mul negDiag aij) hs4.valid
    (by simp [ArithGate.valid, hneg₄, ha4])
  set gs₅ := (emitGate gs₄ (.mul negDiag aij)).1
  set term1 := (emitGate gs₄ (.mul negDiag aij)).2
  have h5eq : gs₅ = gs₄ ++ [.mul negDiag aij] := hs5.eq_snoc
  have h5len : gs₅.length = gs₄.length + 1 := hs5.len_eq
  have hdeg_neg : (ArithDAG.degWires gs₃).getD negDiag 0 ≤ dF := by
    have h3o : (ArithDAG.degWires gs₃).getD negDiag 0 =
        (ArithGate.mul (F := F) (n := m * m) cNeg1 sDiag).degStep (ArithDAG.degWires gs₂) :=
      hs3.deg_out
    have h2o : (ArithDAG.degWires gs₂).getD cNeg1 0 =
        (ArithGate.const (F := F) (n := m * m) (-1)).degStep (ArithDAG.degWires gs₁) :=
      hs2.deg_out
    have h2s : (ArithDAG.degWires gs₂).getD sDiag 0 = (ArithDAG.degWires gs₁).getD sDiag 0 :=
      hs2.deg_old sDiag hout₁
    rw [h3o]
    simp only [ArithGate.degStep, h2o, zero_add, h2s]
    exact hdeg₁
  have hdeg_t1 : (ArithDAG.degWires gs₅).getD term1 0 ≤ dF + 1 := by
    have h5o : (ArithDAG.degWires gs₅).getD term1 0 =
        (ArithGate.mul (F := F) (n := m * m) negDiag aij).degStep (ArithDAG.degWires gs₄) :=
      hs5.deg_out
    have h4o : (ArithDAG.degWires gs₄).getD aij 0 =
        (ArithGate.var (F := F) (n := m * m) (flatMatIdx i j)).degStep (ArithDAG.degWires gs₃) :=
      hs4.deg_out
    have h4n : (ArithDAG.degWires gs₄).getD negDiag 0 = (ArithDAG.degWires gs₃).getD negDiag 0 :=
      hs4.deg_old negDiag hneg3
    rw [h5o]
    simp only [ArithGate.degStep, h4n, h4o]
    exact Nat.add_le_add_right hdeg_neg 1
  have hrow₅ : ∀ r ∈ rs, fWires i r < gs₅.length ∧ (ArithDAG.degWires gs₅).getD (fWires i r) 0 ≤ dF := by
    intro r _
    have h0 := hf i r
    have hlt1 : fWires i r < gs₁.length := by rw [heq₁, List.length_append]; omega
    obtain ⟨dext₁, hdext₁⟩ := ArithDAG.degWires_append gs ext₁
    have hd5 : (ArithDAG.degWires gs₅).getD (fWires i r) 0 = (ArithDAG.degWires gs₄).getD (fWires i r) 0 :=
      hs5.deg_old _ (by rw [h4len, h3len, h2len]; omega)
    have hd4 : (ArithDAG.degWires gs₄).getD (fWires i r) 0 = (ArithDAG.degWires gs₃).getD (fWires i r) 0 :=
      hs4.deg_old _ (by rw [h3len, h2len]; omega)
    have hd3 : (ArithDAG.degWires gs₃).getD (fWires i r) 0 = (ArithDAG.degWires gs₂).getD (fWires i r) 0 :=
      hs3.deg_old _ (by rw [h2len]; omega)
    have hd2 : (ArithDAG.degWires gs₂).getD (fWires i r) 0 = (ArithDAG.degWires gs₁).getD (fWires i r) 0 :=
      hs2.deg_old _ hlt1
    refine ⟨by rw [h5len, h4len, h3len, h2len]; omega, ?_⟩
    rw [hd5, hd4, hd3, hd2, heq₁, hdext₁, ArithDAG.getD_append_left _ _ 0 (by simpa using h0.1)]
    exact h0.2
  obtain ⟨ext₆, heq₆, hlen₆, hout₆, hval₆, hdeg₆, hev₆⟩ :=
    emitDotTail_spec j (fWires i) dF rs gs₅ term1 hs5.valid hs5.out_lt hdeg_t1 hrow₅
  refine ⟨ext₁ ++ [.const (-1), .mul cNeg1 sDiag, .var (flatMatIdx i j), .mul negDiag aij] ++ ext₆, ?_⟩
  dsimp only [emitBirdEntry]
  refine ⟨?_, ?_, hout₆, hval₆, hdeg₆, ?_⟩
  · rw [heq₆, h5eq, h4eq, h3eq, h2eq, heq₁]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · simp only [List.length_append, List.length_cons, List.length_nil, hlen₁, hlen₆, List.length_map]
    omega
  · intro R _ φ A
    let F_mat : Matrix (Fin m) (Fin m) R :=
      Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs).getD (fWires r c) 0
    rw [hev₆ φ A]
    obtain ⟨vext₁, hvext₁⟩ := ArithDAG.evalWires_append φ (flatMat A) gs ext₁
    have ht1_ev : (ArithDAG.evalWires φ (flatMat A) gs₅).getD term1 0 =
        (-∑ r ∈ Finset.Ioi i, F_mat r r) * A i j := by
      have h5o : (ArithDAG.evalWires φ (flatMat A) gs₅).getD term1 0 =
          (ArithGate.mul (F := F) (n := m * m) negDiag aij).evalStep φ (flatMat A)
            (ArithDAG.evalWires φ (flatMat A) gs₄) := hs5.eval_out φ (flatMat A)
      have h4o : (ArithDAG.evalWires φ (flatMat A) gs₄).getD aij 0 =
          (ArithGate.var (F := F) (n := m * m) (flatMatIdx i j)).evalStep φ (flatMat A)
            (ArithDAG.evalWires φ (flatMat A) gs₃) := hs4.eval_out φ (flatMat A)
      have h3o : (ArithDAG.evalWires φ (flatMat A) gs₃).getD negDiag 0 =
          (ArithGate.mul (F := F) (n := m * m) cNeg1 sDiag).evalStep φ (flatMat A)
            (ArithDAG.evalWires φ (flatMat A) gs₂) := hs3.eval_out φ (flatMat A)
      have h2o : (ArithDAG.evalWires φ (flatMat A) gs₂).getD cNeg1 0 =
          (ArithGate.const (F := F) (n := m * m) (-1)).evalStep φ (flatMat A)
            (ArithDAG.evalWires φ (flatMat A) gs₁) := hs2.eval_out φ (flatMat A)
      have h4n : (ArithDAG.evalWires φ (flatMat A) gs₄).getD negDiag 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₃).getD negDiag 0 :=
        hs4.eval_old φ (flatMat A) negDiag hneg3
      have h2s : (ArithDAG.evalWires φ (flatMat A) gs₂).getD sDiag 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₁).getD sDiag 0 :=
        hs2.eval_old φ (flatMat A) sDiag hout₁
      rw [h5o]
      simp only [ArithGate.evalStep, h4n, h4o, h3o, h2o, h2s, hev₁ φ (flatMat A),
        flatMat_flatMatIdx, map_neg, map_one, neg_one_mul]
      have hmap_diag : ((rs.map fun r => fWires r r).map fun w =>
          (ArithDAG.evalWires φ (flatMat A) gs).getD w 0) = rs.map (fun r => F_mat r r) := by
        simp [List.map_map, F_mat]
      rw [hmap_diag, strictUpperFin_sum_eq]
    have hmap_row : (rs.map fun r => (ArithDAG.evalWires φ (flatMat A) gs₅).getD (fWires i r) 0 * A r j) =
        (rs.map fun r => F_mat i r * A r j) := by
      refine List.map_congr_left fun r _ => ?_
      have h0 := hf i r
      have hlt1 : fWires i r < gs₁.length := by rw [heq₁, List.length_append]; omega
      have he5 : (ArithDAG.evalWires φ (flatMat A) gs₅).getD (fWires i r) 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₄).getD (fWires i r) 0 :=
        hs5.eval_old φ (flatMat A) _ (by rw [h4len, h3len, h2len]; omega)
      have he4 : (ArithDAG.evalWires φ (flatMat A) gs₄).getD (fWires i r) 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₃).getD (fWires i r) 0 :=
        hs4.eval_old φ (flatMat A) _ (by rw [h3len, h2len]; omega)
      have he3 : (ArithDAG.evalWires φ (flatMat A) gs₃).getD (fWires i r) 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₂).getD (fWires i r) 0 :=
        hs3.eval_old φ (flatMat A) _ (by rw [h2len]; omega)
      have he2 : (ArithDAG.evalWires φ (flatMat A) gs₂).getD (fWires i r) 0 =
          (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fWires i r) 0 :=
        hs2.eval_old φ (flatMat A) _ hlt1
      rw [he5, he4, he3, he2, heq₁, hvext₁, ArithDAG.getD_append_left _ _ 0 (by simpa using h0.1)]
      rfl
    rw [ht1_ev, hmap_row, strictUpperFin_sum_eq, BirdDet.Spec.stepEntry_eq, Matrix.of_apply]

private def allFinPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)

private theorem allFinPairs_length (m : Nat) : (allFinPairs m).length = m * m := by
  have hconst : ∀ i : Fin m, ((List.finRange m).map fun j => (i, j)).length = m :=
    fun _ => by simp
  simp [allFinPairs, List.length_flatMap, hconst]

private theorem mem_allFinPairs {m : Nat} (p : Fin m × Fin m) : p ∈ allFinPairs m :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
    List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, Prod.eta p⟩⟩

private theorem allFinPairs_nodup (m : Nat) : (allFinPairs m).Nodup := by
  unfold allFinPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange m).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange m).pairwise_of_forall_ne fun a _ b _ hab => ?_
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
  obtain ⟨_, _, hpair⟩ := List.mem_map.mp hx₂
  exact hab (Prod.mk.inj hpair).1.symm

private def emitMatrixEntries {F : Type} {n m : Nat}
    (emitOne : List (ArithGate F n) → Fin m → Fin m → List (ArithGate F n) × Nat)
    (gs : List (ArithGate F n)) :
    List (Fin m × Fin m) → List (ArithGate F n) × (Fin m → Fin m → Nat)
  | [] => (gs, fun _ _ => 0)
  | (i, j) :: ps =>
      let (gs₁, w) := emitOne gs i j
      let (gs₂, rest) := emitMatrixEntries emitOne gs₁ ps
      (gs₂, fun r c => if r = i ∧ c = j then w else rest r c)

private theorem emitMatrixEntries_spec {F : Type} [CommRing F] {n m : Nat}
    (emitOne : List (ArithGate F n) → Fin m → Fin m → List (ArithGate F n) × Nat)
    (costBound degBound : Nat)
    (valFn : ∀ {R : Type} [CommRing R], (F →+* R) → (Fin n → R) → Fin m → Fin m → R)
    (gs₀ : List (ArithGate F n))
    (hOne : ∀ (gs : List (ArithGate F n)) (ext₀ : List (ArithGate F n)),
      gs = gs₀ ++ ext₀ →
      ArithDAG.gatesValidFrom 0 gs = true →
      ∀ (i j : Fin m),
        ∃ ext : List (ArithGate F n),
          (emitOne gs i j).1 = gs ++ ext ∧
          ext.length ≤ costBound ∧
          (emitOne gs i j).2 < (emitOne gs i j).1.length ∧
          ArithDAG.gatesValidFrom 0 (emitOne gs i j).1 = true ∧
          (ArithDAG.degWires (emitOne gs i j).1).getD (emitOne gs i j).2 0 ≤ degBound ∧
          ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
            (ArithDAG.evalWires φ x (emitOne gs i j).1).getD (emitOne gs i j).2 0 = valFn φ x i j)
    (ps : List (Fin m × Fin m)) (hps : ps.Nodup) :
    ∀ (gs : List (ArithGate F n)) (ext₀ : List (ArithGate F n)),
      gs = gs₀ ++ ext₀ →
      ArithDAG.gatesValidFrom 0 gs = true →
      ∃ ext : List (ArithGate F n),
        (emitMatrixEntries emitOne gs ps).1 = gs ++ ext ∧
        ext.length ≤ ps.length * costBound ∧
        ArithDAG.gatesValidFrom 0 (emitMatrixEntries emitOne gs ps).1 = true ∧
        (∀ p ∈ ps,
          (emitMatrixEntries emitOne gs ps).2 p.1 p.2 < (emitMatrixEntries emitOne gs ps).1.length ∧
          (ArithDAG.degWires (emitMatrixEntries emitOne gs ps).1).getD
            ((emitMatrixEntries emitOne gs ps).2 p.1 p.2) 0 ≤ degBound) ∧
        (∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R) (p : Fin m × Fin m),
          p ∈ ps →
          (ArithDAG.evalWires φ x (emitMatrixEntries emitOne gs ps).1).getD
            ((emitMatrixEntries emitOne gs ps).2 p.1 p.2) 0 = valFn φ x p.1 p.2) := by
  induction ps with
  | nil =>
      intro gs _ _ hval
      refine ⟨[], by simp [emitMatrixEntries], by simp, hval, ?_, ?_⟩
      · intro p hp; cases hp
      · intro R _ φ x p hp; cases hp
  | cons p ps ih =>
      rcases p with ⟨i, j⟩
      obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hps
      intro gs ext₀ hgs₀ hval
      obtain ⟨ext₁, heq₁, hlen₁, hout₁, hval₁, hdeg₁, hev₁⟩ := hOne gs ext₀ hgs₀ hval i j
      set gs₁ := (emitOne gs i j).1
      set w := (emitOne gs i j).2
      have h1eq : gs₁ = gs ++ ext₁ := heq₁
      have hgs₁_0 : gs₁ = gs₀ ++ (ext₀ ++ ext₁) := by rw [h1eq, hgs₀, List.append_assoc]
      obtain ⟨ext₂, heq₂, hlen₂, hval₂, hdeg₂, hev₂⟩ := ih hps_nd gs₁ (ext₀ ++ ext₁) hgs₁_0 hval₁
      set gs₂ := (emitMatrixEntries emitOne gs₁ ps).1
      set rest := (emitMatrixEntries emitOne gs₁ ps).2
      have h2eq : gs₂ = gs₁ ++ ext₂ := heq₂
      refine ⟨ext₁ ++ ext₂, ?_⟩
      dsimp only [emitMatrixEntries]
      refine ⟨?_, ?_, hval₂, ?_, ?_⟩
      · change gs₂ = gs ++ (ext₁ ++ ext₂)
        rw [h2eq, h1eq, List.append_assoc]
      · simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · change (if (i = i ∧ j = j) then w else rest i j) < gs₂.length ∧
              (ArithDAG.degWires gs₂).getD (if (i = i ∧ j = j) then w else rest i j) 0 ≤ degBound
          simp only [and_self, ↓reduceIte]
          obtain ⟨dext₂, hdext₂⟩ := ArithDAG.degWires_append gs₁ ext₂
          refine ⟨by rw [h2eq, List.length_append]; omega, ?_⟩
          rw [h2eq, hdext₂, ArithDAG.getD_append_left _ _ 0 (by simpa using hout₁)]
          exact hdeg₁
        · have hne : ¬(q.1 = i ∧ q.2 = j) := fun ⟨h1, h2⟩ =>
            hp_not (by rw [← Prod.eta q, h1, h2] at hmem; exact hmem)
          change (if (q.1 = i ∧ q.2 = j) then w else rest q.1 q.2) < gs₂.length ∧
              (ArithDAG.degWires gs₂).getD (if (q.1 = i ∧ q.2 = j) then w else rest q.1 q.2) 0 ≤ degBound
          simp only [hne, ↓reduceIte]
          exact hdeg₂ q hmem
      · intro R _ φ x q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · change (ArithDAG.evalWires φ x gs₂).getD (if (i = i ∧ j = j) then w else rest i j) 0 =
              valFn φ x i j
          simp only [and_self, ↓reduceIte]
          obtain ⟨vext₂, hvext₂⟩ := ArithDAG.evalWires_append φ x gs₁ ext₂
          rw [h2eq, hvext₂, ArithDAG.getD_append_left _ _ 0 (by simpa using hout₁)]
          exact hev₁ φ x
        · have hne : ¬(q.1 = i ∧ q.2 = j) := fun ⟨h1, h2⟩ =>
            hp_not (by rw [← Prod.eta q, h1, h2] at hmem; exact hmem)
          change (ArithDAG.evalWires φ x gs₂).getD (if (q.1 = i ∧ q.2 = j) then w else rest q.1 q.2) 0 =
              valFn φ x q.1 q.2
          simp only [hne, ↓reduceIte]
          exact hev₂ φ x q hmem

private def emitBirdStepMatrix {F : Type} [CommRing F] {m : Nat}
    (gs : List (ArithGate F (m * m))) (fWires : Fin m → Fin m → Nat) :
    List (ArithGate F (m * m)) × (Fin m → Fin m → Nat) :=
  emitMatrixEntries (emitBirdEntry fWires) gs (allFinPairs m)

private def emitBirdSteps {F : Type} [CommRing F] {m : Nat} :
    Nat → List (ArithGate F (m * m)) → (Fin m → Fin m → Nat) →
    List (ArithGate F (m * m)) × (Fin m → Fin m → Nat)
  | 0, gs, fW => (gs, fW)
  | t + 1, gs, fW =>
      let (gs₁, fW₁) := emitBirdStepMatrix gs fW
      emitBirdSteps t gs₁ fW₁

/-- Constructive division-free `ArithDAG F (m * m)` implementing Bird's `O(m^4)` determinant
algorithm over any commutative ring `F`. -/
def birdDetDAG (F : Type) [CommRing F] (m : Nat) : ArithDAG F (m * m) :=
  match m with
  | 0 => ⟨[.const 1], 0⟩
  | k + 1 =>
      let (gs₀, fW₀) :=
        emitMatrixEntries (fun gs i j => emitGate gs (.var (flatMatIdx i j))) [] (allFinPairs (k + 1))
      let (gsK, fWK) := emitBirdSteps k gs₀ fW₀
      let (gsSign, signW) := emitGate gsK (.const ((-1 : F) ^ k))
      let (gsOut, outW) := emitGate gsSign (.mul signW (fWK 0 0))
      ⟨gsOut, outW⟩

private theorem emitBirdSteps_spec {F : Type} [CommRing F] {m : Nat} (t : Nat) :
    ∀ (gs : List (ArithGate F (m * m))) (fW : Fin m → Fin m → Nat) (d₀ : Nat),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ i j : Fin m, fW i j < gs.length ∧ (ArithDAG.degWires gs).getD (fW i j) 0 ≤ d₀) →
      ∃ ext : List (ArithGate F (m * m)),
        (emitBirdSteps t gs fW).1 = gs ++ ext ∧
        ext.length ≤ t * (m * m * (4 * m + 5)) ∧
        ArithDAG.gatesValidFrom 0 (emitBirdSteps t gs fW).1 = true ∧
        (∀ i j : Fin m,
          (emitBirdSteps t gs fW).2 i j < (emitBirdSteps t gs fW).1.length ∧
          (ArithDAG.degWires (emitBirdSteps t gs fW).1).getD ((emitBirdSteps t gs fW).2 i j) 0 ≤ d₀ + t) ∧
        ∀ {R : Type} [CommRing R] (φ : F →+* R) (A : Matrix (Fin m) (Fin m) R),
          let F₀ : Matrix (Fin m) (Fin m) R :=
            Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs).getD (fW r c) 0
          ∀ i j : Fin m,
            (ArithDAG.evalWires φ (flatMat A) (emitBirdSteps t gs fW).1).getD
                ((emitBirdSteps t gs fW).2 i j) 0 =
              ((BirdDet.Spec.stepEntry A)^[t] F₀) i j := by
  induction t with
  | zero =>
      intro gs fW d₀ hval hf
      refine ⟨[], by simp [emitBirdSteps], by simp, hval, ?_, ?_⟩
      · simpa [emitBirdSteps] using hf
      · intro R _ φ A _ i j
        simp only [emitBirdSteps, Function.iterate_zero, id_eq]
        rfl
  | succ t ih =>
      intro gs fW d₀ hval hf
      have hOne : ∀ (gs_cur : List (ArithGate F (m * m))) (ext₀ : List (ArithGate F (m * m))),
          gs_cur = gs ++ ext₀ →
          ArithDAG.gatesValidFrom 0 gs_cur = true →
          ∀ (i j : Fin m),
            ∃ ext : List (ArithGate F (m * m)),
              (emitBirdEntry fW gs_cur i j).1 = gs_cur ++ ext ∧
              ext.length ≤ 4 * m + 5 ∧
              (emitBirdEntry fW gs_cur i j).2 < (emitBirdEntry fW gs_cur i j).1.length ∧
              ArithDAG.gatesValidFrom 0 (emitBirdEntry fW gs_cur i j).1 = true ∧
              (ArithDAG.degWires (emitBirdEntry fW gs_cur i j).1).getD
                (emitBirdEntry fW gs_cur i j).2 0 ≤ d₀ + 1 ∧
              ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin (m * m) → R),
                (ArithDAG.evalWires φ x (emitBirdEntry fW gs_cur i j).1).getD
                    (emitBirdEntry fW gs_cur i j).2 0 =
                  BirdDet.Spec.stepEntry (Matrix.of fun r c => x (flatMatIdx r c))
                    (Matrix.of fun r c => (ArithDAG.evalWires φ x gs).getD (fW r c) 0) i j := by
        intro gs_cur ext₀ hcur hval_cur i j
        have hf_cur : ∀ r c : Fin m,
            fW r c < gs_cur.length ∧ (ArithDAG.degWires gs_cur).getD (fW r c) 0 ≤ d₀ := by
          intro r c
          obtain ⟨dext₀, hdext₀⟩ := ArithDAG.degWires_append gs ext₀
          refine ⟨by rw [hcur, List.length_append]; exact Nat.lt_of_lt_of_le (hf r c).1 (Nat.le_add_right _ _), ?_⟩
          rw [hcur, hdext₀, ArithDAG.getD_append_left _ _ 0 (by simpa using (hf r c).1)]
          exact (hf r c).2
        obtain ⟨ext_e, heq_e, hlen_e, hout_e, hval_e, hdeg_e, hev_e⟩ :=
          emitBirdEntry_spec fW d₀ i j gs_cur hval_cur hf_cur
        refine ⟨ext_e, heq_e, hlen_e, hout_e, hval_e, hdeg_e, ?_⟩
        intro R _ φ x
        let A_x : Matrix (Fin m) (Fin m) R := Matrix.of fun r c => x (flatMatIdx r c)
        have hx_eq : flatMat A_x = x := by
          funext idx
          cases m with
          | zero => exact Fin.elim0 idx
          | succ k =>
              have hm : 0 < k + 1 := Nat.succ_pos k
              let row : Fin (k + 1) := ⟨idx.val / (k + 1), Nat.div_lt_of_lt_mul idx.isLt⟩
              let col : Fin (k + 1) := ⟨idx.val % (k + 1), Nat.mod_lt _ hm⟩
              have hidx : flatMatIdx row col = idx := by
                apply Fin.ext
                dsimp only [flatMatIdx, row, col]
                have h1 := Nat.div_add_mod idx.val (k + 1)
                rw [Nat.mul_comm (k + 1)] at h1
                exact h1
              change A_x row col = x idx
              dsimp only [A_x, Matrix.of_apply]
              rw [hidx]
        have hev_ax := hev_e φ A_x
        rw [hx_eq] at hev_ax
        obtain ⟨vext₀, hvext₀⟩ := ArithDAG.evalWires_append φ x gs ext₀
        have hF_eq : (Matrix.of fun r c => (ArithDAG.evalWires φ x gs_cur).getD (fW r c) 0) =
            (Matrix.of fun r c => (ArithDAG.evalWires φ x gs).getD (fW r c) 0) := by
          ext r c
          simp only [Matrix.of_apply]
          rw [hcur, hvext₀, ArithDAG.getD_append_left _ _ 0 (by simpa using (hf r c).1)]
        have hev_ax' : (ArithDAG.evalWires φ x (emitBirdEntry fW gs_cur i j).1).getD
            (emitBirdEntry fW gs_cur i j).2 0 =
            BirdDet.Spec.stepEntry A_x
              (Matrix.of fun r c => (ArithDAG.evalWires φ x gs_cur).getD (fW r c) 0) i j := hev_ax
        rw [hev_ax', hF_eq]
      obtain ⟨ext₁, heq₁, hlen₁, hval₁, hdeg₁, hev₁⟩ :=
        emitMatrixEntries_spec (emitBirdEntry fW) (4 * m + 5) (d₀ + 1)
          (fun φ x i j => BirdDet.Spec.stepEntry (Matrix.of fun r c => x (flatMatIdx r c))
            (Matrix.of fun r c => (ArithDAG.evalWires φ x gs).getD (fW r c) 0) i j)
          gs hOne (allFinPairs m) (allFinPairs_nodup m) gs [] (by simp) hval
      rw [allFinPairs_length] at hlen₁
      set gs₁ := (emitBirdStepMatrix gs fW).1
      set fW₁ := (emitBirdStepMatrix gs fW).2
      have h1eq : gs₁ = gs ++ ext₁ := heq₁
      have hf₁ : ∀ i j : Fin m, fW₁ i j < gs₁.length ∧ (ArithDAG.degWires gs₁).getD (fW₁ i j) 0 ≤ d₀ + 1 :=
        fun i j => hdeg₁ (i, j) (mem_allFinPairs (i, j))
      obtain ⟨ext₂, heq₂, hlen₂, hval₂, hdeg₂, hev₂⟩ := ih gs₁ fW₁ (d₀ + 1) hval₁ hf₁
      have h2eq : (emitBirdSteps t gs₁ fW₁).1 = gs₁ ++ ext₂ := heq₂
      refine ⟨ext₁ ++ ext₂, ?_⟩
      dsimp only [emitBirdSteps]
      refine ⟨?_, ?_, hval₂, ?_, ?_⟩
      · change (emitBirdSteps t gs₁ fW₁).1 = gs ++ (ext₁ ++ ext₂)
        rw [h2eq, h1eq, List.append_assoc]
      · have hsucc : (t + 1) * (m * m * (4 * m + 5)) = m * m * (4 * m + 5) + t * (m * m * (4 * m + 5)) := by
          ring
        rw [List.length_append, hsucc]
        exact Nat.add_le_add hlen₁ hlen₂
      · intro i j
        have hd1 : (emitBirdSteps t (emitBirdStepMatrix gs fW).1 (emitBirdStepMatrix gs fW).2).2 i j <
            (emitBirdSteps t (emitBirdStepMatrix gs fW).1 (emitBirdStepMatrix gs fW).2).1.length :=
          (hdeg₂ i j).1
        have hd2 : (ArithDAG.degWires
            (emitBirdSteps t (emitBirdStepMatrix gs fW).1 (emitBirdStepMatrix gs fW).2).1).getD
            ((emitBirdSteps t (emitBirdStepMatrix gs fW).1 (emitBirdStepMatrix gs fW).2).2 i j) 0 ≤
            d₀ + 1 + t :=
          (hdeg₂ i j).2
        exact ⟨hd1, by omega⟩
      · intro R _ φ A i j
        have hstep := hev₂ φ A i j
        change (ArithDAG.evalWires φ (flatMat A) (emitBirdSteps t gs₁ fW₁).1).getD
            ((emitBirdSteps t gs₁ fW₁).2 i j) 0 = _ at hstep
        rw [hstep]
        have hF₁_eq : (Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fW₁ r c) 0) =
            BirdDet.Spec.stepEntry A (Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs).getD (fW r c) 0) := by
          ext r c
          simp only [Matrix.of_apply]
          have he := hev₁ φ (flatMat A) (r, c) (mem_allFinPairs (r, c))
          change (ArithDAG.evalWires φ (flatMat A) gs₁).getD (fW₁ r c) 0 = _ at he
          have hA : (Matrix.of fun i' j' => flatMat A (flatMatIdx i' j')) = A := by
            ext i' j'; simp
          rw [hA] at he
          exact he
        rw [hF₁_eq, Function.iterate_succ_apply]

private theorem bird_sumFrom_eq_sum_Ico {R : Type} [CommRing R] {n lo : Nat} (f : Nat → R) :
    BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih => rw [BirdDet.sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo => rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

private theorem bird_sumFrom_fin_tail {R : Type} [CommRing R] {n : Nat} (i : Fin n) (f : Nat → R) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  classical
  rw [bird_sumFrom_eq_sum_Ico]
  calc
    ∑ k ∈ Finset.Ico (i.val + 1) n, f k
      = ∑ k ∈ (Finset.range n).filter (fun k => i.val < k), f k := by
          congr 1; ext k; simp [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ k ∈ Finset.Ioi i, f k.val := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

private theorem bird_iterate_stepEntry_eq {R : Type} [CommRing R] {n : Nat}
    (arr : Array R) (hA : arr.size = n * n) (t : Nat) (i j : Fin n) :
    ((BirdDet.stepEntry n arr)^[t] (BirdDet.get n arr)) i.val j.val =
      (BirdDet.Spec.stepEntry (Matrix.ofArray arr hA))^[t] (Matrix.ofArray arr hA) i j := by
  have hget : ∀ (r c : Fin n), BirdDet.get n arr r.val c.val = Matrix.ofArray arr hA r c := by
    intro r c
    have hlt : n * r.val + c.val < arr.size := by
      have hr : r.val + 1 ≤ n := r.isLt
      have hc : c.val < n := c.isLt
      rw [hA]
      calc
        n * r.val + c.val < n * r.val + n := Nat.add_lt_add_left hc _
        _ = n * (r.val + 1) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n hr
    rw [BirdDet.get_eq, Matrix.ofArray_apply, Array.getD]
    simp [hlt]
  induction t generalizing i j with
  | zero => simp [hget]
  | succ t ih =>
      simp only [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
        bird_sumFrom_fin_tail, Matrix.of_apply]
      simp_rw [ih, hget]

private theorem bird_det_eq_spec {R : Type} [CommRing R] {k : Nat}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.det = (-1 : R) ^ k * (BirdDet.Spec.stepEntry A)^[k] A 0 0 := by
  let arr : Array R := Array.ofFn fun idx : Fin ((k + 1) * (k + 1)) => A idx.divNat idx.modNat
  have hA : arr.size = (k + 1) * (k + 1) := Array.size_ofFn
  have hmat : Matrix.ofArray arr hA = A := Matrix.ofArray_ofFn A
  have hdet := BirdDet.det_eq_birdDet arr hA
  rw [hmat, BirdDet.birdDet_succ] at hdet
  have h00 := bird_iterate_stepEntry_eq arr hA k (0 : Fin (k + 1)) (0 : Fin (k + 1))
  simp only [Fin.val_zero, hmat] at h00
  rw [hdet, h00]

/-- Complete specification of `birdDetDAG F m`: well-formedness, polynomial gate size
`≤ 4 * m ^ 4 + 5 * m ^ 3 + m ^ 2 + 2`, formal syntactic degree `≤ m`, and exact
agreement with `Matrix.det` over every commutative `F`-algebra / ring homomorphism. -/
theorem birdDetDAG_spec (F : Type) [CommRing F] (m : Nat) :
    (birdDetDAG F m).WellFormed ∧
    (birdDetDAG F m).size ≤ 4 * m ^ 4 + 5 * m ^ 3 + m ^ 2 + 2 ∧
    (birdDetDAG F m).degree ≤ m ∧
    ∀ {R : Type} [CommRing R] (φ : F →+* R) (A : Matrix (Fin m) (Fin m) R),
      (birdDetDAG F m).evalRing φ (flatMat A) = A.det := by
  cases m with
  | zero =>
      refine ⟨⟨by simp [birdDetDAG, ArithDAG.gatesValidFrom, ArithGate.valid], by simp [birdDetDAG]⟩,
        by simp [birdDetDAG, ArithDAG.size],
        by simp [birdDetDAG, ArithDAG.degree, ArithDAG.degWires, ArithGate.degStep], ?_⟩
      intro R _ φ A
      simp [birdDetDAG, ArithDAG.evalRing, ArithDAG.evalWires, ArithGate.evalStep]
  | succ k =>
      let m := k + 1
      have hOne₀ : ∀ (gs : List (ArithGate F (m * m))) (ext₀ : List (ArithGate F (m * m))),
          gs = [] ++ ext₀ →
          ArithDAG.gatesValidFrom 0 gs = true →
          ∀ (i j : Fin m),
            ∃ ext : List (ArithGate F (m * m)),
              (emitGate gs (.var (flatMatIdx i j))).1 = gs ++ ext ∧
              ext.length ≤ 1 ∧
              (emitGate gs (.var (flatMatIdx i j))).2 < (emitGate gs (.var (flatMatIdx i j))).1.length ∧
              ArithDAG.gatesValidFrom 0 (emitGate gs (.var (flatMatIdx i j))).1 = true ∧
              (ArithDAG.degWires (emitGate gs (.var (flatMatIdx i j))).1).getD
                (emitGate gs (.var (flatMatIdx i j))).2 0 ≤ 1 ∧
              ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin (m * m) → R),
                (ArithDAG.evalWires φ x (emitGate gs (.var (flatMatIdx i j))).1).getD
                  (emitGate gs (.var (flatMatIdx i j))).2 0 = x (flatMatIdx i j) := by
        intro gs _ _ hval i j
        have hs := emitGate_spec gs (.var (flatMatIdx i j)) hval rfl
        refine ⟨[.var (flatMatIdx i j)], hs.eq_snoc, Nat.le_refl 1, hs.out_lt, hs.valid, ?_, ?_⟩
        · rw [hs.deg_out]; simp [ArithGate.degStep]
        · intro R _ φ x
          rw [hs.eval_out φ x]; simp [ArithGate.evalStep]
      obtain ⟨ext₀, heq₀, hlen₀, hval₀, hdeg₀, hev₀⟩ :=
        emitMatrixEntries_spec (fun gs i j => emitGate gs (.var (flatMatIdx i j))) 1 1
          (fun _ x i j => x (flatMatIdx i j)) [] hOne₀ (allFinPairs m) (allFinPairs_nodup m)
          [] [] rfl rfl
      rw [allFinPairs_length, Nat.mul_one] at hlen₀
      set gs₀ := (emitMatrixEntries (fun gs i j => emitGate gs (.var (flatMatIdx i j))) [] (allFinPairs m)).1
      set fW₀ := (emitMatrixEntries (fun gs i j => emitGate gs (.var (flatMatIdx i j))) [] (allFinPairs m)).2
      have hf₀ : ∀ i j : Fin m, fW₀ i j < gs₀.length ∧ (ArithDAG.degWires gs₀).getD (fW₀ i j) 0 ≤ 1 :=
        fun i j => hdeg₀ (i, j) (mem_allFinPairs (i, j))
      obtain ⟨extK, heqK, hlenK, hvalK, hdegK, hevK⟩ :=
        emitBirdSteps_spec k gs₀ fW₀ 1 hval₀ hf₀
      set gsK := (emitBirdSteps k gs₀ fW₀).1
      set fWK := (emitBirdSteps k gs₀ fW₀).2
      have hsSign := emitGate_spec gsK (.const ((-1 : F) ^ k)) hvalK rfl
      set gsSign := (emitGate gsK (.const ((-1 : F) ^ k))).1
      set signW := (emitGate gsK (.const ((-1 : F) ^ k))).2
      have hSignLen : gsSign.length = gsK.length + 1 := hsSign.len_eq
      have hsign_lt : signW < gsSign.length := hsSign.out_lt
      have hf00_sign : fWK 0 0 < gsSign.length := by
        rw [hSignLen]; exact Nat.lt_of_lt_of_le (hdegK 0 0).1 (Nat.le_add_right _ _)
      have hsOut := emitGate_spec gsSign (.mul signW (fWK 0 0)) hsSign.valid
        (by simp [ArithGate.valid, hsign_lt, hf00_sign])
      set gsOut := (emitGate gsSign (.mul signW (fWK 0 0))).1
      set outW := (emitGate gsSign (.mul signW (fWK 0 0))).2
      have hOutLen : gsOut.length = gsSign.length + 1 := hsOut.len_eq
      refine ⟨⟨hsOut.valid, hsOut.out_lt⟩, ?_, ?_, ?_⟩
      · change gsOut.length ≤ 4 * m ^ 4 + 5 * m ^ 3 + m ^ 2 + 2
        have hlen_tot : gsOut.length = ext₀.length + extK.length + 2 := by
          rw [hOutLen, hSignLen, heqK, heq₀]
          simp
        have hkm : k ≤ m := Nat.le_succ k
        have hmul_le : k * (m * m * (4 * m + 5)) ≤ m * (m * m * (4 * m + 5)) :=
          Nat.mul_le_mul_right _ hkm
        have hpoly : m * m + m * (m * m * (4 * m + 5)) + 2 = 4 * m ^ 4 + 5 * m ^ 3 + m ^ 2 + 2 := by
          ring
        omega
      · change (ArithDAG.degWires gsOut).getD outW 0 ≤ k + 1
        have hOutD : (ArithDAG.degWires gsOut).getD outW 0 =
            (ArithGate.mul (F := F) (n := m * m) signW (fWK 0 0)).degStep (ArithDAG.degWires gsSign) :=
          hsOut.deg_out
        have hSignD : (ArithDAG.degWires gsSign).getD signW 0 =
            (ArithGate.const (F := F) (n := m * m) ((-1 : F) ^ k)).degStep (ArithDAG.degWires gsK) :=
          hsSign.deg_out
        have hSignF : (ArithDAG.degWires gsSign).getD (fWK 0 0) 0 = (ArithDAG.degWires gsK).getD (fWK 0 0) 0 :=
          hsSign.deg_old (fWK 0 0) (hdegK 0 0).1
        rw [hOutD]
        simp only [ArithGate.degStep, hSignD, zero_add, hSignF]
        have hd00 := (hdegK 0 0).2
        omega
      · intro R _ φ A
        change (ArithDAG.evalWires φ (flatMat A) gsOut).getD outW 0 = A.det
        have hOutE : (ArithDAG.evalWires φ (flatMat A) gsOut).getD outW 0 =
            (ArithGate.mul (F := F) (n := m * m) signW (fWK 0 0)).evalStep φ (flatMat A)
              (ArithDAG.evalWires φ (flatMat A) gsSign) := hsOut.eval_out φ (flatMat A)
        have hSignE : (ArithDAG.evalWires φ (flatMat A) gsSign).getD signW 0 =
            (ArithGate.const (F := F) (n := m * m) ((-1 : F) ^ k)).evalStep φ (flatMat A)
              (ArithDAG.evalWires φ (flatMat A) gsK) := hsSign.eval_out φ (flatMat A)
        have hSignF : (ArithDAG.evalWires φ (flatMat A) gsSign).getD (fWK 0 0) 0 =
            (ArithDAG.evalWires φ (flatMat A) gsK).getD (fWK 0 0) 0 :=
          hsSign.eval_old φ (flatMat A) (fWK 0 0) (hdegK 0 0).1
        rw [hOutE]
        simp only [ArithGate.evalStep, hSignE, hSignF, hevK φ A 0 0, map_pow, map_neg, map_one]
        have hF0_eq : (Matrix.of fun r c => (ArithDAG.evalWires φ (flatMat A) gs₀).getD (fW₀ r c) 0) = A := by
          ext r c
          simp only [Matrix.of_apply]
          have he := hev₀ φ (flatMat A) (r, c) (mem_allFinPairs (r, c))
          simpa using he
        rw [hF0_eq, ← bird_det_eq_spec]

/-- `birdDetDAG F m` computes the generic `m × m` determinant polynomial in `MvPolynomial`. -/
theorem birdDetDAG_toMvPoly (F : Type) [CommRing F] (m : Nat) :
    (birdDetDAG F m).toMvPoly =
      (Matrix.of fun i j : Fin m => MvPolynomial.X (flatMatIdx i j)).det := by
  let Xmat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m * m)) F) :=
    Matrix.of fun i j => MvPolynomial.X (flatMatIdx i j)
  have hflat : flatMat Xmat = MvPolynomial.X := by
    funext idx
    cases m with
    | zero => exact Fin.elim0 idx
    | succ k =>
        have hm : 0 < k + 1 := Nat.succ_pos k
        let row : Fin (k + 1) := ⟨idx.val / (k + 1), Nat.div_lt_of_lt_mul idx.isLt⟩
        let col : Fin (k + 1) := ⟨idx.val % (k + 1), Nat.mod_lt _ hm⟩
        have hidx : flatMatIdx row col = idx := by
          apply Fin.ext
          dsimp only [flatMatIdx, row, col]
          have h1 := Nat.div_add_mod idx.val (k + 1)
          rw [Nat.mul_comm (k + 1)] at h1
          exact h1
        change Xmat row col = MvPolynomial.X idx
        dsimp only [Xmat, Matrix.of_apply]
        rw [hidx]
  have hspec := (birdDetDAG_spec F m).2.2.2 MvPolynomial.C Xmat
  simpa [ArithDAG.toMvPoly, hflat, Xmat] using hspec

/-! ## Section 4: Restricted Circuit Classes, Partial Derivatives, and Partition-Matrix Rank -/

/-- Left-half variable injection `Fin k → Fin (2 * k)` (`i ↦ i`). -/
def splitLeftIdx {k : Nat} (i : Fin k) : Fin (2 * k) :=
  ⟨i.val, by omega⟩

/-- Right-half variable injection `Fin k → Fin (2 * k)` (`j ↦ k + j`). -/
def splitRightIdx {k : Nat} (j : Fin k) : Fin (2 * k) :=
  ⟨k + j.val, by omega⟩

/-- Injectivity of `splitLeftIdx`. -/
theorem splitLeftIdx_injective (k : Nat) : Function.Injective (splitLeftIdx (k := k)) := by
  intro a b h
  exact Fin.ext (by simpa [splitLeftIdx] using congrArg Fin.val h)

/-- Injectivity of `splitRightIdx`. -/
theorem splitRightIdx_injective (k : Nat) : Function.Injective (splitRightIdx (k := k)) := by
  intro a b h
  exact Fin.ext (by
    have hv := congrArg Fin.val h
    simp [splitRightIdx] at hv
    exact hv)

/-- Disjointness of `splitLeftIdx` and `splitRightIdx`. -/
theorem splitLeftIdx_ne_splitRightIdx {k : Nat} (i j : Fin k) :
    splitLeftIdx i ≠ splitRightIdx j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [splitLeftIdx, splitRightIdx] at hv
  omega

/-- Combine left and right exponent vectors `eX, eY : Fin k → Nat` into a `Fin (2 * k) → Nat` tuple. -/
def splitExp (k : Nat) (eX eY : Fin k → Nat) : Fin (2 * k) → Nat :=
  fun idx =>
    if h : idx.val < k then
      eX ⟨idx.val, h⟩
    else
      eY ⟨idx.val - k, by omega⟩

/-- `splitExp` recovers `eX` on `splitLeftIdx i`. -/
@[simp] theorem splitExp_left {k : Nat} (eX eY : Fin k → Nat) (i : Fin k) :
    splitExp k eX eY (splitLeftIdx i) = eX i := by
  simp [splitExp, splitLeftIdx, i.isLt]

/-- `splitExp` recovers `eY` on `splitRightIdx j`. -/
@[simp] theorem splitExp_right {k : Nat} (eX eY : Fin k → Nat) (j : Fin k) :
    splitExp k eX eY (splitRightIdx j) = eY j := by
  have hnot : ¬ (k + j.val < k) := by omega
  simp [splitExp, splitRightIdx, hnot]

/-- `expSum` of `splitExp k eX eY` equals `expSum eX + expSum eY`. -/
theorem expSum_splitExp {k : Nat} (eX eY : Fin k → Nat) :
    expSum (splitExp k eX eY) = expSum eX + expSum eY := by
  have hsplit : ∑ idx : Fin (2 * k), splitExp k eX eY idx =
      (∑ i : Fin k, eX i) + (∑ j : Fin k, eY j) := by
    let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
      { toFun := Sum.elim splitLeftIdx splitRightIdx
        invFun := fun idx =>
          if h : idx.val < k then Sum.inl ⟨idx.val, h⟩ else Sum.inr ⟨idx.val - k, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [splitLeftIdx, i.isLt]
          | inr j =>
              have hnot : ¬ (k + j.val < k) := by omega
              simp [splitRightIdx, hnot]
        right_inv := fun idx => by
          by_cases h : idx.val < k
          · simp [h, splitLeftIdx]
          · apply Fin.ext
            simp [h, splitRightIdx]
            omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [e]
  rw [expSum_eq_univ_sum, expSum_eq_univ_sum, expSum_eq_univ_sum, hsplit]

/-- Multilinear binary exponent tuple on `k` bits corresponding to index `u : Fin (2 ^ k)`. -/
def maskExp (k : Nat) (u : Fin (2 ^ k)) : Fin k → Nat :=
  fun i => if (u.val / 2 ^ i.val) % 2 = 1 then 1 else 0

/-- Every entry of `maskExp k u` is at most `1`. -/
theorem maskExp_le_one (k : Nat) (u : Fin (2 ^ k)) (i : Fin k) : maskExp k u i ≤ 1 := by
  unfold maskExp
  split_ifs <;> omega

/-- `expSum (maskExp k u) ≤ k` for every `u : Fin (2 ^ k)`. -/
theorem expSum_maskExp_le (k : Nat) (u : Fin (2 ^ k)) : expSum (maskExp k u) ≤ k := by
  rw [expSum_eq_univ_sum]
  calc
    ∑ i : Fin k, maskExp k u i ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => maskExp_le_one k u i
    _ = k := by simp

private theorem div_two_pow_mod_two_eq_of_lt {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i : Fin k, (a / 2 ^ i.val) % 2 = (b / 2 ^ i.val) % 2) : a = b := by
  induction k generalizing a b with
  | zero =>
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ k ih =>
      have ha_half : a / 2 < 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at ha
        exact Nat.div_lt_of_lt_mul ha
      have hb_half : b / 2 < 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at hb
        exact Nat.div_lt_of_lt_mul hb
      have h0 : a % 2 = b % 2 := by
        have h' := h ⟨0, Nat.succ_pos k⟩
        simpa using h'
      have htail : a / 2 = b / 2 := ih ha_half hb_half fun i => by
        have h' := h i.succ
        simpa [Nat.pow_succ', Nat.div_div_eq_div_mul] using h'
      omega

/-- `maskExp k` is injective on `Fin (2 ^ k)`. -/
theorem maskExp_injective (k : Nat) : Function.Injective (maskExp k) := by
  intro u v huv
  apply Fin.ext
  refine div_two_pow_mod_two_eq_of_lt u.isLt v.isLt fun i => ?_
  have hi := congrFun huv i
  dsimp only [maskExp] at hi
  have hu := Nat.mod_two_eq_zero_or_one (u.val / 2 ^ i.val)
  have hv := Nat.mod_two_eq_zero_or_one (v.val / 2 ^ i.val)
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> simp_all

/-- The **Nisan / Raz Multilinear Partition Matrix** `partitionMatrix k P` of size `2 ^ k × 2 ^ k`
associated with a polynomial `P : MvPolynomial (Fin (2 * k)) F` under variable split `X ⊔ Y`. -/
noncomputable def partitionMatrix (k : Nat) {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin (2 * k)) F) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  Matrix.of fun u v => P.coeff (expToFinsupp (splitExp k (maskExp k u) (maskExp k v)))

/-- `partitionMatrix` is additive in `P`. -/
theorem partitionMatrix_add (k : Nat) {F : Type} [CommSemiring F]
    (P Q : MvPolynomial (Fin (2 * k)) F) :
    partitionMatrix k (P + Q) = partitionMatrix k P + partitionMatrix k Q := by
  ext u v; simp [partitionMatrix]

/-- `partitionMatrix` commutes with scalar multiplication. -/
theorem partitionMatrix_smul (k : Nat) {F : Type} [CommSemiring F]
    (c : F) (P : MvPolynomial (Fin (2 * k)) F) :
    partitionMatrix k (c • P) = c • partitionMatrix k P := by
  ext u v; simp [partitionMatrix]

/-- Iterated formal partial derivative `iterPDeriv e P` of `P` with respect to exponent tuple `e`. -/
noncomputable def iterPDeriv {n : Nat} {F : Type} [CommSemiring F]
    (e : Fin n → Nat) (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  (List.finRange n).foldl (fun Q i => (MvPolynomial.pderiv i)^[e i] Q) P

/-- Exact characteristic-free partial-derivative formula: evaluating `iterPDeriv e P` at `0`
recovers `P.coeff (expToFinsupp e) * ∏ i, (e i)!`. -/
theorem eval_zero_iterPDeriv {n : Nat} {F : Type} [CommSemiring F]
    (e : Fin n → Nat) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval 0 (iterPDeriv e P) =
      P.coeff (expToFinsupp e) * ∏ i : Fin n, ((e i).factorial : F) := by
  have hfold : ∀ (l : List (Fin n)) (_hl : l.Nodup)
      (Q : MvPolynomial (Fin n) F) (s : Fin n →₀ Nat),
      (l.foldl (fun R i => (MvPolynomial.pderiv i)^[e i] R) Q).coeff s =
        Q.coeff (s + ∑ i ∈ l.toFinset, Finsupp.single i (e i)) *
          ∏ i ∈ l.toFinset, ((∏ j ∈ Finset.range (e i), (s i + j + 1) : Nat) : F) := by
    intro l
    induction l with
    | nil => intro _ Q s; simp
    | cons a tl ih =>
        intro hl Q s
        obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl
        have hiter : ∀ (m : Nat) (R : MvPolynomial (Fin n) F) (t : Fin n →₀ Nat),
            ((MvPolynomial.pderiv a)^[m] R).coeff t =
              R.coeff (t + Finsupp.single a m) * ((∏ j ∈ Finset.range m, (t a + j + 1) : Nat) : F) := by
          intro m
          induction m with
          | zero => intro R t; simp
          | succ m ihm =>
              intro R t
              rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ihm]
              have hadd : t + Finsupp.single a (1 : Nat) + Finsupp.single a m =
                  t + Finsupp.single a (m + 1) := by
                rw [add_assoc, ← Finsupp.single_add, Nat.add_comm 1 m]
              have hval : (t + Finsupp.single a (1 : Nat)) a = t a + 1 := by
                rw [Finsupp.add_apply, Finsupp.single_eq_same]
              rw [hadd, hval, mul_assoc]
              congr 1
              rw [← Nat.cast_one (R := F), ← Nat.cast_add, ← Nat.cast_mul]
              refine congrArg (Nat.cast : Nat → F) ?_
              rw [Finset.prod_range_succ']
              exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => by omega) (by omega)
        rw [List.foldl_cons, ih htl_nd ((MvPolynomial.pderiv a)^[e a] Q) s, hiter]
        have ha_notin_fin : a ∉ tl.toFinset := by simpa using ha_not
        have hsum_coeff : (s + ∑ i ∈ tl.toFinset, Finsupp.single i (e i)) a = s a := by
          simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
          have hzero : (∑ i ∈ tl.toFinset, (Finsupp.single i (e i)) a) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hne : a ≠ i := fun h => ha_notin_fin (h ▸ hi)
              simp [Finsupp.single_eq_of_ne hne]
          omega
        have hto : (a :: tl).toFinset = insert a tl.toFinset := List.toFinset_cons
        rw [hto, Finset.sum_insert ha_notin_fin, Finset.prod_insert ha_notin_fin, hsum_coeff]
        have hadd_comm :
            s + ∑ i ∈ tl.toFinset, Finsupp.single i (e i) + Finsupp.single a (e a) =
              s + (Finsupp.single a (e a) + ∑ i ∈ tl.toFinset, Finsupp.single i (e i)) := by
          abel
        rw [hadd_comm]
        ring
  have h0 := hfold (List.finRange n) (List.nodup_finRange n) P 0
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hto] at h0
  have hsum_e : (∑ i : Fin n, Finsupp.single i (e i)) = expToFinsupp e := by
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hprod_fact : ∀ i : Fin n, (∏ j ∈ Finset.range (e i), (0 + j + 1)) = (e i).factorial := by
    intro i
    induction e i with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih, Nat.mul_comm]; simp
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, iterPDeriv, h0, zero_add, hsum_e]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp only [Finsupp.coe_zero, Pi.zero_apply, hprod_fact i]

/-- Characteristic-free equality between `partitionMatrix k P` and the multilinear
partial-derivative evaluation matrix `(iterPDeriv (splitExp k u v) P).eval 0`. -/
theorem partitionMatrix_eq_partialDeriv_eval_zero (k : Nat) {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin (2 * k)) F) (u v : Fin (2 ^ k)) :
    partitionMatrix k P u v =
      MvPolynomial.eval 0 (iterPDeriv (splitExp k (maskExp k u) (maskExp k v)) P) := by
  rw [eval_zero_iterPDeriv]
  have hprod : (∏ i : Fin (2 * k), ((splitExp k (maskExp k u) (maskExp k v) i).factorial : F)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hle : splitExp k (maskExp k u) (maskExp k v) i ≤ 1 := by
      unfold splitExp
      split_ifs
      · exact maskExp_le_one k u _
      · exact maskExp_le_one k v _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
  rw [hprod, mul_one]
  rfl

/-- Constructive rank bound `HasFactorRank A r`: matrix `A : Matrix m n F` factors as a sum
of `r` rank-`1` outer products `vecMulVec uₜ vₜ` over any commutative ring `F`. -/
def HasFactorRank {m n : Type} {F : Type} [CommSemiring F]
    (A : Matrix m n F) (r : Nat) : Prop :=
  ∃ (u : Fin r → m → F) (v : Fin r → n → F),
    A = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t)

/-- `HasFactorRank` implies `A.rank ≤ r` over any commutative ring with `StrongRankCondition`
(in particular, over every field). -/
theorem Matrix.rank_le_of_hasFactorRank {m n : Type} [Fintype n] [DecidableEq n]
    {F : Type} [CommRing F] [StrongRankCondition F]
    {A : Matrix m n F} {r : Nat} (h : HasFactorRank A r) :
    A.rank ≤ r := by
  classical
  obtain ⟨u, v, rfl⟩ := h
  let U : Matrix m (Fin r) F := Matrix.of fun i t => u t i
  let V : Matrix (Fin r) n F := Matrix.of fun t j => v t j
  have hmul : (∑ t : Fin r, Matrix.vecMulVec (u t) (v t)) = U * V := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec, U, V]
  rw [hmul]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (Fintype.card_fin r).le)

/-- Subadditivity of matrix rank over any field (`rank (A + B) ≤ rank A + rank B`). -/
theorem matrix_rank_add_le {m n : Type} [Fintype n] {F : Type} [Field F]
    (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsub : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Scalar multiplication cannot increase matrix rank (`rank (c • A) ≤ rank A`). -/
theorem matrix_rank_smul_le {m n : Type} [Fintype n] {F : Type} [Field F]
    (c : F) (A : Matrix m n F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Subadditivity of `partitionMatrix` rank (`rank_add_le`). -/
theorem partitionMatrix_rank_add_le (k : Nat) {F : Type} [Field F]
    (P Q : MvPolynomial (Fin (2 * k)) F) :
    (partitionMatrix k (P + Q)).rank ≤ (partitionMatrix k P).rank + (partitionMatrix k Q).rank := by
  rw [partitionMatrix_add]
  exact matrix_rank_add_le _ _

/-- Scalar-multiple rank bound for `partitionMatrix` (`rank_smul_le`). -/
theorem partitionMatrix_rank_smul_le (k : Nat) {F : Type} [Field F]
    (c : F) (P : MvPolynomial (Fin (2 * k)) F) :
    (partitionMatrix k (c • P)).rank ≤ (partitionMatrix k P).rank := by
  rw [partitionMatrix_smul]
  exact matrix_rank_smul_le c _

/-- Vanishing of all `(r + 1) × (r + 1)` minors: if `M.rank ≤ r`, then every `(r + 1) × (r + 1)`
submatrix of `M` over a field `F` has determinant `0`. -/
theorem submatrix_det_eq_zero_of_rank_le {m n : Type} [Fintype n]
    {F : Type} [Field F] {M : Matrix m n F} {r : Nat}
    (hrank : M.rank ≤ r) (rowMap : Fin (r + 1) → m) (colMap : Fin (r + 1) → n) :
    (M.submatrix rowMap colMap).det = 0 := by
  classical
  by_contra hnz
  have hfull := Matrix.rank_of_det_ne_zero hnz
  have hle : (M.submatrix rowMap colMap).rank ≤ M.rank := Matrix.rank_submatrix_le M rowMap colMap
  rw [hfull, Fintype.card_fin] at hle
  omega

/-- Bipartite Set-Multilinear Circuit (`SetMultilinearCirc F k`): a sum of `s` rank-`1`
bipartite products `c_t * (A_t(x) * B_t(y))` on disjoint variable halves `X ⊔ Y`. -/
structure SetMultilinearCirc (F : Type) [CommSemiring F] (k : Nat) where
  terms : List (F × MvPolynomial (Fin k) F × MvPolynomial (Fin k) F)

namespace SetMultilinearCirc

/-- Number of product terms (`size`) of a `SetMultilinearCirc`. -/
def size {F : Type} [CommSemiring F] {k : Nat} (C : SetMultilinearCirc F k) : Nat :=
  C.terms.length

/-- Formal polynomial in `2 * k` variables computed by `C : SetMultilinearCirc F k`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {k : Nat}
    (C : SetMultilinearCirc F k) : MvPolynomial (Fin (2 * k)) F :=
  (C.terms.map fun t =>
    MvPolynomial.C t.1 *
      (MvPolynomial.rename splitLeftIdx t.2.1 * MvPolynomial.rename splitRightIdx t.2.2)).sum

end SetMultilinearCirc

private theorem finsupp_mapDomain_apply_of_inj {α β M : Type} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    (x.mapDomain f) (f a) = x a := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b m s _ _ ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
        Finsupp.single_apply, hf.eq_iff, ih]

private theorem coeff_rename_splitLeft_mul_splitRight {k : Nat} {F : Type} [CommSemiring F]
    (A B : MvPolynomial (Fin k) F) (eX eY : Fin k → Nat) :
    (MvPolynomial.rename (splitLeftIdx (k := k)) A *
        MvPolynomial.rename (splitRightIdx (k := k)) B).coeff (expToFinsupp (splitExp k eX eY)) =
      A.coeff (expToFinsupp eX) * B.coeff (expToFinsupp eY) := by
  classical
  have hsplit : expToFinsupp (splitExp k eX eY) =
      (expToFinsupp eX).mapDomain splitLeftIdx + (expToFinsupp eY).mapDomain splitRightIdx := by
    ext idx
    simp only [expToFinsupp_apply, Finsupp.add_apply]
    by_cases h : idx.val < k
    · let i : Fin k := ⟨idx.val, h⟩
      have hidx : idx = splitLeftIdx i := Fin.ext rfl
      have hL : ((expToFinsupp eX).mapDomain splitLeftIdx) (splitLeftIdx i) = eX i := by
        rw [finsupp_mapDomain_apply_of_inj (splitLeftIdx_injective k)]; rfl
      have hR : ((expToFinsupp eY).mapDomain splitRightIdx) (splitLeftIdx i) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        exact splitLeftIdx_ne_splitRightIdx i j hj.symm
      rw [hidx, splitExp_left, hL, hR, add_zero]
    · let j : Fin k := ⟨idx.val - k, by omega⟩
      have hidx : idx = splitRightIdx j := Fin.ext (by dsimp [j, splitRightIdx]; omega)
      have hL : ((expToFinsupp eX).mapDomain splitLeftIdx) (splitRightIdx j) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        exact splitLeftIdx_ne_splitRightIdx i j hi
      have hR : ((expToFinsupp eY).mapDomain splitRightIdx) (splitRightIdx j) = eY j := by
        rw [finsupp_mapDomain_apply_of_inj (splitRightIdx_injective k)]; rfl
      rw [hidx, splitExp_right, hL, hR, zero_add]
  rw [MvPolynomial.coeff_mul, hsplit]
  have hsingle : ∀ a ∈ A.support, ∀ b ∈ B.support,
      a.mapDomain splitLeftIdx + b.mapDomain splitRightIdx =
        (expToFinsupp eX).mapDomain splitLeftIdx + (expToFinsupp eY).mapDomain splitRightIdx →
      a = expToFinsupp eX ∧ b = expToFinsupp eY := by
    intro a _ b _ hab
    constructor
    · ext i
      have hi := DFunLike.congr_fun hab (splitLeftIdx i)
      have hLa : (a.mapDomain splitLeftIdx) (splitLeftIdx i) = a i :=
        finsupp_mapDomain_apply_of_inj (splitLeftIdx_injective k) a i
      have hLx : ((expToFinsupp eX).mapDomain splitLeftIdx) (splitLeftIdx i) = eX i :=
        finsupp_mapDomain_apply_of_inj (splitLeftIdx_injective k) (expToFinsupp eX) i
      have hRb : (b.mapDomain splitRightIdx) (splitLeftIdx i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => splitLeftIdx_ne_splitRightIdx i j hj.symm
      have hRy : ((expToFinsupp eY).mapDomain splitRightIdx) (splitLeftIdx i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => splitLeftIdx_ne_splitRightIdx i j hj.symm
      simpa [Finsupp.add_apply, hLa, hLx, hRb, hRy] using hi
    · ext j
      have hj := DFunLike.congr_fun hab (splitRightIdx j)
      have hRb : (b.mapDomain splitRightIdx) (splitRightIdx j) = b j :=
        finsupp_mapDomain_apply_of_inj (splitRightIdx_injective k) b j
      have hRy : ((expToFinsupp eY).mapDomain splitRightIdx) (splitRightIdx j) = eY j :=
        finsupp_mapDomain_apply_of_inj (splitRightIdx_injective k) (expToFinsupp eY) j
      have hLa : (a.mapDomain splitLeftIdx) (splitRightIdx j) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => splitLeftIdx_ne_splitRightIdx i j hi
      have hLx : ((expToFinsupp eX).mapDomain splitLeftIdx) (splitRightIdx j) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => splitLeftIdx_ne_splitRightIdx i j hi
      simpa [Finsupp.add_apply, hLa, hLx, hRb, hRy] using hj
  rw [Finset.sum_eq_single (⟨(expToFinsupp eX).mapDomain splitLeftIdx, (expToFinsupp eY).mapDomain splitRightIdx⟩ :
      (Fin (2 * k) →₀ Nat) × (Fin (2 * k) →₀ Nat))]
  · rw [MvPolynomial.coeff_rename_mapDomain _ (splitLeftIdx_injective k),
        MvPolynomial.coeff_rename_mapDomain _ (splitRightIdx_injective k)]
  · rintro ⟨sa, sb⟩ hsab hne
    have hsab' := Finset.mem_antidiagonal.mp hsab
    by_cases hca : (MvPolynomial.rename (splitLeftIdx (k := k)) A).coeff sa = 0
    · simp [hca]
    · by_cases hcb : (MvPolynomial.rename (splitRightIdx (k := k)) B).coeff sb = 0
      · simp [hcb]
      · obtain ⟨a, rfl, ha_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hca
        obtain ⟨b, rfl, hb_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hcb
        have ha_mem : a ∈ A.support := MvPolynomial.mem_support_iff.mpr ha_ne
        have hb_mem : b ∈ B.support := MvPolynomial.mem_support_iff.mpr hb_ne
        have ⟨h1, h2⟩ := hsingle a ha_mem b hb_mem hsab'
        subst h1; subst h2
        exact absurd rfl hne
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]

/-! ## Section 5: Unconditional Exponential Rank Lower Bounds -/

/-- Bipartite product `rename splitLeftIdx A * rename splitRightIdx B` has `HasFactorRank _ 1`. -/
theorem partitionMatrix_rename_mul_hasFactorRank_one {k : Nat} {F : Type} [CommSemiring F]
    (A B : MvPolynomial (Fin k) F) :
    HasFactorRank
      (partitionMatrix k (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B)) 1 := by
  refine ⟨fun _ u => A.coeff (expToFinsupp (maskExp k u)),
          fun _ v => B.coeff (expToFinsupp (maskExp k v)), ?_⟩
  ext u v
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.vecMulVec_apply,
    partitionMatrix, Matrix.of_apply]
  exact coeff_rename_splitLeft_mul_splitRight A B (maskExp k u) (maskExp k v)

/-- Every `SetMultilinearCirc F k` of size `s` yields a `partitionMatrix` of rank at most `s`. -/
theorem setMultilinear_rank_le_size {F : Type} [Field F] {k : Nat}
    (C : SetMultilinearCirc F k) :
    (partitionMatrix k C.toMvPoly).rank ≤ C.size := by
  rcases C with ⟨terms⟩
  change (partitionMatrix k (SetMultilinearCirc.toMvPoly ⟨terms⟩)).rank ≤ terms.length
  induction terms with
  | nil =>
      have h0 : partitionMatrix k (SetMultilinearCirc.toMvPoly (F := F) ⟨[]⟩) = 0 := by
        ext u v; simp [SetMultilinearCirc.toMvPoly, partitionMatrix]
      rw [h0, Matrix.rank_zero]
      exact Nat.zero_le _
  | cons hd tl ih =>
      rcases hd with ⟨c, A, B⟩
      have hterm : SetMultilinearCirc.toMvPoly ⟨(c, A, B) :: tl⟩ =
          c • (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B) +
            SetMultilinearCirc.toMvPoly ⟨tl⟩ := by
        simp [SetMultilinearCirc.toMvPoly, MvPolynomial.smul_eq_C_mul]
      rw [hterm]
      have hadd := partitionMatrix_rank_add_le k
        (c • (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B))
        (SetMultilinearCirc.toMvPoly ⟨tl⟩)
      have hsmul := partitionMatrix_rank_smul_le k c
        (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B)
      have hr1 : (partitionMatrix k
          (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B)).rank ≤ 1 :=
        Matrix.rank_le_of_hasFactorRank (partitionMatrix_rename_mul_hasFactorRank_one A B)
      rw [List.length_cons]
      omega

/-- Explicit full-rank diagonal inner-product polynomial `∏ i, (1 + x_i y_i)` in `2 * k` variables. -/
noncomputable def diagProdPoly (k : Nat) (F : Type) [CommSemiring F] : MvPolynomial (Fin (2 * k)) F :=
  ∏ i : Fin k, (1 + MvPolynomial.X (splitLeftIdx i) * MvPolynomial.X (splitRightIdx i))

/-- `diagProdPoly k F` has total degree at most `2 * k`. -/
theorem totalDegree_diagProdPoly_le (k : Nat) (F : Type) [CommSemiring F] :
    (diagProdPoly k F).totalDegree ≤ 2 * k := by
  unfold diagProdPoly
  calc
    (∏ i : Fin k, (1 + MvPolynomial.X (splitLeftIdx i) * MvPolynomial.X (splitRightIdx i) :
        MvPolynomial (Fin (2 * k)) F)).totalDegree
      ≤ ∑ i : Fin k, (1 + MvPolynomial.X (splitLeftIdx i) * MvPolynomial.X (splitRightIdx i) :
          MvPolynomial (Fin (2 * k)) F).totalDegree :=
          MvPolynomial.totalDegree_finsetProd Finset.univ _
    _ ≤ ∑ _i : Fin k, 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (1 : MvPolynomial (Fin (2 * k)) F).totalDegree ≤ 2 := by
            rw [MvPolynomial.totalDegree_one]; omega
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le h1 ?_)
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hL : (MvPolynomial.X (splitLeftIdx i) : MvPolynomial (Fin (2 * k)) F).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          have hR : (MvPolynomial.X (splitRightIdx i) : MvPolynomial (Fin (2 * k)) F).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          omega
    _ = 2 * k := by simp [Nat.mul_comm]

private theorem splitExp_eq_iff {k : Nat} {eX₁ eY₁ eX₂ eY₂ : Fin k → Nat} :
    splitExp k eX₁ eY₁ = splitExp k eX₂ eY₂ ↔ eX₁ = eX₂ ∧ eY₁ = eY₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simpa [splitExp_left] using congrFun h (splitLeftIdx i)
    · simpa [splitExp_right] using congrFun h (splitRightIdx j)
  · rintro ⟨rfl, rfl⟩; rfl

private theorem prod_diag_subset_eq_monomial {k : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin k)) :
    (∏ i ∈ S, (MvPolynomial.X (splitLeftIdx i) * MvPolynomial.X (splitRightIdx i) :
        MvPolynomial (Fin (2 * k)) F)) =
      MvPolynomial.monomial
        (expToFinsupp (splitExp k (fun i => if i ∈ S then 1 else 0) (fun i => if i ∈ S then 1 else 0))) 1 := by
  classical
  induction S using Finset.induction with
  | empty =>
      have h0 : expToFinsupp (splitExp k (fun _ => 0) (fun _ => 0)) = 0 := by
        ext idx; simp [splitExp]
      simp [h0]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih]
      have hX : (MvPolynomial.X (splitLeftIdx a) * MvPolynomial.X (splitRightIdx a) :
          MvPolynomial (Fin (2 * k)) F) =
          MvPolynomial.monomial (Finsupp.single (splitLeftIdx a) 1 + Finsupp.single (splitRightIdx a) 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun s => MvPolynomial.monomial s (1 : F)) (Finsupp.ext fun idx => ?_)
      simp [Finsupp.single_apply]
      by_cases hlt : idx.val < k
      · let i : Fin k := ⟨idx.val, hlt⟩
        have hidx : idx = splitLeftIdx i := Fin.ext rfl
        rw [hidx, splitExp_left, splitExp_left]
        have hneR : splitRightIdx a ≠ splitLeftIdx i := fun h => splitLeftIdx_ne_splitRightIdx i a h.symm
        have hL_iff : splitLeftIdx a = splitLeftIdx i ↔ a = i := (splitLeftIdx_injective k).eq_iff
        simp only [hneR, ↓reduceIte, hL_iff]
        by_cases hia : a = i
        · subst hia; simp [ha]
        · have hia' : i ≠ a := Ne.symm hia
          by_cases hiS : i ∈ S <;> simp [hia, hia', hiS]
      · let j : Fin k := ⟨idx.val - k, by omega⟩
        have hidx : idx = splitRightIdx j := Fin.ext (by dsimp [j, splitRightIdx]; omega)
        rw [hidx, splitExp_right, splitExp_right]
        have hneL : splitLeftIdx a ≠ splitRightIdx j := splitLeftIdx_ne_splitRightIdx a j
        have hR_iff : splitRightIdx a = splitRightIdx j ↔ a = j := (splitRightIdx_injective k).eq_iff
        simp only [hneL, ↓reduceIte, hR_iff]
        by_cases hja : a = j
        · subst hja; simp [ha]
        · have hja' : j ≠ a := Ne.symm hja
          by_cases hjS : j ∈ S <;> simp [hja, hja', hjS]

/-- Exact identity matrix theorem: `partitionMatrix k (diagProdPoly k F) = 1` over any
commutative semiring `F` (characteristic-free). -/
theorem partitionMatrix_diagProdPoly (k : Nat) (F : Type) [CommSemiring F] :
    partitionMatrix k (diagProdPoly k F) = 1 := by
  classical
  ext u v
  unfold partitionMatrix diagProdPoly
  rw [Matrix.of_apply, Finset.prod_one_add, MvPolynomial.coeff_sum]
  let Su : Finset (Fin k) := Finset.univ.filter fun i => maskExp k u i = 1
  have hSu : (fun i : Fin k => if i ∈ Su then 1 else 0) = maskExp k u := by
    funext i
    simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold maskExp
    split_ifs <;> simp_all
  rw [Finset.sum_eq_single Su]
  · rw [prod_diag_subset_eq_monomial, MvPolynomial.coeff_monomial, hSu]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : expToFinsupp (splitExp k (maskExp k u) (maskExp k u)) ≠
          expToFinsupp (splitExp k (maskExp k u) (maskExp k v)) := fun h => by
        have h1 := (splitExp_eq_iff.mp (expToFinsupp_injective (2 * k) h)).2
        exact huv (maskExp_injective k h1)
      simp [hne, huv]
  · intro S _ hne
    rw [prod_diag_subset_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      have hX := (splitExp_eq_iff.mp (expToFinsupp_injective (2 * k) heq)).1
      apply hne
      ext i
      have hi := congrFun hX i
      have hu := congrFun hSu i
      simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases hiS : i ∈ S <;> by_cases hiM : maskExp k u i = 1 <;> simp_all
    · rfl
  · intro hnot
    exact absurd (Finset.mem_univ Su) hnot

/-- Over any field `F`, `diagProdPoly k F` achieves full `2 ^ k` partition-matrix rank. -/
theorem diagProdPoly_rank_eq (k : Nat) (F : Type) [Field F] :
    (partitionMatrix k (diagProdPoly k F)).rank = 2 ^ k := by
  rw [partitionMatrix_diagProdPoly, Matrix.rank_one, Fintype.card_fin]

/-- Unconditional exponential set-multilinear lower bound: any `SetMultilinearCirc F k`
computing `diagProdPoly k F` has size at least `2 ^ k`. -/
theorem setMultilinear_exp_lower_bound {F : Type} [Field F] {k : Nat}
    (C : SetMultilinearCirc F k) (hC : C.toMvPoly = diagProdPoly k F) :
    2 ^ k ≤ C.size := by
  have hr := setMultilinear_rank_le_size C
  rw [hC, diagProdPoly_rank_eq] at hr
  exact hr

/-! ### Homogeneous Depth-3 (`ΣΠΣ`) Exponential Lower Bound via Block Partition Rank -/

/-- Explicit linear form `c + ∑ i, a i * X i` in `n` variables over `F`. -/
structure LinearForm (F : Type) (n : Nat) where
  const : F
  coeffs : Fin n → F

/-- Formal polynomial `MvPolynomial (Fin n) F` represented by a `LinearForm`. -/
noncomputable def LinearForm.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (L : LinearForm F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C L.const + ∑ i : Fin n, MvPolynomial.C (L.coeffs i) * MvPolynomial.X i

/-- A single Depth-3 product gate `c * ∏ j : Fin m, L_j` of bounded formal degree `m`. -/
structure Depth3ProdGate (F : Type) (n : Nat) where
  coeff : F
  factors : List (LinearForm F n)

/-- Formal polynomial of a `Depth3ProdGate`. -/
noncomputable def Depth3ProdGate.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (G : Depth3ProdGate F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C G.coeff * (G.factors.map LinearForm.toMvPoly).prod

/-- Depth-3 `ΣΠΣ` arithmetic circuit (`Depth3SPS F n`): sum of `Depth3ProdGate`s. -/
structure Depth3SPS (F : Type) (n : Nat) where
  gates : List (Depth3ProdGate F n)

/-- Top fan-in (`size`) of a `Depth3SPS` circuit. -/
def Depth3SPS.size {F : Type} {n : Nat} (C : Depth3SPS F n) : Nat :=
  C.gates.length

/-- Formal polynomial computed by a `Depth3SPS` circuit. -/
noncomputable def Depth3SPS.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : Depth3SPS F n) : MvPolynomial (Fin n) F :=
  (C.gates.map Depth3ProdGate.toMvPoly).sum

/-- Predicate asserting each product gate in `C : Depth3SPS F n` has fan-in at most `d`. -/
def Depth3SPS.HasProdDegreeBound {F : Type} {n : Nat} (C : Depth3SPS F n) (d : Nat) : Prop :=
  ∀ G ∈ C.gates, G.factors.length ≤ d

/-- Left block variable index `blockVarLeft i b` in `Fin (2 * (8 * k))`. -/
def blockVarLeft {k : Nat} (i : Fin k) (b : Fin 8) : Fin (2 * (8 * k)) :=
  ⟨i.val * 8 + b.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hb : b.val < 8 := b.isLt
    omega⟩

/-- Right block variable index `blockVarRight i b` in `Fin (2 * (8 * k))`. -/
def blockVarRight {k : Nat} (i : Fin k) (b : Fin 8) : Fin (2 * (8 * k)) :=
  ⟨8 * k + (i.val * 8 + b.val), by
    have hi : i.val + 1 ≤ k := i.isLt
    have hb : b.val < 8 := b.isLt
    omega⟩

/-- Left block index `blockHalfIdx i b` in `Fin (8 * k)`. -/
def blockHalfIdx {k : Nat} (i : Fin k) (b : Fin 8) : Fin (8 * k) :=
  ⟨i.val * 8 + b.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hb : b.val < 8 := b.isLt
    omega⟩

/-- Half-to-full left embedding `Fin (8 * k) → Fin (2 * (8 * k))`. -/
def blockLeftHalf {k : Nat} (idx : Fin (8 * k)) : Fin (2 * (8 * k)) :=
  splitLeftIdx (k := 8 * k) idx

/-- Half-to-full right embedding `Fin (8 * k) → Fin (2 * (8 * k))`. -/
def blockRightHalf {k : Nat} (idx : Fin (8 * k)) : Fin (2 * (8 * k)) :=
  splitRightIdx (k := 8 * k) idx

/-- Multilinear block exponent on `Fin (8 * k)` choosing slot `u i` in each of `k` blocks of `8`. -/
def blockHalfExp (k : Nat) (u : Fin k → Fin 8) : Fin (8 * k) → Nat :=
  fun idx =>
    let q : Fin k := ⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
    if idx = blockHalfIdx q (u q) then 1 else 0

private theorem blockHalfExp_at {k : Nat} (u : Fin k → Fin 8) (i : Fin k) (b : Fin 8) :
    blockHalfExp k u (blockHalfIdx i b) = if u i = b then 1 else 0 := by
  unfold blockHalfExp blockHalfIdx
  have hdiv : (i.val * 8 + b.val) / 8 = i.val := by
    rw [Nat.mul_comm i.val 8, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hi_eq : (⟨(i.val * 8 + b.val) / 8, Nat.div_lt_of_lt_mul (by
      have hi : i.val + 1 ≤ k := i.isLt
      have hb : b.val < 8 := b.isLt
      omega)⟩ : Fin k) = i := Fin.ext hdiv
  rw [hi_eq]
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; apply h2
    have hv := congrArg Fin.val h1
    exact Fin.ext (by dsimp at hv; omega)
  · exfalso; apply h1
    apply Fin.ext
    dsimp
    rw [h3]
  · rfl

/-- Block-partition matrix `blockPartitionMatrix k P` of size `8 ^ k × 8 ^ k`, extracting the
multilinear derivative coefficients on block-indexed `X ⊔ Y` variables. -/
noncomputable def blockPartitionMatrix (k : Nat) {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin (2 * (8 * k))) F) : Matrix (Fin k → Fin 8) (Fin k → Fin 8) F :=
  Matrix.of fun u v =>
    P.coeff (expToFinsupp (splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k v)))

/-- Equivalence between `blockPartitionMatrix k P` and iterated partial derivatives at `0`. -/
theorem blockPartitionMatrix_eq_partialDeriv_eval_zero (k : Nat) {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin (2 * (8 * k))) F) (u v : Fin k → Fin 8) :
    blockPartitionMatrix k P u v =
      MvPolynomial.eval 0 (iterPDeriv (splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k v)) P) := by
  rw [eval_zero_iterPDeriv]
  have hprod : (∏ i : Fin (2 * (8 * k)),
      ((splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k v) i).factorial : F)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hle : splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k v) i ≤ 1 := by
      dsimp only [splitExp, blockHalfExp]
      split_ifs <;> omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
  rw [hprod, mul_one]
  rfl

/-- `blockPartitionMatrix k` preserves addition. -/
@[simp] theorem blockPartitionMatrix_add (k : Nat) {F : Type} [CommSemiring F]
    (P Q : MvPolynomial (Fin (2 * (8 * k))) F) :
    blockPartitionMatrix k (P + Q) = blockPartitionMatrix k P + blockPartitionMatrix k Q := by
  ext u v; simp [blockPartitionMatrix]

/-- `blockPartitionMatrix k` preserves scalar multiplication. -/
@[simp] theorem blockPartitionMatrix_smul (k : Nat) {F : Type} [CommSemiring F]
    (c : F) (P : MvPolynomial (Fin (2 * (8 * k))) F) :
    blockPartitionMatrix k (c • P) = c • blockPartitionMatrix k P := by
  ext u v; simp [blockPartitionMatrix]

private theorem blockPartitionMatrix_rename_mul_hasFactorRank_one {k : Nat} {F : Type} [CommSemiring F]
    (A B : MvPolynomial (Fin (8 * k)) F) :
    HasFactorRank
      (blockPartitionMatrix k (MvPolynomial.rename splitLeftIdx A * MvPolynomial.rename splitRightIdx B)) 1 := by
  refine ⟨fun _ u => A.coeff (expToFinsupp (blockHalfExp k u)),
          fun _ v => B.coeff (expToFinsupp (blockHalfExp k v)), ?_⟩
  ext u v
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.vecMulVec_apply,
    blockPartitionMatrix, Matrix.of_apply]
  exact coeff_rename_splitLeft_mul_splitRight A B (blockHalfExp k u) (blockHalfExp k v)

private noncomputable def linearFormLeftHalf {F : Type} [CommSemiring F] {m : Nat}
    (L : LinearForm F (2 * m)) : MvPolynomial (Fin m) F :=
  ∑ i : Fin m, MvPolynomial.C (L.coeffs (splitLeftIdx i)) * MvPolynomial.X i

private noncomputable def linearFormRightHalf {F : Type} [CommSemiring F] {m : Nat}
    (L : LinearForm F (2 * m)) : MvPolynomial (Fin m) F :=
  MvPolynomial.C L.const + ∑ j : Fin m, MvPolynomial.C (L.coeffs (splitRightIdx j)) * MvPolynomial.X j

private theorem linearForm_split {F : Type} [CommSemiring F] {m : Nat}
    (L : LinearForm F (2 * m)) :
    L.toMvPoly = MvPolynomial.rename splitLeftIdx (linearFormLeftHalf L) +
      MvPolynomial.rename splitRightIdx (linearFormRightHalf L) := by
  unfold LinearForm.toMvPoly linearFormLeftHalf linearFormRightHalf
  simp only [map_add, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := Sum.elim splitLeftIdx splitRightIdx
      invFun := fun idx =>
        if h : idx.val < m then Sum.inl ⟨idx.val, h⟩ else Sum.inr ⟨idx.val - m, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [splitLeftIdx, i.isLt]
        | inr j =>
            have hnot : ¬ (m + j.val < m) := by omega
            simp [splitRightIdx, hnot]
      right_inv := fun idx => by
        by_cases h : idx.val < m
        · simp [h, splitLeftIdx]
        · apply Fin.ext; simp [h, splitRightIdx]; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [e]
  abel

/-- Every `Depth3ProdGate` of `m` linear forms has `blockPartitionMatrix` rank at most `2 ^ m`. -/
theorem depth3ProdGate_blockPartitionMatrix_rank_le {F : Type} [Field F] {k : Nat}
    (G : Depth3ProdGate F (2 * (8 * k))) :
    (blockPartitionMatrix k G.toMvPoly).rank ≤ 2 ^ G.factors.length := by
  classical
  have hprod_eq : (G.factors.map LinearForm.toMvPoly).prod =
      ∏ j : Fin G.factors.length,
        (MvPolynomial.rename splitLeftIdx (linearFormLeftHalf (G.factors[j])) +
          MvPolynomial.rename splitRightIdx (linearFormRightHalf (G.factors[j]))) := by
    rw [← Fin.prod_ofFn]
    have hmap : G.factors.map LinearForm.toMvPoly =
        List.ofFn fun j : Fin G.factors.length =>
          MvPolynomial.rename splitLeftIdx (linearFormLeftHalf (G.factors[j])) +
            MvPolynomial.rename splitRightIdx (linearFormRightHalf (G.factors[j])) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp [linearForm_split]
    rw [hmap]
  have hexp : (G.factors.map LinearForm.toMvPoly).prod =
      ∑ T : Finset (Fin G.factors.length),
        MvPolynomial.rename splitLeftIdx (∏ j ∈ T, linearFormLeftHalf (G.factors[j])) *
          MvPolynomial.rename splitRightIdx
            (∏ j ∈ Finset.univ \ T, linearFormRightHalf (G.factors[j])) := by
    rw [hprod_eq, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [map_prod, Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  have hG : G.toMvPoly = G.coeff • (G.factors.map LinearForm.toMvPoly).prod := by
    simp [Depth3ProdGate.toMvPoly, MvPolynomial.smul_eq_C_mul]
  rw [hG, blockPartitionMatrix_smul]
  refine (matrix_rank_smul_le G.coeff _).trans ?_
  rw [hexp]
  have hsum : ∀ (S : Finset (Finset (Fin G.factors.length))),
      (blockPartitionMatrix k
        (∑ T ∈ S, MvPolynomial.rename splitLeftIdx (∏ j ∈ T, linearFormLeftHalf (G.factors[j])) *
          MvPolynomial.rename splitRightIdx
            (∏ j ∈ Finset.univ \ T, linearFormRightHalf (G.factors[j])))).rank ≤ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty, Finset.card_empty]
        have h0 : blockPartitionMatrix k (0 : MvPolynomial (Fin (2 * (8 * k))) F) = 0 := by
          ext u v; simp [blockPartitionMatrix]
        rw [h0, Matrix.rank_zero]
    | insert T S hTS ih =>
        rw [Finset.sum_insert hTS, blockPartitionMatrix_add, Finset.card_insert_of_notMem hTS]
        have hr1 : (blockPartitionMatrix k
            (MvPolynomial.rename splitLeftIdx (∏ j ∈ T, linearFormLeftHalf (G.factors[j])) *
              MvPolynomial.rename splitRightIdx
                (∏ j ∈ Finset.univ \ T, linearFormRightHalf (G.factors[j])))).rank ≤ 1 :=
          Matrix.rank_le_of_hasFactorRank (blockPartitionMatrix_rename_mul_hasFactorRank_one _ _)
        exact (matrix_rank_add_le _ _).trans (by omega)
  have hcard := hsum Finset.univ
  simpa [Fintype.card_finset, Fintype.card_fin] using hcard

/-- Subadditivity of `blockPartitionMatrix` rank for a bounded-degree `Depth3SPS` circuit:
if every product gate has at most `d` linear factors, rank is at most `C.size * 2 ^ d`. -/
theorem depth3SPS_blockPartitionMatrix_rank_le {F : Type} [Field F] {k d : Nat}
    (C : Depth3SPS F (2 * (8 * k))) (hd : C.HasProdDegreeBound d) :
    (blockPartitionMatrix k C.toMvPoly).rank ≤ C.size * 2 ^ d := by
  rcases C with ⟨gates⟩
  change (blockPartitionMatrix k (Depth3SPS.toMvPoly ⟨gates⟩)).rank ≤ gates.length * 2 ^ d
  induction gates with
  | nil =>
      have h0 : blockPartitionMatrix k (Depth3SPS.toMvPoly (F := F) ⟨[]⟩) = 0 := by
        ext u v; simp [Depth3SPS.toMvPoly, blockPartitionMatrix]
      rw [h0, Matrix.rank_zero]
      exact Nat.zero_le _
  | cons G tl ih =>
      have hG_deg : G.factors.length ≤ d := hd G List.mem_cons_self
      have htl_deg : Depth3SPS.HasProdDegreeBound ⟨tl⟩ d := fun G' hG' =>
        hd G' (List.mem_cons_of_mem G hG')
      have hsplit : Depth3SPS.toMvPoly ⟨G :: tl⟩ = G.toMvPoly + Depth3SPS.toMvPoly ⟨tl⟩ := by
        simp [Depth3SPS.toMvPoly]
      rw [hsplit, blockPartitionMatrix_add, List.length_cons]
      have hG_rank : (blockPartitionMatrix k G.toMvPoly).rank ≤ 2 ^ d :=
        (depth3ProdGate_blockPartitionMatrix_rank_le G).trans (Nat.pow_le_pow_right (by omega) hG_deg)
      have htl_rank := ih htl_deg
      have hsum := matrix_rank_add_le (blockPartitionMatrix k G.toMvPoly)
        (blockPartitionMatrix k (Depth3SPS.toMvPoly ⟨tl⟩))
      calc
        (blockPartitionMatrix k G.toMvPoly + blockPartitionMatrix k (Depth3SPS.toMvPoly ⟨tl⟩)).rank
          ≤ (blockPartitionMatrix k G.toMvPoly).rank +
              (blockPartitionMatrix k (Depth3SPS.toMvPoly ⟨tl⟩)).rank := hsum
        _ ≤ 2 ^ d + tl.length * 2 ^ d := Nat.add_le_add hG_rank htl_rank
        _ = (tl.length + 1) * 2 ^ d := by ring

/-- Explicit multilinear degree-`2 * k` homogeneous polynomial
`∏ i, ∑ b : Fin 8, x_{i,b} * y_{i,b}` in `2 * (8 * k)` variables. -/
noncomputable def blockInnerProdPoly (k : Nat) (F : Type) [CommSemiring F] :
    MvPolynomial (Fin (2 * (8 * k))) F :=
  ∏ i : Fin k, ∑ b : Fin 8, MvPolynomial.X (blockVarLeft i b) * MvPolynomial.X (blockVarRight i b)

private theorem blockVarLeft_eq_blockLeftHalf {k : Nat} (i : Fin k) (b : Fin 8) :
    blockVarLeft i b = blockLeftHalf (blockHalfIdx i b) := rfl

private theorem blockVarRight_eq_blockRightHalf {k : Nat} (i : Fin k) (b : Fin 8) :
    blockVarRight i b = blockRightHalf (blockHalfIdx i b) := rfl

private theorem prod_block_eq_monomial {k : Nat} {F : Type} [CommSemiring F]
    (f : Fin k → Fin 8) :
    (∏ i : Fin k, (MvPolynomial.X (blockVarLeft i (f i)) * MvPolynomial.X (blockVarRight i (f i)) :
        MvPolynomial (Fin (2 * (8 * k))) F)) =
      MvPolynomial.monomial
        (expToFinsupp (splitExp (8 * k) (blockHalfExp k f) (blockHalfExp k f))) 1 := by
  classical
  have hS : ∀ (S : Finset (Fin k)),
      (∏ i ∈ S, (MvPolynomial.X (blockVarLeft i (f i)) * MvPolynomial.X (blockVarRight i (f i)) :
          MvPolynomial (Fin (2 * (8 * k))) F)) =
        MvPolynomial.monomial
          (∑ i ∈ S, (Finsupp.single (blockVarLeft i (f i)) 1 +
            Finsupp.single (blockVarRight i (f i)) 1)) 1 := by
    intro S
    induction S using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
        have hX : (MvPolynomial.X (blockVarLeft a (f a)) * MvPolynomial.X (blockVarRight a (f a)) :
            MvPolynomial (Fin (2 * (8 * k))) F) =
            MvPolynomial.monomial
              (Finsupp.single (blockVarLeft a (f a)) 1 + Finsupp.single (blockVarRight a (f a)) 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hS Finset.univ]
  refine congrArg (fun s => MvPolynomial.monomial s (1 : F)) (Finsupp.ext fun idx => ?_)
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, expToFinsupp_apply,
    Finset.sum_add_distrib]
  by_cases hlt : idx.val < 8 * k
  · let half : Fin (8 * k) := ⟨idx.val, hlt⟩
    have hidx : idx = splitLeftIdx half := Fin.ext rfl
    rw [hidx, splitExp_left]
    have hR0 : (∑ i : Fin k, if blockVarRight i (f i) = splitLeftIdx half then (1 : Nat) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with heq
      · exfalso
        exact splitLeftIdx_ne_splitRightIdx half (blockHalfIdx i (f i)) heq.symm
      · rfl
    rw [hR0, add_zero]
    let i0 : Fin k := ⟨half.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
    have hleft_inj : Function.Injective (splitLeftIdx (k := 8 * k)) := splitLeftIdx_injective (8 * k)
    have hhalf_iff : ∀ i : Fin k,
        blockVarLeft i (f i) = splitLeftIdx half ↔
          i = i0 ∧ half = blockHalfIdx i0 (f i0) := by
      intro i
      change splitLeftIdx (blockHalfIdx i (f i)) = splitLeftIdx half ↔ _
      rw [hleft_inj.eq_iff]
      constructor
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp only [blockHalfIdx] at hv
        have hi0 : i = i0 := Fin.ext (by
          dsimp only [i0]
          rw [← hv, Nat.mul_comm i.val 8, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (f i).isLt, Nat.add_zero])
        subst hi0
        exact ⟨rfl, heq.symm⟩
      · rintro ⟨rfl, h⟩; exact h.symm
    by_cases hhit : half = blockHalfIdx i0 (f i0)
    · rw [Finset.sum_eq_single i0]
      · have hL_eq : blockVarLeft i0 (f i0) = splitLeftIdx half := by
          rw [hhit]; rfl
        rw [hhit, blockHalfExp_at]
        simp [hL_eq, hhit]
      · intro i _ hi_ne
        split_ifs with hL_eq
        · exact absurd ((hhalf_iff i).mp hL_eq).1 hi_ne
        · rfl
      · intro hm; exact absurd (Finset.mem_univ i0) hm
    · have h0 : (∑ i : Fin k, if blockVarLeft i (f i) = splitLeftIdx half then (1 : Nat) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hL_eq
        · exact absurd ((hhalf_iff i).mp hL_eq).2 hhit
        · rfl
      rw [h0]
      dsimp only [blockHalfExp]
      split_ifs with heq
      · exfalso
        apply hhit
        have hq : (⟨half.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i0 := rfl
        simpa [hq] using heq
      · rfl
  · let half : Fin (8 * k) := ⟨idx.val - 8 * k, by omega⟩
    have hidx : idx = splitRightIdx half := Fin.ext (by dsimp [half, splitRightIdx]; omega)
    rw [hidx, splitExp_right]
    have hL0 : (∑ i : Fin k, if blockVarLeft i (f i) = splitRightIdx half then (1 : Nat) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with heq
      · exfalso
        exact splitLeftIdx_ne_splitRightIdx (blockHalfIdx i (f i)) half heq
      · rfl
    rw [hL0, zero_add]
    let i0 : Fin k := ⟨half.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
    have hright_inj : Function.Injective (splitRightIdx (k := 8 * k)) := splitRightIdx_injective (8 * k)
    have hhalf_iff : ∀ i : Fin k,
        blockVarRight i (f i) = splitRightIdx half ↔
          i = i0 ∧ half = blockHalfIdx i0 (f i0) := by
      intro i
      change splitRightIdx (blockHalfIdx i (f i)) = splitRightIdx half ↔ _
      rw [hright_inj.eq_iff]
      constructor
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp only [blockHalfIdx] at hv
        have hi0 : i = i0 := Fin.ext (by
          dsimp only [i0]
          rw [← hv, Nat.mul_comm i.val 8, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (f i).isLt, Nat.add_zero])
        subst hi0
        exact ⟨rfl, heq.symm⟩
      · rintro ⟨rfl, h⟩; exact h.symm
    by_cases hhit : half = blockHalfIdx i0 (f i0)
    · rw [Finset.sum_eq_single i0]
      · have hR_eq : blockVarRight i0 (f i0) = splitRightIdx half := by
          rw [hhit]; rfl
        rw [hhit, blockHalfExp_at]
        simp [hR_eq, hhit]
      · intro i _ hi_ne
        split_ifs with hR_eq
        · exact absurd ((hhalf_iff i).mp hR_eq).1 hi_ne
        · rfl
      · intro hm; exact absurd (Finset.mem_univ i0) hm
    · have h0 : (∑ i : Fin k, if blockVarRight i (f i) = splitRightIdx half then (1 : Nat) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hR_eq
        · exact absurd ((hhalf_iff i).mp hR_eq).2 hhit
        · rfl
      rw [h0]
      dsimp only [blockHalfExp]
      split_ifs with heq
      · exfalso
        apply hhit
        have hq : (⟨half.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i0 := rfl
        simpa [hq] using heq
      · rfl

private theorem blockHalfExp_injective (k : Nat) : Function.Injective (blockHalfExp k) := by
  intro u v huv
  funext i
  have h := congrFun huv (blockHalfIdx i (u i))
  rw [blockHalfExp_at, blockHalfExp_at] at h
  simp only [↓reduceIte] at h
  split_ifs at h with hvu
  exact hvu.symm

/-- Exact identity matrix theorem: `blockPartitionMatrix k (blockInnerProdPoly k F) = 1`. -/
theorem blockPartitionMatrix_blockInnerProdPoly (k : Nat) (F : Type) [CommSemiring F] :
    blockPartitionMatrix k (blockInnerProdPoly k F) = 1 := by
  classical
  ext u v
  unfold blockPartitionMatrix blockInnerProdPoly
  rw [Matrix.of_apply, Fintype.prod_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single u]
  · rw [prod_block_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : expToFinsupp (splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k u)) ≠
          expToFinsupp (splitExp (8 * k) (blockHalfExp k u) (blockHalfExp k v)) := fun h => by
        have h2 := (splitExp_eq_iff.mp (expToFinsupp_injective (2 * (8 * k)) h)).2
        exact huv (blockHalfExp_injective k h2)
      simp [hne, huv]
  · intro f _ hf
    rw [prod_block_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have h1 := (splitExp_eq_iff.mp (expToFinsupp_injective (2 * (8 * k)) heq)).1
      exact absurd (blockHalfExp_injective k h1) hf
    · rfl
  · intro hm; exact absurd (Finset.mem_univ u) hm

/-- Over any field `F`, `blockInnerProdPoly k F` achieves full `8 ^ k` block-partition rank. -/
theorem blockInnerProdPoly_rank_eq (k : Nat) (F : Type) [Field F] :
    (blockPartitionMatrix k (blockInnerProdPoly k F)).rank = 8 ^ k := by
  rw [blockPartitionMatrix_blockInnerProdPoly, Matrix.rank_one, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Unconditional exponential homogeneous depth-3 `ΣΠΣ` lower bound: any `Depth3SPS` circuit
of product fan-in at most `2 * k` computing `blockInnerProdPoly k F` has top fan-in `≥ 2 ^ k`. -/
theorem homogeneous_depth3_exp_lower_bound {F : Type} [Field F] {k : Nat}
    (C : Depth3SPS F (2 * (8 * k))) (hd : C.HasProdDegreeBound (2 * k))
    (hC : C.toMvPoly = blockInnerProdPoly k F) :
    2 ^ k ≤ C.size := by
  have hle := depth3SPS_blockPartitionMatrix_rank_le C hd
  rw [hC, blockInnerProdPoly_rank_eq] at hle
  have h8 : 8 ^ k = 2 ^ k * 2 ^ (2 * k) := by
    calc
      8 ^ k = (2 * 4) ^ k := by norm_num
      _ = 2 ^ k * 4 ^ k := Nat.mul_pow 2 4 k
      _ = 2 ^ k * (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ k * 2 ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm 2 k]
  have hpos : 0 < 2 ^ (2 * k) := Nat.pow_pos (by omega)
  rw [h8] at hle
  exact Nat.le_of_mul_le_mul_right hle hpos

/-! ## Section 6: Algebraic Naturalization of Rank-Based Lower Bounds -/

private def minorDetVarMap (k d r : Nat) (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) :
    Fin ((r + 1) * (r + 1)) → MonomialBound (2 * k) d := fun idx =>
  let row : Fin (r + 1) := ⟨idx.val / (r + 1), Nat.div_lt_of_lt_mul idx.isLt⟩
  let col : Fin (r + 1) := ⟨idx.val % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
  findMonomialIdx (n := 2 * k) (d := d)
    (splitExp k (maskExp k (Fin.castLE hr row)) (maskExp k (Fin.castLE hr col))) (by
      rw [expSum_splitExp]
      have hu := expSum_maskExp_le k (Fin.castLE hr row)
      have hv := expSum_maskExp_le k (Fin.castLE hr col)
      omega)

/-- Explicit minor-determinant distinguisher `minorDetDAG F k d r hr hd` acting on the
coefficient vector `MonomialBound (2 * k) d` of a polynomial in `2 * k` variables of degree `≤ d`.
It extracts the top-left `(r + 1) × (r + 1)` submatrix of `partitionMatrix k` and feeds it
into `birdDetDAG F (r + 1)`. -/
def minorDetDAG (F : Type) [CommRing F] (k d r : Nat) (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) :
    ArithDAG F (monomialDim (2 * k) d) :=
  (birdDetDAG F (r + 1)).reindexVars (minorDetVarMap k d r hr hd)

/-- Exact evaluation of `minorDetDAG` on `coeffVec (2 * k) d P`: it equals the determinant
of the top-left `(r + 1) × (r + 1)` minor of `partitionMatrix k P`. -/
theorem minorDetDAG_eval_eq_det (F : Type) [CommRing F] (k d r : Nat)
    (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) (P : MvPolynomial (Fin (2 * k)) F) :
    (minorDetDAG F k d r hr hd).eval (coeffVec (2 * k) d P) =
      ((partitionMatrix k P).submatrix (Fin.castLE hr) (Fin.castLE hr)).det := by
  change ((birdDetDAG F (r + 1)).reindexVars (minorDetVarMap k d r hr hd)).evalRing (RingHom.id F)
      (coeffVec (2 * k) d P) = _
  rw [(ArithDAG.reindexVars_spec (minorDetVarMap k d r hr hd) (birdDetDAG F (r + 1))).2.2.2]
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    (partitionMatrix k P).submatrix (Fin.castLE hr) (Fin.castLE hr)
  have hflat : (coeffVec (2 * k) d P ∘ minorDetVarMap k d r hr hd) = flatMat A := by
    funext idx
    dsimp only [Function.comp_apply, minorDetVarMap, flatMat]
    rw [coeffVec, monomialExp_findMonomialIdx]
    rfl
  rw [hflat]
  exact (birdDetDAG_spec F (r + 1)).2.2.2 (RingHom.id F) A

/-- Algebraic Naturalization of Rank-Based Lower Bounds (`rankMethod_is_algebraic_natural_proof`):
For any target rank bound `r + 1 ≤ 2 ^ k` and degree bound `2 * k ≤ d`, `minorDetDAG` yields a
distinguisher polynomial `D := (minorDetDAG F k d r hr hd).toMvPoly` over coefficient space
`MonomialBound (2 * k) d` satisfying all three properties of an Algebraic Natural Proof against
`SetMultilinearCirc` of size `≤ r`:
1. **Non-Zero (Zariski-Large):** `D` evaluates to `1 ≠ 0` on `coeffVec (2 * k) d (diagProdPoly k F)`
   (so `D ≠ 0` over any `[Field F]`);
2. **Constructive:** `D` has an explicit `ArithDAG` of `size ≤ 4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2`
   and formal degree `≤ r + 1`;
3. **Useful:** `D` vanishes on `coeffVec (2 * k) d C.toMvPoly` for every `SetMultilinearCirc` with `C.size ≤ r`. -/
theorem rankMethod_is_algebraic_natural_proof (F : Type) [Field F] (k d r : Nat)
    (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) :
    let D := minorDetDAG F k d r hr hd
    HasAlgCircuitSize F (monomialDim (2 * k) d) D.toMvPoly
      (4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2) (r + 1) ∧
    MvPolynomial.eval (coeffVec (2 * k) d (diagProdPoly k F)) D.toMvPoly = 1 ∧
    D.toMvPoly ≠ 0 ∧
    ∀ C : SetMultilinearCirc F k, C.size ≤ r →
      MvPolynomial.eval (coeffVec (2 * k) d C.toMvPoly) D.toMvPoly = 0 := by
  intro D
  have hspec := birdDetDAG_spec F (r + 1)
  have hrx := ArithDAG.reindexVars_spec (minorDetVarMap k d r hr hd) (birdDetDAG F (r + 1))
  have hwf : D.WellFormed := hrx.1 hspec.1
  have hsz : D.size ≤ 4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2 := by
    dsimp only [D, minorDetDAG]
    rw [hrx.2.1]
    exact hspec.2.1
  have hdg : D.degree ≤ r + 1 := by
    dsimp only [D, minorDetDAG]
    rw [hrx.2.2.1]
    exact hspec.2.2.1
  have hdiag : MvPolynomial.eval (coeffVec (2 * k) d (diagProdPoly k F)) D.toMvPoly = 1 := by
    rw [ArithDAG.eval_toMvPoly, minorDetDAG_eval_eq_det, partitionMatrix_diagProdPoly]
    have hsub : ((1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F).submatrix
        (Fin.castLE hr) (Fin.castLE hr)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hsub, Matrix.det_one]
  refine ⟨⟨D, hwf, hsz, hdg, rfl⟩, hdiag, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hdiag
    exact zero_ne_one hdiag
  · intro C hC
    rw [ArithDAG.eval_toMvPoly, minorDetDAG_eval_eq_det]
    exact submatrix_det_eq_zero_of_rank_le ((setMultilinear_rank_le_size C).trans hC) _ _

end PNP.AlgebraicNaturalProofsCore
