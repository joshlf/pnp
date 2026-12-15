/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB23PolyhedralCircuitsCore

/-!
# Borgwardt-Brugger (2024): Homogenization and Balas Disjunctive Core

Purely rational (`ℚ`/`ℤ`/`ℕ`) formalization of the structural circuit corollaries, homogenization,
and guarded Balas disjunctive extension from Sections 2, 3.2, and 4.2 of Steffen Borgwardt and
Matthias Brugger, *Circuits in Extended Formulations*
(*Discrete Optimization* 54:100825, 2024, DOI `10.1016/j.disopt.2024.100825`).

## Contents
1. **Structural Inheritance Corollaries:**
   - Orthogonal projection invariance (`cor2_orthogonal_proj`, Corollary 2).
   - Standard-form slack lifting (`stdFormSys`, `stdFormPoly`, `cor3_standard_form_slack`,
     Corollary 3).
2. **Homogenization (`Section 3.2`):**
   - Homogenization linear system and cone (`homSys`, `homPoly`), pointedness equivalence
     (`homSys_isPointed_iff`), basic-solution support characterization
     (`lemma6_basicSol_iff_support_minimal`, Lemma 6), and homogenized circuits
     (`lemma7_homSys_circuits`, `lemma7_homPoly_circuits`,
     `lemma7_minimal_basicSols_in_hom_circuits`, Lemma 7).
3. **Compact Guarded Balas Disjunctive Extension (`Section 4.2`):**
   - Disjunctive system and polyhedron (`balasSys`, `balasPoly`), compact projection theorem
     (`prop2_balas_compact`, guarded Proposition 2), and circuit characterization at both system
     and minimal-description levels (`lemma10_balasSys_circuits`,
     `isPolyCircuit_imp_isCircuit_of_linSys`, `lemma10_balasPoly_circuits`, Lemma 10).
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BB23HomogenizationAndBalasCore

open PNP.RationalPolyhedronBitSizeCore PNP.BB23PolyhedralCircuitsCore

section StructuralCorollariesAndHomBalas

/-! ## Section 1: Corollaries 2-3, Homogenization (Lemmas 6-7), and Balas (Proposition 2, Lemma 10) -/

/-- The coordinate-embedding slice `{z : Fin (n + k) → ℚ | splitLeft z ∈ P ∧ splitRight z = b0}`
is affinely isomorphic to `P` via orthogonal projection `splitLeft`, preserving `affDim` and
polyhedral circuits (Corollary 2). -/
theorem cor2_orthogonal_proj {n k : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P)
    (hneP : P.Nonempty) (b0 : Fin k → ℚ) :
    let Q : Set (Fin (n + k) → ℚ) := {z | splitLeft z ∈ P ∧ splitRight z = b0}
    IsRationalPolyhedron Q ∧ Q.Nonempty ∧
      splitLeftLM n k '' Q = P ∧
      Set.InjOn (splitLeftLM n k) Q ∧
      affDim Q = affDim P ∧
      (∀ g : Fin (n + k) → ℚ, splitRight g = 0 →
        (IsPolyCircuit Q g ↔ IsPolyCircuit P (splitLeft g))) ∧
      (∀ g : Fin (n + k) → ℚ, IsPolyCircuit Q g → IsPolyCircuit P (splitLeft g)) ∧
      (∀ g' : Fin n → ℚ, IsPolyCircuit P g' → IsPolyCircuit Q (joinVec g' 0)) := by
  intro Q
  obtain ⟨m, M, r, hP_eq⟩ := hP
  let M' : Matrix (Fin (m + (k + k))) (Fin (n + k)) ℚ :=
    Matrix.of fun r_idx c_idx =>
      if h1 : r_idx.val < m then
        if h2 : c_idx.val < n then M ⟨r_idx.val, h1⟩ ⟨c_idx.val, h2⟩ else 0
      else
        let j := r_idx.val - m
        if hj1 : j < k then
          if hj2 : c_idx.val = n + j then 1 else 0
        else
          if hj3 : c_idx.val = n + (j - k) then (-1) else 0
  let r' : Fin (m + (k + k)) → ℚ := fun r_idx =>
    if h1 : r_idx.val < m then r ⟨r_idx.val, h1⟩
    else
      let j := r_idx.val - m
      if hj1 : j < k then b0 ⟨j, hj1⟩
      else -b0 ⟨j - k, by omega⟩
  have hQ_rat : IsRationalPolyhedron Q := by
    refine ⟨m + (k + k), M', r', ?_⟩
    ext z
    simp only [Q, hP_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzP, hzb⟩ row
      change (∑ c : Fin (n + k), M' row c * z c) ≤ r' row
      by_cases h1 : row.val < m
      · have hsplit : (∑ c : Fin (n + k), M' row c * z c) =
            (M *ᵥ splitLeft z) ⟨row.val, h1⟩ := by
          rw [Fin.sum_univ_add]
          have hs1 : (∑ i : Fin n, M' row (Fin.castAdd k i) * z (Fin.castAdd k i)) =
              (M *ᵥ splitLeft z) ⟨row.val, h1⟩ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [M', Matrix.of_apply, h1, i.isLt, splitLeft]
          have hs2 : (∑ j : Fin k, M' row (Fin.natAdd n j) * z (Fin.natAdd n j)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hn : ¬ (n + j.val < n) := by omega
            simp [M', Matrix.of_apply, h1, hn]
          rw [hs1, hs2, add_zero]
        rw [hsplit]
        simp only [r', h1, ↓reduceDIte]
        exact hzP ⟨row.val, h1⟩
      · have hj : row.val - m < k + k := by omega
        by_cases hj1 : row.val - m < k
        · have hrow : (∑ c : Fin (n + k), M' row c * z c) =
              z ⟨n + (row.val - m), by omega⟩ := by
            rw [Finset.sum_eq_single ⟨n + (row.val - m), by omega⟩]
            · simp [M', Matrix.of_apply, h1, hj1]
            · intro c _ hne
              have hne' : c.val ≠ n + (row.val - m) := fun h => hne (Fin.ext h)
              simp [M', Matrix.of_apply, h1, hj1, hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hzb_j : z ⟨n + (row.val - m), by omega⟩ = b0 ⟨row.val - m, hj1⟩ := by
            have := congrFun hzb ⟨row.val - m, hj1⟩
            simpa [splitRight, Fin.natAdd] using this
          rw [hrow, hzb_j]
          simp [r', h1, hj1]
        · have hrow : (∑ c : Fin (n + k), M' row c * z c) =
              -z ⟨n + (row.val - m - k), by omega⟩ := by
            rw [Finset.sum_eq_single ⟨n + (row.val - m - k), by omega⟩]
            · simp [M', Matrix.of_apply, h1, hj1]
            · intro c _ hne
              have hne' : c.val ≠ n + (row.val - m - k) := fun h => hne (Fin.ext h)
              simp [M', Matrix.of_apply, h1, hj1, hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hzb_j : z ⟨n + (row.val - m - k), by omega⟩ = b0 ⟨row.val - m - k, by omega⟩ := by
            have := congrFun hzb ⟨row.val - m - k, by omega⟩
            simpa [splitRight, Fin.natAdd] using this
          rw [hrow, hzb_j]
          simp [r', h1, hj1]
    · intro hM'
      refine ⟨fun i => ?_, funext fun j => ?_⟩
      · have hrow := hM' ⟨i.val, by omega⟩
        change (∑ c : Fin (n + k), M' ⟨i.val, by omega⟩ c * z c) ≤ r' ⟨i.val, by omega⟩ at hrow
        have hsplit : (∑ c : Fin (n + k), M' ⟨i.val, by omega⟩ c * z c) =
            (M *ᵥ splitLeft z) i := by
          rw [Fin.sum_univ_add]
          have hs1 : (∑ c : Fin n, M' ⟨i.val, by omega⟩ (Fin.castAdd k c) *
              z (Fin.castAdd k c)) = (M *ᵥ splitLeft z) i := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [M', Matrix.of_apply, i.isLt, c.isLt, splitLeft]
          have hs2 : (∑ c : Fin k, M' ⟨i.val, by omega⟩ (Fin.natAdd n c) *
              z (Fin.natAdd n c)) = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            have hn : ¬ (n + c.val < n) := by omega
            simp [M', Matrix.of_apply, i.isLt, hn]
          rw [hs1, hs2, add_zero]
        rw [hsplit] at hrow
        simpa [r', i.isLt] using hrow
      · have h1 := hM' ⟨m + j.val, by omega⟩
        have h2 := hM' ⟨m + k + j.val, by omega⟩
        change (∑ c : Fin (n + k), M' ⟨m + j.val, by omega⟩ c * z c) ≤ r' ⟨m + j.val, by omega⟩ at h1
        change (∑ c : Fin (n + k), M' ⟨m + k + j.val, by omega⟩ c * z c) ≤
            r' ⟨m + k + j.val, by omega⟩ at h2
        have hn1 : ¬ (m + j.val < m) := by omega
        have hn2 : ¬ (m + k + j.val < m) := by omega
        have hk1 : m + j.val - m < k := by omega
        have hk2 : ¬ (m + k + j.val - m < k) := by omega
        have hs1 : (∑ c : Fin (n + k), M' ⟨m + j.val, by omega⟩ c * z c) =
            z ⟨n + j.val, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨n + j.val, by omega⟩]
          · simp [M', Matrix.of_apply, hn1]
          · intro c _ hne
            have hne' : c.val ≠ n + j.val := fun h => hne (Fin.ext h)
            simp [M', Matrix.of_apply, hn1, hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs2 : (∑ c : Fin (n + k), M' ⟨m + k + j.val, by omega⟩ c * z c) =
            -z ⟨n + j.val, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨n + j.val, by omega⟩]
          · have heq : n + j.val = n + (m + k + j.val - m - k) := by omega
            simp [M', Matrix.of_apply, hn2, hk2, heq]
          · intro c _ hne
            have hne' : c.val ≠ n + (m + k + j.val - m - k) := by
              intro h; apply hne; ext; dsimp; omega
            simp [M', Matrix.of_apply, hn2, hk2, hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hr1 : r' ⟨m + j.val, by omega⟩ = b0 j := by
          simp [r', hn1]
        have hr2 : r' ⟨m + k + j.val, by omega⟩ = -b0 j := by
          have hj_eq : (⟨m + k + j.val - m - k, by omega⟩ : Fin k) = j := by
            ext; simp; omega
          simp [r', hn2, hk2, hj_eq]
        rw [hs1, hr1] at h1
        rw [hs2, hr2] at h2
        change splitRight z j = b0 j
        have hle : splitRight z j = z ⟨n + j.val, by omega⟩ := rfl
        rw [hle]
        linarith
  have hQ_ne : Q.Nonempty := by
    rcases hneP with ⟨x0, hx0⟩
    exact ⟨joinVec x0 b0, by simp [Q, hx0]⟩
  have hImg : (fun z => splitLeftLM n k z + (0 : Fin n → ℚ)) '' Q = P := by
    ext x
    simp only [Set.mem_image, add_zero, Q, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hzP, _⟩, rfl⟩; change splitLeft z ∈ P at hzP; exact hzP
    · intro hx
      refine ⟨joinVec x b0, ⟨?_, splitRight_joinVec x b0⟩, ?_⟩
      · simpa using hx
      · change splitLeft (joinVec x b0) = x; simp
  have hInj : Set.InjOn (fun z => splitLeftLM n k z + (0 : Fin n → ℚ)) Q := by
    rintro z1 ⟨_, hz1b⟩ z2 ⟨_, hz2b⟩ hEq
    simp only [add_zero] at hEq
    rw [← joinVec_split z1, ← joinVec_split z2, hz1b, hz2b]
    change joinVec (splitLeftLM n k z1) b0 = joinVec (splitLeftLM n k z2) b0
    rw [hEq]
  have hP_rat : IsRationalPolyhedron P := ⟨m, M, r, hP_eq⟩
  have hL2 := lemma2_affIso_circuits hQ_rat hQ_ne hP_rat hneP (splitLeftLM n k) 0 hImg hInj
  have hImg' : splitLeftLM n k '' Q = P := by simpa using hImg
  have hInj' : Set.InjOn (splitLeftLM n k) Q := by simpa using hInj
  have haff_Q : ∀ g : Fin (n + k) → ℚ, splitRight g = 0 →
      (IsPolyCircuit Q g ↔ IsPolyCircuit P (splitLeft g)) := by
    intro g hrg
    rcases hneP with ⟨x0, hx0⟩
    let z0 : Fin (n + k) → ℚ := joinVec x0 b0
    have hz0Q : z0 ∈ Q := by simp [Q, z0, hx0]
    by_cases h_aff : g ∈ affDir Q
    · exact hL2.2.1 g h_aff
    · constructor
      · intro hgQ; exact hL2.2.2.1 g hgQ
      · intro hgP
        obtain ⟨gQ, hgQ, hgQ_eq⟩ := hL2.2.2.2 (splitLeft g) hgP
        have hsplitQ : splitRight gQ = 0 := by
          obtain ⟨pQ, qQ, SQ, hminQ, hcg⟩ := hgQ
          have hgQ_aff : gQ ∈ affDir Q := by rw [← hminQ.ker_eq_affDir]; exact hcg.1
          have hsub : affDir Q ≤ LinearMap.ker (splitRightLM n k) := by
            intro w hw
            change splitRight w = 0
            induction hw using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨a, ha, b, hb, rfl⟩
              ext j; change a (Fin.natAdd n j) - b (Fin.natAdd n j) = 0
              have ha' := congrFun ha.2 j; have hb' := congrFun hb.2 j
              change a (Fin.natAdd n j) = b0 j at ha'
              change b (Fin.natAdd n j) = b0 j at hb'
              linarith
            | zero => simp
            | add _ _ _ _ ha hb => simp [ha, hb]
            | smul r _ _ ha => simp [ha]
          exact hsub hgQ_aff
        have heq_g : gQ = g := by
          rw [← joinVec_split gQ, ← joinVec_split g, hsplitQ, hrg]
          change joinVec (splitLeftLM n k gQ) 0 = joinVec (splitLeft g) 0
          rw [hgQ_eq]
        exact heq_g ▸ hgQ
  refine ⟨hQ_rat, hQ_ne, hImg', hInj', hL2.1, haff_Q, hL2.2.2.1, fun g' hg' => ?_⟩
  exact (haff_Q (joinVec g' 0) (splitRight_joinVec g' 0)).mpr (by simpa using hg')

/-- Standard-form slack lifting of a linear system `S : LinSys p q n` to `LinSys (p + q) q (n + q)`:
variables are `(x, s) ∈ ℚ^n × ℚ^q` with `Ax = b`, `Bx + s = d`, and `s ≥ 0`. -/
def stdFormSys {p q n : ℕ} (S : LinSys p q n) : LinSys (p + q) q (n + q) where
  A := Matrix.of fun i j =>
    if hi : i.val < p then
      if hj : j.val < n then S.A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      let r : ℕ := i.val - p
      if hj : j.val < n then S.B ⟨r, by omega⟩ ⟨j.val, hj⟩
      else if j.val - n = r then 1 else 0
  b := fun i =>
    if hi : i.val < p then S.b ⟨i.val, hi⟩ else S.d ⟨i.val - p, by omega⟩
  B := Matrix.of fun i j =>
    if hj : n ≤ j.val then if j.val - n = i.val then (-1) else 0 else 0
  d := 0

/-- The standard-form slack polyhedron `{(x, s) | Ax = b ∧ Bx + s = d ∧ s ≥ 0}` in `ℚ^{n + q}`. -/
def stdFormPoly {p q n : ℕ} (S : LinSys p q n) : Set (Fin (n + q) → ℚ) :=
  {z | S.A *ᵥ splitLeft z = S.b ∧
       S.B *ᵥ splitLeft z + splitRight z = S.d ∧
       ∀ i : Fin q, 0 ≤ splitRight z i}

/-- Evaluating the equality matrix of `stdFormSys S` on `(x, s)`. -/
theorem stdFormSys_mulVec_A {p q n : ℕ} (S : LinSys p q n) (z : Fin (n + q) → ℚ) :
    (∀ i : Fin p, ((stdFormSys S).A *ᵥ z) (Fin.castAdd q i) = (S.A *ᵥ splitLeft z) i) ∧
    (∀ i : Fin q, ((stdFormSys S).A *ᵥ z) (Fin.natAdd p i) =
      (S.B *ᵥ splitLeft z) i + splitRight z i) := by
  constructor
  · intro i
    change (∑ c : Fin (n + q), (stdFormSys S).A (Fin.castAdd q i) c * z c) = _
    rw [Fin.sum_univ_add]
    have hs1 : (∑ j : Fin n, (stdFormSys S).A (Fin.castAdd q i) (Fin.castAdd q j) *
        z (Fin.castAdd q j)) = (S.A *ᵥ splitLeft z) i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [stdFormSys, i.isLt, j.isLt, splitLeft]
    have hs2 : (∑ j : Fin q, (stdFormSys S).A (Fin.castAdd q i) (Fin.natAdd n j) *
        z (Fin.natAdd n j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hn : ¬ (n + j.val < n) := by omega
      simp [stdFormSys, i.isLt, hn]
    rw [hs1, hs2, add_zero]
  · intro i
    change (∑ c : Fin (n + q), (stdFormSys S).A (Fin.natAdd p i) c * z c) = _
    rw [Fin.sum_univ_add]
    have hp : ¬ (p + i.val < p) := by omega
    have hi_eq : (⟨p + i.val - p, by omega⟩ : Fin q) = i := by ext; dsimp; omega
    have hs1 : (∑ j : Fin n, (stdFormSys S).A (Fin.natAdd p i) (Fin.castAdd q j) *
        z (Fin.castAdd q j)) = (S.B *ᵥ splitLeft z) i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [stdFormSys, Matrix.of_apply, hp, j.isLt, splitLeft]
    have hs2 : (∑ j : Fin q, (stdFormSys S).A (Fin.natAdd p i) (Fin.natAdd n j) *
        z (Fin.natAdd n j)) = splitRight z i := by
      rw [Finset.sum_eq_single i]
      · have hn : ¬ (n + i.val < n) := by omega
        simp [stdFormSys, Matrix.of_apply, hp, hn, splitRight]
      · intro j _ hne
        have hn : ¬ (n + j.val < n) := by omega
        have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
        simp [stdFormSys, Matrix.of_apply, hp, hn, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2]

/-- Evaluating the inequality matrix of `stdFormSys S` on `(x, s)`. -/
@[simp] theorem stdFormSys_mulVec_B {p q n : ℕ} (S : LinSys p q n) (z : Fin (n + q) → ℚ)
    (i : Fin q) : ((stdFormSys S).B *ᵥ z) i = -splitRight z i := by
  change (∑ c : Fin (n + q), (stdFormSys S).B i c * z c) = -splitRight z i
  rw [Fin.sum_univ_add]
  have hs1 : (∑ j : Fin n, (stdFormSys S).B i (Fin.castAdd q j) * z (Fin.castAdd q j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : ¬ (n ≤ j.val) := by omega
    simp [stdFormSys, Matrix.of_apply, hn]
  have hs2 : (∑ j : Fin q, (stdFormSys S).B i (Fin.natAdd n j) * z (Fin.natAdd n j)) =
      -splitRight z i := by
    rw [Finset.sum_eq_single i]
    · have hn : n ≤ n + i.val := by omega
      simp [stdFormSys, Matrix.of_apply, hn, splitRight]
    · intro j _ hne
      have hn : n ≤ n + j.val := by omega
      have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
      simp [stdFormSys, Matrix.of_apply, hn, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hs1, hs2, zero_add]

/-- `(stdFormSys S).poly = stdFormPoly S`. -/
theorem stdFormSys_poly {p q n : ℕ} (S : LinSys p q n) :
    (stdFormSys S).poly = stdFormPoly S := by
  ext z
  simp only [LinSys.poly, stdFormPoly, Set.mem_ofPred_eq]
  have hA := stdFormSys_mulVec_A S z
  constructor
  · rintro ⟨hzA, hzB⟩
    refine ⟨funext fun i => ?_, funext fun i => ?_, fun i => ?_⟩
    · have := congrFun hzA (Fin.castAdd q i)
      rw [hA.1 i] at this
      simpa [stdFormSys, i.isLt] using this
    · have := congrFun hzA (Fin.natAdd p i)
      rw [hA.2 i] at this
      have hp : ¬ (p + i.val < p) := by omega
      simpa [stdFormSys, hp] using this
    · have := hzB i
      rw [stdFormSys_mulVec_B] at this
      change -splitRight z i ≤ 0 at this
      linarith
  · rintro ⟨hzA, hzB, hznn⟩
    refine ⟨funext fun r => ?_, fun i => ?_⟩
    · induction r using Fin.addCases with
      | left i =>
        rw [hA.1 i, congrFun hzA i]
        simp [stdFormSys, i.isLt]
      | right i =>
        rw [hA.2 i, ← Pi.add_apply, congrFun hzB i]
        have hp : ¬ (p + i.val < p) := by omega
        simp [stdFormSys, hp]
    · rw [stdFormSys_mulVec_B]
      change -splitRight z i ≤ 0
      linarith [hznn i]

/-- Introducing non-negative slack variables `s` in `stdFormSys S` preserves pointedness:
`(x, s) ∈ ker A_std ∩ ker B_std` forces `s = 0`, `A x = 0`, and `B x = 0`, so `stdFormSys S`
is pointed iff `S` is pointed. -/
theorem stdFormSys_isPointed_iff {p q n : ℕ} (S : LinSys p q n) :
    IsPointed (stdFormSys S) ↔ IsPointed S := by
  constructor
  · intro hpt x hxA hxB
    let z := joinVec x (0 : Fin q → ℚ)
    have hzA : (stdFormSys S).A *ᵥ z = 0 := by
      ext r
      induction r using Fin.addCases with
      | left i =>
        rw [(stdFormSys_mulVec_A S z).1 i]
        simp [z, hxA]
      | right i =>
        rw [(stdFormSys_mulVec_A S z).2 i]
        simp [z, hxB]
    have hzB : (stdFormSys S).B *ᵥ z = 0 := by
      ext i; rw [stdFormSys_mulVec_B]; simp [z]
    have hz0 := hpt z hzA hzB
    have hx0 := congrArg splitLeft hz0
    simpa [z] using hx0
  · intro hpt z hzA hzB
    have hsr : splitRight z = 0 := by
      ext i
      change splitRight z i = 0
      have hi := congrFun hzB i
      rw [stdFormSys_mulVec_B] at hi
      change -splitRight z i = 0 at hi
      linarith
    have hxA : S.A *ᵥ splitLeft z = 0 := by
      ext i
      change (S.A *ᵥ splitLeft z) i = 0
      have hi := congrFun hzA (Fin.castAdd q i)
      rw [(stdFormSys_mulVec_A S z).1 i] at hi
      exact hi
    have hxB : S.B *ᵥ splitLeft z = 0 := by
      ext i
      change (S.B *ᵥ splitLeft z) i = 0
      have hi := congrFun hzA (Fin.natAdd p i)
      rw [(stdFormSys_mulVec_A S z).2 i] at hi
      change (S.B *ᵥ splitLeft z) i + splitRight z i = 0 at hi
      have hsi : splitRight z i = 0 := congrFun hsr i
      linarith
    have hsl : splitLeft z = 0 := hpt (splitLeft z) hxA hxB
    rw [← joinVec_split z, hsl, hsr, joinVec_zero]

/-- Standard-form slack lifting `x ↦ (x, d - B x)` is an affine isomorphism between `S.poly`
and `stdFormPoly S`, giving an exact bijection on polyhedral circuits (Corollary 3). -/
theorem cor3_standard_form_slack {p q n : ℕ} (S : LinSys p q n) (hne : S.poly.Nonempty) :
    IsRationalPolyhedron (stdFormPoly S) ∧ (stdFormPoly S).Nonempty ∧
      splitLeftLM n q '' stdFormPoly S = S.poly ∧
      Set.InjOn (splitLeftLM n q) (stdFormPoly S) ∧
      affDim (stdFormPoly S) = affDim S.poly ∧
      (∀ g : Fin (n + q) → ℚ, (S.B *ᵥ splitLeft g + splitRight g = 0) →
        (IsPolyCircuit (stdFormPoly S) g ↔ IsPolyCircuit S.poly (splitLeft g))) ∧
      (∀ g : Fin (n + q) → ℚ, IsPolyCircuit (stdFormPoly S) g → IsPolyCircuit S.poly (splitLeft g)) ∧
      (∀ g' : Fin n → ℚ, IsPolyCircuit S.poly g' →
        IsPolyCircuit (stdFormPoly S) (joinVec g' (-(S.B *ᵥ g')))) := by
  have hQ_rat : IsRationalPolyhedron (stdFormPoly S) := by
    rw [← stdFormSys_poly]; exact (stdFormSys S).isRationalPolyhedron
  have hQ_ne : (stdFormPoly S).Nonempty := by
    rcases hne with ⟨x0, hx0⟩
    refine ⟨joinVec x0 (S.d - S.B *ᵥ x0), ?_⟩
    refine ⟨by simpa using hx0.1, ?_, fun i => ?_⟩
    · ext i; simp
    · simp only [splitRight_joinVec, Pi.sub_apply]
      linarith [hx0.2 i]
  have hImg : (fun z => splitLeftLM n q z + (0 : Fin n → ℚ)) '' stdFormPoly S = S.poly := by
    ext x
    simp only [Set.mem_image, add_zero, stdFormPoly, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hzA, hzB, hznn⟩, rfl⟩
      refine ⟨hzA, fun i => ?_⟩
      have hi := congrFun hzB i
      have hsi := hznn i
      change (S.B *ᵥ splitLeftLM n q z) i + splitRight z i = S.d i at hi
      linarith
    · intro hx
      refine ⟨joinVec x (S.d - S.B *ᵥ x), ⟨by simpa using hx.1, by ext i; simp, fun i => ?_⟩, ?_⟩
      · simp only [splitRight_joinVec, Pi.sub_apply]; linarith [hx.2 i]
      · change splitLeft (joinVec x (S.d - S.B *ᵥ x)) = x; simp
  have hInj : Set.InjOn (fun z => splitLeftLM n q z + (0 : Fin n → ℚ)) (stdFormPoly S) := by
    rintro z1 ⟨_, hz1B, _⟩ z2 ⟨_, hz2B, _⟩ hEq
    simp only [add_zero] at hEq
    have hs_eq : splitRight z1 = splitRight z2 := by
      ext i
      have h1 := congrFun hz1B i
      have h2 := congrFun hz2B i
      change (S.B *ᵥ splitLeftLM n q z1) i + splitRight z1 i = S.d i at h1
      change (S.B *ᵥ splitLeftLM n q z2) i + splitRight z2 i = S.d i at h2
      rw [hEq] at h1
      linarith
    rw [← joinVec_split z1, ← joinVec_split z2, hs_eq]
    change joinVec (splitLeftLM n q z1) (splitRight z2) =
      joinVec (splitLeftLM n q z2) (splitRight z2)
    rw [hEq]
  have hL2 := lemma2_affIso_circuits hQ_rat hQ_ne S.isRationalPolyhedron hne (splitLeftLM n q) 0 hImg hInj
  have hImg' : splitLeftLM n q '' stdFormPoly S = S.poly := by simpa using hImg
  have hInj' : Set.InjOn (splitLeftLM n q) (stdFormPoly S) := by simpa using hInj
  have hAffEq : ∀ g : Fin (n + q) → ℚ, g ∈ affDir (stdFormPoly S) →
      S.B *ᵥ splitLeft g + splitRight g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, ha, b, hb, rfl⟩
      ext i
      change (S.B *ᵥ (splitLeft a - splitLeft b)) i + (splitRight a - splitRight b) i = 0
      have haB := congrFun ha.2.1 i
      have hbB := congrFun hb.2.1 i
      change (S.B *ᵥ splitLeft a) i + splitRight a i = S.d i at haB
      change (S.B *ᵥ splitLeft b) i + splitRight b i = S.d i at hbB
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
      linarith
    | zero => simp
    | add u v _ _ ha hb =>
      ext i
      change (S.B *ᵥ (splitLeft u + splitLeft v)) i + (splitRight u + splitRight v) i = 0
      have ha' := congrFun ha i
      have hb' := congrFun hb i
      change (S.B *ᵥ splitLeft u) i + splitRight u i = 0 at ha'
      change (S.B *ᵥ splitLeft v) i + splitRight v i = 0 at hb'
      rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
      linarith
    | smul c u _ ha =>
      ext i
      change (S.B *ᵥ (c • splitLeft u)) i + (c • splitRight u) i = 0
      have ha' := congrFun ha i
      change (S.B *ᵥ splitLeft u) i + splitRight u i = 0 at ha'
      have hs : (S.B *ᵥ (c • splitLeft u)) i + (c • splitRight u) i = 0 := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        calc c * (S.B *ᵥ splitLeft u) i + c * splitRight u i
            = c * ((S.B *ᵥ splitLeft u) i + splitRight u i) := by ring
          _ = 0 := by rw [ha', mul_zero]
      exact hs
  have hAff_iff : ∀ g : Fin (n + q) → ℚ, (S.B *ᵥ splitLeft g + splitRight g = 0) →
      (IsPolyCircuit (stdFormPoly S) g ↔ IsPolyCircuit S.poly (splitLeft g)) := by
    intro g hgs
    constructor
    · intro hgQ; exact hL2.2.2.1 g hgQ
    · intro hgP
      obtain ⟨gQ, hgQ, hgQ_eq⟩ := hL2.2.2.2 (splitLeft g) hgP
      have hgQ_aff : gQ ∈ affDir (stdFormPoly S) := by
        obtain ⟨_, _, SQ, hminQ, hcg⟩ := hgQ
        rw [← hminQ.ker_eq_affDir]; exact hcg.1
      have hgQ_rel := hAffEq gQ hgQ_aff
      have heq_g : gQ = g := by
        have hsl : splitLeft gQ = splitLeft g := hgQ_eq
        have hsr : splitRight gQ = splitRight g := by
          ext i
          have h1 := congrFun hgQ_rel i
          have h2 := congrFun hgs i
          simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
          rw [hsl] at h1
          linarith
        rw [← joinVec_split gQ, ← joinVec_split g, hsl, hsr]
      exact heq_g ▸ hgQ
  refine ⟨hQ_rat, hQ_ne, hImg', hInj', hL2.1, hAff_iff, hL2.2.2.1, fun g' hg' => ?_⟩
  have hgs : S.B *ᵥ splitLeft (joinVec g' (-(S.B *ᵥ g'))) +
      splitRight (joinVec g' (-(S.B *ᵥ g'))) = 0 := by simp
  exact (hAff_iff _ hgs).mpr (by simpa using hg')

/-- Typed homogenization concatenation `(t, x) ↦ Fin.cons t x` into `Fin (n + 1) → ℚ`. -/
def consVec {n : ℕ} (t : ℚ) (x : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.cons (α := fun _ => ℚ) t x

@[simp] private theorem consVec_apply_zero {n : ℕ} (t : ℚ) (x : Fin n → ℚ) :
    consVec t x 0 = t := rfl

@[simp] private theorem consVec_apply_succ {n : ℕ} (t : ℚ) (x : Fin n → ℚ) (i : Fin n) :
    consVec t x i.succ = x i := rfl

@[simp] private theorem tailVec_consVec {n : ℕ} (t : ℚ) (x : Fin n → ℚ) :
    tailVec (consVec t x) = x := rfl

@[simp] private theorem tailVec_zero {n : ℕ} : tailVec (0 : Fin (n + 1) → ℚ) = 0 := rfl

@[simp] private theorem consVec_head_tailVec {n : ℕ} (z : Fin (n + 1) → ℚ) :
    consVec (z 0) (tailVec z) = z := by
  ext k; induction k using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem consVec_dot {n : ℕ} (t : ℚ) (x : Fin n → ℚ) (z : Fin (n + 1) → ℚ) :
    consVec t x ⬝ᵥ z = t * z 0 + x ⬝ᵥ tailVec z := by
  rw [dotProduct_cons_split (consVec t x) z, consVec_apply_zero, tailVec_consVec]

/-- Homogenization of `S : LinSys p q n` in variables `(t, x) = consVec t x : Fin (n + 1) → ℚ`:
`Ax - tb = 0`, `Bx - td ≤ 0`, and `-t ≤ 0`. -/
def homSys {p q n : ℕ} (S : LinSys p q n) : LinSys p (q + 1) (n + 1) where
  A := Matrix.of fun i => consVec (-S.b i) (S.A i)
  b := 0
  B := Matrix.of fun j =>
    if hj : j.val < q then consVec (-S.d ⟨j.val, hj⟩) (S.B ⟨j.val, hj⟩)
    else consVec (-1) 0
  d := 0

/-- The homogenization cone `hom(P) = {(t, x) ∈ ℚ^{n+1} | t ≥ 0 ∧ A x = t b ∧ B x ≤ t d}`. -/
def homPoly {p q n : ℕ} (S : LinSys p q n) : Set (Fin (n + 1) → ℚ) :=
  {z | 0 ≤ z 0 ∧ S.A *ᵥ tailVec z = z 0 • S.b ∧
       ∀ i : Fin q, (S.B *ᵥ tailVec z) i ≤ z 0 * S.d i}

/-- Evaluating `(homSys S).A *ᵥ z` on `(t, x)`. -/
@[simp] theorem homSys_mulVec_A {p q n : ℕ} (S : LinSys p q n) (z : Fin (n + 1) → ℚ) :
    (homSys S).A *ᵥ z = S.A *ᵥ tailVec z - z 0 • S.b := by
  ext i
  change consVec (-S.b i) (S.A i) ⬝ᵥ z = (S.A *ᵥ tailVec z) i - z 0 * S.b i
  rw [consVec_dot]
  change -S.b i * z 0 + (S.A *ᵥ tailVec z) i = (S.A *ᵥ tailVec z) i - z 0 * S.b i
  ring

/-- Evaluating `(homSys S).B *ᵥ z` on `(t, x)`. -/
theorem homSys_mulVec_B {p q n : ℕ} (S : LinSys p q n) (z : Fin (n + 1) → ℚ) :
    (∀ i : Fin q, ((homSys S).B *ᵥ z) i.castSucc = (S.B *ᵥ tailVec z) i - z 0 * S.d i) ∧
    ((homSys S).B *ᵥ z) (Fin.last q) = -z 0 := by
  constructor
  · intro i
    change ((homSys S).B i.castSucc) ⬝ᵥ z = _
    have hi : i.castSucc.val < q := i.isLt
    have heq : (⟨i.castSucc.val, hi⟩ : Fin q) = i := Fin.ext rfl
    have hmat : (homSys S).B i.castSucc = consVec (-S.d i) (S.B i) := by
      change (if hj : i.castSucc.val < q then consVec (-S.d ⟨i.castSucc.val, hj⟩)
        (S.B ⟨i.castSucc.val, hj⟩) else consVec (-1) 0) = _
      split_ifs
      rw [heq]
    rw [hmat, consVec_dot]
    change -S.d i * z 0 + (S.B *ᵥ tailVec z) i = (S.B *ᵥ tailVec z) i - z 0 * S.d i
    ring
  · change ((homSys S).B (Fin.last q)) ⬝ᵥ z = _
    have hn : ¬ ((Fin.last q).val < q) := by simp
    have hmat : (homSys S).B (Fin.last q) = consVec (-1) 0 := by
      change (if hj : (Fin.last q).val < q then consVec (-S.d ⟨(Fin.last q).val, hj⟩)
        (S.B ⟨(Fin.last q).val, hj⟩) else consVec (-1) 0) = _
      split_ifs
      rfl
    rw [hmat, consVec_dot, zero_dotProduct, add_zero, neg_one_mul]

/-- `(homSys S).poly = homPoly S`. -/
theorem homSys_poly {p q n : ℕ} (S : LinSys p q n) : (homSys S).poly = homPoly S := by
  ext z
  simp only [LinSys.poly, homPoly, Set.mem_ofPred_eq]
  have hB := homSys_mulVec_B S z
  constructor
  · rintro ⟨hzA, hzB⟩
    rw [homSys_mulVec_A] at hzA
    refine ⟨?_, sub_eq_zero.mp hzA, fun i => ?_⟩
    · have := hzB (Fin.last q); rw [hB.2] at this; change -z 0 ≤ 0 at this; linarith
    · have := hzB i.castSucc; rw [hB.1 i] at this
      change (S.B *ᵥ tailVec z) i - z 0 * S.d i ≤ 0 at this; linarith
  · rintro ⟨ht, hAx, hBx⟩
    refine ⟨?_, fun j => ?_⟩
    · change (homSys S).A *ᵥ z = 0
      rw [homSys_mulVec_A, sub_eq_zero]; exact hAx
    · induction j using Fin.lastCases with
      | last => rw [hB.2]; change -z 0 ≤ 0; linarith
      | cast i => rw [hB.1 i]; change (S.B *ᵥ tailVec z) i - z 0 * S.d i ≤ 0; linarith [hBx i]

/-- `(homSys S).recCone = homPoly S`. -/
theorem homSys_recCone_eq_poly {p q n : ℕ} (S : LinSys p q n) :
    (homSys S).recCone = homPoly S := by
  rw [← homSys_poly]
  ext z
  simp [LinSys.recCone, LinSys.poly, homSys]

/-- `homSys S` is pointed iff `S` is pointed. -/
theorem homSys_isPointed_iff {p q n : ℕ} (S : LinSys p q n) :
    IsPointed (homSys S) ↔ IsPointed S := by
  constructor
  · intro hpt x hxA hxB
    have hz := hpt (consVec 0 x) (by rw [homSys_mulVec_A]; simp [hxA]) (by
      ext j
      induction j using Fin.lastCases with
      | last => rw [(homSys_mulVec_B S _).2]; simp
      | cast i => rw [(homSys_mulVec_B S _).1 i]; simp [hxB])
    have hxt := congrArg tailVec hz
    simpa using hxt
  · intro hpt z hzA hzB
    have hz0 : z 0 = 0 := by
      have := congrFun hzB (Fin.last q)
      rw [(homSys_mulVec_B S z).2] at this
      change -z 0 = 0 at this
      linarith
    have hxA : S.A *ᵥ tailVec z = 0 := by
      rw [homSys_mulVec_A, hz0, zero_smul, sub_zero] at hzA; exact hzA
    have hxB : S.B *ᵥ tailVec z = 0 := by
      ext i
      have hi := congrFun hzB i.castSucc
      rw [(homSys_mulVec_B S z).1 i, hz0, zero_mul, sub_zero] at hi
      exact hi
    have hxt : tailVec z = 0 := hpt (tailVec z) hxA hxB
    rw [← consVec_head_tailVec z, hz0, hxt]
    ext k; induction k using Fin.cases <;> simp [consVec]

/-- For any pointed system `S`, `v` with `A v = b` is a basic solution (`IsBasicSol S v`) iff
`supp (B *ᵥ v - d)` is inclusion-minimal among `{x | A x = b}`, i.e., `v` has inclusion-maximal
equality set among `aff(P)` (Lemma 6). -/
theorem lemma6_basicSol_iff_support_minimal {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S)
    {v : Fin n → ℚ} (hvA : S.A *ᵥ v = S.b) :
    IsBasicSol S v ↔
      ∀ x : Fin n → ℚ, S.A *ᵥ x = S.b → supp (S.B *ᵥ x - S.d) ⊆ supp (S.B *ᵥ v - S.d) → x = v := by
  constructor
  · intro hbas x hxA hsub
    have hyA : S.A *ᵥ (x - v) = 0 := by rw [Matrix.mulVec_sub, hxA, hvA, sub_self]
    have hyB : ∀ i : Fin q, (S.B *ᵥ v) i = S.d i → (S.B *ᵥ (x - v)) i = 0 := by
      intro i hi
      have hnot_v : i ∉ supp (S.B *ᵥ v - S.d) := by
        rw [mem_supp_iff, Pi.sub_apply]; push Not; exact sub_eq_zero.mpr hi
      have hnot_x : i ∉ supp (S.B *ᵥ x - S.d) := fun hm => hnot_v (hsub hm)
      rw [mem_supp_iff, Pi.sub_apply] at hnot_x; push Not at hnot_x
      rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero.mp hnot_x, hi, sub_self]
    exact sub_eq_zero.mp (hbas.2 (x - v) hyA hyB)
  · intro hmin
    refine ⟨hvA, fun y hyA hyB => ?_⟩
    by_contra hy0
    have hyB_ne : S.B *ᵥ y ≠ 0 := fun h0 => hy0 (hpt y hyA h0)
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin q, (S.B *ᵥ y) i0 ≠ 0 := by
      by_contra hno; push Not at hno; exact hyB_ne (funext hno)
    have hvi0 : (S.B *ᵥ v) i0 ≠ S.d i0 := fun heq => hi0 (hyB i0 heq)
    let t : ℚ := (S.d i0 - (S.B *ᵥ v) i0) / (S.B *ᵥ y) i0
    have ht_ne : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hvi0)) hi0
    let x : Fin n → ℚ := v + t • y
    have hxA : S.A *ᵥ x = S.b := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hvA, hyA, smul_zero, add_zero]
    have hsub : supp (S.B *ᵥ x - S.d) ⊆ supp (S.B *ᵥ v - S.d) := by
      intro i hi
      rw [mem_supp_iff, Pi.sub_apply] at hi ⊢
      intro hvi
      apply hi
      have hye : (S.B *ᵥ y) i = 0 := hyB i (sub_eq_zero.mp hvi)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hye, mul_zero,
        add_zero, sub_eq_zero.mp hvi, sub_self]
    have hxeq := hmin x hxA hsub
    have : t • y = 0 := by
      have := congrArg (fun w => w - v) hxeq
      simpa [x] using this
    rcases smul_eq_zero.mp this with ht0 | hy0'
    · exact ht_ne ht0
    · exact hy0 hy0'

/-- Complete circuit characterization of `homSys S`: circuits `(t, x)` are either `(0, g)` for
`g ∈ C(S)` or scalar multiples of `(1, v)` for `v ∈ B(S)`. -/
theorem lemma7_homSys_circuits {p q n : ℕ} (S : LinSys p q n) :
    (∀ v : Fin n → ℚ, S.A *ᵥ v = S.b → (IsBasicSol S v ↔ IsCircuit (homSys S) (consVec 1 v))) ∧
    (∀ g : Fin n → ℚ, IsCircuit S g ↔ IsCircuit (homSys S) (consVec 0 g)) ∧
    (∀ h : Fin (n + 1) → ℚ, IsCircuit (homSys S) h →
      (h 0 = 0 ∧ IsCircuit S (tailVec h)) ∨
      (h 0 ≠ 0 ∧ IsBasicSol S ((h 0)⁻¹ • tailVec h))) := by
  have h1 : ∀ v : Fin n → ℚ, S.A *ᵥ v = S.b →
      (IsBasicSol S v ↔ IsCircuit (homSys S) (consVec 1 v)) := by
    intro v hvA
    constructor
    · intro hbas
      refine ⟨by rw [homSys_mulVec_A]; simp [hvA], ?_, fun y hyA hy0 hsub => ?_⟩
      · intro h0; have := congrFun h0 0; simp at this
      · rw [homSys_mulVec_A] at hyA; have hyAx := sub_eq_zero.mp hyA
        have hy_act : ∀ i : Fin q, (S.B *ᵥ v) i = S.d i → (S.B *ᵥ tailVec y) i = y 0 * S.d i := by
          intro i hi
          have hnot_v : i.castSucc ∉ supp ((homSys S).B *ᵥ consVec 1 v) := by
            rw [mem_supp_iff, (homSys_mulVec_B S _).1 i]; push Not; simp [hi]
          have hnot_y := fun hm => hnot_v (hsub hm)
          rw [mem_supp_iff, (homSys_mulVec_B S y).1 i] at hnot_y
          have hnot_y' : ¬ ((S.B *ᵥ tailVec y) i - y 0 * S.d i ≠ 0) := hnot_y
          push Not at hnot_y'
          exact sub_eq_zero.mp hnot_y'
        by_cases hyz : y 0 = 0
        · rw [hyz, zero_smul] at hyAx
          have hyt0 : tailVec y = 0 := hbas.2 (tailVec y) hyAx fun i hi => by
            simpa [hyz] using hy_act i hi
          exfalso; apply hy0
          rw [← consVec_head_tailVec y, hyz, hyt0]
          ext k; induction k using Fin.cases <;> simp [consVec]
        · let v' := (y 0)⁻¹ • tailVec y
          have hv'A : S.A *ᵥ v' = S.b := by
            rw [Matrix.mulVec_smul, hyAx, smul_smul, inv_mul_cancel₀ hyz, one_smul]
          have hdiff : v' - v = 0 := hbas.2 (v' - v) (by rw [Matrix.mulVec_sub, hv'A, hvA, sub_self])
            fun i hi => by
              rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
              simp only [v', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              rw [hy_act i hi, hi]
              field_simp [hyz]
          have hv'_eq : tailVec y = y 0 • v := by
            have := sub_eq_zero.mp hdiff
            calc tailVec y = y 0 • v' := by simp [v', smul_smul, mul_inv_cancel₀ hyz]
              _ = y 0 • v := by rw [this]
          have hy_eq : y = y 0 • consVec 1 v := by
            rw [← consVec_head_tailVec y, hv'_eq]
            ext k; induction k using Fin.cases <;> simp [consVec]
          rw [hy_eq, Matrix.mulVec_smul, supp_smul hyz]
    · intro hc
      refine ⟨hvA, fun w hwA hwB => ?_⟩
      by_contra hw0
      let y : Fin (n + 1) → ℚ := consVec 0 w
      have hyA : (homSys S).A *ᵥ y = 0 := by rw [homSys_mulVec_A]; simp [y, hwA]
      have hy0 : y ≠ 0 := fun h0 => hw0 (by simpa [y] using congrArg tailVec h0)
      have hsub : supp ((homSys S).B *ᵥ y) ⊆ supp ((homSys S).B *ᵥ consVec 1 v) := by
        intro j hj
        rw [mem_supp_iff] at hj ⊢
        induction j using Fin.lastCases with
        | last => rw [(homSys_mulVec_B S y).2] at hj; simp [y] at hj
        | cast i =>
          rw [(homSys_mulVec_B S y).1 i] at hj
          rw [(homSys_mulVec_B S _).1 i]
          simp only [y, consVec_apply_zero, tailVec_consVec, zero_mul, sub_zero, one_mul] at hj ⊢
          intro hvi; apply hj; exact hwB i (sub_eq_zero.mp hvi)
      have heq := hc.2.2 y hyA hy0 hsub
      have hlast_y : Fin.last q ∉ supp ((homSys S).B *ᵥ y) := by
        rw [mem_supp_iff, (homSys_mulVec_B S y).2]; simp [y]
      have hlast_v : Fin.last q ∈ supp ((homSys S).B *ᵥ consVec 1 v) := by
        rw [mem_supp_iff, (homSys_mulVec_B S _).2]; simp
      rw [← heq] at hlast_v
      exact hlast_y hlast_v
  have h2 : ∀ g : Fin n → ℚ, IsCircuit S g ↔ IsCircuit (homSys S) (consVec 0 g) := by
    intro g
    constructor
    · intro hg
      refine ⟨by rw [homSys_mulVec_A]; simp [hg.1], ?_, fun y hyA hy0 hsub => ?_⟩
      · intro h0; exact hg.2.1 (by simpa using congrArg tailVec h0)
      · have hlast_g : Fin.last q ∉ supp ((homSys S).B *ᵥ consVec 0 g) := by
          rw [mem_supp_iff, (homSys_mulVec_B S _).2]; simp
        have hlast_y : Fin.last q ∉ supp ((homSys S).B *ᵥ y) := fun hm => hlast_g (hsub hm)
        rw [mem_supp_iff, (homSys_mulVec_B S y).2] at hlast_y; push Not at hlast_y
        have hyz : y 0 = 0 := by linarith
        rw [homSys_mulVec_A, hyz, zero_smul, sub_zero] at hyA
        have hyt0 : tailVec y ≠ 0 := fun h0 => hy0 (by
          rw [← consVec_head_tailVec y, hyz, h0]; ext k; induction k using Fin.cases <;> simp [consVec])
        have hsub_x : supp (S.B *ᵥ tailVec y) ⊆ supp (S.B *ᵥ g) := by
          intro i hi
          rw [mem_supp_iff] at hi ⊢
          have hmem : i.castSucc ∈ supp ((homSys S).B *ᵥ y) := by
            rw [mem_supp_iff, (homSys_mulVec_B S y).1 i, hyz, zero_mul, sub_zero]; exact hi
          have hmem' := hsub hmem
          rw [mem_supp_iff, (homSys_mulVec_B S _).1 i] at hmem'
          simpa using hmem'
        have heq_x := hg.2.2 (tailVec y) hyA hyt0 hsub_x
        ext j
        induction j using Fin.lastCases with
        | last =>
          simp only [mem_supp_iff, (homSys_mulVec_B S _).2, hyz, consVec_apply_zero, neg_zero]
        | cast i =>
          simp only [mem_supp_iff, (homSys_mulVec_B S _).1 i, hyz, consVec_apply_zero,
            tailVec_consVec, zero_mul, sub_zero]
          have := Finset.ext_iff.mp heq_x i
          simpa [mem_supp_iff] using this
    · intro hg
      have hgA : S.A *ᵥ g = 0 := by
        have := hg.1; rw [homSys_mulVec_A] at this; simpa using this
      have hg0 : g ≠ 0 := fun h0 => hg.2.1 (by
        rw [h0]; ext k; induction k using Fin.cases with | zero => rfl | succ => rfl)
      refine ⟨hgA, hg0, fun y hyA hy0 hsub => ?_⟩
      let hy : Fin (n + 1) → ℚ := consVec 0 y
      have hsub' : supp ((homSys S).B *ᵥ hy) ⊆ supp ((homSys S).B *ᵥ consVec 0 g) := by
        intro j hj
        rw [mem_supp_iff] at hj ⊢
        induction j using Fin.lastCases with
        | last => rw [(homSys_mulVec_B S hy).2] at hj; simp [hy] at hj
        | cast i =>
          rw [(homSys_mulVec_B S hy).1 i] at hj
          rw [(homSys_mulVec_B S _).1 i]
          simp only [hy, consVec_apply_zero, tailVec_consVec, zero_mul, sub_zero] at hj ⊢
          exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hj))
      have heq := hg.2.2 hy (by rw [homSys_mulVec_A]; simp [hy, hyA])
        (fun h0 => hy0 (by simpa [hy] using congrArg tailVec h0)) hsub'
      ext i
      have := Finset.ext_iff.mp heq i.castSucc
      simp only [mem_supp_iff, (homSys_mulVec_B S _).1 i, hy, consVec_apply_zero, tailVec_consVec,
        zero_mul, sub_zero] at this
      rw [mem_supp_iff, mem_supp_iff]
      exact this
  refine ⟨h1, h2, fun h hc => ?_⟩
  by_cases hz : h 0 = 0
  · left
    have h_eq : h = consVec 0 (tailVec h) := by
      ext k; induction k using Fin.cases with
      | zero => exact hz
      | succ => rfl
    exact ⟨hz, (h2 (tailVec h)).mpr (h_eq ▸ hc)⟩
  · right
    have hvA : S.A *ᵥ ((h 0)⁻¹ • tailVec h) = S.b := by
      have hA := hc.1; rw [homSys_mulVec_A, sub_eq_zero] at hA
      rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ hz, one_smul]
    have h_eq : consVec 1 ((h 0)⁻¹ • tailVec h) = (h 0)⁻¹ • h := by
      rw [← consVec_head_tailVec h]
      ext k; induction k using Fin.cases with
      | zero => simp [consVec, inv_mul_cancel₀ hz]
      | succ i => simp [consVec, tailVec]
    have hc' := isCircuit_smul (inv_ne_zero hz) hc
    rw [← h_eq] at hc'
    exact ⟨hz, (h1 _ hvA).mpr hc'⟩

private theorem affDir_homPoly_eq {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (hne : P.Nonempty) :
    affDir (homPoly S) = LinearMap.ker (homSys S).A.mulVecLin := by
  have hrel : ∃ x0 ∈ S.poly, ∀ i : Fin q, (S.B *ᵥ x0) i < S.d i := by
    have hstrict : ∀ i : Fin q, ∃ x ∈ S.poly, (S.B *ᵥ x) i < S.d i := by
      intro i
      have hfac := hmin.row_facet i
      by_contra hno; push Not at hno
      have heq : P = {x ∈ P | (S.B *ᵥ x) i = S.d i} := by
        ext x; refine ⟨fun hx => ⟨hx, le_antisymm ((hmin.poly_eq.symm ▸ hx).2 i)
          (hno x (hmin.poly_eq.symm ▸ hx))⟩, fun hx => hx.1⟩
      exact hfac.2.1.ne heq.symm
    exact (S.exists_relInt_and_affDir_eq_ker (hmin.poly_eq.symm ▸ hne) hstrict).1
  rcases hrel with ⟨x0, hx0S, hx0_lt⟩
  let z0 : Fin (n + 1) → ℚ := consVec 1 x0
  have hz0_hom : z0 ∈ homPoly S :=
    ⟨zero_le_one, by simp [z0, hx0S.1], fun i => by simpa [z0] using hx0S.2 i⟩
  have hker_eq : LinearMap.ker (homSys S).A.mulVecLin = affDir (homPoly S) := by
    apply le_antisymm
    · intro w hw
      change (homSys S).A *ᵥ w = 0 at hw
      let t_cand (j : Fin (q + 1)) : ℚ :=
        if hj : ((homSys S).B *ᵥ w) j > 0 then
          (-((homSys S).B *ᵥ z0) j) / ((homSys S).B *ᵥ w) j
        else 1
      have ht_pos : ∀ j : Fin (q + 1), 0 < t_cand j := by
        intro j
        by_cases hj : ((homSys S).B *ᵥ w) j > 0
        · simp only [t_cand, hj, ↓reduceDIte]
          apply div_pos _ hj
          induction j using Fin.lastCases with
          | last => rw [(homSys_mulVec_B S z0).2]; simp [z0]
          | cast i =>
            rw [(homSys_mulVec_B S z0).1 i]
            simp only [z0, consVec_apply_zero, tailVec_consVec, one_mul]
            linarith [hx0_lt i]
        · simp [t_cand, hj]
      let ε : ℚ := Finset.univ.inf' Finset.univ_nonempty t_cand
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff]; intro j _; exact ht_pos j
      have hz1 : z0 + ε • w ∈ homPoly S := by
        rw [← homSys_poly]
        refine ⟨(by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero]
          exact (homSys_poly S ▸ hz0_hom).1), fun j => ?_⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hd0 : (homSys S).d j = 0 := rfl
        rw [hd0]
        by_cases hj : ((homSys S).B *ᵥ w) j > 0
        · have hle : ε ≤ t_cand j := Finset.inf'_le _ (Finset.mem_univ j)
          simp only [t_cand, hj, ↓reduceDIte] at hle
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hj)
          rw [div_mul_cancel₀ _ (ne_of_gt hj)] at hmul
          linarith
        · push Not at hj
          have h1 := (homSys_poly S ▸ hz0_hom).2 j
          rw [hd0] at h1
          have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε_pos) hj
          linarith
      have hdiff : z0 + ε • w - z0 ∈ affDir (homPoly S) :=
        Submodule.subset_span ⟨z0 + ε • w, hz1, z0, hz0_hom, rfl⟩
      rw [add_sub_cancel_left] at hdiff
      simpa [inv_smul_smul₀ (ne_of_gt hε_pos)] using (affDir (homPoly S)).smul_mem ε⁻¹ hdiff
    · intro w hw
      change (homSys S).A *ᵥ w = 0
      refine Submodule.span_induction (p := fun u _ => (homSys S).A *ᵥ u = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [← homSys_poly] at ha hb
        rw [Matrix.mulVec_sub, ha.1, hb.1, sub_self]
      · simp
      · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, ha, hb, add_zero]
      · intro r _ _ ha; rw [Matrix.mulVec_smul, ha, smul_zero]
  exact hker_eq.symm

private theorem dotProduct_eq_zero_on_affDir_of_face {n : ℕ} {Q F : Set (Fin n → ℚ)}
    {c : Fin n → ℚ} {δ : ℚ} (hEq : F = {x ∈ Q | c ⬝ᵥ x = δ}) {w : Fin n → ℚ}
    (hw : w ∈ affDir F) : c ⬝ᵥ w = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    have ha' : c ⬝ᵥ a = δ := (hEq ▸ ha).2
    have hb' : c ⬝ᵥ b = δ := (hEq ▸ hb).2
    rw [dotProduct_sub, ha', hb', sub_self]
  | zero => simp
  | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]

private theorem affDim_lt_of_proper_face {n : ℕ} {Q G : Set (Fin n → ℚ)} (_hQ_ne : Q.Nonempty)
    (hG_ne : G.Nonempty) (hG_ss : G ⊂ Q) (hG_face : IsFace Q G) : affDim G < affDim Q := by
  rcases hG_face with ⟨_, rfl | ⟨c, δ, hval, hEq⟩⟩
  · exact absurd hG_ne Set.not_nonempty_empty
  have hex : ∃ x1 ∈ Q, x1 ∉ G := by
    by_contra hno; push Not at hno; exact hG_ss.ne (Set.Subset.antisymm hG_ss.subset hno)
  rcases hex with ⟨x1, hx1Q, hx1G⟩
  rcases hG_ne with ⟨x0, hx0G⟩
  have hx0Q : x0 ∈ Q := hG_ss.subset hx0G
  have hcx0 : c ⬝ᵥ x0 = δ := (hEq ▸ hx0G).2
  have hcx1 : c ⬝ᵥ x1 < δ := lt_of_le_of_ne (hval x1 hx1Q) fun h => hx1G (hEq ▸ ⟨hx1Q, h⟩)
  have hnot : x1 - x0 ∉ affDir G := by
    intro hmem
    have hcz := dotProduct_eq_zero_on_affDir_of_face hEq hmem
    rw [dotProduct_sub, hcx0] at hcz
    linarith
  have hle : affDir G ≤ affDir Q := affDir_mono hG_ss.subset
  have hlt : affDir G < affDir Q := lt_of_le_of_ne hle fun heq =>
    hnot (heq ▸ Submodule.subset_span ⟨x1, hx1Q, x0, hx0Q, rfl⟩)
  exact Submodule.finrank_strictMono hlt

private theorem affDim_homPoly_eq {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (hne : P.Nonempty) :
    affDim (homPoly S) = affDim P + 1 := by
  have haff_hom := affDir_homPoly_eq hmin hne
  rcases hne with ⟨x0, hx0P⟩
  have hx0A : S.A *ᵥ x0 = S.b := (hmin.poly_eq.symm ▸ hx0P).1
  let e : affDir (homPoly S) ≃ₗ[ℚ] ℚ × affDir P :=
    { toFun := fun z => (z.1 0, ⟨tailVec z.1 - z.1 0 • x0, by
        rw [← hmin.ker_eq_affDir]
        change S.A *ᵥ (tailVec z.1 - z.1 0 • x0) = 0
        have hz : z.1 ∈ LinearMap.ker (homSys S).A.mulVecLin := haff_hom.le z.2
        change (homSys S).A *ᵥ z.1 = 0 at hz
        rw [homSys_mulVec_A] at hz
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx0A]
        exact hz⟩)
      invFun := fun ⟨t, w⟩ => ⟨consVec t (w.1 + t • x0), by
        rw [haff_hom]
        change (homSys S).A *ᵥ consVec t (w.1 + t • x0) = 0
        have hwA : S.A *ᵥ w.1 = 0 := hmin.ker_eq_affDir.ge w.2
        rw [homSys_mulVec_A, consVec_apply_zero, tailVec_consVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, hwA, hx0A, zero_add, sub_self]⟩
      left_inv := fun z => by
        apply Subtype.ext
        dsimp only
        rw [sub_add_cancel]
        exact consVec_head_tailVec z.1
      right_inv := fun ⟨t, w⟩ => by ext <;> simp
      map_add' := fun a b => by
        ext
        · simp
        · simp [tailVec]; ring
      map_smul' := fun r a => by
        ext
        · simp
        · simp [tailVec]; ring }
  unfold affDim
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]
  exact Nat.add_comm 1 _

private theorem homPoly_row_facet {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (hne : P.Nonempty) (i : Fin q) :
    IsFacet (homPoly S) {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0} := by
  let F := {x ∈ P | (S.B *ᵥ x) i = S.d i}
  have hF := hmin.row_facet i
  rcases hF with ⟨⟨xF, hxF⟩, hF_prop, _, hF_dim⟩
  have hFxF : (S.B *ᵥ xF) i = S.d i := hxF.2
  have hxFP : xF ∈ S.poly := hmin.poly_eq.symm ▸ hxF.1
  let F' := {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0}
  have hF'_ne : F'.Nonempty := by
    refine ⟨consVec 1 xF, ⟨zero_le_one, by simp [hxFP.1], fun r => by
      simpa using hxFP.2 r⟩, ?_⟩
    rw [(homSys_mulVec_B S _).1 i]; simp [hFxF]
  have hF'_ss : F' ⊂ homPoly S := by
    rw [Set.ssubset_iff_of_subset fun _ hz => hz.1]
    have hex : ∃ x1 ∈ P, x1 ∉ F := by
      by_contra hno; push Not at hno; exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hno)
    rcases hex with ⟨x1, hx1P, hx1F⟩
    have hx1S : x1 ∈ S.poly := hmin.poly_eq.symm ▸ hx1P
    refine ⟨consVec 1 x1, ⟨zero_le_one, by simp [hx1S.1], fun r => by
      simpa using hx1S.2 r⟩, ?_⟩
    intro hmem
    have heq := hmem.2
    rw [(homSys_mulVec_B S _).1 i] at heq
    simp only [consVec_apply_zero, tailVec_consVec, one_mul, sub_eq_zero] at heq
    exact hx1F ⟨hx1P, heq⟩
  have hF'_face : IsFace (homPoly S) F' := by
    refine ⟨fun _ hz => hz.1, Or.inr ⟨(homSys S).B i.castSucc, 0, fun z hz => ?_, ?_⟩⟩
    · rw [← homSys_poly] at hz; exact hz.2 i.castSucc
    · ext z; rfl
  have hhom_ne : (homPoly S).Nonempty := ⟨0, by simp [homPoly]⟩
  have hdim_lt : affDim F' < affDim (homPoly S) :=
    affDim_lt_of_proper_face hhom_ne hF'_ne hF'_ss hF'_face
  let fInj : (ℚ × affDir F) →ₗ[ℚ] affDir F' :=
    { toFun := fun ⟨t, w⟩ => ⟨consVec t (w.1 + t • xF), by
        have hw_aff : consVec 0 w.1 ∈ affDir F' := by
          let lift : (Fin n → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) :=
            { toFun := consVec 0
              map_add' := fun a b => by ext k; induction k using Fin.cases with | zero => simp | succ => simp
              map_smul' := fun r a => by ext k; induction k using Fin.cases with | zero => simp | succ => simp }
          have himg : (fun x => lift x + consVec 1 0) '' F ⊆ F' := by
            rintro _ ⟨x, hx, rfl⟩
            have hxS : x ∈ S.poly := hmin.poly_eq.symm ▸ hx.1
            have hlin : lift x + consVec 1 0 = consVec 1 x := by
              ext k; induction k using Fin.cases with | zero => simp [lift] | succ => simp [lift]
            dsimp only
            rw [hlin]
            refine ⟨⟨zero_le_one, by simp [hxS.1], fun r => by simpa using hxS.2 r⟩, ?_⟩
            rw [(homSys_mulVec_B S _).1 i]; simp [hx.2]
          apply affDir_mono himg
          rw [affDir_image_affine]
          exact ⟨w.1, w.2, rfl⟩
        have h1_aff : consVec 1 xF ∈ affDir F' := by
          have hz1 : consVec 1 xF ∈ F' := by
            refine ⟨⟨zero_le_one, by simp [hxFP.1], fun r => by simpa using hxFP.2 r⟩, ?_⟩
            rw [(homSys_mulVec_B S _).1 i]; simp [hFxF]
          have hz2 : consVec 2 ((2 : ℚ) • xF) ∈ F' := by
            refine ⟨⟨by norm_num, by simp [hxFP.1, Matrix.mulVec_smul], fun r => ?_⟩, ?_⟩
            · simp only [consVec_apply_zero, tailVec_consVec, Matrix.mulVec_smul, Pi.smul_apply,
                smul_eq_mul]
              linarith [hxFP.2 r]
            · rw [(homSys_mulVec_B S _).1 i]
              simp only [consVec_apply_zero, tailVec_consVec, Matrix.mulVec_smul, Pi.smul_apply,
                smul_eq_mul, hFxF, sub_self]
          have hdiff : consVec 2 ((2 : ℚ) • xF) - consVec 1 xF = consVec 1 xF := by
            ext k; induction k using Fin.cases with
            | zero => simp; norm_num
            | succ c => simp; ring
          rw [← hdiff]
          exact Submodule.subset_span ⟨consVec 2 ((2 : ℚ) • xF), hz2, consVec 1 xF, hz1, rfl⟩
        have hcomb : consVec t (w.1 + t • xF) = consVec 0 w.1 + t • consVec 1 xF := by
          ext k; induction k using Fin.cases with | zero => simp | succ => simp
        rw [hcomb]
        exact (affDir F').add_mem hw_aff ((affDir F').smul_mem t h1_aff)⟩
      map_add' := fun a b => by
        apply Subtype.ext; ext k; induction k using Fin.cases with
        | zero => simp
        | succ => simp [add_smul]; ring
      map_smul' := fun r a => by
        apply Subtype.ext; ext k; induction k using Fin.cases with
        | zero => simp
        | succ => simp; ring }
  have hf_inj : Function.Injective fInj := by
    intro ⟨t1, w1⟩ ⟨t2, w2⟩ hEq
    have hval := congrArg Subtype.val hEq
    have ht : t1 = t2 := by simpa [fInj] using congrArg (fun u => u 0) hval
    have hw : w1 = w2 := by
      apply Subtype.ext
      have htail := congrArg tailVec hval
      simp only [fInj, ht] at htail
      exact add_right_cancel htail
    exact Prod.ext ht hw
  have hdim_ge : affDim F + 1 ≤ affDim F' := by
    have hle : Module.finrank ℚ (ℚ × affDir F) ≤ Module.finrank ℚ (affDir F') := by
      have heq := (LinearEquiv.ofInjective fInj hf_inj).finrank_eq
      rw [heq]
      exact Submodule.finrank_le (LinearMap.range fInj)
    rw [Module.finrank_prod, Module.finrank_self] at hle
    unfold affDim
    omega
  have hdim_hom := affDim_homPoly_eq hmin hne
  change affDim F + 1 = affDim P at hF_dim
  have hgoal : affDim F' + 1 = affDim (homPoly S) := by
    unfold affDim at hF_dim hdim_ge hdim_hom hdim_lt ⊢
    omega
  refine ⟨hF'_ne, hF'_ss, hF'_face, hgoal⟩

private theorem homPoly_every_facet {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (hne : P.Nonempty) {G : Set (Fin (n + 1) → ℚ)}
    (hG : IsFacet (homPoly S) G) :
    (∃ i : Fin q, G = {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0}) ∨
    G = {z ∈ homPoly S | ((homSys S).B *ᵥ z) (Fin.last q) = 0} := by
  rcases hG with ⟨⟨zG, hzG⟩, hG_prop, ⟨_, hG_eq⟩, hG_dim⟩
  rcases hG_eq with rfl | ⟨c, δ, hval, hEq⟩
  · exact absurd hzG (Set.notMem_empty zG)
  have h0_hom : (0 : Fin (n + 1) → ℚ) ∈ homPoly S := by simp [homPoly]
  have hδ0 : 0 ≤ δ := by simpa using hval 0 h0_hom
  have hzG2 : (2 : ℚ) • zG ∈ homPoly S := by
    have hzGS : zG ∈ (homSys S).poly := homSys_poly S ▸ hG_prop.subset hzG
    have hb0 : (homSys S).b = 0 := rfl
    rw [← homSys_poly]
    exact ⟨by rw [Matrix.mulVec_smul, hzGS.1, hb0, smul_zero], fun r => by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hzGS.2 r)⟩
  have hczG : c ⬝ᵥ zG = δ := (hEq ▸ hzG).2
  have hδ_le : δ ≤ 0 := by
    have h2 := hval ((2 : ℚ) • zG) hzG2
    rw [dotProduct_smul, smul_eq_mul, hczG] at h2
    linarith
  have hδ : δ = 0 := le_antisymm hδ_le hδ0
  subst hδ
  have hne_hom : (homSys S).poly.Nonempty := ⟨0, by rw [homSys_poly]; exact h0_hom⟩
  obtain ⟨u, y, hy_nn, hABc, _⟩ :=
    (linSys_farkas_affine_iff (homSys S) hne_hom c 0).mp fun x hx => hval x (homSys_poly S ▸ hx)
  have hy_ne : ∃ r0 : Fin (q + 1), 0 < y r0 := by
    by_contra hno; push Not at hno
    have hy0 : y = 0 := funext fun r => le_antisymm (hno r) (hy_nn r)
    have hc_eq : c = (homSys S).Aᵀ *ᵥ u := by rw [← hABc, hy0, Matrix.mulVec_zero, add_zero]
    have hb0 : (homSys S).b = 0 := rfl
    have hall : homPoly S ⊆ G := by
      intro z hz
      rw [hEq]
      refine ⟨hz, ?_⟩
      have hzS : z ∈ (homSys S).poly := homSys_poly S ▸ hz
      rw [hc_eq, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hzS.1, hb0,
        zero_dotProduct]
    exact hG_prop.ne (Set.Subset.antisymm hG_prop.subset hall)
  rcases hy_ne with ⟨r0, hr0_pos⟩
  let F0 := {z ∈ homPoly S | ((homSys S).B *ᵥ z) r0 = 0}
  have hsub_F0 : G ⊆ F0 := by
    intro z hzG'
    refine ⟨hG_prop.subset hzG', ?_⟩
    have hcz0 : c ⬝ᵥ z = 0 := (hEq ▸ hzG').2
    have hsum0 : ∑ r : Fin (q + 1), y r * ((homSys S).B *ᵥ z) r = 0 := by
      have hzS : z ∈ (homSys S).poly := homSys_poly S ▸ hG_prop.subset hzG'
      have hb0 : (homSys S).b = 0 := rfl
      have h1 : c ⬝ᵥ z = u ⬝ᵥ ((homSys S).A *ᵥ z) + y ⬝ᵥ ((homSys S).B *ᵥ z) := by
        rw [← hABc, add_dotProduct, dotProduct_comm ((homSys S).Aᵀ *ᵥ u),
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_comm ((homSys S).Bᵀ *ᵥ y), Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_comm ((homSys S).A *ᵥ z), dotProduct_comm ((homSys S).B *ᵥ z)]
      rw [hcz0, hzS.1, hb0, dotProduct_zero, zero_add] at h1
      exact h1.symm
    have hle0 : ∀ r ∈ Finset.univ, y r * ((homSys S).B *ᵥ z) r ≤ 0 := fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hy_nn r) ((homSys_poly S ▸ hG_prop.subset hzG').2 r)
    have hr0_prod : y r0 * ((homSys S).B *ᵥ z) r0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum0 r0 (Finset.mem_univ r0)
    rcases mul_eq_zero.mp hr0_prod with hyr0 | hBr0
    · exact absurd hyr0 (ne_of_gt hr0_pos)
    · exact hBr0
  have hF0_ne : F0.Nonempty := ⟨zG, hsub_F0 hzG⟩
  have hF0_ss : F0 ⊂ homPoly S := by
    rw [Set.ssubset_iff_of_subset fun _ hz => hz.1]
    induction r0 using Fin.lastCases with
    | last =>
      rcases hne with ⟨x0, hx0P⟩
      have hx0S : x0 ∈ S.poly := hmin.poly_eq.symm ▸ hx0P
      refine ⟨consVec 1 x0, ⟨zero_le_one, by simp [hx0S.1], fun r => by
        simpa using hx0S.2 r⟩, ?_⟩
      intro hmem
      have hB := hmem.2
      rw [(homSys_mulVec_B S _).2] at hB
      simp at hB
    | cast i =>
      exact Set.exists_of_ssubset (homPoly_row_facet hmin hne i).2.1
  have hF0_face : IsFace (homPoly S) F0 := by
    refine ⟨fun _ hz => hz.1, Or.inr ⟨(homSys S).B r0, 0, fun z hz => ?_, ?_⟩⟩
    · rw [← homSys_poly] at hz; exact hz.2 r0
    · ext z; rfl
  have hdim_F0_lt : affDim F0 < affDim (homPoly S) :=
    affDim_lt_of_proper_face ⟨0, h0_hom⟩ hF0_ne hF0_ss hF0_face
  have hdim_eq : affDim G = affDim F0 :=
    le_antisymm (Submodule.finrank_mono (affDir_mono hsub_F0)) (by omega)
  have haff_eq : affDir G = affDir F0 :=
    Submodule.eq_of_le_of_finrank_eq (affDir_mono hsub_F0) hdim_eq
  have hG_eq_F0 : G = F0 := by
    apply Set.Subset.antisymm hsub_F0
    intro z hzF0
    have hdiff : z - zG ∈ affDir G := by
      rw [haff_eq]
      exact Submodule.subset_span ⟨z, hzF0, zG, hsub_F0 hzG, rfl⟩
    have hc_diff : c ⬝ᵥ (z - zG) = 0 := dotProduct_eq_zero_on_affDir_of_face hEq hdiff
    have hcz : c ⬝ᵥ z = 0 := by
      rw [dotProduct_sub, hczG, sub_zero] at hc_diff
      exact hc_diff
    rw [hEq]
    exact ⟨hzF0.1, hcz⟩
  induction r0 using Fin.lastCases with
  | last => exact Or.inr hG_eq_F0
  | cast i => exact Or.inl ⟨i, hG_eq_F0⟩

-- Helper: for a facet `F = {x ∈ P | B i ⬝ᵥ x = d i}`, the functional `w ↦ B i ⬝ᵥ w` on `affDir P`
-- has kernel equal to `comap (affDir P).subtype (affDir F)`.
private theorem facet_row_ker_eq {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (i : Fin q) (hFac : IsFacet P {x ∈ P | (S.B *ᵥ x) i = S.d i}) :
    LinearMap.ker
      ({ toFun := fun w : affDir P => S.B i ⬝ᵥ w.1
         map_add' := fun a b => dotProduct_add _ a.1 b.1
         map_smul' := fun r a => by simp [dotProduct_smul] } : affDir P →ₗ[ℚ] ℚ) =
    Submodule.comap (affDir P).subtype (affDir {x ∈ P | (S.B *ᵥ x) i = S.d i}) := by
  let F := {x ∈ P | (S.B *ᵥ x) i = S.d i}
  rcases hFac with ⟨⟨x0, hx0⟩, hF_prop, _, hF_dim⟩
  have hex_x1 : ∃ x1 ∈ P, x1 ∉ F := by
    by_contra hno; push Not at hno; exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hno)
  rcases hex_x1 with ⟨x1, hx1P, hx1F⟩
  let l : affDir P →ₗ[ℚ] ℚ :=
    { toFun := fun w => S.B i ⬝ᵥ w.1
      map_add' := fun a b => dotProduct_add _ a.1 b.1
      map_smul' := fun r a => by simp [dotProduct_smul] }
  let W : Submodule ℚ (affDir P) := Submodule.comap (affDir P).subtype (affDir F)
  have hW_dim : Module.finrank ℚ W + 1 = Module.finrank ℚ (affDir P) := by
    have hle_r : affDir F ≤ (affDir P).subtype.range := by
      rw [Submodule.range_subtype]
      exact affDir_mono hF_prop.subset
    have hmap := Submodule.map_comap_eq_of_le hle_r
    have h1d := Submodule.finrank_map_subtype_eq (affDir P) W
    rw [hmap] at h1d
    change Module.finrank ℚ (affDir F) + 1 = Module.finrank ℚ (affDir P) at hF_dim
    rw [h1d] at hF_dim
    exact hF_dim
  have hW : W ≤ LinearMap.ker l := by
    intro ⟨w, _⟩ hw
    change S.B i ⬝ᵥ w = 0
    have hwF : w ∈ affDir F := hw
    refine Submodule.span_induction (p := fun u _ => S.B i ⬝ᵥ u = 0) ?_ ?_ ?_ ?_ hwF
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : (S.B *ᵥ a) i = S.d i := ha.2
      have hb' : (S.B *ᵥ b) i = S.d i := hb.2
      rw [dotProduct_sub]; exact sub_eq_zero.mpr (ha'.trans hb'.symm)
    · simp
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro r a _ ha; rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
  let v0 : affDir P := ⟨x1 - x0, Submodule.subset_span ⟨x1, hx1P, x0, hF_prop.subset hx0, rfl⟩⟩
  have hv0 : l v0 ≠ 0 := by
    change S.B i ⬝ᵥ (x1 - x0) ≠ 0
    rw [dotProduct_sub]
    have hx0_eq : S.B i ⬝ᵥ x0 = S.d i := hx0.2
    have hx1_ne : S.B i ⬝ᵥ x1 ≠ S.d i := fun h => hx1F ⟨hx1P, h⟩
    intro h; exact hx1_ne (by linarith)
  have hlt : LinearMap.ker l < ⊤ := lt_of_le_of_ne le_top fun h => by
    have hv_mem : v0 ∈ LinearMap.ker l := h ▸ Submodule.mem_top
    exact hv0 hv_mem
  have hdim_k : Module.finrank ℚ (LinearMap.ker l) < Module.finrank ℚ (affDir P) := by
    simpa using Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_eq hW (by have := Submodule.finrank_mono hW; omega)).symm

/-- For any nonempty polyhedron `P` with minimal description `S`, every basic solution `v ∈ B(S)`
lifts to a polyhedral circuit `(1, v) ∈ C(hom(P))` (Lemma 7, forward inclusion). -/
theorem lemma7_minimal_basicSols_in_hom_circuits {p q n : ℕ} {P : Set (Fin n → ℚ)}
    {S : LinSys p q n} (hmin : IsMinimalDesc P S) (hne : P.Nonempty)
    {v : Fin n → ℚ} (hbas : IsBasicSol S v) :
    IsPolyCircuit (homPoly S) (consVec 1 v) := by
  have hhom_rat : IsRationalPolyhedron (homPoly S) := by
    rw [← homSys_poly]; exact (homSys S).isRationalPolyhedron
  have hhom_ne : (homPoly S).Nonempty := ⟨0, by simp [homPoly]⟩
  obtain ⟨pH, qH, SH, hminH⟩ := exists_minimalDesc hhom_rat hhom_ne
  rw [isPolyCircuit_iff_isCircuit hminH]
  have hrow_map : ∀ i : Fin q, ∃ k : Fin qH, ∀ w : Fin (n + 1) → ℚ, w ∈ affDir (homPoly S) →
      (((homSys S).B *ᵥ w) i.castSucc = 0 ↔ (SH.B *ᵥ w) k = 0) := by
    intro i
    have hFac := homPoly_row_facet hmin hne i
    obtain ⟨k, hk_eq, _⟩ := every_facet_of_minimalDesc hminH hFac
    have hfacH : IsFacet (homPoly S) {z ∈ homPoly S | (SH.B *ᵥ z) k = SH.d k} := hk_eq ▸ hFac
    let F1 := {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0}
    let F2 := {z ∈ homPoly S | (SH.B *ᵥ z) k = SH.d k}
    have hAff : F1 = F2 := hk_eq
    have hF1_ker : ∀ u ∈ affDir (homPoly S), ((homSys S).B *ᵥ u) i.castSucc = 0 ↔
        u ∈ affDir F1 := by
      intro u hu
      constructor
      · intro huB
        have hker : LinearMap.ker
            ({ toFun := fun z : affDir (homPoly S) => (homSys S).B i.castSucc ⬝ᵥ z.1
               map_add' := fun a b => dotProduct_add _ a.1 b.1
               map_smul' := fun r a => by simp [dotProduct_smul] } :
              affDir (homPoly S) →ₗ[ℚ] ℚ) =
            Submodule.comap (affDir (homPoly S)).subtype (affDir F1) :=
          facet_row_ker_eq (S := homSys S) i.castSucc (by simpa [F1, homSys_poly, homSys] using hFac)
        have hmem : (⟨u, hu⟩ : affDir (homPoly S)) ∈
            Submodule.comap (affDir (homPoly S)).subtype (affDir F1) := by
          rw [← hker]; exact huB
        exact hmem
      · intro huF
        refine Submodule.span_induction (p := fun u' _ => ((homSys S).B *ᵥ u') i.castSucc = 0)
          ?_ ?_ ?_ ?_ huF
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [Matrix.mulVec_sub, Pi.sub_apply, ha.2, hb.2, sub_self]
        · simp
        · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
        · intro r _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
    have hF2_ker : ∀ u ∈ affDir (homPoly S), (SH.B *ᵥ u) k = 0 ↔ u ∈ affDir F2 := by
      intro u hu
      have hk := facet_row_ker_eq (S := SH) k hfacH
      have hmem : (SH.B *ᵥ u) k = 0 ↔ (⟨u, hu⟩ : affDir (homPoly S)) ∈
          Submodule.comap (affDir (homPoly S)).subtype (affDir F2) := by
        rw [← hk]; rfl
      exact hmem
    have hk_iff : ∀ w : Fin (n + 1) → ℚ, w ∈ affDir (homPoly S) →
        (((homSys S).B *ᵥ w) i.castSucc = 0 ↔ (SH.B *ᵥ w) k = 0) := by
      intro w hw
      rw [hF1_ker w hw, hF2_ker w hw, hAff]
    exact ⟨k, hk_iff⟩
  choose ι hι using hrow_map
  have hv_aff : consVec 1 v ∈ affDir (homPoly S) := by
    rw [affDir_homPoly_eq hmin hne]
    change (homSys S).A *ᵥ consVec 1 v = 0
    rw [homSys_mulVec_A]; simp [hbas.1]
  refine ⟨by rw [← hminH.ker_eq_affDir] at hv_aff; exact hv_aff,
    fun h0 => by have := congrFun h0 0; simp at this, fun y hyA hy0 hsub => ?_⟩
  have hy_aff : y ∈ affDir (homPoly S) := by rw [← hminH.ker_eq_affDir]; exact hyA
  have hyA_hom : (homSys S).A *ᵥ y = 0 := by rw [affDir_homPoly_eq hmin hne] at hy_aff; exact hy_aff
  rw [homSys_mulVec_A] at hyA_hom
  have hyAx := sub_eq_zero.mp hyA_hom
  have hy_act : ∀ i : Fin q, (S.B *ᵥ v) i = S.d i → (S.B *ᵥ tailVec y) i = y 0 * S.d i := by
    intro i hi
    have hv_zero : ((homSys S).B *ᵥ consVec 1 v) i.castSucc = 0 := by
      rw [(homSys_mulVec_B S _).1 i]; simp [hi]
    have hnot_v : ι i ∉ supp (SH.B *ᵥ consVec 1 v) := by
      rw [mem_supp_iff]; push Not; exact (hι i _ hv_aff).mp hv_zero
    have hnot_y : ι i ∉ supp (SH.B *ᵥ y) := fun hm => hnot_v (hsub hm)
    rw [mem_supp_iff] at hnot_y; push Not at hnot_y
    have hy_zero := (hι i y hy_aff).mpr hnot_y
    rw [(homSys_mulVec_B S y).1 i] at hy_zero
    exact sub_eq_zero.mp hy_zero
  by_cases hyz : y 0 = 0
  · rw [hyz, zero_smul] at hyAx
    have hyt0 : tailVec y = 0 := hbas.2 (tailVec y) hyAx fun i hi => by
      simpa [hyz] using hy_act i hi
    exfalso; apply hy0
    rw [← consVec_head_tailVec y, hyz, hyt0]
    ext c; induction c using Fin.cases with | zero => rfl | succ => rfl
  · let v' := (y 0)⁻¹ • tailVec y
    have hv'A : S.A *ᵥ v' = S.b := by
      rw [Matrix.mulVec_smul, hyAx, smul_smul, inv_mul_cancel₀ hyz, one_smul]
    have hdiff : v' - v = 0 := hbas.2 (v' - v) (by rw [Matrix.mulVec_sub, hv'A, hbas.1, sub_self])
      fun i hi => by
        rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
        simp only [v', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hy_act i hi, hi, ← mul_assoc, inv_mul_cancel₀ hyz, one_mul]
    have hv'_eq : tailVec y = y 0 • v := by
      calc tailVec y = y 0 • v' := by simp [v', smul_smul, mul_inv_cancel₀ hyz]
        _ = y 0 • v := by rw [sub_eq_zero.mp hdiff]
    have hy_eq : y = y 0 • consVec 1 v := by
      rw [← consVec_head_tailVec y, hv'_eq]
      ext c; induction c using Fin.cases with | zero => simp | succ => simp
    rw [hy_eq, Matrix.mulVec_smul, supp_smul hyz]

/-- Polyhedral circuit characterization of `homPoly S` when `S` is pointed and minimal:
every circuit `(t, x) ∈ C(hom(P))` is either `(0, g)` for `g ∈ C(P)` or `t • (1, v)` for
`v ∈ B(S)` (Lemma 7). -/
theorem lemma7_homPoly_circuits {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (hne : P.Nonempty) (hpt : IsPointed S)
    (h : Fin (n + 1) → ℚ) (hh : IsPolyCircuit (homPoly S) h) :
    (h 0 = 0 ∧ IsPolyCircuit P (tailVec h)) ∨
    (h 0 ≠ 0 ∧ IsBasicSol S ((h 0)⁻¹ • tailVec h)) := by
  have hhom_rat : IsRationalPolyhedron (homPoly S) := by
    rw [← homSys_poly]; exact (homSys S).isRationalPolyhedron
  have hhom_ne : (homPoly S).Nonempty := ⟨0, by simp [homPoly]⟩
  obtain ⟨pH, qH, SH, hminH⟩ := exists_minimalDesc hhom_rat hhom_ne
  have hhS : IsCircuit SH h := (isPolyCircuit_iff_isCircuit hminH h).mp hh
  have hSH_fac : ∀ k : Fin qH,
      (∃ i : Fin q, ∀ w ∈ affDir (homPoly S),
        (SH.B *ᵥ w) k = 0 ↔ ((homSys S).B *ᵥ w) i.castSucc = 0) ∨
      (∀ w ∈ affDir (homPoly S),
        (SH.B *ᵥ w) k = 0 ↔ ((homSys S).B *ᵥ w) (Fin.last q) = 0) := by
    intro k
    have hFk := hminH.row_facet k
    have hfk_hom := homPoly_every_facet hmin hne hFk
    have hF_ker : ∀ (r0 : Fin (q + 1)) (G : Set (Fin (n + 1) → ℚ)),
        G = {z ∈ homPoly S | ((homSys S).B *ᵥ z) r0 = 0} →
        {z ∈ homPoly S | (SH.B *ᵥ z) k = SH.d k} = G →
        ∀ w ∈ affDir (homPoly S), (SH.B *ᵥ w) k = 0 ↔ ((homSys S).B *ᵥ w) r0 = 0 := by
      intro r0 G hG_def hEqG w hw
      have hk := facet_row_ker_eq (S := SH) k hFk
      have hmem1 : (SH.B *ᵥ w) k = 0 ↔ (⟨w, hw⟩ : affDir (homPoly S)) ∈
          Submodule.comap (affDir (homPoly S)).subtype (affDir G) := by
        rw [← hEqG, ← hk]; rfl
      have hG_ker : ((homSys S).B *ᵥ w) r0 = 0 ↔ w ∈ affDir G := by
        constructor
        · intro hwB
          have hkerG : LinearMap.ker
              ({ toFun := fun z : affDir (homPoly S) => (homSys S).B r0 ⬝ᵥ z.1
                 map_add' := fun a b => dotProduct_add _ a.1 b.1
                 map_smul' := fun r a => by simp [dotProduct_smul] } :
                affDir (homPoly S) →ₗ[ℚ] ℚ) =
              Submodule.comap (affDir (homPoly S)).subtype (affDir G) := by
            have hd0 : (homSys S).d r0 = 0 := rfl
            have hset1 : G = {x ∈ homPoly S | ((homSys S).B *ᵥ x) r0 = (homSys S).d r0} := by
              rw [hG_def, hd0]
            have hFacR0 : IsFacet (homPoly S)
                {x ∈ homPoly S | ((homSys S).B *ᵥ x) r0 = (homSys S).d r0} := by
              rw [← hset1, ← hEqG]; exact hFk
            have hker := facet_row_ker_eq (P := homPoly S) (S := homSys S) r0 hFacR0
            rwa [← hset1] at hker
          have : (⟨w, hw⟩ : affDir (homPoly S)) ∈
              Submodule.comap (affDir (homPoly S)).subtype (affDir G) := by
            rw [← hkerG]; exact hwB
          exact this
        · intro hwG
          refine Submodule.span_induction (p := fun u _ => ((homSys S).B *ᵥ u) r0 = 0)
            ?_ ?_ ?_ ?_ hwG
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            rw [hG_def] at ha hb
            rw [Matrix.mulVec_sub, Pi.sub_apply, ha.2, hb.2, sub_self]
          · simp
          · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
          · intro r _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
      rw [hmem1]; exact hG_ker.symm
    rcases hfk_hom with ⟨i, hi⟩ | hlast
    · left; exact ⟨i, hF_ker i.castSucc _ rfl hi⟩
    · right; exact hF_ker (Fin.last q) _ rfl hlast
  by_cases hh0 : h 0 = 0
  · left
    refine ⟨hh0, ?_⟩
    rw [isPolyCircuit_iff_isCircuit hmin]
    have h_aff : h ∈ affDir (homPoly S) := by rw [← hminH.ker_eq_affDir]; exact hhS.1
    rw [affDir_homPoly_eq hmin hne] at h_aff
    have hgA : S.A *ᵥ tailVec h = 0 := by
      change (homSys S).A *ᵥ h = 0 at h_aff
      rw [homSys_mulVec_A, hh0, zero_smul, sub_zero] at h_aff
      exact h_aff
    have hg0 : tailVec h ≠ 0 := fun h0 => hhS.2.1 (by
      rw [← consVec_head_tailVec h, hh0, h0]
      ext c; induction c using Fin.cases with | zero => rfl | succ => rfl)
    refine ⟨hgA, hg0, fun y hyA hy0 hsub => ?_⟩
    let yh : Fin (n + 1) → ℚ := consVec 0 y
    have hyh_aff : yh ∈ affDir (homPoly S) := by
      rw [affDir_homPoly_eq hmin hne]
      change (homSys S).A *ᵥ yh = 0
      rw [homSys_mulVec_A]; simp [yh, hyA]
    have hyhA : SH.A *ᵥ yh = 0 := by rw [← hminH.ker_eq_affDir] at hyh_aff; exact hyh_aff
    have hyh0 : yh ≠ 0 := fun h0 => hy0 (by simpa [yh] using congrArg tailVec h0)
    have hsubH : supp (SH.B *ᵥ yh) ⊆ supp (SH.B *ᵥ h) := by
      intro k hk
      rw [mem_supp_iff, ne_eq] at hk ⊢
      rcases hSH_fac k with ⟨i, hi⟩ | hlast
      · rw [hi yh hyh_aff] at hk
        rw [hi h (by rw [← hminH.ker_eq_affDir]; exact hhS.1)]
        rw [(homSys_mulVec_B S yh).1 i] at hk
        rw [(homSys_mulVec_B S h).1 i, hh0]
        simp only [yh, consVec_apply_zero, tailVec_consVec, zero_mul, sub_zero] at hk ⊢
        exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hk))
      · rw [hlast yh hyh_aff] at hk
        exfalso; apply hk
        rw [(homSys_mulVec_B S yh).2]; simp [yh]
    have heqH := hhS.2.2 yh hyhA hyh0 hsubH
    have hrow_map : ∀ i : Fin q, ∃ k : Fin qH, ∀ w ∈ affDir (homPoly S),
        ((homSys S).B *ᵥ w) i.castSucc = 0 ↔ (SH.B *ᵥ w) k = 0 := by
      intro i
      have hFac := homPoly_row_facet hmin hne i
      obtain ⟨k, hk_eq, _⟩ := every_facet_of_minimalDesc hminH hFac
      refine ⟨k, fun w hw => ?_⟩
      have hk := facet_row_ker_eq (S := SH) k (hk_eq ▸ hFac)
      have hmem2 : (SH.B *ᵥ w) k = 0 ↔ w ∈ affDir {z ∈ homPoly S | (SH.B *ᵥ z) k = SH.d k} := by
        have : (SH.B *ᵥ w) k = 0 ↔ (⟨w, hw⟩ : affDir (homPoly S)) ∈
            Submodule.comap (affDir (homPoly S)).subtype
              (affDir {z ∈ homPoly S | (SH.B *ᵥ z) k = SH.d k}) := by rw [← hk]; rfl
        exact this
      have hmem1 : ((homSys S).B *ᵥ w) i.castSucc = 0 ↔
          w ∈ affDir {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0} := by
        constructor
        · intro hwB
          have hkerG : LinearMap.ker
              ({ toFun := fun z : affDir (homPoly S) => (homSys S).B i.castSucc ⬝ᵥ z.1
                 map_add' := fun a b => dotProduct_add _ a.1 b.1
                 map_smul' := fun r a => by simp [dotProduct_smul] } :
                affDir (homPoly S) →ₗ[ℚ] ℚ) =
              Submodule.comap (affDir (homPoly S)).subtype
                (affDir {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0}) :=
            facet_row_ker_eq (S := homSys S) i.castSucc
              (by simpa [homSys_poly, homSys] using hFac)
          have : (⟨w, hw⟩ : affDir (homPoly S)) ∈ Submodule.comap (affDir (homPoly S)).subtype
              (affDir {z ∈ homPoly S | ((homSys S).B *ᵥ z) i.castSucc = 0}) := by
            rw [← hkerG]; exact hwB
          exact this
        · intro hwG
          refine Submodule.span_induction (p := fun u _ => ((homSys S).B *ᵥ u) i.castSucc = 0)
            ?_ ?_ ?_ ?_ hwG
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            rw [Matrix.mulVec_sub, Pi.sub_apply, ha.2, hb.2, sub_self]
          · simp
          · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
          · intro r _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
      rw [hmem1, hmem2, ← hk_eq]
    ext i
    obtain ⟨k, hk⟩ := hrow_map i
    have heq_k := Finset.ext_iff.mp heqH k
    simp only [mem_supp_iff, ne_eq] at heq_k ⊢
    rw [← hk yh hyh_aff, ← hk h (by rw [← hminH.ker_eq_affDir]; exact hhS.1),
      (homSys_mulVec_B S yh).1 i, (homSys_mulVec_B S h).1 i, hh0] at heq_k
    simpa [yh] using heq_k
  · right
    refine ⟨hh0, ?_⟩
    have h_aff : h ∈ affDir (homPoly S) := by rw [← hminH.ker_eq_affDir]; exact hhS.1
    rw [affDir_homPoly_eq hmin hne] at h_aff
    have hvA : S.A *ᵥ ((h 0)⁻¹ • tailVec h) = S.b := by
      change (homSys S).A *ᵥ h = 0 at h_aff
      rw [homSys_mulVec_A, sub_eq_zero] at h_aff
      rw [Matrix.mulVec_smul, h_aff, smul_smul, inv_mul_cancel₀ hh0, one_smul]
    refine ⟨hvA, fun w hwA hwB => ?_⟩
    by_contra hw0
    let yw : Fin (n + 1) → ℚ := consVec 0 w
    have hyw_aff : yw ∈ affDir (homPoly S) := by
      rw [affDir_homPoly_eq hmin hne]
      change (homSys S).A *ᵥ yw = 0
      rw [homSys_mulVec_A]; simp [yw, hwA]
    have hywA : SH.A *ᵥ yw = 0 := by rw [← hminH.ker_eq_affDir] at hyw_aff; exact hyw_aff
    have hyw0 : yw ≠ 0 := fun h0 => hw0 (by simpa [yw] using congrArg tailVec h0)
    have hsubH : supp (SH.B *ᵥ yw) ⊆ supp (SH.B *ᵥ h) := by
      intro k hk
      rw [mem_supp_iff, ne_eq] at hk ⊢
      rcases hSH_fac k with ⟨i, hi⟩ | hlast
      · have h_aff_h : h ∈ affDir (homPoly S) := by rw [← hminH.ker_eq_affDir]; exact hhS.1
        rw [hi yw hyw_aff] at hk
        rw [hi h h_aff_h]
        rw [(homSys_mulVec_B S yw).1 i] at hk
        rw [(homSys_mulVec_B S h).1 i]
        simp only [yw, consVec_apply_zero, tailVec_consVec, zero_mul, sub_zero] at hk ⊢
        intro h_eq
        apply hk
        apply hwB i
        have hmul : (S.B *ᵥ ((h 0)⁻¹ • tailVec h)) i = (h 0)⁻¹ * (S.B *ᵥ tailVec h) i := by
          simp [Matrix.mulVec_smul]
        rw [hmul, mul_comm (h 0)⁻¹]
        have hstep := congrArg (fun t => t * (h 0)⁻¹) (sub_eq_zero.mp h_eq)
        calc (S.B *ᵥ tailVec h) i * (h 0)⁻¹ = h 0 * S.d i * (h 0)⁻¹ := hstep
          _ = S.d i := by rw [mul_comm (h 0), mul_assoc, mul_inv_cancel₀ hh0, mul_one]
      · rw [hlast yw hyw_aff] at hk
        exfalso; apply hk; rw [(homSys_mulVec_B S yw).2]; simp [yw]
    have hptH : IsPointed SH := by
      intro z hzA hzB
      have hz_rec : z ∈ SH.recCone := ⟨hzA, fun k => le_of_eq (congrFun hzB k)⟩
      have hnz_rec : -z ∈ SH.recCone :=
        ⟨by rw [Matrix.mulVec_neg, hzA, neg_zero], fun k => by
          rw [Matrix.mulVec_neg, Pi.neg_apply, congrFun hzB k, Pi.zero_apply, neg_zero]⟩
      have hrec_eq : SH.recCone = homPoly S := by
        have hhom_rec : recSet (homPoly S) = homPoly S := by
          have h0_mem : (0 : Fin (n + 1) → ℚ) ∈ (homSys S).poly := by
            rw [homSys_poly]
            exact ⟨le_refl 0, by simp, fun _ => by simp⟩
          rw [← homSys_poly, (homSys S).recSet_eq_recCone ⟨0, h0_mem⟩, homSys_recCone_eq_poly,
            homSys_poly]
        rw [← SH.recSet_eq_recCone (hminH.poly_eq.symm ▸ hhom_ne), hminH.poly_eq, hhom_rec]
      have hz_hom : z ∈ (homSys S).recCone := by rw [homSys_recCone_eq_poly, ← hrec_eq]; exact hz_rec
      have hnz_hom : -z ∈ (homSys S).recCone := by
        rw [homSys_recCone_eq_poly, ← hrec_eq]; exact hnz_rec
      have hz0 : (homSys S).B *ᵥ z = 0 := by
        ext r
        exact le_antisymm (hz_hom.2 r) (by
          have := hnz_hom.2 r
          rw [Matrix.mulVec_neg, Pi.neg_apply, neg_nonpos] at this
          exact this)
      exact (homSys_isPointed_iff S).mpr hpt z hz_hom.1 hz0
    obtain ⟨r, hr_eq⟩ := circuit_support_sub_eq_smul hptH hhS hywA hsubH
    have hr0 : r = 0 := by
      have h0 := congrFun hr_eq 0
      simp only [yw, consVec_apply_zero, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hh0
    apply hyw0
    rw [hr_eq, hr0, zero_smul]

private def flatTerm {k n : ℕ} (f : Fin k → Fin n → ℚ) (idx : Fin (k * n)) : ℚ :=
  if hn : 0 < n then
    f ⟨idx.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n k]; exact idx.isLt)⟩
      ⟨idx.val % n, Nat.mod_lt _ hn⟩
  else 0

private def flatY {k n : ℕ} (y : Fin k → Fin n → ℚ) : Fin (k * n) → ℚ := flatTerm y

private def unflatY {k n : ℕ} (yf : Fin (k * n) → ℚ) (i : Fin k) (c : Fin n) : ℚ :=
  yf ⟨i.val * n + c.val, by nlinarith [i.isLt, c.isLt]⟩

@[simp] private theorem unflatY_flatY {k n : ℕ} (y : Fin k → Fin n → ℚ) (i : Fin k) (c : Fin n) :
    unflatY (flatY y) i c = y i c := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  simp only [unflatY, flatY, flatTerm, hn, ↓reduceDIte]
  have hd : (i.val * n + c.val) / n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt c.isLt, zero_add]
  have hm : (i.val * n + c.val) % n = c.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  congr 1 <;> ext <;> [exact hd; exact hm]

private def prodEquivFinMul {k n : ℕ} (hn : 0 < n) : Fin k × Fin n ≃ Fin (k * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun idx :=
    (⟨idx.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n k]; exact idx.isLt)⟩,
     ⟨idx.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    ext
    · change (p.1.val * n + p.2.val) / n = p.1.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · change (p.1.val * n + p.2.val) % n = p.2.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    ext
    change idx.val / n * n + idx.val % n = idx.val
    rw [Nat.mul_comm (idx.val / n) n, Nat.div_add_mod]

private theorem sum_flatY {k n : ℕ} (f : Fin k → Fin n → ℚ) (yf : Fin (k * n) → ℚ) :
    (∑ idx : Fin (k * n), flatTerm f idx * yf idx) =
      ∑ i : Fin k, ∑ c : Fin n, f i c * unflatY yf i c := by
  by_cases hn : 0 < n
  · have h_eq := Fintype.sum_equiv (prodEquivFinMul hn : Fin k × Fin n ≃ Fin (k * n))
      (fun p => f p.1 p.2 * unflatY yf p.1 p.2)
      (fun idx => flatTerm f idx * yf idx)
      (fun p => by
        have hdiv : (p.1.val * n + p.2.val) / n = p.1.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.isLt, zero_add]
        have hmod : (p.1.val * n + p.2.val) % n = p.2.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
        simp only [flatTerm, prodEquivFinMul, Equiv.coe_fn_mk, hn, ↓reduceDIte, unflatY]
        congr 1
        congr 1 <;> ext <;> [exact hdiv.symm; exact hmod.symm])
    rw [← h_eq, Fintype.sum_prod_type]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp

/-- Extracting the shared `x : Fin n → ℚ` block from a Balas disjunctive vector. -/
def balasX {k n : ℕ} (z : Fin (n + (k * n + k)) → ℚ) : Fin n → ℚ := splitLeft z

/-- Extracting the `i`-th scaled vector `y_i : Fin n → ℚ` from a Balas disjunctive vector. -/
def balasY {k n : ℕ} (z : Fin (n + (k * n + k)) → ℚ) (i : Fin k) : Fin n → ℚ :=
  unflatY (splitLeft (splitRight z)) i

/-- Extracting the convex weight `λ_i : ℚ` from a Balas disjunctive vector. -/
def balasLam {k n : ℕ} (z : Fin (n + (k * n + k)) → ℚ) (i : Fin k) : ℚ :=
  splitRight (splitRight z) i

/-- Constructing a Balas disjunctive vector from `(x, y, λ)`. -/
def balasVec {k n : ℕ} (x : Fin n → ℚ) (y : Fin k → Fin n → ℚ) (lam : Fin k → ℚ) :
    Fin (n + (k * n + k)) → ℚ :=
  joinVec x (joinVec (flatY y) lam)

/-- Projection of a `balasVec` onto `x` recovers `x`. -/
@[simp] theorem balasX_balasVec {k n : ℕ} (x : Fin n → ℚ) (y : Fin k → Fin n → ℚ)
    (lam : Fin k → ℚ) : balasX (balasVec x y lam) = x := by simp [balasX, balasVec]

/-- Projection of a `balasVec` onto block `y i` recovers `y i`. -/
@[simp] theorem balasY_balasVec {k n : ℕ} (x : Fin n → ℚ) (y : Fin k → Fin n → ℚ)
    (lam : Fin k → ℚ) (i : Fin k) : balasY (balasVec x y lam) i = y i := by
  ext c; simp [balasY, balasVec]

/-- Projection of a `balasVec` onto weight `lam` recovers `lam`. -/
@[simp] theorem balasLam_balasVec {k n : ℕ} (x : Fin n → ℚ) (y : Fin k → Fin n → ℚ)
    (lam : Fin k → ℚ) : balasLam (balasVec x y lam) = lam := by
  ext i; simp [balasLam, balasVec]

@[simp] private theorem balasY_zero {k n : ℕ} (i : Fin k) :
    balasY (0 : Fin (n + (k * n + k)) → ℚ) i = 0 := rfl

@[simp] private theorem balasLam_zero {k n : ℕ} (i : Fin k) :
    balasLam (0 : Fin (n + (k * n + k)) → ℚ) i = 0 := rfl

private theorem balasVec_zero {k n : ℕ} :
    balasVec (0 : Fin n → ℚ) (0 : Fin k → Fin n → ℚ) (0 : Fin k → ℚ) = 0 := by
  ext idx
  unfold balasVec joinVec flatY flatTerm
  induction idx using Fin.addCases with
  | left _ => simp
  | right r =>
    induction r using Fin.addCases with
    | left _ => simp
    | right _ => simp

/-- Reassembling a Balas vector from `(balasX z, balasY z, balasLam z)` recovers `z`. -/
theorem balasVec_eta {k n : ℕ} (z : Fin (n + (k * n + k)) → ℚ) :
    balasVec (balasX z) (balasY z) (balasLam z) = z := by
  unfold balasVec balasX balasY balasLam
  have hflat : flatY (fun i => unflatY (splitLeft (splitRight z)) i) = splitLeft (splitRight z) := by
    ext idx
    by_cases hn : 0 < n
    · simp only [flatY, flatTerm, hn, ↓reduceDIte, unflatY]
      congr 1; ext
      have hdm : idx.val / n * n + idx.val % n = idx.val := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      exact hdm
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      exfalso; rw [hn0, mul_zero] at idx; exact Fin.elim0 idx
  rw [hflat, joinVec_split, joinVec_split]

/-- Balas disjunctive linear system for `k` systems `S i : LinSys p q n`.
Equality rows (`n + (1 + k * p)`): `x - ∑ y_i = 0`, `∑ λ_i = 1`, and `A_i y_i - λ_i b_i = 0`.
Inequality rows (`k * q + k`): `B_i y_i - λ_i d_i ≤ 0` and `-λ_i ≤ 0`. -/
def balasSys {k p q n : ℕ} (S : Fin k → LinSys p q n) :
    LinSys (n + (1 + k * p)) (k * q + k) (n + (k * n + k)) where
  A := Matrix.of fun row col =>
    if h1 : row.val < n then
      if hc1 : col.val < n then (if col.val = row.val then 1 else 0)
      else if hc2 : col.val - n < k * n then
        if (col.val - n) % n = row.val then (-1) else 0
      else 0
    else if h2 : row.val - n = 0 then
      if hc3 : n + k * n ≤ col.val then 1 else 0
    else
      let r := row.val - n - 1
      if hp : 0 < p then
        let i : Fin k := ⟨r / p, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p k]; omega)⟩
        let a : Fin p := ⟨r % p, Nat.mod_lt _ hp⟩
        if hc1 : col.val < n then 0
        else if hc2 : col.val - n < k * n then
          if hn : 0 < n then
            if (col.val - n) / n = i.val then
              (S i).A a ⟨(col.val - n) % n, Nat.mod_lt _ hn⟩
            else 0
          else 0
        else
          if col.val - n - k * n = i.val then -(S i).b a else 0
      else 0
  b := fun row => if row.val = n then 1 else 0
  B := Matrix.of fun row col =>
    if h1 : row.val < k * q then
      if hq : 0 < q then
        let i : Fin k := ⟨row.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q k]; exact h1)⟩
        let r : Fin q := ⟨row.val % q, Nat.mod_lt _ hq⟩
        if hc1 : col.val < n then 0
        else if hc2 : col.val - n < k * n then
          if hn : 0 < n then
            if (col.val - n) / n = i.val then
              (S i).B r ⟨(col.val - n) % n, Nat.mod_lt _ hn⟩
            else 0
          else 0
        else
          if col.val - n - k * n = i.val then -(S i).d r else 0
      else 0
    else
      let i := row.val - k * q
      if col.val = n + k * n + i then (-1) else 0
  d := 0

/-- The Balas disjunctive polyhedron `{(x, y, λ) | x = ∑ y_i ∧ ∑ λ_i = 1 ∧ λ_i ≥ 0 ∧ (λ_i, y_i) ∈ hom(S_i)}`. -/
def balasPoly {k p q n : ℕ} (S : Fin k → LinSys p q n) : Set (Fin (n + (k * n + k)) → ℚ) :=
  {z | balasX z = ∑ i : Fin k, balasY z i ∧
       (∑ i : Fin k, balasLam z i) = 1 ∧
       (∀ i : Fin k, 0 ≤ balasLam z i) ∧
       (∀ i : Fin k, (S i).A *ᵥ balasY z i = balasLam z i • (S i).b) ∧
       (∀ i : Fin k, ∀ r : Fin q, ((S i).B *ᵥ balasY z i) r ≤ balasLam z i * (S i).d r)}

/-- Evaluation of `(balasSys S).A *ᵥ z`. -/
theorem balasSys_mulVec_A {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (z : Fin (n + (k * n + k)) → ℚ) :
    (∀ c : Fin n, ((balasSys S).A *ᵥ z) (Fin.castAdd (1 + k * p) c) =
      balasX z c - ∑ i : Fin k, balasY z i c) ∧
    ((balasSys S).A *ᵥ z) (Fin.natAdd n (Fin.castAdd (k * p) 0)) =
      ∑ i : Fin k, balasLam z i ∧
    (∀ (i : Fin k) (a : Fin p),
      ((balasSys S).A *ᵥ z)
        (Fin.natAdd n (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩)) =
      ((S i).A *ᵥ balasY z i) a - balasLam z i * (S i).b a) := by
  refine ⟨fun c => ?_, ?_, fun i a => ?_⟩
  · change (∑ col : Fin (n + (k * n + k)),
      (balasSys S).A (Fin.castAdd (1 + k * p) c) col * z col) = _
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hs1 : (∑ j : Fin n, (balasSys S).A (Fin.castAdd (1 + k * p) c)
        (Fin.castAdd (k * n + k) j) * z (Fin.castAdd (k * n + k) j)) = balasX z c := by
      rw [Finset.sum_eq_single c]
      · simp [balasSys, c.isLt, balasX, splitLeft]
      · intro j _ hne
        have hne' : j.val ≠ c.val := fun h => hne (Fin.ext h)
        simp [balasSys, c.isLt, j.isLt, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs2 : (∑ idx : Fin (k * n), (balasSys S).A (Fin.castAdd (1 + k * p) c)
        (Fin.natAdd n (Fin.castAdd k idx)) * z (Fin.natAdd n (Fin.castAdd k idx))) =
        -∑ i : Fin k, balasY z i c := by
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      let f0 : Fin k → Fin n → ℚ := fun _ j => if j.val = c.val then (-1 : ℚ) else 0
      have htrans : (∑ idx : Fin (k * n), (balasSys S).A (Fin.castAdd (1 + k * p) c)
          (Fin.natAdd n (Fin.castAdd k idx)) * z (Fin.natAdd n (Fin.castAdd k idx))) =
          ∑ idx : Fin (k * n), flatTerm f0 idx * (splitLeft (splitRight z)) idx := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hc1 : ¬ (n + idx.val < n) := by omega
        have hc2 : n + idx.val - n < k * n := by simp [idx.isLt]
        simp [balasSys, flatTerm, f0, c.isLt, hc1, hn, splitLeft, splitRight]
      rw [htrans, sum_flatY, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [f0, balasY]
      · intro j _ hne
        have hne' : j.val ≠ c.val := fun h => hne (Fin.ext h)
        simp [f0, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs3 : (∑ l : Fin k, (balasSys S).A (Fin.castAdd (1 + k * p) c)
        (Fin.natAdd n (Fin.natAdd (k * n) l)) * z (Fin.natAdd n (Fin.natAdd (k * n) l))) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hc1 : ¬ (n + (k * n + l.val) < n) := by omega
      simp [balasSys, c.isLt, hc1]
    rw [hs1, hs2, hs3, add_zero, sub_eq_add_neg]
  · change (∑ col : Fin (n + (k * n + k)),
      (balasSys S).A (Fin.natAdd n (Fin.castAdd (k * p) 0)) col * z col) = _
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hs1 : (∑ j : Fin n, (balasSys S).A (Fin.natAdd n (Fin.castAdd (k * p) 0))
        (Fin.castAdd (k * n + k) j) * z (Fin.castAdd (k * n + k) j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hc3 : ¬ (n + k * n ≤ j.val) := by omega
      simp [balasSys, hc3]
    have hs2 : (∑ idx : Fin (k * n), (balasSys S).A (Fin.natAdd n (Fin.castAdd (k * p) 0))
        (Fin.natAdd n (Fin.castAdd k idx)) * z (Fin.natAdd n (Fin.castAdd k idx))) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hc3 : ¬ (n + k * n ≤ n + idx.val) := by omega
      simp [balasSys, hc3]
    have hs3 : (∑ l : Fin k, (balasSys S).A (Fin.natAdd n (Fin.castAdd (k * p) 0))
        (Fin.natAdd n (Fin.natAdd (k * n) l)) * z (Fin.natAdd n (Fin.natAdd (k * n) l))) =
        ∑ i : Fin k, balasLam z i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc3 : n + k * n ≤ n + (k * n + l.val) := by omega
      simp [balasSys, hc3, balasLam, splitRight]
    rw [hs1, hs2, hs3, zero_add, zero_add]
  · let row : Fin (n + (1 + k * p)) :=
      Fin.natAdd n (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩)
    change (∑ col : Fin (n + (k * n + k)), (balasSys S).A row col * z col) = _
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have h1 : ¬ (row.val < n) := by simp [row]
    have h2 : ¬ (row.val - n = 0) := by simp [row]
    have hr_val : row.val - n - 1 = i.val * p + a.val := by simp [row]
    have hi_val : (row.val - n - 1) / p = i.val := by
      rw [hr_val, Nat.add_comm (i.val * p) a.val, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt a.isLt, zero_add]
    have ha_val : (row.val - n - 1) % p = a.val := by
      rw [hr_val, Nat.add_comm (i.val * p) a.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    have hi_eq : (⟨(row.val - n - 1) / p, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p k]; omega)⟩ : Fin k) = i :=
      Fin.ext hi_val
    have ha_eq : (⟨(row.val - n - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = a := Fin.ext ha_val
    have hs1 : (∑ j : Fin n, (balasSys S).A row (Fin.castAdd (k * n + k) j) *
        z (Fin.castAdd (k * n + k) j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [balasSys, h1, h2, hp, j.isLt]
    have hs2 : (∑ idx : Fin (k * n), (balasSys S).A row (Fin.natAdd n (Fin.castAdd k idx)) *
        z (Fin.natAdd n (Fin.castAdd k idx))) = ((S i).A *ᵥ balasY z i) a := by
      by_cases hn : 0 < n
      · let f0 : Fin k → Fin n → ℚ := fun i' j => if i'.val = i.val then (S i).A a j else 0
        have htrans : (∑ idx : Fin (k * n), (balasSys S).A row (Fin.natAdd n (Fin.castAdd k idx)) *
            z (Fin.natAdd n (Fin.castAdd k idx))) =
            ∑ idx : Fin (k * n), flatTerm f0 idx * (splitLeft (splitRight z)) idx := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          congr 1
          have hc1 : ¬ (n + idx.val < n) := by omega
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd, h1, h2, hp, hc1,
            Nat.add_sub_cancel_left, idx.isLt, hn, ↓reduceDIte, ha_eq, hi_val, flatTerm, f0]
        rw [htrans, sum_flatY, Finset.sum_eq_single i]
        · simp [f0, balasY, Matrix.mulVec, dotProduct]
        · intro j _ hne; simp [f0, Fin.val_inj.ne.mpr hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0; simp [Matrix.mulVec]
    have hs3 : (∑ l : Fin k, (balasSys S).A row (Fin.natAdd n (Fin.natAdd (k * n) l)) *
        z (Fin.natAdd n (Fin.natAdd (k * n) l))) = -(balasLam z i * (S i).b a) := by
      rw [Finset.sum_eq_single i]
      · have hc1 : ¬ (n + (k * n + i.val) < n) := by omega
        have hc2 : ¬ (n + (k * n + i.val) - n < k * n) := by omega
        have hsub : n + (k * n + i.val) - n - k * n = i.val := by omega
        have hlam : z (Fin.natAdd n (Fin.natAdd (k * n) i)) = balasLam z i := rfl
        rw [hlam]
        have hmat : (balasSys S).A row (Fin.natAdd n (Fin.natAdd (k * n) i)) = -(S i).b a := by
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, h1, h2, hp, hc1, hc2, hsub,
            ha_eq, hi_val, ↓reduceDIte, ↓reduceIte]
        rw [hmat]; ring
      · intro l _ hne
        have hc1 : ¬ (n + (k * n + l.val) < n) := by omega
        have hc2 : ¬ (n + (k * n + l.val) - n < k * n) := by omega
        have hsub : n + (k * n + l.val) - n - k * n = l.val := by omega
        have hne' : l.val ≠ i.val := fun h => hne (Fin.ext h)
        have hmat : (balasSys S).A row (Fin.natAdd n (Fin.natAdd (k * n) l)) = 0 := by
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, h1, h2, hp, hc1, hc2, hsub,
            hi_val, hne', ↓reduceDIte, ↓reduceIte]
        rw [hmat, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2, hs3, zero_add, sub_eq_add_neg]

/-- Evaluation of `(balasSys S).B *ᵥ z`. -/
theorem balasSys_mulVec_B {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (z : Fin (n + (k * n + k)) → ℚ) :
    (∀ (i : Fin k) (r : Fin q), ((balasSys S).B *ᵥ z)
      (Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩) =
      ((S i).B *ᵥ balasY z i) r - balasLam z i * (S i).d r) ∧
    (∀ i : Fin k, ((balasSys S).B *ᵥ z) (Fin.natAdd (k * q) i) = -balasLam z i) := by
  constructor
  · intro i r
    let row : Fin (k * q + k) :=
      Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩
    change (∑ col : Fin (n + (k * n + k)), (balasSys S).B row col * z col) = _
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have h1 : row.val < k * q := by simp [row]; nlinarith [i.isLt, r.isLt]
    have hi_val : row.val / q = i.val := by
      simp only [row, Fin.val_castAdd]
      rw [Nat.add_comm (i.val * q) r.val, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt r.isLt, zero_add]
    have hr_val : row.val % q = r.val := by
      simp only [row, Fin.val_castAdd]
      rw [Nat.add_comm (i.val * q) r.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hi_eq : (⟨row.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q k]; exact h1)⟩ : Fin k) = i :=
      Fin.ext hi_val
    have hr_eq : (⟨row.val % q, Nat.mod_lt _ hq⟩ : Fin q) = r := Fin.ext hr_val
    have hs1 : (∑ j : Fin n, (balasSys S).B row (Fin.castAdd (k * n + k) j) *
        z (Fin.castAdd (k * n + k) j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_; simp [balasSys, h1, hq, j.isLt]
    have hs2 : (∑ idx : Fin (k * n), (balasSys S).B row (Fin.natAdd n (Fin.castAdd k idx)) *
        z (Fin.natAdd n (Fin.castAdd k idx))) = ((S i).B *ᵥ balasY z i) r := by
      by_cases hn : 0 < n
      · let f0 : Fin k → Fin n → ℚ := fun i' j => if i'.val = i.val then (S i).B r j else 0
        have htrans : (∑ idx : Fin (k * n), (balasSys S).B row (Fin.natAdd n (Fin.castAdd k idx)) *
            z (Fin.natAdd n (Fin.castAdd k idx))) =
            ∑ idx : Fin (k * n), flatTerm f0 idx * (splitLeft (splitRight z)) idx := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          congr 1
          have hc1 : ¬ (n + idx.val < n) := by omega
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd, h1, hq, hc1,
            Nat.add_sub_cancel_left, idx.isLt, hn, ↓reduceDIte, hr_eq, hi_val, flatTerm, f0]
        rw [htrans, sum_flatY, Finset.sum_eq_single i]
        · simp [f0, balasY, Matrix.mulVec, dotProduct]
        · intro j _ hne; simp [f0, Fin.val_inj.ne.mpr hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0; simp [Matrix.mulVec]
    have hs3 : (∑ l : Fin k, (balasSys S).B row (Fin.natAdd n (Fin.natAdd (k * n) l)) *
        z (Fin.natAdd n (Fin.natAdd (k * n) l))) = -(balasLam z i * (S i).d r) := by
      rw [Finset.sum_eq_single i]
      · have hc1 : ¬ (n + (k * n + i.val) < n) := by omega
        have hc2 : ¬ (n + (k * n + i.val) - n < k * n) := by omega
        have hsub : n + (k * n + i.val) - n - k * n = i.val := by omega
        have hlam : z (Fin.natAdd n (Fin.natAdd (k * n) i)) = balasLam z i := rfl
        rw [hlam]
        have hmat : (balasSys S).B row (Fin.natAdd n (Fin.natAdd (k * n) i)) = -(S i).d r := by
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, h1, hq, hc1, hc2, hsub,
            hr_eq, hi_val, ↓reduceDIte, ↓reduceIte]
        rw [hmat]; ring
      · intro l _ hne
        have hc1 : ¬ (n + (k * n + l.val) < n) := by omega
        have hc2 : ¬ (n + (k * n + l.val) - n < k * n) := by omega
        have hsub : n + (k * n + l.val) - n - k * n = l.val := by omega
        have hne' : l.val ≠ i.val := fun h => hne (Fin.ext h)
        have hmat : (balasSys S).B row (Fin.natAdd n (Fin.natAdd (k * n) l)) = 0 := by
          simp only [balasSys, Matrix.of_apply, Fin.val_natAdd, h1, hq, hc1, hc2, hsub,
            hi_val, hne', ↓reduceDIte, ↓reduceIte]
        rw [hmat, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2, hs3, zero_add, sub_eq_add_neg]
  · intro i
    let row := Fin.natAdd (k * q) i
    change (∑ col : Fin (n + (k * n + k)), (balasSys S).B row col * z col) = -balasLam z i
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have h1 : ¬ (row.val < k * q) := by simp [row]
    have hr_sub : row.val - k * q = i.val := by simp [row]
    have hs1 : (∑ j : Fin n, (balasSys S).B row (Fin.castAdd (k * n + k) j) *
        z (Fin.castAdd (k * n + k) j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.val ≠ n + k * n + (row.val - k * q) := by omega
      simp [balasSys, h1, hne]
    have hs2 : (∑ idx : Fin (k * n), (balasSys S).B row (Fin.natAdd n (Fin.castAdd k idx)) *
        z (Fin.natAdd n (Fin.castAdd k idx))) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hne : n + idx.val ≠ n + k * n + (row.val - k * q) := by omega
      simp [balasSys, h1, hne]
    have hs3 : (∑ l : Fin k, (balasSys S).B row (Fin.natAdd n (Fin.natAdd (k * n) l)) *
        z (Fin.natAdd n (Fin.natAdd (k * n) l))) = -balasLam z i := by
      rw [Finset.sum_eq_single i]
      · simp [balasSys, h1, hr_sub, balasLam, splitRight, add_assoc]
      · intro l _ hne
        have hne' : n + (k * n + l.val) ≠ n + k * n + (row.val - k * q) := by omega
        simp [balasSys, h1, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2, hs3, zero_add, zero_add]

private theorem balasSys_mulVec_A_eq_zero {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (z : Fin (n + (k * n + k)) → ℚ)
    (h1 : balasX z = ∑ i : Fin k, balasY z i)
    (h2 : (∑ i : Fin k, balasLam z i) = 0)
    (h3 : ∀ i : Fin k, (S i).A *ᵥ balasY z i = balasLam z i • (S i).b) :
    (balasSys S).A *ᵥ z = 0 := by
  have hA := balasSys_mulVec_A S z
  ext row
  by_cases hlt : row.val < n
  · let c : Fin n := ⟨row.val, hlt⟩
    have hreq : row = Fin.castAdd (1 + k * p) c := rfl
    rw [hreq, hA.1 c, congrFun h1 c, Finset.sum_apply, sub_self]; rfl
  · by_cases hzero : row.val - n = 0
    · have hreq : row = Fin.natAdd n (Fin.castAdd (k * p) 0) := by ext; simp; omega
      rw [hreq, hA.2.1, h2]; rfl
    · have hp : 0 < p := by
        by_contra hp0
        have hle : p ≤ 0 := Nat.le_of_not_lt hp0
        have hl : row.val < n + (1 + k * p) := row.isLt
        nlinarith [show row.val ≥ n + 1 by omega]
      let idx := row.val - n - 1
      have hidx_lt : idx < p * k := by rw [Nat.mul_comm p k]; omega
      let i : Fin k := ⟨idx / p, Nat.div_lt_of_lt_mul hidx_lt⟩
      let a : Fin p := ⟨idx % p, Nat.mod_lt _ hp⟩
      have hreq : row = Fin.natAdd n
          (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩) := by
        ext
        simp only [Fin.val_natAdd, i, a]
        have hdm := Nat.div_add_mod idx p
        rw [Nat.mul_comm p (idx / p)] at hdm
        omega
      rw [hreq, hA.2.2 i a, congrFun (h3 i) a, Pi.smul_apply, smul_eq_mul, sub_self]; rfl

private theorem balasIneq_row_cases {k q : ℕ} (row : Fin (k * q + k)) :
    (0 < q ∧ ∃ (i : Fin k) (r : Fin q),
      row = Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩) ∨
    (∃ i : Fin k, row = Fin.natAdd (k * q) i) := by
  by_cases h1 : row.val < k * q
  · have hq : 0 < q := by
      by_contra hq0
      have hle : q ≤ 0 := Nat.le_of_not_lt hq0
      nlinarith [h1]
    have hlt : row.val < q * k := by rw [Nat.mul_comm q k]; exact h1
    let i : Fin k := ⟨row.val / q, Nat.div_lt_of_lt_mul hlt⟩
    let r : Fin q := ⟨row.val % q, Nat.mod_lt _ hq⟩
    refine Or.inl ⟨hq, i, r, ?_⟩
    ext; simp only [Fin.val_castAdd, i, r]
    rw [Nat.mul_comm (row.val / q) q, Nat.div_add_mod row.val q]
  · refine Or.inr ⟨⟨row.val - k * q, by omega⟩, ?_⟩
    ext; simp; omega

/-- `(balasSys S).poly = balasPoly S`. -/
theorem balasSys_poly {k p q n : ℕ} (S : Fin k → LinSys p q n) :
    (balasSys S).poly = balasPoly S := by
  ext z
  have hA := balasSys_mulVec_A S z
  have hB := balasSys_mulVec_B S z
  simp only [LinSys.poly, balasPoly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzA, hzB⟩
    refine ⟨funext fun c => ?_, ?_, fun i => ?_, fun i => funext fun a => ?_, fun i r => ?_⟩
    · have hc := congrFun hzA (Fin.castAdd (1 + k * p) c)
      rw [hA.1 c] at hc
      have hbn : ¬ ((Fin.castAdd (1 + k * p) c).val = n) := by simp [c.isLt.ne]
      simp only [balasSys, hbn, ↓reduceIte] at hc
      rw [Finset.sum_apply]; exact sub_eq_zero.mp hc
    · have hs := congrFun hzA (Fin.natAdd n (Fin.castAdd (k * p) (0 : Fin 1)))
      rw [hA.2.1] at hs
      have hbn : (Fin.natAdd n (Fin.castAdd (k * p) (0 : Fin 1))).val = n := by simp
      simp only [balasSys, hbn, ↓reduceIte] at hs
      exact hs
    · have hl := hzB (Fin.natAdd (k * q) i)
      rw [hB.2 i] at hl; change -balasLam z i ≤ 0 at hl; linarith
    · let rowA : Fin (n + (1 + k * p)) :=
        Fin.natAdd n (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩)
      have ha := congrFun hzA rowA
      rw [hA.2.2 i a] at ha
      have hbn : ¬ (rowA.val = n) := by simp [rowA]
      simp only [balasSys, hbn, ↓reduceIte] at ha
      exact sub_eq_zero.mp ha
    · have hr := hzB (Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩)
      rw [hB.1 i r] at hr
      change ((S i).B *ᵥ balasY z i) r - balasLam z i * (S i).d r ≤ 0 at hr
      linarith
  · rintro ⟨hx, hlam1, hlann, hAy, hBy⟩
    refine ⟨funext fun row => ?_, fun row => ?_⟩
    · by_cases h1 : row.val < n
      · let c : Fin n := ⟨row.val, h1⟩
        have hreq : row = Fin.castAdd (1 + k * p) c := by ext; rfl
        have hb_row : (balasSys S).b row = 0 := by simp [balasSys, show row.val ≠ n by omega]
        rw [hb_row, hreq, hA.1 c, congrFun hx c, Finset.sum_apply, sub_self]
      · by_cases h2 : row.val - n = 0
        · have hreq : row = Fin.natAdd n (Fin.castAdd (k * p) (0 : Fin 1)) := by ext; simp; omega
          have hb_row : (balasSys S).b row = 1 := by simp [balasSys, show row.val = n by omega]
          rw [hb_row, hreq, hA.2.1, hlam1]
        · have hp : 0 < p := by
            by_contra hp0
            have hle : p ≤ 0 := Nat.le_of_not_lt hp0
            have hl : row.val < n + (1 + k * p) := row.isLt
            nlinarith [show row.val ≥ n + 1 by omega]
          let idx := row.val - n - 1
          have hidx_lt : idx < p * k := by rw [Nat.mul_comm p k]; omega
          let i : Fin k := ⟨idx / p, Nat.div_lt_of_lt_mul hidx_lt⟩
          let a : Fin p := ⟨idx % p, Nat.mod_lt _ hp⟩
          have hreq : row = Fin.natAdd n
              (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩) := by
            ext; simp only [Fin.val_natAdd, i, a]
            have hdm := Nat.div_add_mod idx p
            rw [Nat.mul_comm p (idx / p)] at hdm; omega
          have hb_row : (balasSys S).b row = 0 := by simp [balasSys, show row.val ≠ n by omega]
          rw [hb_row, hreq, hA.2.2 i a, congrFun (hAy i) a, Pi.smul_apply, smul_eq_mul, sub_self]
    · rcases balasIneq_row_cases row with ⟨_, i, r, hreq⟩ | ⟨i, hreq⟩
      · rw [hreq, hB.1 i r]
        change ((S i).B *ᵥ balasY z i) r - balasLam z i * (S i).d r ≤ 0
        linarith [hBy i r]
      · rw [hreq, hB.2 i]
        change -balasLam z i ≤ 0
        linarith [hlann i]

/-- When all input polytopes `(S i).poly` are bounded (`IsBounded (S i).poly`), `balasSys S` is
pointed and bounded, and `balasX '' balasPoly S` equals `convexHull ℚ (⋃ i, (S i).poly)`
(guarded Proposition 2). -/
theorem prop2_balas_compact {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (hne : ∀ i : Fin k, (S i).poly.Nonempty) (hbdd : ∀ i : Fin k, IsBounded (S i).poly) :
    IsPointed (balasSys S) ∧ IsBounded (balasPoly S) ∧
      (balasX : (Fin (n + (k * n + k)) → ℚ) → Fin n → ℚ) '' balasPoly S =
        (convexHull ℚ (⋃ i : Fin k, (S i).poly) : Set (Fin n → ℚ)) := by
  have hrec_bdd : ∀ i : Fin k, (S i).recCone = {0} := fun i =>
    ((S i).isBounded_iff_recCone_eq_zero (hne i)).mp (hbdd i)
  have hrec0 : (balasSys S).recCone = {0} := by
    apply Set.Subset.antisymm _ (by intro z hz; rw [hz]; exact ⟨by simp, fun _ => by simp⟩)
    intro z hz
    have hA := balasSys_mulVec_A S z
    have hB := balasSys_mulVec_B S z
    have hx : balasX z = ∑ i : Fin k, balasY z i := by
      ext c
      have hrow := congrFun hz.1 (Fin.castAdd (1 + k * p) c)
      rw [hA.1 c, Pi.zero_apply] at hrow
      rw [Finset.sum_apply]
      exact sub_eq_zero.mp hrow
    have hlam0 : (∑ i : Fin k, balasLam z i) = 0 := by
      have := congrFun hz.1 (Fin.natAdd n (Fin.castAdd (k * p) 0))
      rw [hA.2.1] at this; exact this
    have hlam_nn : ∀ i : Fin k, 0 ≤ balasLam z i := fun i => by
      have := hz.2 (Fin.natAdd (k * q) i)
      rw [hB.2 i] at this; change -balasLam z i ≤ 0 at this; linarith
    have hlam_i : ∀ i : Fin k, balasLam z i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hlam_nn j).mp hlam0 i (Finset.mem_univ i)
    have hy0 : ∀ i : Fin k, balasY z i = 0 := fun i => by
      have hy_rec : balasY z i ∈ (S i).recCone := by
        refine ⟨funext fun a => ?_, fun r => ?_⟩
        · have ha := congrFun hz.1
            (Fin.natAdd n (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩))
          rw [hA.2.2 i a, hlam_i i, zero_mul, sub_zero] at ha; exact ha
        · have hr := hz.2 (Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩)
          rw [hB.1 i r, hlam_i i, zero_mul, sub_zero] at hr; exact hr
      rw [hrec_bdd i] at hy_rec; exact hy_rec
    have hx0 : balasX z = 0 := by rw [hx]; simp [hy0]
    rw [← balasVec_eta z, hx0, show balasY z = 0 from funext hy0, show balasLam z = 0 from funext hlam_i]
    exact balasVec_zero
  have hpt_bal : IsPointed (balasSys S) := fun z hzA hzB => by
    have hz_rec : z ∈ (balasSys S).recCone := ⟨hzA, fun r => le_of_eq (congrFun hzB r)⟩
    rw [hrec0] at hz_rec; exact hz_rec
  by_cases hk : k = 0
  · subst hk
    have hemp : balasPoly S = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hlam1, _⟩; simp at hlam1
    have hbdd_bal : IsBounded (balasPoly S) := by
      refine ⟨0, fun z hz => ?_⟩; rw [hemp] at hz; exact absurd hz (Set.notMem_empty z)
    refine ⟨hpt_bal, hbdd_bal, ?_⟩
    rw [hemp, Set.image_empty]
    simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hbal_ne : (balasPoly S).Nonempty := by
    let i0 : Fin k := ⟨0, hk_pos⟩
    obtain ⟨x0, hx0⟩ := hne i0
    refine ⟨balasVec x0 (Pi.single i0 x0) (Pi.single i0 1), ?_⟩
    refine ⟨by simp, by simp, fun i => by by_cases hi : i = i0 <;> simp [hi],
      fun i => by by_cases hi : i = i0 <;> simp [hi, hx0.1],
      fun i r => by by_cases hi : i = i0 <;> simp [hi, hx0.2 r]⟩
  have hbdd_bal : IsBounded (balasPoly S) := by
    rw [← balasSys_poly]
    exact ((balasSys S).isBounded_iff_recCone_eq_zero (balasSys_poly S ▸ hbal_ne)).mpr hrec0
  have hImg : balasX '' balasPoly S =
      (convexHull ℚ (⋃ i : Fin k, (S i).poly) : Set (Fin n → ℚ)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨z, ⟨hx, hlam1, hlann, hAy, hBy⟩, rfl⟩
      choose x_wit hx_wit using hne
      let pts : Fin k → Fin n → ℚ := fun i =>
        if hi : balasLam z i = 0 then x_wit i else (balasLam z i)⁻¹ • balasY z i
      have hpts_mem : ∀ i : Fin k, pts i ∈ ⋃ j : Fin k, (S j).poly := fun i => by
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        by_cases hi : balasLam z i = 0
        · simp [pts, hi, hx_wit i]
        · have hpos : 0 < balasLam z i := lt_of_le_of_ne (hlann i) (Ne.symm hi)
          simp only [pts, hi, ↓reduceDIte]
          refine ⟨by rw [Matrix.mulVec_smul, hAy i, smul_smul, inv_mul_cancel₀ hi, one_smul], fun r => ?_⟩
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hmul := mul_le_mul_of_nonneg_left (hBy i r) (inv_nonneg.mpr (le_of_lt hpos))
          rwa [← mul_assoc, inv_mul_cancel₀ hi, one_mul] at hmul
      have hy_zero : ∀ i : Fin k, balasLam z i = 0 → balasY z i = 0 := fun i hi => by
        have hrec : balasY z i ∈ (S i).recCone := by
          refine ⟨by rw [hAy i, hi, zero_smul], fun r => by simpa [hi] using hBy i r⟩
        rw [hrec_bdd i] at hrec; exact hrec
      have hcomb : balasX z = ∑ i : Fin k, balasLam z i • pts i := by
        rw [hx]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : balasLam z i = 0
        · simp [pts, hi, hy_zero i hi]
        · simp [pts, hi, smul_smul]
      rw [hcomb]
      have hcm := Finset.univ.centerMass_mem_convexHull (fun i _ => hlann i)
        (by rw [hlam1]; exact one_pos) (fun i _ => hpts_mem i)
      simpa [Finset.centerMass, hlam1] using hcm
    · have hconv_img : Convex ℚ (balasX '' balasPoly S) := by
        have hconv_bal : Convex ℚ (balasPoly S) := by
          rw [← balasSys_poly]; exact (balasSys S).poly_convex
        exact hconv_bal.linear_image (splitLeftLM n (k * n + k))
      refine convexHull_min ?_ hconv_img
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i0, hx_i0⟩
      refine ⟨balasVec x (Pi.single i0 x) (Pi.single i0 1), ?_, by simp⟩
      refine ⟨by simp, by simp, fun i => by by_cases hi : i = i0 <;> simp [hi],
        fun i => by by_cases hi : i = i0 <;> simp [hi, hx_i0.1],
        fun i r => by by_cases hi : i = i0 <;> simp [hi, hx_i0.2 r]⟩
  exact ⟨hpt_bal, hbdd_bal, hImg⟩

/-- Circuit decomposition of `balasSys S`: every circuit `(g_x, g_y, g_λ)` is supported either
on a single block `i` with `g_λ = 0` and `g_y_i ∈ C(S i)`, or on two blocks `i1 ≠ i2` with
`g_λ_{i1} = -g_λ_{i2} ≠ 0` and `g_x` a nonzero multiple of `v1 - v2` for basic solutions
`v1 ∈ B(S i1)`, `v2 ∈ B(S i2)` (Lemma 10, system level). -/
theorem lemma10_balasSys_circuits {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (hpt : ∀ i : Fin k, IsPointed (S i))
    (g : Fin (n + (k * n + k)) → ℚ) (hg : IsCircuit (balasSys S) g) :
    (∃ i0 : Fin k, balasLam g = 0 ∧ (∀ i ≠ i0, balasY g i = 0) ∧
      balasX g = balasY g i0 ∧ IsCircuit (S i0) (balasY g i0)) ∨
    (∃ (i1 i2 : Fin k) (c : ℚ) (v1 v2 : Fin n → ℚ),
      i1 ≠ i2 ∧ c ≠ 0 ∧ balasLam g i1 = c ∧ balasLam g i2 = -c ∧
      (∀ i, i ≠ i1 → i ≠ i2 → balasY g i = 0 ∧ balasLam g i = 0) ∧
      IsBasicSol (S i1) v1 ∧ IsBasicSol (S i2) v2 ∧
      balasY g i1 = c • v1 ∧ balasY g i2 = (-c) • v2 ∧ balasX g = c • (v1 - v2)) := by
  have hA := balasSys_mulVec_A S g
  have hB := balasSys_mulVec_B S g
  have hx : balasX g = ∑ i : Fin k, balasY g i := by
    ext c
    have hrow := congrFun hg.1 (Fin.castAdd (1 + k * p) c)
    rw [hA.1 c, Pi.zero_apply] at hrow
    rw [Finset.sum_apply]
    exact sub_eq_zero.mp hrow
  have hlam0 : (∑ i : Fin k, balasLam g i) = 0 := by
    have := congrFun hg.1 (Fin.natAdd n (Fin.castAdd (k * p) 0))
    rw [hA.2.1] at this; exact this
  have hAy : ∀ i : Fin k, (S i).A *ᵥ balasY g i = balasLam g i • (S i).b := fun i => by
    ext a
    have ha := congrFun hg.1
      (Fin.natAdd n (Fin.natAdd 1 ⟨i.val * p + a.val, by nlinarith [i.isLt, a.isLt]⟩))
    rw [hA.2.2 i a] at ha; exact sub_eq_zero.mp ha
  by_cases h_zero_lam : ∃ i0 : Fin k, balasLam g i0 = 0 ∧ balasY g i0 ≠ 0
  · rcases h_zero_lam with ⟨i0, hlam_i0, hy_i0⟩
    left
    let z' := balasVec (balasY g i0) (Pi.single i0 (balasY g i0)) 0
    have hz'A : (balasSys S).A *ᵥ z' = 0 :=
      balasSys_mulVec_A_eq_zero S z' (by simp [z']) (by simp [z']) fun i => by
        by_cases hi : i = i0
        · subst hi; simp [z', hAy i, hlam_i0]
        · simp [z', Pi.single_eq_of_ne hi]
    have hz'0 : z' ≠ 0 := fun h0 => hy_i0 (by simpa [z'] using congrArg (fun u => balasY u i0) h0)
    have hsub : supp ((balasSys S).B *ᵥ z') ⊆ supp ((balasSys S).B *ᵥ g) := by
      have hB' := balasSys_mulVec_B S z'
      intro row hrow
      rw [mem_supp_iff] at hrow ⊢
      rcases balasIneq_row_cases row with ⟨_, i, r, hreq⟩ | ⟨i, hreq⟩
      · rw [hreq, hB'.1 i r] at hrow
        rw [hreq, hB.1 i r]
        by_cases hi : i = i0
        · subst hi; simpa [z', hlam_i0] using hrow
        · exfalso; apply hrow; simp [z', Pi.single_eq_of_ne hi]
      · rw [hreq, hB'.2 i] at hrow
        exfalso; apply hrow; simp [z']
    have heq := hg.2.2 z' hz'A hz'0 hsub
    have hlam_all : balasLam g = 0 := by
      ext i
      have h0 : Fin.natAdd (k * q) i ∉ supp ((balasSys S).B *ᵥ z') := by
        rw [mem_supp_iff, (balasSys_mulVec_B S z').2 i]; simp [z']
      rw [heq, mem_supp_iff, hB.2 i, ne_eq, neg_eq_zero] at h0
      exact not_not.mp h0
    have hy_other : ∀ i ≠ i0, balasY g i = 0 := by
      intro i hi
      have hAi : (S i).A *ᵥ balasY g i = 0 := by
        rw [hAy i, hlam_all, Pi.zero_apply, zero_smul]
      have hBi : (S i).B *ᵥ balasY g i = 0 := by
        ext r
        have h0 : Fin.castAdd k ⟨i.val * q + r.val, by nlinarith [i.isLt, r.isLt]⟩ ∉
            supp ((balasSys S).B *ᵥ z') := by
          rw [mem_supp_iff, (balasSys_mulVec_B S z').1 i r]
          simp [z', Pi.single_eq_of_ne hi]
        rw [heq, mem_supp_iff, hB.1 i r, hlam_all, Pi.zero_apply, zero_mul, sub_zero, ne_eq] at h0
        exact not_not.mp h0
      exact hpt i (balasY g i) hAi hBi
    refine ⟨i0, hlam_all, hy_other, ?_, ?_⟩
    · rw [hx, Finset.sum_eq_single i0]
      · intro j _ hj; exact hy_other j hj
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine ⟨by simpa [hlam_i0] using hAy i0, hy_i0, fun w hwA hw0 hsub_w => ?_⟩
      let zw := balasVec w (Pi.single i0 w) 0
      have hzwA : (balasSys S).A *ᵥ zw = 0 :=
        balasSys_mulVec_A_eq_zero S zw (by simp [zw]) (by simp [zw]) fun i => by
          by_cases hi : i = i0
          · subst hi; simp [zw, hwA]
          · simp [zw, Pi.single_eq_of_ne hi]
      have hzw0 : zw ≠ 0 := fun h0 => hw0 (by simpa [zw] using congrArg (fun u => balasY u i0) h0)
      have hsub_zw : supp ((balasSys S).B *ᵥ zw) ⊆ supp ((balasSys S).B *ᵥ g) := by
        have hB' := balasSys_mulVec_B S zw
        intro row hrow
        rw [mem_supp_iff] at hrow ⊢
        rcases balasIneq_row_cases row with ⟨_, i, r, hreq⟩ | ⟨i, hreq⟩
        · rw [hreq, hB'.1 i r] at hrow
          rw [hreq, hB.1 i r]
          by_cases hi : i = i0
          · subst hi
            simp only [zw, balasY_balasVec, balasLam_balasVec, Pi.single_eq_same, Pi.zero_apply,
              zero_mul, sub_zero] at hrow
            simpa [hlam_i0] using mem_supp_iff.mp (hsub_w (mem_supp_iff.mpr hrow))
          · exfalso; apply hrow; simp [zw, Pi.single_eq_of_ne hi]
        · rw [hreq, hB'.2 i] at hrow; exfalso; apply hrow; simp [zw]
      have heq_zw := hg.2.2 zw hzwA hzw0 hsub_zw
      ext r
      have hr := Finset.ext_iff.mp heq_zw (Fin.castAdd k ⟨i0.val * q + r.val, by nlinarith [i0.isLt, r.isLt]⟩)
      simp only [mem_supp_iff, hB.1 i0 r, (balasSys_mulVec_B S zw).1 i0 r, zw, balasY_balasVec,
        balasLam_balasVec, Pi.single_eq_same, Pi.zero_apply, zero_mul, sub_zero, hlam_i0] at hr
      rw [mem_supp_iff, mem_supp_iff]
      exact hr
  · push Not at h_zero_lam
    right
    have hlam_ne0 : ∃ i1 : Fin k, balasLam g i1 ≠ 0 := by
      by_contra hno; push Not at hno
      apply hg.2.1
      have hy0 : ∀ i : Fin k, balasY g i = 0 := fun i => h_zero_lam i (hno i)
      have hx0 : balasX g = 0 := by rw [hx]; simp [hy0]
      rw [← balasVec_eta g, hx0, show balasY g = 0 from funext hy0, show balasLam g = 0 from funext hno]
      exact balasVec_zero
    rcases hlam_ne0 with ⟨ia, hia⟩
    have hpos_ex : ∃ i1 : Fin k, 0 < balasLam g i1 := by
      by_contra hno; push Not at hno
      have hall : ∀ i : Fin k, balasLam g i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hno j).mp hlam0 i (Finset.mem_univ i)
      exact hia (hall ia)
    have hneg_ex : ∃ i2 : Fin k, balasLam g i2 < 0 := by
      by_contra hno; push Not at hno
      have hall : ∀ i : Fin k, balasLam g i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hno j).mp hlam0 i (Finset.mem_univ i)
      exact hia (hall ia)
    rcases hpos_ex with ⟨i1, hi1⟩
    rcases hneg_ex with ⟨i2, hi2⟩
    have hi12 : i1 ≠ i2 := fun h => by rw [h] at hi1; linarith
    let v1 := (balasLam g i1)⁻¹ • balasY g i1
    let v2 := (balasLam g i2)⁻¹ • balasY g i2
    let z' := balasVec (v1 - v2) (Pi.single i1 v1 + Pi.single i2 (-v2))
      (Pi.single i1 (1 : ℚ) + Pi.single i2 (-1 : ℚ))
    have hz'A : (balasSys S).A *ᵥ z' = 0 :=
      balasSys_mulVec_A_eq_zero S z' (by simp [z', Finset.sum_add_distrib, sub_eq_add_neg])
        (by simp [z', Finset.sum_add_distrib]) fun i => by
          simp only [z', balasY_balasVec, balasLam_balasVec, Pi.add_apply]
          by_cases h_1 : i = i1
          · subst h_1
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi12, add_zero, one_smul]
            rw [Matrix.mulVec_smul, hAy i, smul_smul, inv_mul_cancel₀ (ne_of_gt hi1), one_smul]
          · by_cases h_2 : i = i2
            · subst h_2
              simp only [Pi.single_eq_of_ne hi12.symm, Pi.single_eq_same, zero_add]
              rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hAy i, smul_smul,
                inv_mul_cancel₀ (ne_of_lt hi2), one_smul]
              simp
            · simp [Pi.single_eq_of_ne h_1, Pi.single_eq_of_ne h_2]
    have hz'0 : z' ≠ 0 := fun h0 => by
      have h1 := congrArg (fun u => balasLam u i1) h0
      simp [z', hi12] at h1
    have hsub : supp ((balasSys S).B *ᵥ z') ⊆ supp ((balasSys S).B *ᵥ g) := by
      have hB' := balasSys_mulVec_B S z'
      intro row hrow
      rw [mem_supp_iff] at hrow ⊢
      rcases balasIneq_row_cases row with ⟨_, i, r, hreq⟩ | ⟨i, hreq⟩
      · rw [hreq, hB'.1 i r] at hrow
        rw [hreq, hB.1 i r]
        by_cases h_1 : i = i1
        · subst h_1
          simp only [z', balasY_balasVec, balasLam_balasVec, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hi12, add_zero, one_mul, v1, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul] at hrow
          intro heq0; apply hrow
          calc (balasLam g i)⁻¹ * ((S i).B *ᵥ balasY g i) r - (S i).d r
              = (balasLam g i)⁻¹ * (((S i).B *ᵥ balasY g i) r - balasLam g i * (S i).d r) := by
                field_simp [ne_of_gt hi1]
            _ = 0 := by rw [heq0, mul_zero]
        · by_cases h_2 : i = i2
          · subst h_2
            simp only [z', balasY_balasVec, balasLam_balasVec, Pi.add_apply,
              Pi.single_eq_of_ne hi12.symm, Pi.single_eq_same, zero_add, v2, Matrix.mulVec_neg,
              Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hrow
            intro heq0; apply hrow
            calc -((balasLam g i)⁻¹ * ((S i).B *ᵥ balasY g i) r) - (-1) * (S i).d r
                = -(balasLam g i)⁻¹ *
                    (((S i).B *ᵥ balasY g i) r - balasLam g i * (S i).d r) := by
                  field_simp [ne_of_lt hi2]; ring
              _ = 0 := by rw [heq0, mul_zero]
          · exfalso; apply hrow
            simp [z', Pi.single_eq_of_ne h_1, Pi.single_eq_of_ne h_2]
      · rw [hreq, hB'.2 i] at hrow
        rw [hreq, hB.2 i]
        by_cases h_1 : i = i1
        · subst h_1; exact neg_ne_zero.mpr (ne_of_gt hi1)
        · by_cases h_2 : i = i2
          · subst h_2; exact neg_ne_zero.mpr (ne_of_lt hi2)
          · exfalso; apply hrow; simp [z', Pi.single_eq_of_ne h_1, Pi.single_eq_of_ne h_2]
    have heq := hg.2.2 z' hz'A hz'0 hsub
    have hother : ∀ i : Fin k, i ≠ i1 → i ≠ i2 → balasY g i = 0 ∧ balasLam g i = 0 := by
      intro i hne1 hne2
      have hlam_i : balasLam g i = 0 := by
        have h0 : Fin.natAdd (k * q) i ∉ supp ((balasSys S).B *ᵥ z') := by
          rw [mem_supp_iff, (balasSys_mulVec_B S z').2 i]
          simp [z', Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
        rw [heq, mem_supp_iff, hB.2 i, ne_eq, neg_eq_zero] at h0
        exact not_not.mp h0
      exact ⟨h_zero_lam i hlam_i, hlam_i⟩
    have hlam2_eq : balasLam g i2 = -balasLam g i1 := by
      have hsum : balasLam g i1 + balasLam g i2 = 0 := by
        have hsplit : ∑ i : Fin k, balasLam g i = balasLam g i1 + balasLam g i2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase i1).erase i2, balasLam g x = 0 :=
            Finset.sum_eq_zero fun j hj =>
              (hother j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                (Finset.ne_of_mem_erase hj)).2
          rw [hrest, add_zero]
        linarith
      linarith
    have hbas_of : ∀ i0 : Fin k, balasLam g i0 ≠ 0 →
        IsBasicSol (S i0) ((balasLam g i0)⁻¹ • balasY g i0) := by
      intro i0 hi0
      refine ⟨by rw [Matrix.mulVec_smul, hAy i0, smul_smul, inv_mul_cancel₀ hi0, one_smul],
        fun w hwA hwB => ?_⟩
      by_contra hw0
      let zw := balasVec w (Pi.single i0 w) 0
      have hzwA : (balasSys S).A *ᵥ zw = 0 :=
        balasSys_mulVec_A_eq_zero S zw (by simp [zw]) (by simp [zw]) fun i => by
          by_cases hi : i = i0
          · subst hi; simp [zw, hwA]
          · simp [zw, Pi.single_eq_of_ne hi]
      have hzw0 : zw ≠ 0 := fun h0 => hw0 (by simpa [zw] using congrArg (fun u => balasY u i0) h0)
      have hsub_zw : supp ((balasSys S).B *ᵥ zw) ⊆ supp ((balasSys S).B *ᵥ g) := by
        have hB' := balasSys_mulVec_B S zw
        intro row hrow
        rw [mem_supp_iff] at hrow ⊢
        rcases balasIneq_row_cases row with ⟨_, i, r, hreq⟩ | ⟨i, hreq⟩
        · rw [hreq, hB'.1 i r] at hrow
          rw [hreq, hB.1 i r]
          by_cases hi : i = i0
          · subst hi
            simp only [zw, balasY_balasVec, balasLam_balasVec, Pi.single_eq_same, Pi.zero_apply,
              zero_mul, sub_zero] at hrow
            intro hge; apply hrow; apply hwB r
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have := congrArg (fun t => (balasLam g i)⁻¹ * t) (sub_eq_zero.mp hge)
            field_simp [hi0] at this ⊢
            exact this
          · exfalso; apply hrow; simp [zw, Pi.single_eq_of_ne hi]
        · rw [hreq, hB'.2 i] at hrow; exfalso; apply hrow; simp [zw]
      have heq_zw := hg.2.2 zw hzwA hzw0 hsub_zw
      have hlam_mem : Fin.natAdd (k * q) i0 ∈ supp ((balasSys S).B *ᵥ g) := by
        rw [mem_supp_iff, hB.2 i0]; exact neg_ne_zero.mpr hi0
      rw [← heq_zw, mem_supp_iff, (balasSys_mulVec_B S zw).2 i0] at hlam_mem
      simp [zw] at hlam_mem
    have hy1 : balasY g i1 = balasLam g i1 • v1 := by
      simp [v1, smul_smul, mul_inv_cancel₀ (ne_of_gt hi1)]
    have hy2 : balasY g i2 = (-balasLam g i1) • v2 := by
      rw [← hlam2_eq]; simp [v2, smul_smul, mul_inv_cancel₀ (ne_of_lt hi2)]
    have hx_eq : balasX g = balasLam g i1 • (v1 - v2) := by
      have hsum : ∑ i : Fin k, balasY g i = balasY g i1 + balasY g i2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i1).erase i2, balasY g x = 0 :=
          Finset.sum_eq_zero fun j hj =>
            (hother j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
              (Finset.ne_of_mem_erase hj)).1
        rw [hrest, add_zero]
      rw [hx, hsum, hy1, hy2, neg_smul, smul_sub, sub_eq_add_neg]
    exact ⟨i1, i2, balasLam g i1, v1, v2, hi12, ne_of_gt hi1, rfl, hlam2_eq, hother,
      hbas_of i1 (ne_of_gt hi1), hbas_of i2 (ne_of_lt hi2), hy1, hy2, hx_eq⟩

/-- Any polyhedral circuit of a nonempty pointed system `S.poly` is a circuit of `S` itself
(`IsPolyCircuit S.poly g → IsCircuit S g`), allowing redundant inequalities to be pruned safely
for non-inheritance lower bounds. -/
theorem isPolyCircuit_imp_isCircuit_of_linSys {p q n : ℕ} (S : LinSys p q n)
    (hne : S.poly.Nonempty) (hpt : IsPointed S) (g : Fin n → ℚ) (hg : IsPolyCircuit S.poly g) :
    IsCircuit S g := by
  obtain ⟨pM, qM, SM, hmin⟩ := exists_minimalDesc S.isRationalPolyhedron hne
  have hgM : IsCircuit SM g := (isPolyCircuit_iff_isCircuit hmin g).mp hg
  have hrow_map : ∀ j : Fin qM, ∃ r : Fin q,
      (∃ x ∈ S.poly, (S.B *ᵥ x) r < S.d r) ∧
      {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j} = {x ∈ S.poly | (S.B *ᵥ x) r = S.d r} := by
    intro j
    have hFac := hmin.row_facet j
    rcases hFac with ⟨⟨xF, hxF⟩, hF_prop, ⟨_, hF_eq⟩, hF_dim⟩
    rcases hF_eq with h_emp | ⟨c, δ, hval, hEq⟩
    · exfalso; rw [h_emp] at hxF; exact hxF
    obtain ⟨u, y, hy_nn, hABc, hbud⟩ := (linSys_farkas_affine_iff S hne c δ).mp hval
    have hxFS : xF ∈ S.poly := hxF.1
    have hcxF : c ⬝ᵥ xF = δ := (hEq ▸ hxF).2
    have hgap0 : δ - (u ⬝ᵥ S.b + y ⬝ᵥ S.d) = 0 := by
      have h1 : c ⬝ᵥ xF = u ⬝ᵥ S.b + y ⬝ᵥ (S.B *ᵥ xF) := by
        conv_lhs =>
          rw [← hABc, add_dotProduct, dotProduct_comm (S.Aᵀ *ᵥ u), dotProduct_comm (S.Bᵀ *ᵥ y),
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            dotProduct_comm (S.A *ᵥ xF), dotProduct_comm (S.B *ᵥ xF)]
        rw [hxFS.1]
      have hyle : y ⬝ᵥ (S.B *ᵥ xF) ≤ y ⬝ᵥ S.d :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hxFS.2 r) (hy_nn r)
      linarith
    have hr_ex : ∃ r : Fin q, 0 < y r ∧ ∃ x ∈ S.poly, (S.B *ᵥ x) r < S.d r := by
      by_contra hno; push Not at hno
      have hall : S.poly ⊆ {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j} := by
        intro x hx
        rw [hEq]
        refine ⟨hx, ?_⟩
        have hcx : c ⬝ᵥ x = u ⬝ᵥ S.b + y ⬝ᵥ (S.B *ᵥ x) := by
          conv_lhs =>
            rw [← hABc, add_dotProduct, dotProduct_comm (S.Aᵀ *ᵥ u), dotProduct_comm (S.Bᵀ *ᵥ y),
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              dotProduct_comm (S.A *ᵥ x), dotProduct_comm (S.B *ᵥ x)]
          rw [hx.1]
        have hy_eq : y ⬝ᵥ (S.B *ᵥ x) = y ⬝ᵥ S.d := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hyr : y r = 0
          · simp [hyr]
          · have hypos : 0 < y r := lt_of_le_of_ne (hy_nn r) (Ne.symm hyr)
            have hle := hno r hypos x hx
            rw [le_antisymm (hx.2 r) hle]
        rw [hcx, hy_eq]; linarith
      exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hall)
    rcases hr_ex with ⟨r0, hr0_pos, x_lt, hx_ltP, h_lt⟩
    let F_j := {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j}
    let G_r := {x ∈ S.poly | (S.B *ᵥ x) r0 = S.d r0}
    have hsub : F_j ⊆ G_r := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hxFj : x ∈ {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j} := hx
      have hcx : c ⬝ᵥ x = δ := (hEq ▸ hxFj).2
      have hsum : ∑ r : Fin q, y r * (S.d r - (S.B *ᵥ x) r) = 0 := by
        have h1 : c ⬝ᵥ x = u ⬝ᵥ S.b + y ⬝ᵥ (S.B *ᵥ x) := by
          conv_lhs =>
            rw [← hABc, add_dotProduct, dotProduct_comm (S.Aᵀ *ᵥ u), dotProduct_comm (S.Bᵀ *ᵥ y),
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              dotProduct_comm (S.A *ᵥ x), dotProduct_comm (S.B *ᵥ x)]
          rw [hx.1.1]
        have hdiff : ∑ r : Fin q, y r * (S.d r - (S.B *ᵥ x) r) =
            y ⬝ᵥ S.d - y ⬝ᵥ (S.B *ᵥ x) := by
          simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hnn : ∀ r ∈ Finset.univ, 0 ≤ y r * (S.d r - (S.B *ᵥ x) r) := fun r _ =>
        mul_nonneg (hy_nn r) (sub_nonneg.mpr (hx.1.2 r))
      have hr0_eq := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum r0 (Finset.mem_univ r0)
      rcases mul_eq_zero.mp hr0_eq with hy0 | hdiff0
      · exact absurd hy0 (ne_of_gt hr0_pos)
      · linarith
    have hG_ss : G_r ⊂ S.poly := by
      rw [Set.ssubset_iff_of_subset fun _ hx => hx.1]
      exact ⟨x_lt, hx_ltP, fun h => ne_of_lt h_lt h.2⟩
    have hG_face : IsFace S.poly G_r :=
      ⟨fun _ hx => hx.1, Or.inr ⟨S.B r0, S.d r0, fun _ hx => hx.2 r0, rfl⟩⟩
    have hG_ne : G_r.Nonempty := ⟨xF, hsub ⟨hxFS, hxF.2⟩⟩
    have hdim_lt := affDim_lt_of_proper_face hne hG_ne hG_ss hG_face
    change affDim F_j + 1 = affDim S.poly at hF_dim
    have hdim_le : affDim F_j ≤ affDim G_r := Submodule.finrank_mono (affDir_mono hsub)
    have hdim_eq : affDim F_j = affDim G_r := by
      unfold affDim at hF_dim hdim_lt hdim_le ⊢
      omega
    have haff_eq : affDir F_j = affDir G_r :=
      Submodule.eq_of_le_of_finrank_eq (affDir_mono hsub) hdim_eq
    refine ⟨r0, ⟨x_lt, hx_ltP, h_lt⟩, Set.Subset.antisymm hsub fun x hx => ?_⟩
    have hdiff : x - xF ∈ affDir F_j := by
      rw [haff_eq]
      exact Submodule.subset_span ⟨x, hx, xF, hsub ⟨hxFS, hxF.2⟩, rfl⟩
    have hcx : c ⬝ᵥ x = δ := by
      have hc0 : c ⬝ᵥ (x - xF) = 0 := by
        refine Submodule.span_induction (p := fun u _ => c ⬝ᵥ u = 0) ?_ ?_ ?_ ?_ hdiff
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          have ha' : a ∈ {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j} := ha
          have hb' : b ∈ {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j} := hb
          have hca : c ⬝ᵥ a = δ := (hEq ▸ ha').2
          have hcb : c ⬝ᵥ b = δ := (hEq ▸ hb').2
          rw [dotProduct_sub, hca, hcb, sub_self]
        · simp
        · intro _ _ _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
        · intro r _ _ ha; rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
      rw [dotProduct_sub, hcxF] at hc0
      exact sub_eq_zero.mp hc0
    rw [hEq]; exact ⟨hx.1, hcx⟩
  choose ι _ hι_eq using hrow_map
  have hg_aff : g ∈ affDir S.poly := by rw [← hmin.ker_eq_affDir]; exact hgM.1
  have hgA : S.A *ᵥ g = 0 := (S.affDir_le_ker) hg_aff
  refine ⟨hgA, hgM.2.1, fun y hyA hy0 hsub => ?_⟩
  have hy_imp : ∀ r : Fin q, (∀ x ∈ S.poly, (S.B *ᵥ x) r = S.d r) → (S.B *ᵥ y) r = 0 := by
    intro r hr_eq
    have hgr0 : (S.B *ᵥ g) r = 0 := by
      refine Submodule.span_induction (p := fun u _ => (S.B *ᵥ u) r = 0) ?_ ?_ ?_ ?_ hg_aff
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [Matrix.mulVec_sub, Pi.sub_apply, hr_eq a ha, hr_eq b hb, sub_self]
      · simp
      · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
      · intro c _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
    have hnot : r ∉ supp (S.B *ᵥ g) := by rw [mem_supp_iff]; push Not; exact hgr0
    have hnot_y : r ∉ supp (S.B *ᵥ y) := fun hm => hnot (hsub hm)
    rw [mem_supp_iff] at hnot_y; push Not at hnot_y; exact hnot_y
  have hy_aff : y ∈ affDir S.poly := by
    by_cases hq : q = 0
    · rcases hne with ⟨x0, hx0P⟩
      have hx1P : x0 + y ∈ S.poly := by
        refine ⟨by rw [Matrix.mulVec_add, hx0P.1, hyA, add_zero], fun r => ?_⟩
        have hle : q ≤ 0 := Nat.le_of_eq hq
        exact absurd (lt_of_lt_of_le r.isLt hle) (Nat.not_lt_zero _)
      have hdiff : x0 + y - x0 ∈ affDir S.poly :=
        Submodule.subset_span ⟨x0 + y, hx1P, x0, hx0P, rfl⟩
      rwa [add_sub_cancel_left] at hdiff
    classical
    have _inst : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
    let ineqSet := Finset.univ.filter fun r : Fin q => ∃ x ∈ S.poly, (S.B *ᵥ x) r < S.d r
    have hsub_rel : ∃ x0 ∈ S.poly, ∀ r ∈ ineqSet, (S.B *ᵥ x0) r < S.d r := by
      by_cases hi_emp : ineqSet = ∅
      · rcases hne with ⟨x0, hx0⟩; exact ⟨x0, hx0, fun r hr => by simp [hi_emp] at hr⟩
      · have hi_ne : ineqSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hi_emp
        choose x_r hx_rP hx_r_lt using fun (r : ineqSet) => (Finset.mem_filter.mp r.2).2
        let w : ℚ := (ineqSet.card : ℚ)⁻¹
        have hw_pos : 0 < w := inv_pos.mpr (Nat.cast_pos.mpr hi_ne.card_pos)
        let x0 := ∑ r : ineqSet, w • x_r r
        have hx0P : x0 ∈ S.poly := by
          have hcm := Finset.univ.centerMass_mem_convexHull (fun (_ : ineqSet) _ => le_of_lt hw_pos)
            (by simp [w, hi_ne.card_pos.ne']) (fun r _ => hx_rP r)
          have hcv := S.poly_convex.convexHull_eq
          rw [hcv] at hcm
          simpa [Finset.centerMass, x0, w, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            hi_ne.card_pos.ne'] using hcm
        refine ⟨x0, hx0P, fun r hr => ?_⟩
        let r0 : ineqSet := ⟨r, hr⟩
        rw [show (S.B *ᵥ x0) r = ∑ k : ineqSet, w * (S.B *ᵥ x_r k) r by
          simp [x0, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]]
        have hle_sum : ∑ k : ineqSet, w * (S.B *ᵥ x_r k) r ≤ ∑ _ : ineqSet, w * S.d r := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hx_rP k).2 r) (le_of_lt hw_pos)
        have hlt_one : w * (S.B *ᵥ x_r r0) r < w * S.d r :=
          mul_lt_mul_of_pos_left (hx_r_lt r0) hw_pos
        have hsum_lt : ∑ k : ineqSet, w * (S.B *ᵥ x_r k) r < ∑ _ : ineqSet, w * S.d r :=
          Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left ((hx_rP k).2 r) (le_of_lt hw_pos))
            ⟨r0, Finset.mem_univ r0, hlt_one⟩
        have heq_d : ∑ _ : ineqSet, w * S.d r = S.d r := by
          simp [w, Finset.sum_const, hi_ne.card_pos.ne']
        linarith
    rcases hsub_rel with ⟨x0, hx0P, hx0_lt⟩
    let t_cand (r : Fin q) : ℚ :=
      if hr : (S.B *ᵥ y) r > 0 then (S.d r - (S.B *ᵥ x0) r) / (S.B *ᵥ y) r else 1
    have ht_pos : ∀ r : Fin q, 0 < t_cand r := fun r => by
      by_cases hr : (S.B *ᵥ y) r > 0
      · have hr_in : r ∈ ineqSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          by_contra hno; push Not at hno
          have heq_r : ∀ x ∈ S.poly, (S.B *ᵥ x) r = S.d r := fun x hx =>
            le_antisymm (hx.2 r) (hno x hx)
          have hyr0 := hy_imp r heq_r
          linarith
        simp only [t_cand, hr, ↓reduceDIte]
        exact div_pos (sub_pos.mpr (hx0_lt r hr_in)) hr
      · simp [t_cand, hr]
    let ε : ℚ := Finset.univ.inf' Finset.univ_nonempty t_cand
    have hε_pos : 0 < ε := by rw [Finset.lt_inf'_iff]; intro r _; exact ht_pos r
    have hx1P : x0 + ε • y ∈ S.poly := by
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx0P.1, hyA, smul_zero, add_zero],
        fun r => ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : (S.B *ᵥ y) r > 0
      · have hle : ε ≤ t_cand r := Finset.inf'_le _ (Finset.mem_univ r)
        simp only [t_cand, hr, ↓reduceDIte] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hr)
        rw [div_mul_cancel₀ _ (ne_of_gt hr)] at hmul
        linarith
      · push Not at hr
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε_pos) hr
        linarith [hx0P.2 r]
    have hdiff : x0 + ε • y - x0 ∈ affDir S.poly :=
      Submodule.subset_span ⟨x0 + ε • y, hx1P, x0, hx0P, rfl⟩
    rw [add_sub_cancel_left] at hdiff
    simpa [inv_smul_smul₀ (ne_of_gt hε_pos)] using (affDir S.poly).smul_mem ε⁻¹ hdiff
  have hyM : SM.A *ᵥ y = 0 := by rw [← hmin.ker_eq_affDir] at hy_aff; exact hy_aff
  have hsubM : supp (SM.B *ᵥ y) ⊆ supp (SM.B *ᵥ g) := by
    intro j hj
    rw [mem_supp_iff] at hj ⊢
    have hfac := hmin.row_facet j
    have hk := facet_row_ker_eq (S := SM) j hfac
    let G := {x ∈ S.poly | (S.B *ᵥ x) (ι j) = S.d (ι j)}
    have heq_ker : ∀ w ∈ affDir S.poly, (SM.B *ᵥ w) j = 0 ↔ (S.B *ᵥ w) (ι j) = 0 := by
      intro w hw
      have h1 : (SM.B *ᵥ w) j = 0 ↔ w ∈ affDir G := by
        have hm : (SM.B *ᵥ w) j = 0 ↔ (⟨w, hw⟩ : affDir S.poly) ∈
            Submodule.comap (affDir S.poly).subtype (affDir {x ∈ S.poly | (SM.B *ᵥ x) j = SM.d j}) := by
          rw [← hk]; rfl
        rw [hι_eq j] at hm
        exact hm
      have h2 : (S.B *ᵥ w) (ι j) = 0 ↔ w ∈ affDir G := by
        constructor
        · intro hwB
          have hGfac : IsFacet S.poly G := by
            change IsFacet S.poly {x ∈ S.poly | (S.B *ᵥ x) (ι j) = S.d (ι j)}
            rw [← hι_eq j]
            exact hfac
          have hkerG : LinearMap.ker
              ({ toFun := fun z : affDir S.poly => S.B (ι j) ⬝ᵥ z.1
                 map_add' := fun a b => dotProduct_add _ a.1 b.1
                 map_smul' := fun r a => by simp [dotProduct_smul] } :
                affDir S.poly →ₗ[ℚ] ℚ) =
              Submodule.comap (affDir S.poly).subtype (affDir G) :=
            facet_row_ker_eq (S := S) (ι j) hGfac
          have : (⟨w, hw⟩ : affDir S.poly) ∈
              Submodule.comap (affDir S.poly).subtype (affDir G) := by
            rw [← hkerG]; exact hwB
          exact this
        · intro hwG
          refine Submodule.span_induction (p := fun u _ => (S.B *ᵥ u) (ι j) = 0)
            ?_ ?_ ?_ ?_ hwG
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            rw [Matrix.mulVec_sub, Pi.sub_apply, ha.2, hb.2, sub_self]
          · simp
          · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
          · intro r _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
      rw [h1, h2]
    rw [ne_eq, heq_ker y hy_aff] at hj
    rw [ne_eq, heq_ker g hg_aff]
    exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hj))
  have hptM : IsPointed SM := by
    intro w hwA hwB
    have hw_aff : w ∈ affDir S.poly := by rw [← hmin.ker_eq_affDir]; exact hwA
    have hrec_eq : SM.recCone = S.recCone := by
      rw [← SM.recSet_eq_recCone (hmin.poly_eq.symm ▸ hne), hmin.poly_eq, S.recSet_eq_recCone hne]
    have hw_rec : w ∈ S.recCone := by
      rw [← hrec_eq]; exact ⟨hwA, fun j => le_of_eq (congrFun hwB j)⟩
    have hnw_rec : -w ∈ S.recCone := by
      rw [← hrec_eq]; exact ⟨by rw [Matrix.mulVec_neg, hwA, neg_zero], fun j => by
        rw [Matrix.mulVec_neg, Pi.neg_apply, congrFun hwB j, Pi.zero_apply, neg_zero]⟩
    have hwB0 : S.B *ᵥ w = 0 := by
      ext r
      exact le_antisymm (hw_rec.2 r) (by
        have := hnw_rec.2 r; rw [Matrix.mulVec_neg, Pi.neg_apply, neg_nonpos] at this; exact this)
    exact hpt w hw_rec.1 hwB0
  obtain ⟨r, rfl⟩ := circuit_support_sub_eq_smul hptM hgM hyM hsubM
  have hr0 : r ≠ 0 := fun h0 => hy0 (by simp [h0])
  rw [Matrix.mulVec_smul, supp_smul hr0]

/-- Polyhedral circuit characterization for the compact guarded Balas disjunctive extension
`balasPoly S` (Lemma 10, polyhedral level): every `IsPolyCircuit (balasPoly S) g` satisfies
`IsCircuit (balasSys S) g` and thus projects under `balasX` either into `C(S i0)` or onto a
nonzero multiple of `v1 - v2` for basic solutions `v1 ∈ B(S i1), v2 ∈ B(S i2)`. -/
theorem lemma10_balasPoly_circuits {k p q n : ℕ} (S : Fin k → LinSys p q n)
    (hne : ∀ i : Fin k, (S i).poly.Nonempty) (hbdd : ∀ i : Fin k, IsBounded (S i).poly)
    (hk : 0 < k) (g : Fin (n + (k * n + k)) → ℚ) (hg : IsPolyCircuit (balasPoly S) g) :
    (∃ i0 : Fin k, balasLam g = 0 ∧ (∀ i ≠ i0, balasY g i = 0) ∧
      balasX g = balasY g i0 ∧ IsCircuit (S i0) (balasY g i0)) ∨
    (∃ (i1 i2 : Fin k) (c : ℚ) (v1 v2 : Fin n → ℚ),
      i1 ≠ i2 ∧ c ≠ 0 ∧ balasLam g i1 = c ∧ balasLam g i2 = -c ∧
      (∀ i, i ≠ i1 → i ≠ i2 → balasY g i = 0 ∧ balasLam g i = 0) ∧
      IsBasicSol (S i1) v1 ∧ IsBasicSol (S i2) v2 ∧
      balasY g i1 = c • v1 ∧ balasY g i2 = (-c) • v2 ∧ balasX g = c • (v1 - v2)) := by
  have hpt_all : ∀ i : Fin k, IsPointed (S i) := fun i =>
    (S i).isPointed_of_isBounded (hne i) (hbdd i)
  have hprop2 := prop2_balas_compact S hne hbdd
  have hbal_ne : (balasSys S).poly.Nonempty := by
    rw [balasSys_poly]
    let i0 : Fin k := ⟨0, hk⟩
    obtain ⟨x0, hx0⟩ := hne i0
    refine ⟨balasVec x0 (Pi.single i0 x0) (Pi.single i0 1), ?_⟩
    refine ⟨by simp, by simp, fun i => by by_cases hi : i = i0 <;> simp [hi],
      fun i => by by_cases hi : i = i0 <;> simp [hi, hx0.1],
      fun i r => by by_cases hi : i = i0 <;> simp [hi, hx0.2 r]⟩
  have hgS := isPolyCircuit_imp_isCircuit_of_linSys (balasSys S) hbal_ne hprop2.1 g
    (by rwa [balasSys_poly])
  exact lemma10_balasSys_circuits S hpt_all g hgS

end StructuralCorollariesAndHomBalas

end PNP.BB23HomogenizationAndBalasCore


