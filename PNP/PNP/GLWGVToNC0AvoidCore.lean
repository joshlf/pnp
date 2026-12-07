/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.ResXorLinearAlgebraCore

/-!
# Guruswami–Lyu–Wang (`ECCC TR22-102`) `GV -> NC⁰_4-AVOID` Reduction & `NC⁰_2 ∈ P` Escape

This module formalizes the constant-locality Range Avoidance threshold between `NC⁰_2` and
`NC⁰_4` established by Guruswami, Lyu, and Wang (*Range Avoidance for Constant-Depth Circuits:
Hardness and Algorithms*, *RANDOM* 2022, `ECCC TR22-102`), bridging linear error-correcting
Gilbert–Varshamov (`GV`) bounds with `4`-local non-degenerate circuits and `MultiOutputCircuit`
Range Avoidance (`PNP.RangeAvoidanceAndNktAsymmetry`).

## Main Results

1. **Hamming Geometry & Constructive Gilbert–Varshamov (`GV`) Bounds (Section 1):**
   - Exact Hamming weight (`hammingWeight`), Hamming distance (`hammingDist`), translation
     invariance, triangle inequality, and Hamming balls (`hammingBall`, `hammingBallSize`).
   - Constructive greedy syndrome avoidance (`gv_syndrome_avoid_exists`) and full Gilbert–Varshamov
     parity-check existence (`gilbert_varshamov_parity_check_exists`): whenever
     `hammingBallSize n (d - 1) < 2 ^ r`, there exists an `r × n` binary parity-check matrix `H`
     with minimum distance `≥ d`.
   - Equivalence between `GV` distance-`d` avoidance (`IsGVAvoidWitness`) and avoiding the
     `(d - 1)`-Hamming thickening of a linear code (`gv_avoid_iff_thickening_miss`, `gv_avoid_total`).
2. **`NC⁰_k` Circuits, Pure `MultiOutputCircuit` Compilation, & `NC⁰_2 ∈ P` Collapse (Section 2):**
   - Exact `k`-local `NC⁰` circuits (`NC0Circuit k n m`) and pure, well-formed compilation to
     `PNP.RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit` (`nc0ToMultiOutputCircuit`,
     `nc0ToMultiOutputCircuit_avoid_iff`).
   - Exact 16-function classification of 2-input Boolean gates into constant, `𝔽₂`-affine, and
     uniquely forced skewed gates (`bool2_classification`).
   - Explicit deterministic polynomial-time `NC⁰_2-AVOID` solver (`solveNC02Avoid`,
     `solveNC02Avoid_sound`): iteratively eliminates skewed gates by forcing their unique minority
     assignment (`n ↦ n - 2, m ↦ m - 1`) and resolves the residual `𝔽₂`-affine system via a dual
     kernel vector from `ResXorLinearAlgebraCore.homRREF` / `rrefSolve`.
3. **GLW (`ECCC TR22-102`) `GV -> NC⁰_4-AVOID` Lift & Non-Degenerate Rank-2 Escape (Section 3):**
   - Stretch-preserving `NC⁰_4` prefix-XOR lift (`glwLinearLiftNC04`) of arbitrary unbounded-fan-in
     `𝔽₂`-linear / `GV` generator matrices `G : 𝔽₂^k → 𝔽₂^m` into `3`-local (hence `4`-local)
     circuits with exact avoidance equivalence via `foldLiftAvoid`
     (`glw_lift_avoid_iff_linear_avoid`), plus `1`-error `GV` thickening lift into `NC⁰_4`.
   - Non-degenerate bilinear `4`-local gate `quad4Gate(a₁, b₁, a₂, b₂) = (a₁ ∧ b₁) ⊕ (a₂ ∧ b₂)`
     proved non-affine (`quad4Gate_not_affine`) and essential in all 4 inputs
     (`quad4Gate_essential_all_4`), escaping `NC⁰_2` pairwise XOR collapse.
   - Explicit `NC⁰_4` bilinear rank-2 stretching generator `glwRank2BilinearNC04 p q`
     (`2(p + q) → p * q`, stretching for `p, q ≥ 5`), whose avoided outputs are precisely `p × q`
     binary matrices of `𝔽₂`-rank `≥ 3` (`glwRank2_avoid_iff_not_rank_le_2`), verified on concrete
     finite witnesses.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`RangeAvoidance/*`) for standard
  Range Avoidance formulations and Guruswami–Lyu–Wang (`ECCC TR22-102`, *RANDOM* 2022) for the
  `NC⁰_2` vs. `NC⁰_4` boundary and `GV -> NC⁰_4-AVOID` reductions.
-/

namespace PNP.GLWGVToNC0AvoidCore

open PNP
open PNP.RangeAvoidanceAndNktAsymmetry
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Hamming Geometry & Constructive Gilbert–Varshamov (`GV`) Bounds -/

/-- `allF2Vecs n` contains no duplicate binary vectors. -/
theorem allF2Vecs_nodup (n : Nat) : (allF2Vecs n).Nodup := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        have hinj : ∀ b : Bool,
            Function.Injective (fun (f : Fin k → Bool) => (Fin.cases b f : Fin (k + 1) → Bool)) := by
          intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
        refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        have h0 := congrFun hfg 0; cases h0
  exact haux n

/-- Every binary vector `a : F2Vec n` appears in `allF2Vecs n`. -/
theorem mem_allF2Vecs {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool),
      f ∈ PNP.TreeCPDensityCore.allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i; cases i using Fin.cases <;> rfl
  exact haux n a

/-- `allF2Vecs n` has exact length `2 ^ n`. -/
theorem allF2Vecs_length (n : Nat) : (allF2Vecs n).length = 2 ^ n := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  exact haux n

/-- Hamming weight of a binary vector `v : F2Vec n`: number of `true` coordinates. -/
def hammingWeight {n : Nat} (v : F2Vec n) : Nat :=
  ((List.finRange n).filter (fun i => v i)).length

/-- Hamming distance between `u, v : F2Vec n`: number of coordinates where `u i ≠ v i`. -/
def hammingDist {n : Nat} (u v : F2Vec n) : Nat :=
  hammingWeight (f2Add u v)

/-- The zero vector has Hamming weight `0`. -/
@[simp] theorem hammingWeight_zero (n : Nat) : hammingWeight (f2Zero n) = 0 := by
  dsimp only [hammingWeight, f2Zero]
  have h : (List.finRange n).filter (fun _ => false) = [] := by
    induction (List.finRange n) with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [h]; rfl

/-- A vector has Hamming weight `0` iff it equals `f2Zero n`. -/
theorem hammingWeight_eq_zero_iff {n : Nat} (v : F2Vec n) :
    hammingWeight v = 0 ↔ v = f2Zero n := by
  constructor
  · intro h
    have hnil : (List.finRange n).filter (fun i => v i) = [] := List.eq_nil_of_length_eq_zero h
    funext i
    dsimp only [f2Zero]
    cases hvi : v i with
    | false => rfl
    | true =>
        have hmem : i ∈ (List.finRange n).filter (fun j => v j) :=
          List.mem_filter.mpr ⟨List.mem_finRange i, hvi⟩
        rw [hnil] at hmem
        cases hmem
  · rintro rfl
    exact hammingWeight_zero n

/-- Hamming distance from a vector to itself is `0`. -/
@[simp] theorem hammingDist_self {n : Nat} (u : F2Vec n) : hammingDist u u = 0 := by
  simp [hammingDist, f2Add_self]

/-- Symmetry of Hamming distance. -/
theorem hammingDist_comm {n : Nat} (u v : F2Vec n) : hammingDist u v = hammingDist v u := by
  simp [hammingDist, f2Add_comm]

/-- Hamming distance vanishes iff the two vectors are equal. -/
theorem hammingDist_eq_zero_iff {n : Nat} (u v : F2Vec n) :
    hammingDist u v = 0 ↔ u = v := by
  rw [hammingDist, hammingWeight_eq_zero_iff]
  constructor
  · intro h
    have h1 := congrArg (fun z => f2Add z v) h
    rwa [f2Add_assoc, f2Add_self, f2Add_zero_right, f2Add_zero_left] at h1
  · rintro rfl
    exact f2Add_self u

/-- Translation invariance of Hamming distance under `𝔽₂` vector addition. -/
theorem hammingDist_add_right {n : Nat} (u v w : F2Vec n) :
    hammingDist (f2Add u w) (f2Add v w) = hammingDist u v := by
  dsimp only [hammingDist]
  have h : f2Add (f2Add u w) (f2Add v w) = f2Add u v := by
    funext i
    dsimp only [f2Add]
    cases u i <;> cases v i <;> cases w i <;> rfl
  rw [h]

private theorem filter_length_le_add_of_imp {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      have ha := h a List.mem_cons_self
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a <;> cases hr : r a
      · simp; omega
      · simp; omega
      · simp; omega
      · simp; omega
      · exfalso
        rcases ha hp with h1 | h2
        · rw [hq] at h1; cases h1
        · rw [hr] at h2; cases h2
      · simp; omega
      · simp; omega
      · simp; omega

/-- Triangle inequality for Hamming distance over `𝔽₂^n`. -/
theorem hammingDist_triangle {n : Nat} (u v w : F2Vec n) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  dsimp only [hammingDist, hammingWeight]
  refine filter_length_le_add_of_imp (List.finRange n)
    (fun i => f2Add u w i) (fun i => f2Add u v i) (fun i => f2Add v w i) ?_
  intro i _ hi
  dsimp only [f2Add] at hi ⊢
  cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp_all

/-- Hamming weight of `f2Unit n j` is `1`. -/
theorem hammingWeight_unit {n : Nat} (j : Fin n) : hammingWeight (f2Unit n j) = 1 := by
  dsimp only [hammingWeight, f2Unit]
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter (fun i => decide (i = j))).length = if j ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons a xs ih =>
        obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.filter_cons]
        by_cases haj : a = j
        · subst haj
          simp only [decide_true, ↓reduceIte, List.length_cons, List.mem_cons_self]
          rw [ih hxs_nd]
          simp [ha_not]
        · have hne : j ≠ a := fun h => haj h.symm
          simp only [decide_eq_false haj, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            hne, false_or]
          exact ih hxs_nd
  rw [haux (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- Explicit list of all vectors in `𝔽₂^n` of Hamming weight `≤ d`. -/
def hammingBall (n d : Nat) : List (F2Vec n) :=
  (allF2Vecs n).filter (fun v => decide (hammingWeight v ≤ d))

/-- Cardinality `Vol₂(n, d)` of the binary Hamming ball of radius `d` in `𝔽₂^n`. -/
def hammingBallSize (n d : Nat) : Nat :=
  (hammingBall n d).length

/-- Membership characterization for `hammingBall n d`. -/
theorem mem_hammingBall_iff {n d : Nat} (v : F2Vec n) :
    v ∈ hammingBall n d ↔ hammingWeight v ≤ d := by
  simp only [hammingBall, List.mem_filter, mem_allF2Vecs, true_and, decide_eq_true_eq]

/-- `hammingBall n d` has no duplicate vectors. -/
theorem hammingBall_nodup (n d : Nat) : (hammingBall n d).Nodup :=
  (allF2Vecs_nodup n).filter _

/-- `hammingBallSize n d ≤ 2 ^ n`. -/
theorem hammingBallSize_le_two_pow (n d : Nat) : hammingBallSize n d ≤ 2 ^ n := by
  dsimp only [hammingBallSize, hammingBall]
  calc ((allF2Vecs n).filter _).length ≤ (allF2Vecs n).length := List.length_filter_le _ _
    _ = 2 ^ n := allF2Vecs_length n

/-- Evaluate an `m × n` binary matrix `M` on `x : F2Vec n`. -/
def evalLinear {n m : Nat} (M : Fin m → F2Vec n) (x : F2Vec n) : F2Vec m :=
  fun j => f2Dot (M j) x

/-- Linearity of `evalLinear` with respect to `f2Add`. -/
theorem evalLinear_add {n m : Nat} (M : Fin m → F2Vec n) (x y : F2Vec n) :
    evalLinear M (f2Add x y) = f2Add (evalLinear M x) (evalLinear M y) := by
  funext j
  exact f2Dot_add_right (M j) x y

/-- `evalLinear M (f2Zero n) = f2Zero m`. -/
theorem evalLinear_zero {n m : Nat} (M : Fin m → F2Vec n) :
    evalLinear M (f2Zero n) = f2Zero m := by
  funext j
  exact f2Dot_zero_right (M j)

/-- Syndrome of `v : F2Vec n` with respect to an `r × n` parity-check matrix `H`. -/
def syndrome {r n : Nat} (H : Fin r → F2Vec n) (v : F2Vec n) : F2Vec r :=
  evalLinear H v

/-- Parity-check minimum distance predicate: no nonzero `v` of weight `< d` lies in `ker(H)`. -/
def MinDistAtLeast {r n : Nat} (H : Fin r → F2Vec n) (d : Nat) : Prop :=
  ∀ v : F2Vec n, v ≠ f2Zero n → hammingWeight v < d → syndrome H v ≠ f2Zero r

private theorem filter_ne_len_lt_generic {α : Type} [DecidableEq α]
    (t : α) (cs : List α) (ht : t ∈ cs) :
    (cs.filter (fun z => !(decide (z = t)))).length < cs.length := by
  induction cs with
  | nil => cases ht
  | cons c cs ih =>
      rcases List.mem_cons.mp ht with rfl | hc
      · simp only [List.filter_cons, List.length_cons, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)
      · have ih' := ih hc
        simp only [List.filter_cons, List.length_cons]
        cases decide (c = t)
        · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ ih'
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_trans ih' (Nat.lt_succ_self _)

private theorem exists_not_mem_of_nodup_lt_generic {α : Type} [DecidableEq α]
    (ts cs : List α) (hnod : ts.Nodup) (hlt : cs.length < ts.length) :
    ∃ y ∈ ts, y ∉ cs := by
  induction ts generalizing cs with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons t ts ih =>
      obtain ⟨ht_not, hts_nd⟩ := List.nodup_cons.mp hnod
      by_cases ht : t ∈ cs
      · have hlt' : (cs.filter (fun z => !(decide (z = t)))).length < ts.length := by
          have hf := filter_ne_len_lt_generic t cs ht
          simp only [List.length_cons] at hlt
          omega
        obtain ⟨y, hy_mem, hy_not⟩ := ih (cs.filter (fun z => !(decide (z = t)))) hts_nd hlt'
        refine ⟨y, List.mem_cons_of_mem t hy_mem, fun hy_cs => ?_⟩
        have hne : y ≠ t := fun h => ht_not (h ▸ hy_mem)
        exact hy_not (List.mem_filter.mpr ⟨hy_cs, by simp [hne]⟩)
      · exact ⟨t, List.mem_cons_self, ht⟩

/-- **Gilbert–Varshamov Greedy Syndrome Avoidance (`gv_syndrome_avoid_exists`):**
Whenever `hammingBallSize n r_err < 2 ^ r`, there exists a syndrome column `s : F2Vec r`
distinct from `syndrome H v` for every vector `v : F2Vec n` of Hamming weight `≤ r_err`. -/
theorem gv_syndrome_avoid_exists {r n r_err : Nat} (H : Fin r → F2Vec n)
    (hlt : hammingBallSize n r_err < 2 ^ r) :
    ∃ s : F2Vec r, ∀ v : F2Vec n, hammingWeight v ≤ r_err → syndrome H v ≠ s := by
  let img := (hammingBall n r_err).map (syndrome H)
  have hlen : img.length < (allF2Vecs r).length := by
    rw [List.length_map, allF2Vecs_length]
    exact hlt
  obtain ⟨s, _, hs_not⟩ := exists_not_mem_of_nodup_lt_generic (allF2Vecs r) img
    (allF2Vecs_nodup r) hlen
  refine ⟨s, fun v hv heq => hs_not ?_⟩
  exact List.mem_map.mpr ⟨v, (mem_hammingBall_iff v).mpr hv, heq⟩

/-- Append column `s : F2Vec r` at index `n` to an `r × n` matrix `H`. -/
def appendCol {r n : Nat} (H : Fin r → F2Vec n) (s : F2Vec r) : Fin r → F2Vec (n + 1) :=
  fun row j =>
    if hj : j.val < n then H row ⟨j.val, hj⟩ else s row

private def dropLastVec {n : Nat} (w : F2Vec (n + 1)) : F2Vec n :=
  fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem finRange_succ_last (n : Nat) :
    (List.finRange (n + 1)).Perm
      ((List.finRange n).map (fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1))) ++
        [⟨n, Nat.lt_succ_self n⟩]) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange (n + 1)) ?_).mpr fun x => ?_
  · refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map ?_, List.nodup_singleton _, ?_⟩
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      have hb' : b = ⟨n, Nat.lt_succ_self n⟩ := List.mem_singleton.mp hb
      subst hb'
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
  · constructor
    · intro _
      by_cases hx : x.val < n
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, rfl⟩)
      · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp x.isLt) (Nat.le_of_not_lt hx))
        subst hxeq
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · intro _
      exact List.mem_finRange x

private theorem hammingWeight_succ_split {n : Nat} (w : F2Vec (n + 1)) :
    hammingWeight w =
      hammingWeight (dropLastVec w) + (if w ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := by
  dsimp only [hammingWeight, dropLastVec]
  have hp := (finRange_succ_last n).filter (fun i : Fin (n + 1) => w i)
  rw [hp.length_eq, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have h1 : (List.finRange n).filter (fun i : Fin n => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      (List.finRange n).filter ((fun i : Fin (n + 1) => w i) ∘
        fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1))) := rfl
  rw [← h1]
  cases hw : w ⟨n, Nat.lt_succ_self n⟩ <;> simp [hw]

private theorem foldr_xor_perm {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (f : α → Bool) :
    l₁.foldr (fun i acc => xor (f i) acc) false = l₂.foldr (fun i acc => xor (f i) acc) false := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b l =>
      simp only [List.foldr_cons]
      cases f a <;> cases f b <;> cases l.foldr (fun i acc => xor (f i) acc) false <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem syndrome_appendCol {r n : Nat} (H : Fin r → F2Vec n) (s : F2Vec r)
    (w : F2Vec (n + 1)) :
    syndrome (appendCol H s) w =
      if w ⟨n, Nat.lt_succ_self n⟩ then f2Add (syndrome H (dropLastVec w)) s
      else syndrome H (dropLastVec w) := by
  funext row
  dsimp only [syndrome, evalLinear, f2Dot]
  rw [foldr_xor_perm (finRange_succ_last n)]
  rw [List.foldr_append, List.foldr_map]
  simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
  have hlast : appendCol H s row ⟨n, Nat.lt_succ_self n⟩ = s row := by
    simp [appendCol]
  rw [hlast]
  have hcongr : ∀ (l : List (Fin n)) (init : Bool),
      l.foldr (fun i acc =>
        xor (appendCol H s row ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
          w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) acc) init =
      xor (l.foldr (fun i acc => xor (H row i && dropLastVec w i) acc) false) init := by
    intro l init
    induction l with
    | nil => simp
    | cons a xs ih =>
        simp only [List.foldr_cons]
        rw [ih]
        have ha : appendCol H s row ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = H row a := by
          simp [appendCol, a.isLt]
        rw [ha]
        exact (Bool.xor_assoc _ _ _).symm
  have h1 := hcongr (List.finRange n) (s row && w ⟨n, Nat.lt_succ_self n⟩)
  change (List.finRange n).foldr (fun i acc =>
      xor (appendCol H s row ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
        w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) acc) (s row && w ⟨n, Nat.lt_succ_self n⟩) = _
  rw [h1]
  cases hw : w ⟨n, Nat.lt_succ_self n⟩
  · simp [evalLinear, f2Dot]
  · simp [evalLinear, f2Dot, f2Add]

/-- Appending any syndrome `s` avoiding `syndrome H (hammingBall n (d - 1))` preserves
minimum distance `≥ d`. -/
theorem gv_extend_minDist {r n d : Nat} (H : Fin r → F2Vec n) (s : F2Vec r)
    (hH : MinDistAtLeast H d)
    (hs : ∀ v : F2Vec n, hammingWeight v ≤ d - 1 → syndrome H v ≠ s) :
    MinDistAtLeast (appendCol H s) d := by
  intro w hw_ne hw_wt
  have hsplit := hammingWeight_succ_split w
  rw [syndrome_appendCol]
  cases hlast : w ⟨n, Nat.lt_succ_self n⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdrop_ne : dropLastVec w ≠ f2Zero n := by
      intro h0
      apply hw_ne
      funext j
      dsimp only [f2Zero]
      by_cases hj : j.val < n
      · have := congrFun h0 ⟨j.val, hj⟩
        simpa [dropLastVec, f2Zero] using this
      · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.le_of_not_lt hj))
        subst hjeq; exact hlast
    have hdrop_wt : hammingWeight (dropLastVec w) < d := by
      rw [hlast] at hsplit; simp at hsplit; omega
    exact hH (dropLastVec w) hdrop_ne hdrop_wt
  · simp only [↓reduceIte]
    have hdrop_wt : hammingWeight (dropLastVec w) ≤ d - 1 := by
      rw [hlast] at hsplit; simp at hsplit; omega
    intro h0
    apply hs (dropLastVec w) hdrop_wt
    have h1 := congrArg (fun z => f2Add z s) h0
    rwa [f2Add_assoc, f2Add_self, f2Add_zero_right, f2Add_zero_left] at h1

private theorem hammingBallSize_mono_n (n d : Nat) :
    hammingBallSize n d ≤ hammingBallSize (n + 1) d := by
  let emb : F2Vec n → F2Vec (n + 1) := fun v j =>
    if hj : j.val < n then v ⟨j.val, hj⟩ else false
  have hinj : Function.Injective emb := by
    intro u v huv
    funext i
    have := congrFun huv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [emb, i.isLt] using this
  have hwt : ∀ v : F2Vec n, hammingWeight (emb v) = hammingWeight v := by
    intro v
    rw [hammingWeight_succ_split (emb v)]
    have h0 : emb v ⟨n, Nat.lt_succ_self n⟩ = false := by simp [emb]
    have hd : dropLastVec (emb v) = v := by
      funext i; simp [dropLastVec, emb, i.isLt]
    rw [h0, hd]; simp
  have hsub : ∀ x ∈ (hammingBall n d).map emb, x ∈ hammingBall (n + 1) d := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact (mem_hammingBall_iff _).mpr (by rw [hwt v]; exact (mem_hammingBall_iff v).mp hv)
  have hnd : ((hammingBall n d).map emb).Nodup := (hammingBall_nodup n d).map hinj
  have hlen : ((hammingBall n d).map emb).length ≤ (hammingBall (n + 1) d).length := by
    have haux : ∀ (A B : List (F2Vec (n + 1))), A.Nodup → (∀ x ∈ A, x ∈ B) →
        A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
          intro B hAnd hAB
          obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hAnd
          have haB : a ∈ B := hAB a List.mem_cons_self
          have hperm : (a :: B.erase a).Perm B := (List.perm_cons_erase haB).symm
          have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
            (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
              (hAB x (List.mem_cons_of_mem a hx))
          have hle := ih (B.erase a) has_nd hsub'
          have hlenB := hperm.length_eq
          simp only [List.length_cons] at hlenB ⊢
          omega
    exact haux _ _ hnd hsub
  simpa [hammingBallSize, List.length_map] using hlen

/-- **Constructive Gilbert–Varshamov (`GV`) Linear Code Existence Theorem
(`gilbert_varshamov_parity_check_exists`):**
Whenever `hammingBallSize n (d - 1) < 2 ^ r`, there exists an `r × n` binary parity-check
matrix `H` with minimum distance `≥ d` (every nonzero `v` of weight `< d` has `syndrome H v ≠ 0`). -/
theorem gilbert_varshamov_parity_check_exists (r n d : Nat)
    (hgv : hammingBallSize n (d - 1) < 2 ^ r) :
    ∃ H : Fin r → F2Vec n, MinDistAtLeast H d := by
  induction n with
  | zero =>
      refine ⟨fun _ i => Fin.elim0 i, fun v hv _ => False.elim (hv ?_)⟩
      funext i; exact Fin.elim0 i
  | succ m ih =>
      have hgv_m : hammingBallSize m (d - 1) < 2 ^ r :=
        Nat.lt_of_le_of_lt (hammingBallSize_mono_n m (d - 1)) hgv
      obtain ⟨H, hH⟩ := ih hgv_m
      obtain ⟨s, hs⟩ := gv_syndrome_avoid_exists H hgv_m
      exact ⟨appendCol H s, gv_extend_minDist H s hH hs⟩

/-- `y : F2Vec m` is a `GV`-avoidance witness for linear generator `G : 𝔽₂^n → 𝔽₂^m` at
distance `d` if every codeword `evalLinear G x` is at Hamming distance `≥ d` from `y`. -/
def IsGVAvoidWitness {n m : Nat} (G : Fin m → F2Vec n) (d : Nat) (y : F2Vec m) : Prop :=
  ∀ x : F2Vec n, d ≤ hammingDist (evalLinear G x) y

/-- `y` is a `GV`-avoidance witness at distance `d` iff `y` avoids the `(d - 1)`-Hamming
thickening `{evalLinear G x ⊕ e | hammingWeight e < d}`. -/
theorem gv_avoid_iff_thickening_miss {n m : Nat} (G : Fin m → F2Vec n) (d : Nat) (y : F2Vec m) :
    IsGVAvoidWitness G d y ↔
      ∀ (x : F2Vec n) (e : F2Vec m), hammingWeight e < d → f2Add (evalLinear G x) e ≠ y := by
  constructor
  · intro h x e he heq
    have hd := h x
    rw [← heq] at hd
    have hdist : hammingDist (evalLinear G x) (f2Add (evalLinear G x) e) = hammingWeight e := by
      dsimp only [hammingDist]
      have hsum : f2Add (evalLinear G x) (f2Add (evalLinear G x) e) = e := by
        rw [← f2Add_assoc, f2Add_self, f2Add_zero_left]
      rw [hsum]
    omega
  · intro h x
    by_contra hlt
    have hlt' : hammingDist (evalLinear G x) y < d := Nat.lt_of_not_le hlt
    apply h x (f2Add (evalLinear G x) y) hlt'
    rw [← f2Add_assoc, f2Add_self, f2Add_zero_left]

/-- **Constructive `GV-AVOID` Totality (`gv_avoid_total`):**
Whenever `1 ≤ d` and `2 ^ n * hammingBallSize m (d - 1) < 2 ^ m`, every linear generator
`G : 𝔽₂^n → 𝔽₂^m` admits a `GV`-avoiding vector `y : F2Vec m` at distance `≥ d`. -/
theorem gv_avoid_total {n m d : Nat} (G : Fin m → F2Vec n) (hd : 1 ≤ d)
    (hvol : 2 ^ n * hammingBallSize m (d - 1) < 2 ^ m) :
    ∃ y : F2Vec m, IsGVAvoidWitness G d y := by
  let thick := (allF2Vecs n).flatMap fun x =>
    (hammingBall m (d - 1)).map fun e => f2Add (evalLinear G x) e
  have hlen : thick.length < (allF2Vecs m).length := by
    have hflat : ∀ (xs : List (F2Vec n)),
        (xs.flatMap fun x => (hammingBall m (d - 1)).map fun e => f2Add (evalLinear G x) e).length =
          xs.length * hammingBallSize m (d - 1) := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
            hammingBallSize, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, allF2Vecs_length, allF2Vecs_length]
    exact hvol
  obtain ⟨y, _, hy_not⟩ := exists_not_mem_of_nodup_lt_generic (allF2Vecs m) thick
    (allF2Vecs_nodup m) hlen
  refine ⟨y, (gv_avoid_iff_thickening_miss G d y).mpr fun x e he heq => hy_not ?_⟩
  refine List.mem_flatMap.mpr ⟨x, mem_allF2Vecs x, List.mem_map.mpr ⟨e, ?_, heq⟩⟩
  exact (mem_hammingBall_iff e).mpr (by omega)

/-! ## Section 2: `NC⁰_k` Circuits, `MultiOutputCircuit` Compilation, & `NC⁰_2 ∈ P` Collapse -/

/-- A `k`-local `NC⁰_k` multi-output Boolean circuit mapping `n` input bits to `m` output bits:
each output wire `j : Fin m` reads `k` input indices `vars j` and applies truth table `gate j`. -/
structure NC0Circuit (k n m : Nat) where
  -- Input wire wiring for each output coordinate `j : Fin m` and local slot `t : Fin k`.
  vars : Fin m → Fin k → Fin n
  -- Local `k`-ary Boolean gate applied at output coordinate `j : Fin m`.
  gate : Fin m → (Fin k → Bool) → Bool

/-- Evaluate an `NC0Circuit k n m` on input assignment `x : F2Vec n`. -/
def NC0Circuit.eval {k n m : Nat} (C : NC0Circuit k n m) (x : F2Vec n) : F2Vec m :=
  fun j => C.gate j (fun t => x (C.vars j t))

/-- `y : F2Vec m` is a Range Avoidance witness for `C : NC0Circuit k n m`. -/
def IsAvoidNC0 {k n m : Nat} (C : NC0Circuit k n m) (y : F2Vec m) : Prop :=
  ∀ x : F2Vec n, C.eval x ≠ y

/-- Convert `F2Vec n` to `Word` (`List Bool` of length `n`). -/
def vecToWord {n : Nat} (v : F2Vec n) : Word :=
  (List.finRange n).map v

/-- Convert `Word` to `F2Vec n` (padding out-of-range indices with `false`). -/
def wordToVec (n : Nat) (w : Word) : F2Vec n :=
  fun i => w.getD i.val false

/-- `vecToWord v` has exact length `n`. -/
@[simp] theorem vecToWord_length {n : Nat} (v : F2Vec n) : (vecToWord v).length = n := by
  simp [vecToWord]

/-- `wordToVec n (vecToWord v) = v`. -/
@[simp] theorem wordToVec_vecToWord {n : Nat} (v : F2Vec n) :
    wordToVec n (vecToWord v) = v := by
  funext i
  dsimp only [wordToVec, vecToWord]
  have hlt : i.val < ((List.finRange n).map v).length := by simp
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  exact congrArg v (Fin.ext rfl)

/-- `vecToWord (wordToVec n w) = w` whenever `w.length = n`. -/
theorem vecToWord_wordToVec {n : Nat} {w : Word} (hw : w.length = n) :
    vecToWord (wordToVec n w) = w := by
  have hlen : (vecToWord (wordToVec n w)).length = w.length := by simp [hw]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  simp only [vecToWord, List.getElem_map, List.getElem_finRange, wordToVec]
  exact List.getD_eq_getElem w false hi2

/-- Append a pure gate to a gate list and return its wire index. -/
private def pushGate (gs : List PNP.OracleCircuit.Gate) (g : PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  (gs.length, gs ++ [g])

private def GatesWF (inLen : Nat) (gs : List PNP.OracleCircuit.Gate) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), PNP.OracleCircuit.Gate.valid inLen i gs[i] = true

private def GatesPure (gs : List PNP.OracleCircuit.Gate) : Prop :=
  ∀ g ∈ gs, isPureGate g = true

private theorem evalGates_append_pure (x : Word) (gs₁ gs₂ : List PNP.OracleCircuit.Gate)
    (acc : List Bool) :
    PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs₁ ++ gs₂) acc =
      PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs₂
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, PNP.OracleCircuit.evalGates]
      exact ih _

private theorem evalGates_length (x : Word) (gs : List PNP.OracleCircuit.Gate) (acc : List Bool) :
    (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [PNP.OracleCircuit.evalGates]
  | cons g gs ih =>
      simp only [PNP.OracleCircuit.evalGates, ih, List.length_append, List.length_cons]
      simp; omega

private theorem evalGates_prefix (x : Word) (gs : List PNP.OracleCircuit.Gate) (acc : List Bool)
    (o : Nat) (ho : o < acc.length) :
    PNP.OracleCircuit.lookup
      (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs acc) o =
      PNP.OracleCircuit.lookup acc o := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [PNP.OracleCircuit.evalGates]
      rw [ih _ (by simp; omega)]
      simp only [PNP.OracleCircuit.lookup]
      have h1 : o < (acc ++ [g.eval PNP.ConstructiveKarpLipton.emptyOracle x acc]).length := by
        simp; omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem ho, Option.getD_some,
        Option.getD_some, List.getElem_append_left ho]

private theorem evalPureAt_append_left (gs₁ gs₂ : List PNP.OracleCircuit.Gate) (x : Word)
    (o : Nat) (ho : o < gs₁.length) :
    evalPureAt (gs₁ ++ gs₂) x o = evalPureAt gs₁ x o := by
  dsimp only [evalPureAt]
  rw [evalGates_append_pure]
  exact evalGates_prefix x gs₂ _ o (by rw [evalGates_length]; simp; exact ho)

private theorem evalPureAt_pushGate (gs : List PNP.OracleCircuit.Gate) (g : PNP.OracleCircuit.Gate)
    (x : Word) :
    evalPureAt (gs ++ [g]) x gs.length =
      g.eval PNP.ConstructiveKarpLipton.emptyOracle x
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []) := by
  dsimp only [evalPureAt]
  rw [evalGates_append_pure]
  simp only [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.lookup]
  set acc := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []
  have hacc : acc.length = gs.length := by rw [evalGates_length]; simp
  have hlt : gs.length < (acc ++ [g.eval PNP.ConstructiveKarpLipton.emptyOracle x acc]).length := by
    simp [hacc]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_right (by omega)]
  simp [hacc]

private theorem gatesWF_pushGate {inLen : Nat} {gs : List PNP.OracleCircuit.Gate}
    {g : PNP.OracleCircuit.Gate} (hgs : GatesWF inLen gs)
    (hg : PNP.OracleCircuit.Gate.valid inLen gs.length g = true) :
    GatesWF inLen (gs ++ [g]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by simp at hi; omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hg

private theorem gatesPure_pushGate {gs : List PNP.OracleCircuit.Gate} {g : PNP.OracleCircuit.Gate}
    (hgs : GatesPure gs) (hg : isPureGate g = true) : GatesPure (gs ++ [g]) := by
  intro u hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact hgs u h1
  · rw [List.mem_singleton.mp h2]; exact hg

/-- Emit a single-bit literal matching `b` on wire `w`. -/
private def emitLit (w : Nat) (b : Bool) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  if b then (w, gs) else pushGate gs (.neg w)

/-- Emit conjunction of two wires `w₁, w₂`. -/
private def emitAnd (w₁ w₂ : Nat) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  pushGate gs (.conj w₁ w₂)

/-- Emit disjunction `w₁ ∨ w₂ = ¬(¬w₁ ∧ ¬w₂)`. -/
private def emitOr (w₁ w₂ : Nat) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  let (n1, gs1) := pushGate gs (.neg w₁)
  let (n2, gs2) := pushGate gs1 (.neg w₂)
  let (na, gs3) := pushGate gs2 (.conj n1 n2)
  pushGate gs3 (.neg na)

/-- Emit a minterm matching assignment `a : Fin k → Bool` on input indices `vars : Fin k → Fin n`. -/
private def emitMinterm {k n : Nat} (vars : Fin k → Fin n) (a : Fin k → Bool)
    (gs : List PNP.OracleCircuit.Gate) : Nat × List PNP.OracleCircuit.Gate :=
  (List.finRange k).foldl
    (fun (acc, cur) t =>
      let (wi, cur1) := pushGate cur (.input (vars t).val)
      let (wl, cur2) := emitLit wi (a t) cur1
      emitAnd acc wl cur2)
    (pushGate gs .verum)

/-- Emit a DNF circuit for an arbitrary `k`-local Boolean function `f : (Fin k → Bool) → Bool`. -/
private def emitLocalGate {k n : Nat} (vars : Fin k → Fin n) (f : (Fin k → Bool) → Bool)
    (gs : List PNP.OracleCircuit.Gate) : Nat × List PNP.OracleCircuit.Gate :=
  ((allF2Vecs k).filter f).foldl
    (fun (acc, cur) a =>
      let r := emitMinterm vars a cur
      emitOr acc r.1 r.2)
    (pushGate gs .falsum)

/-- Compile any `NC0Circuit k n m` into a pure, well-formed `MultiOutputCircuit`. -/
def nc0ToMultiOutputCircuit {k n m : Nat} (C : NC0Circuit k n m) : MultiOutputCircuit :=
  let res := (List.finRange m).foldl
    (fun (outs, cur) j =>
      let (wj, cur') := emitLocalGate (C.vars j) (C.gate j) cur
      (outs ++ [wj], cur'))
    ([], [])
  ⟨n, res.2, res.1⟩

private theorem emitAnd_spec {inLen w₁ w₂ : Nat} {gs : List PNP.OracleCircuit.Gate}
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (h1 : w₁ < gs.length) (h2 : w₂ < gs.length)
    (x : Word) :
    let r := emitAnd w₁ w₂ gs
    (∃ ext, r.2 = gs ++ ext) ∧ r.1 < r.2.length ∧ GatesWF inLen r.2 ∧ GatesPure r.2 ∧
      evalPureAt r.2 x r.1 = (evalPureAt gs x w₁ && evalPureAt gs x w₂) := by
  dsimp only [emitAnd, pushGate]
  refine ⟨⟨[.conj w₁ w₂], rfl⟩, by simp, ?_, ?_, ?_⟩
  · exact gatesWF_pushGate hgs (by simp [PNP.OracleCircuit.Gate.valid, h1, h2])
  · exact gatesPure_pushGate hp rfl
  · rw [evalPureAt_pushGate]; rfl

private theorem emitOr_spec {inLen w₁ w₂ : Nat} {gs : List PNP.OracleCircuit.Gate}
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (h1 : w₁ < gs.length) (h2 : w₂ < gs.length)
    (x : Word) :
    let r := emitOr w₁ w₂ gs
    (∃ ext, r.2 = gs ++ ext) ∧ r.1 < r.2.length ∧ GatesWF inLen r.2 ∧ GatesPure r.2 ∧
      evalPureAt r.2 x r.1 = (evalPureAt gs x w₁ || evalPureAt gs x w₂) := by
  dsimp only [emitOr, pushGate]
  let gs1 : List PNP.OracleCircuit.Gate := gs ++ [.neg w₁]
  let gs2 : List PNP.OracleCircuit.Gate := gs1 ++ [.neg w₂]
  let gs3 : List PNP.OracleCircuit.Gate := gs2 ++ [.conj gs.length gs1.length]
  let gs4 : List PNP.OracleCircuit.Gate := gs3 ++ [.neg gs2.length]
  have hwf1 : GatesWF inLen gs1 :=
    gatesWF_pushGate hgs (by simp [PNP.OracleCircuit.Gate.valid, h1])
  have hp1 : GatesPure gs1 := gatesPure_pushGate hp rfl
  have hwf2 : GatesWF inLen gs2 :=
    gatesWF_pushGate hwf1 (by simp [PNP.OracleCircuit.Gate.valid, gs1]; omega)
  have hp2 : GatesPure gs2 := gatesPure_pushGate hp1 rfl
  have hwf3 : GatesWF inLen gs3 :=
    gatesWF_pushGate hwf2 (by simp [PNP.OracleCircuit.Gate.valid, gs1, gs2])
  have hp3 : GatesPure gs3 := gatesPure_pushGate hp2 rfl
  have hwf4 : GatesWF inLen gs4 :=
    gatesWF_pushGate hwf3 (by simp [PNP.OracleCircuit.Gate.valid, gs1, gs2, gs3])
  have hp4 : GatesPure gs4 := gatesPure_pushGate hp3 rfl
  refine ⟨⟨[.neg w₁, .neg w₂, .conj gs.length (gs.length + 1),
      .neg (gs.length + 1 + 1)], by simp [List.append_assoc]⟩,
    by simp, hwf4, hp4, ?_⟩
  change evalPureAt gs4 x gs3.length = _
  dsimp only [gs4]
  rw [evalPureAt_pushGate]
  change (!evalPureAt gs3 x gs2.length) = _
  have he3 : evalPureAt gs3 x gs2.length = (!evalPureAt gs x w₁ && !evalPureAt gs x w₂) := by
    dsimp only [gs3]
    rw [evalPureAt_pushGate]
    change (evalPureAt gs2 x gs.length && evalPureAt gs2 x gs1.length) = _
    have ha : evalPureAt gs2 x gs.length = !evalPureAt gs x w₁ := by
      dsimp only [gs2]
      rw [evalPureAt_append_left gs1 _ _ _ (by simp [gs1])]
      dsimp only [gs1]
      rw [evalPureAt_pushGate]; rfl
    have hb : evalPureAt gs2 x gs1.length = !evalPureAt gs x w₂ := by
      dsimp only [gs2]
      rw [evalPureAt_pushGate]
      change (!evalPureAt gs1 x w₂) = _
      dsimp only [gs1]
      exact congrArg (!·) (evalPureAt_append_left gs _ _ _ h2)
    rw [ha, hb]
  rw [he3]
  cases evalPureAt gs x w₁ <;> cases evalPureAt gs x w₂ <;> rfl

private theorem emitMinterm_spec {k n : Nat} (vars : Fin k → Fin n) (a : Fin k → Bool)
    (gs : List PNP.OracleCircuit.Gate) (hgs : GatesWF n gs) (hp : GatesPure gs) (x : F2Vec n) :
    let r := emitMinterm vars a gs
    (∃ ext, r.2 = gs ++ ext) ∧ r.1 < r.2.length ∧ GatesWF n r.2 ∧ GatesPure r.2 ∧
      evalPureAt r.2 (vecToWord x) r.1 = decide ((fun t => x (vars t)) = a) := by
  dsimp only [emitMinterm]
  have hstep : ∀ (ts : List (Fin k)) (w0 : Nat) (cur0 : List PNP.OracleCircuit.Gate),
      w0 < cur0.length → GatesWF n cur0 → GatesPure cur0 →
      let r := ts.foldl
        (fun (acc, cur) t =>
          let (wi, cur1) := pushGate cur (.input (vars t).val)
          let (wl, cur2) := emitLit wi (a t) cur1
          emitAnd acc wl cur2)
        (w0, cur0)
      (∃ ext, r.2 = cur0 ++ ext) ∧ r.1 < r.2.length ∧ GatesWF n r.2 ∧ GatesPure r.2 ∧
        evalPureAt r.2 (vecToWord x) r.1 =
          (evalPureAt cur0 (vecToWord x) w0 && ts.all (fun t => x (vars t) == a t)) := by
    intro ts
    induction ts with
    | nil =>
        intro w0 cur0 hw0 hwf0 hp0
        exact ⟨⟨[], by simp⟩, hw0, hwf0, hp0, by simp⟩
    | cons t ts ih =>
        intro w0 cur0 hw0 hwf0 hp0
        simp only [List.foldl_cons, List.all_cons]
        let cur1 := cur0 ++ [.input (vars t).val]
        have hwf1 : GatesWF n cur1 :=
          gatesWF_pushGate hwf0 (by simp [PNP.OracleCircuit.Gate.valid, (vars t).isLt])
        have hp1 : GatesPure cur1 := gatesPure_pushGate hp0 rfl
        have hwi : evalPureAt cur1 (vecToWord x) cur0.length = x (vars t) := by
          rw [evalPureAt_pushGate]
          dsimp only [PNP.OracleCircuit.Gate.eval, PNP.OracleCircuit.lookup, vecToWord]
          have hlt : (vars t).val < ((List.finRange n).map x).length := by simp
          rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
          exact congrArg x (Fin.ext rfl)
        have hw0_1 : evalPureAt cur1 (vecToWord x) w0 = evalPureAt cur0 (vecToWord x) w0 :=
          evalPureAt_append_left cur0 _ _ _ hw0
        let litRes := emitLit cur0.length (a t) cur1
        have hlit : (∃ ext, litRes.2 = cur1 ++ ext) ∧ litRes.1 < litRes.2.length ∧
            GatesWF n litRes.2 ∧ GatesPure litRes.2 ∧
            evalPureAt litRes.2 (vecToWord x) litRes.1 = (x (vars t) == a t) ∧
            evalPureAt litRes.2 (vecToWord x) w0 = evalPureAt cur0 (vecToWord x) w0 := by
          cases hat : a t
          · dsimp only [litRes, emitLit, pushGate]
            rw [hat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨[.neg cur0.length], rfl⟩, by simp,
              gatesWF_pushGate hwf1 (by simp [PNP.OracleCircuit.Gate.valid, cur1]),
              gatesPure_pushGate hp1 rfl, ?_, ?_⟩
            · rw [evalPureAt_pushGate]
              change (!evalPureAt cur1 (vecToWord x) cur0.length) = _
              rw [hwi]; cases x (vars t) <;> rfl
            · rw [evalPureAt_append_left cur1 _ _ _ (by simp [cur1]; omega), hw0_1]
          · dsimp only [litRes, emitLit]
            rw [hat]
            simp only [↓reduceIte]
            refine ⟨⟨[], by simp⟩, by simp [cur1], hwf1, hp1, ?_, hw0_1⟩
            rw [hwi]; cases x (vars t) <;> rfl
        obtain ⟨⟨eLit, heLit⟩, hlit_lt, hwf2, hp2, hlit_ev, hw0_2⟩ := hlit
        have hw0_lt2 : w0 < litRes.2.length := by rw [heLit]; simp [cur1]; omega
        obtain ⟨⟨eAnd, heAnd⟩, hand_lt, hwf3, hp3, hand_ev⟩ :=
          emitAnd_spec hwf2 hp2 hw0_lt2 hlit_lt (vecToWord x)
        have hrest := ih (emitAnd w0 litRes.1 litRes.2).1 (emitAnd w0 litRes.1 litRes.2).2
          hand_lt hwf3 hp3
        obtain ⟨⟨eRest, heRest⟩, hr_lt, hwfR, hpR, hr_ev⟩ := hrest
        refine ⟨⟨[.input (vars t).val] ++ eLit ++ eAnd ++ eRest, ?_⟩, hr_lt, hwfR, hpR, ?_⟩
        · change (ts.foldl _ (emitAnd w0 litRes.1 litRes.2)).2 = _
          rw [heRest, heAnd, heLit]; simp [cur1, List.append_assoc]
        · change evalPureAt (ts.foldl _ (emitAnd w0 litRes.1 litRes.2)).2 (vecToWord x)
              (ts.foldl _ (emitAnd w0 litRes.1 litRes.2)).1 = _
          rw [hr_ev, hand_ev, hw0_2, hlit_ev, Bool.and_assoc]
  have hwf0 : GatesWF n (gs ++ [.verum]) :=
    gatesWF_pushGate hgs (by simp [PNP.OracleCircuit.Gate.valid])
  have hp0 : GatesPure (gs ++ [.verum]) := gatesPure_pushGate hp rfl
  obtain ⟨⟨e1, he1⟩, hlt1, hwf1, hp1, hev1⟩ :=
    hstep (List.finRange k) gs.length (gs ++ [.verum]) (by simp) hwf0 hp0
  have hpush : pushGate gs .verum = (gs.length, gs ++ [.verum]) := rfl
  rw [hpush]
  refine ⟨⟨[.verum] ++ e1, by rw [he1, List.append_assoc]⟩, hlt1, hwf1, hp1, ?_⟩
  rw [hev1, evalPureAt_pushGate]
  dsimp only [PNP.OracleCircuit.Gate.eval]
  rw [Bool.true_and]
  cases hdec : decide ((fun t => x (vars t)) = a) with
  | true =>
      have heq := of_decide_eq_true hdec
      refine List.all_eq_true.mpr fun t _ => ?_
      rw [congrFun heq t]; exact beq_self_eq_true _
  | false =>
      apply Bool.eq_false_iff.mpr
      intro hall
      have hfun : (fun t => x (vars t)) = a := funext fun t =>
        eq_of_beq (List.all_eq_true.mp hall t (List.mem_finRange t))
      rw [decide_eq_true hfun] at hdec; cases hdec

private theorem emitLocalGate_spec {k n : Nat} (vars : Fin k → Fin n) (f : (Fin k → Bool) → Bool)
    (gs : List PNP.OracleCircuit.Gate) (hgs : GatesWF n gs) (hp : GatesPure gs) (x : F2Vec n) :
    let r := emitLocalGate vars f gs
    (∃ ext, r.2 = gs ++ ext) ∧ r.1 < r.2.length ∧ GatesWF n r.2 ∧ GatesPure r.2 ∧
      evalPureAt r.2 (vecToWord x) r.1 = f (fun t => x (vars t)) := by
  dsimp only [emitLocalGate]
  have hstep : ∀ (as : List (Fin k → Bool)) (w0 : Nat) (cur0 : List PNP.OracleCircuit.Gate),
      w0 < cur0.length → GatesWF n cur0 → GatesPure cur0 →
      let r := as.foldl
        (fun (acc, cur) a =>
          let rm := emitMinterm vars a cur
          emitOr acc rm.1 rm.2)
        (w0, cur0)
      (∃ ext, r.2 = cur0 ++ ext) ∧ r.1 < r.2.length ∧ GatesWF n r.2 ∧ GatesPure r.2 ∧
        evalPureAt r.2 (vecToWord x) r.1 =
          (evalPureAt cur0 (vecToWord x) w0 || as.any (fun a => decide ((fun t => x (vars t)) = a))) := by
    intro as
    induction as with
    | nil =>
        intro w0 cur0 hw0 hwf0 hp0
        exact ⟨⟨[], by simp⟩, hw0, hwf0, hp0, by simp⟩
    | cons a as ih =>
        intro w0 cur0 hw0 hwf0 hp0
        simp only [List.foldl_cons, List.any_cons]
        obtain ⟨⟨eM, heM⟩, hm_lt, hwf1, hp1, hm_ev⟩ := emitMinterm_spec vars a cur0 hwf0 hp0 x
        have hw0_lt1 : w0 < (emitMinterm vars a cur0).2.length := by rw [heM]; simp; omega
        have hw0_ev1 : evalPureAt (emitMinterm vars a cur0).2 (vecToWord x) w0 =
            evalPureAt cur0 (vecToWord x) w0 := by
          rw [heM]; exact evalPureAt_append_left cur0 eM _ _ hw0
        obtain ⟨⟨eO, heO⟩, ho_lt, hwf2, hp2, ho_ev⟩ :=
          emitOr_spec hwf1 hp1 hw0_lt1 hm_lt (vecToWord x)
        let rO := emitOr w0 (emitMinterm vars a cur0).1 (emitMinterm vars a cur0).2
        obtain ⟨⟨eR, heR⟩, hr_lt, hwfR, hpR, hr_ev⟩ := ih rO.1 rO.2 ho_lt hwf2 hp2
        have hpair : (rO.1, rO.2) = rO := Prod.mk.eta
        have hfold_eq :
            as.foldl (fun (acc, cur) a => let rm := emitMinterm vars a cur; emitOr acc rm.1 rm.2) rO =
            as.foldl (fun (acc, cur) a => let rm := emitMinterm vars a cur; emitOr acc rm.1 rm.2) (rO.1, rO.2) :=
          congrArg
            (fun p => as.foldl (fun (acc, cur) a => let rm := emitMinterm vars a cur; emitOr acc rm.1 rm.2) p)
            hpair.symm
        refine ⟨⟨eM ++ eO ++ eR, ?_⟩, ?_, ?_, ?_, ?_⟩
        · change (as.foldl _ rO).2 = _
          rw [hfold_eq, heR, heO, heM]
          simp only [List.append_assoc]
        · change (as.foldl _ rO).1 < (as.foldl _ rO).2.length
          rw [hfold_eq]; exact hr_lt
        · change GatesWF n (as.foldl _ rO).2
          rw [hfold_eq]; exact hwfR
        · change GatesPure (as.foldl _ rO).2
          rw [hfold_eq]; exact hpR
        · change evalPureAt (as.foldl _ rO).2 (vecToWord x) (as.foldl _ rO).1 = _
          rw [hfold_eq, hr_ev, ho_ev, hw0_ev1, hm_ev, Bool.or_assoc]
  have hwf0 : GatesWF n (gs ++ [.falsum]) :=
    gatesWF_pushGate hgs (by simp [PNP.OracleCircuit.Gate.valid])
  have hp0 : GatesPure (gs ++ [.falsum]) := gatesPure_pushGate hp rfl
  obtain ⟨⟨e1, he1⟩, hlt1, hwf1, hp1, hev1⟩ :=
    hstep ((allF2Vecs k).filter f) gs.length (gs ++ [.falsum]) (by simp) hwf0 hp0
  have hpush : pushGate gs .falsum = (gs.length, gs ++ [.falsum]) := rfl
  rw [hpush]
  refine ⟨⟨[.falsum] ++ e1, by rw [he1, List.append_assoc]⟩, hlt1, hwf1, hp1, ?_⟩
  rw [hev1, evalPureAt_pushGate]
  dsimp only [PNP.OracleCircuit.Gate.eval]
  rw [Bool.false_or]
  cases hf : f (fun t => x (vars t)) with
  | true =>
      refine List.any_eq_true.mpr ⟨fun t => x (vars t), ?_, decide_eq_true rfl⟩
      exact List.mem_filter.mpr ⟨mem_allF2Vecs _, hf⟩
  | false =>
      apply Bool.eq_false_iff.mpr
      intro hany
      obtain ⟨a, ha_mem, ha_eq⟩ := List.any_eq_true.mp hany
      have heq := of_decide_eq_true ha_eq
      have ha_f := (List.mem_filter.mp ha_mem).2
      rw [← heq, hf] at ha_f; cases ha_f

/-- **Sound Pure Compilation `NC0Circuit → MultiOutputCircuit` (`nc0ToMultiOutputCircuit_spec`):**
`nc0ToMultiOutputCircuit C` is well-formed, oracle-free (`IsPure`), has `inLen = n` and
`outputs.length = m`, and evaluates identically to `C.eval` on every `x : F2Vec n`. -/
theorem nc0ToMultiOutputCircuit_spec {k n m : Nat} (C : NC0Circuit k n m) :
    (nc0ToMultiOutputCircuit C).WellFormed ∧
    (nc0ToMultiOutputCircuit C).IsPure ∧
    (nc0ToMultiOutputCircuit C).inLen = n ∧
    (nc0ToMultiOutputCircuit C).outputs.length = m ∧
    ∀ x : F2Vec n, evalMulti (nc0ToMultiOutputCircuit C) (vecToWord x) = vecToWord (C.eval x) := by
  have hloop : ∀ (js : List (Fin m)) (outs0 : List Nat) (cur0 : List PNP.OracleCircuit.Gate),
      (∀ o ∈ outs0, o < cur0.length) → GatesWF n cur0 → GatesPure cur0 →
      let r := js.foldl
        (fun (outs, cur) j =>
          let (wj, cur') := emitLocalGate (C.vars j) (C.gate j) cur
          (outs ++ [wj], cur'))
        (outs0, cur0)
      (∃ ext, r.2 = cur0 ++ ext) ∧
      (∀ o ∈ r.1, o < r.2.length) ∧
      GatesWF n r.2 ∧ GatesPure r.2 ∧
      r.1.length = outs0.length + js.length ∧
      ∀ x : F2Vec n, r.1.map (evalPureAt r.2 (vecToWord x)) =
        outs0.map (evalPureAt cur0 (vecToWord x)) ++ js.map (fun j => C.eval x j) := by
    intro js
    induction js with
    | nil =>
        intro outs0 cur0 ho hwf hp
        exact ⟨⟨[], by simp⟩, ho, hwf, hp, by simp, fun _ => by simp⟩
    | cons j js ih =>
        intro outs0 cur0 ho hwf hp
        simp only [List.foldl_cons]
        obtain ⟨⟨e1, he1⟩, hlt1, hwf1, hp1, _⟩ :=
          emitLocalGate_spec (C.vars j) (C.gate j) cur0 hwf hp (f2Zero n)
        have ho1 : ∀ o ∈ outs0 ++ [(emitLocalGate (C.vars j) (C.gate j) cur0).1],
            o < (emitLocalGate (C.vars j) (C.gate j) cur0).2.length := by
          intro o hm
          rcases List.mem_append.mp hm with h1 | h2
          · rw [he1]; simp; have := ho o h1; omega
          · rw [List.mem_singleton.mp h2]; exact hlt1
        obtain ⟨⟨e2, he2⟩, ho2, hwf2, hp2, hlen2, hev2⟩ := ih _ _ ho1 hwf1 hp1
        refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ho2, hwf2, hp2, ?_, fun x => ?_⟩
        · simp only [List.length_append, List.length_cons] at hlen2 ⊢
          simp at hlen2; omega
        · rw [hev2 x, List.map_append, List.map_singleton, List.map_cons]
          have h1 : outs0.map (evalPureAt (emitLocalGate (C.vars j) (C.gate j) cur0).2 (vecToWord x)) =
              outs0.map (evalPureAt cur0 (vecToWord x)) :=
            List.map_congr_left fun o hm => by
              rw [he1]; exact evalPureAt_append_left cur0 e1 _ o (ho o hm)
          have h2 : evalPureAt (emitLocalGate (C.vars j) (C.gate j) cur0).2 (vecToWord x)
              (emitLocalGate (C.vars j) (C.gate j) cur0).1 = C.eval x j :=
            (emitLocalGate_spec (C.vars j) (C.gate j) cur0 hwf hp x).2.2.2.2
          rw [h1, h2, List.append_assoc]; rfl
  obtain ⟨_, ho, hwf, hp, hlen, hev⟩ := hloop (List.finRange m) [] [] (by simp)
    (fun _ hi => by simp at hi) (fun _ hm => by simp at hm)
  refine ⟨⟨hwf, ho⟩, hp, rfl, ?_, fun x => ?_⟩
  · simpa [nc0ToMultiOutputCircuit] using hlen
  · dsimp only [evalMulti, nc0ToMultiOutputCircuit, vecToWord]
    have hx := hev x
    simp only [List.map_nil, List.nil_append] at hx
    exact hx

/-- Exact Range Avoidance equivalence between `NC0Circuit` and its compiled `MultiOutputCircuit`. -/
theorem nc0ToMultiOutputCircuit_avoid_iff {k n m : Nat} (C : NC0Circuit k n m) (y : F2Vec m) :
    IsAvoidSolution (nc0ToMultiOutputCircuit C) (vecToWord y) ↔ IsAvoidNC0 C y := by
  have hspec := nc0ToMultiOutputCircuit_spec C
  constructor
  · intro ⟨_, hmiss⟩ x hEq
    apply hmiss (vecToWord x) (by rw [vecToWord_length, hspec.2.2.1])
    rw [hspec.2.2.2.2 x, hEq]
  · intro hnc
    refine ⟨by rw [vecToWord_length, hspec.2.2.2.1], fun w hw hEq => ?_⟩
    rw [hspec.2.2.1] at hw
    have hw' : vecToWord (wordToVec n w) = w := vecToWord_wordToVec hw
    rw [← hw', hspec.2.2.2.2] at hEq
    apply hnc (wordToVec n w)
    have hback := congrArg (wordToVec m) hEq
    simpa using hback

/-! ### Exact `NC⁰_2 ∈ P` Deterministic Polynomial-Time Range Avoidance Solver -/

/-- Canonical classification of a `≤ 2`-local Boolean gate over `n` variables:
either constant, `𝔽₂`-affine, or uniquely minority-forced (`skew`: outputs `val` iff
`x u = a₀ ∧ x v = b₀` on distinct variables `u ≠ v`). -/
inductive Gate2Spec (n : Nat) where
  -- Constant gate outputting `b`.
  | const (b : Bool)
  -- `𝔽₂`-affine gate `⟨vec, x⟩ ⊕ bias`.
  | affine (vec : F2Vec n) (bias : Bool)
  -- Uniquely minority-forced 2-variable gate: outputs `val` iff `x u = a₀ ∧ x v = b₀`.
  | skew (u v : Fin n) (huv : u ≠ v) (a₀ b₀ val : Bool)

/-- Evaluate a `Gate2Spec n` on `x : F2Vec n`. -/
def Gate2Spec.eval {n : Nat} : Gate2Spec n → F2Vec n → Bool
  | .const b, _ => b
  | .affine vec bias, x => xor (f2Dot vec x) bias
  | .skew u v _ a₀ b₀ val, x =>
      if (x u == a₀) && (x v == b₀) then val else !val

/-- Construct a `Fin 2 → Bool` pair from two Booleans. -/
def pair2 (a b : Bool) : Fin 2 → Bool :=
  fun t => if t.val = 0 then a else b

/-- Classify any 2-local wire `(u, v)` and truth table `g : (Fin 2 → Bool) → Bool` into a
semantically equivalent `Gate2Spec n`. -/
def classifyGate2 {n : Nat} (u v : Fin n) (g : (Fin 2 → Bool) → Bool) : Gate2Spec n :=
  if huv : u = v then
    let g0 := g (pair2 false false)
    let g1 := g (pair2 true true)
    if g0 == g1 then .const g0
    else .affine (f2Unit n u) g0
  else
    let b00 := g (pair2 false false)
    let b01 := g (pair2 false true)
    let b10 := g (pair2 true false)
    let b11 := g (pair2 true true)
    if b00 == b01 && b00 == b10 && b00 == b11 then
      .const b00
    else if xor (xor b00 b01) (xor b10 b11) == false then
      let vec : F2Vec n :=
        f2Add (if xor b00 b10 then f2Unit n u else f2Zero n)
              (if xor b00 b01 then f2Unit n v else f2Zero n)
      .affine vec b00
    else if b00 != b01 && b00 != b10 then
      .skew u v huv false false b00
    else if b01 != b00 && b01 != b11 then
      .skew u v huv false true b01
    else if b10 != b00 && b10 != b11 then
      .skew u v huv true false b10
    else
      .skew u v huv true true b11

private theorem pair2_eta (f : Fin 2 → Bool) :
    pair2 (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) = f := by
  funext t
  rcases t with ⟨tv, htv⟩
  have : tv = 0 ∨ tv = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-- **Exact 16-Function `NC⁰_2` Gate Classification (`classifyGate2_eval`):**
Every 2-local gate `g(x_u, x_v)` is semantically identical to `classifyGate2 u v g`, which is
either constant, `𝔽₂`-affine, or uniquely minority-forced (`skew`). -/
theorem classifyGate2_eval {n : Nat} (u v : Fin n) (g : (Fin 2 → Bool) → Bool) (x : F2Vec n) :
    (classifyGate2 u v g).eval x = g (pair2 (x u) (x v)) := by
  dsimp only [classifyGate2]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceDIte]
    cases h0 : g (pair2 false false) <;> cases h1 : g (pair2 true true) <;>
      cases hxu : x u <;> simp [Gate2Spec.eval, f2Dot_unit_left, h0, h1, hxu]
  · simp only [huv, ↓reduceDIte]
    cases h00 : g (pair2 false false) <;> cases h01 : g (pair2 false true) <;>
      cases h10 : g (pair2 true false) <;> cases h11 : g (pair2 true true) <;>
      cases hxu : x u <;> cases hxv : x v <;>
      simp [Gate2Spec.eval, f2Dot_add_left, f2Dot_unit_left, f2Dot_zero_left,
        h00, h01, h10, h11, hxu, hxv]

private theorem rrefInsert_length_le {n : Nat} (B : List (Fin n × LinLit n)) (p : Fin n)
    (e' : LinLit n) : (rrefInsert B p e').length ≤ B.length + 1 := by
  dsimp only [rrefInsert]
  simp only [List.length_cons, List.length_map, Nat.le_refl]

private theorem rrefBuild_length_le {n : Nat} (order : List (Fin n)) (eqs : List (LinLit n))
    {B : List (Fin n × LinLit n)} (hB : rrefBuild order eqs = some B) :
    B.length ≤ eqs.length := by
  dsimp only [rrefBuild] at hB
  have haux : ∀ (es : List (LinLit n)) (B₀ B₁ : List (Fin n × LinLit n)),
      es.foldlM (fun B e =>
        let e' := rrefReduce B e
        match order.find? (fun i => e'.vec i) with
        | some p => some (rrefInsert B p e')
        | none => if e'.rhs then none else some B) B₀ = some B₁ →
      B₁.length ≤ B₀.length + es.length := by
    intro es
    induction es with
    | nil =>
        intro B₀ B₁ h
        simp only [List.foldlM_nil] at h
        cases h; simp
    | cons e es ih =>
        intro B₀ B₁ h
        simp only [List.foldlM_cons, List.length_cons] at h ⊢
        cases hfind : order.find? (fun i => (rrefReduce B₀ e).vec i) with
        | some p =>
            simp only [hfind] at h
            have h1 := ih (rrefInsert B₀ p (rrefReduce B₀ e)) B₁ h
            have h2 := rrefInsert_length_le B₀ p (rrefReduce B₀ e)
            omega
        | none =>
            simp only [hfind] at h
            cases hrhs : (rrefReduce B₀ e).rhs with
            | true => simp [hrhs] at h
            | false =>
                simp only [hrhs, Bool.false_eq_true, ↓reduceIte] at h
                have h1 := ih B₀ B₁ h
                omega
  have := haux eqs [] B hB
  simpa using this

private theorem homRREF_length_le {n : Nat} (outside inside : List (Fin n)) (vecs : List (F2Vec n)) :
    (homRREF outside inside vecs).length ≤ vecs.length := by
  dsimp only [homRREF]
  cases hb : rrefBuild (outside ++ inside) (vecs.map fun v => ⟨v, false⟩) with
  | none => simp
  | some B =>
      simp only [Option.getD_some]
      have h1 := rrefBuild_length_le (outside ++ inside) (vecs.map fun v => ⟨v, false⟩) hb
      simpa using h1

/-- **Polynomial-Time `𝔽₂`-Affine Range Avoidance Solver (`solveAffineAvoid`):**
Given `M : Fin m → F2Vec n` and `bias : F2Vec m` with `n < m`, computes a dual kernel vector
`u ∈ ker(Mᵀ)` via `ResXorLinearAlgebraCore.homRREF` and `rrefSolve`, returning a concrete vector
`y : F2Vec m` outside `{evalLinear M x ⊕ bias | x ∈ 𝔽₂^n}`. -/
def solveAffineAvoid {n m : Nat} (M : Fin m → F2Vec n) (bias : F2Vec m) : F2Vec m :=
  let rows : List (F2Vec m) := (List.finRange n).map (fun i => (fun j : Fin m => M j i))
  let B := homRREF [] (List.finRange m) rows
  match (List.finRange m).find? (fun q => !(B.map Prod.fst).contains q) with
  | some q => f2Add bias (f2Unit m q)
  | none => bias

private theorem f2Dot_transpose {n m : Nat} (M : Fin m → F2Vec n) (u : F2Vec m) (x : F2Vec n) :
    f2Dot u (evalLinear M x) = f2Dot (fun i : Fin n => f2Dot (fun j : Fin m => M j i) u) x := by
  dsimp only [f2Dot, evalLinear]
  have hswap : ∀ (ls : List (Fin m)) (ks : List (Fin n)),
      ls.foldr (fun j acc => xor (u j && ks.foldr (fun i acc2 => xor (M j i && x i) acc2) false) acc) false =
      ks.foldr (fun i acc => xor (ls.foldr (fun j acc2 => xor (M j i && u j) acc2) false && x i) acc) false := by
    intro ls
    induction ls with
    | nil =>
        intro ks
        induction ks with
        | nil => rfl
        | cons k ks ihk => simp
    | cons j js ih =>
        intro ks
        simp only [List.foldr_cons, ih ks]
        clear ih
        induction ks with
        | nil => simp
        | cons k ks ihk =>
            simp only [List.foldr_cons]
            have hstep : ∀ (a b c d e f : Bool),
                xor (a && xor b c) (xor d e) = xor (xor (a && b) d) (xor (a && c) e) := by
              intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
            rw [hstep (u j) (M j k && x k) _ _ _ false, ihk]
            generalize js.foldr (fun j' acc2 => xor (M j' k && u j') acc2) false = s1
            generalize ks.foldr (fun i acc =>
              xor (xor (M j i && u j)
                (js.foldr (fun j' acc2 => xor (M j' i && u j') acc2) false) && x i) acc) false = s2
            cases u j <;> cases M j k <;> cases x k <;> cases s1 <;> cases s2 <;> rfl
  exact hswap (List.finRange m) (List.finRange n)

/-- **Soundness of `solveAffineAvoid` (`solveAffineAvoid_sound`):**
Whenever `n < m`, `solveAffineAvoid M bias` strictly avoids `x ↦ f2Add (evalLinear M x) bias`. -/
theorem solveAffineAvoid_sound {n m : Nat} (M : Fin m → F2Vec n) (bias : F2Vec m)
    (hnm : n < m) :
    ∀ x : F2Vec n, f2Add (evalLinear M x) bias ≠ solveAffineAvoid M bias := by
  dsimp only [solveAffineAvoid]
  set rows : List (F2Vec m) := (List.finRange n).map (fun i => (fun j : Fin m => M j i))
  set B := homRREF [] (List.finRange m) rows
  have hBlen : B.length ≤ n := by
    have h1 := homRREF_length_le [] (List.finRange m) rows
    simpa [B, rows] using h1
  have hfind_some : ∃ q : Fin m,
      (List.finRange m).find? (fun q => !(B.map Prod.fst).contains q) = some q := by
    cases hf : (List.finRange m).find? (fun q => !(B.map Prod.fst).contains q) with
    | some q => exact ⟨q, rfl⟩
    | none =>
        exfalso
        have hall : ∀ q ∈ List.finRange m, q ∈ B.map Prod.fst := by
          intro q hq
          have hno := List.find?_eq_none.mp hf q hq
          simpa using hno
        have hlt : (B.map Prod.fst).length < (List.finRange m).length := by
          rw [List.length_map, List.length_finRange]; omega
        obtain ⟨q, hqm, hqnot⟩ :=
          exists_not_mem_of_nodup_lt_generic (List.finRange m) (B.map Prod.fst)
            (List.nodup_finRange m) hlt
        exact hqnot (hall q hqm)
  obtain ⟨q, hq⟩ := hfind_some
  rw [hq]
  have hq_not_piv : q ∉ B.map Prod.fst := by
    have hp := List.find?_some (p := fun q => !(B.map Prod.fst).contains q) hq
    simpa using hp
  obtain ⟨hRREF, hrhs, hker, _⟩ := homRREF_spec [] (List.finRange m) (fun i => List.mem_finRange i) rows
  let u := rrefSolve B (f2Unit m q)
  have hu_q : u q = true := by
    have := rrefSolve_nonpivot B (f2Unit m q) hq_not_piv
    simpa [u, f2Unit] using this
  have hu_ker : ∀ i : Fin n, f2Dot (fun j : Fin m => M j i) u = false := by
    intro i
    have hsat : ∀ pr ∈ B, f2Dot pr.2.vec u = false := fun pr hpr => by
      have hs := rrefSolve_sat hRREF (f2Unit m q) pr hpr
      dsimp only [LinLit.eval] at hs
      rw [hrhs pr hpr] at hs
      exact eq_of_beq hs
    exact (hker u).mp hsat _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  intro x hEq
  have hdot := congrArg (f2Dot u) hEq
  rw [f2Dot_add_right, f2Dot_add_right, f2Dot_transpose, f2Dot_unit_right, hu_q] at hdot
  have hzero : f2Dot (fun i : Fin n => f2Dot (fun j : Fin m => M j i) u) x = false := by
    have hfun : (fun i : Fin n => f2Dot (fun j : Fin m => M j i) u) = f2Zero n :=
      funext fun i => hu_ker i
    rw [hfun, f2Dot_zero_left]
  rw [hzero, Bool.false_xor] at hdot
  cases f2Dot u bias <;> simp at hdot

/-- Map an index in `Fin (n - 2)` into `Fin n` skipping distinct fixed indices `u, v : Fin n`. -/
private def skipTwo {n : Nat} (u v : Fin n) (huv : u ≠ v) (i : Fin (n - 2)) : Fin n :=
  let lo := min u.val v.val
  let hi := max u.val v.val
  let val1 := if i.val < lo then i.val else i.val + 1
  let val2 := if val1 < hi then val1 else val1 + 1
  ⟨val2, by
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hhi : hi < n := Nat.max_lt.mpr ⟨u.isLt, v.isLt⟩
    have hlo : lo < hi := by
      dsimp only [lo, hi]
      cases Nat.lt_or_gt_of_ne hne with
      | inl h => rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]; exact h
      | inr h => rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]; exact h
    dsimp only [val2, val1]
    split_ifs <;> omega⟩

private theorem skipTwo_ne {n : Nat} (u v : Fin n) (huv : u ≠ v) (i : Fin (n - 2)) :
    skipTwo u v huv i ≠ u ∧ skipTwo u v huv i ≠ v := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h1 : (skipTwo u v huv i).val ≠ min u.val v.val := by
    dsimp only [skipTwo]
    split_ifs <;> omega
  have h2 : (skipTwo u v huv i).val ≠ max u.val v.val := by
    dsimp only [skipTwo]
    split_ifs <;> omega
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [Nat.min_eq_left (Nat.le_of_lt h)] at h1; exact h1 hv
    · rw [Nat.max_eq_left (Nat.le_of_lt h)] at h2; exact h2 hv
  · intro heq
    have hv := congrArg Fin.val heq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [Nat.max_eq_right (Nat.le_of_lt h)] at h2; exact h2 hv
    · rw [Nat.min_eq_right (Nat.le_of_lt h)] at h1; exact h1 hv

private theorem skipTwo_injective {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    Function.Injective (skipTwo u v huv) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp only [skipTwo] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-- Partial inverse of `skipTwo u v huv`: returns `some i` for any `w ∉ {u, v}`. -/
private def unskipTwo {n : Nat} (u v : Fin n) (_huv : u ≠ v) (w : Fin n) : Option (Fin (n - 2)) :=
  if w = u ∨ w = v then none
  else
    let lo := min u.val v.val
    let hi := max u.val v.val
    let idx := if w.val < lo then w.val else if w.val < hi then w.val - 1 else w.val - 2
    if h : idx < n - 2 then some ⟨idx, h⟩ else none

private theorem unskipTwo_some_spec {n : Nat} (u v : Fin n) (huv : u ≠ v)
    (w : Fin n) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ i : Fin (n - 2), unskipTwo u v huv w = some i ∧ skipTwo u v huv i = w := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hlo_lt_hi : min u.val v.val < max u.val v.val := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]; exact h
    · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]; exact h
  have hhi_lt : max u.val v.val < n := Nat.max_lt.mpr ⟨u.isLt, v.isLt⟩
  have hw_lo : w.val ≠ min u.val v.val := by
    intro h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at h; exact hwu (Fin.ext h)
    · rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at h; exact hwv (Fin.ext h)
  have hw_hi : w.val ≠ max u.val v.val := by
    intro h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [Nat.max_eq_right (Nat.le_of_lt hlt)] at h; exact hwv (Fin.ext h)
    · rw [Nat.max_eq_left (Nat.le_of_lt hlt)] at h; exact hwu (Fin.ext h)
  dsimp only [unskipTwo]
  have hnot : ¬(w = u ∨ w = v) := fun h => h.elim hwu hwv
  simp only [hnot, ↓reduceIte]
  have hlt_idx : (if w.val < min u.val v.val then w.val
      else if w.val < max u.val v.val then w.val - 1 else w.val - 2) < n - 2 := by
    split_ifs <;> omega
  refine ⟨⟨_, hlt_idx⟩, ?_, ?_⟩
  · simp only [hlt_idx, ↓reduceDIte]
  apply Fin.ext
  dsimp only [skipTwo]
  split_ifs <;> omega

/-- Restrict a vector `x : F2Vec n` to the `n - 2` unfixed coordinates `skipTwo u v huv`. -/
private def restrictTwo {n : Nat} (u v : Fin n) (huv : u ≠ v) (x : F2Vec n) : F2Vec (n - 2) :=
  fun i => x (skipTwo u v huv i)

/-- Substitute `x u = a₀` and `x v = b₀` into a `Gate2Spec n`, yielding a `Gate2Spec (n - 2)`. -/
private def substGate2 {n : Nat} (u v : Fin n) (huv : u ≠ v) (a₀ b₀ : Bool) :
    Gate2Spec n → Gate2Spec (n - 2)
  | .const b => .const b
  | .affine vec bias =>
      let vec' : F2Vec (n - 2) := fun i => vec (skipTwo u v huv i)
      let bias' := xor (xor bias (vec u && a₀)) (vec v && b₀)
      .affine vec' bias'
  | .skew p q _hpq ap bp val =>
      match unskipTwo u v huv p, unskipTwo u v huv q with
      | none, none =>
          let xp := if p == u then a₀ else b₀
          let xq := if q == u then a₀ else b₀
          .const (if (xp == ap) && (xq == bp) then val else !val)
      | none, some q' =>
          let xp := if p == u then a₀ else b₀
          if xp == ap then
            -- Outputs `val` iff `x' q' == bp`, which is affine in `q'`!
            .affine (f2Unit (n - 2) q') (if bp then !val else val)
          else .const (!val)
      | some p', none =>
          let xq := if q == u then a₀ else b₀
          if xq == bp then
            .affine (f2Unit (n - 2) p') (if ap then !val else val)
          else .const (!val)
      | some p', some q' =>
          if hpq' : p' = q' then .const (!val)
          else .skew p' q' hpq' ap bp val

private theorem finRange_perm_skipTwo {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    (List.finRange n).Perm (u :: v :: (List.finRange (n - 2)).map (skipTwo u v huv)) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n) ?_).mpr fun w => ?_
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      (List.nodup_finRange (n - 2)).map (skipTwo_injective u v huv)⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · exact huv h1
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h2
        exact (skipTwo_ne u v huv i).1 hi
    · intro hm
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      exact (skipTwo_ne u v huv i).2 hi
  · constructor
    · intro _
      by_cases hwu : w = u
      · subst hwu; exact List.mem_cons_self
      · by_cases hwv : w = v
        · subst hwv; exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨i, _, hi⟩ := unskipTwo_some_spec u v huv w hwu hwv
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩))
    · intro _; exact List.mem_finRange w

private theorem substGate2_eval {n : Nat} (u v : Fin n) (huv : u ≠ v) (a₀ b₀ : Bool)
    (g : Gate2Spec n) (x : F2Vec n) (hxu : x u = a₀) (hxv : x v = b₀) :
    (substGate2 u v huv a₀ b₀ g).eval (restrictTwo u v huv x) = g.eval x := by
  cases g with
  | const b => rfl
  | affine vec bias =>
      dsimp only [substGate2, Gate2Spec.eval, restrictTwo, f2Dot]
      rw [foldr_xor_perm (finRange_perm_skipTwo u v huv)]
      simp only [List.foldr_cons, List.foldr_map, hxu, hxv]
      cases vec u && a₀ <;> cases vec v && b₀ <;> cases bias <;>
        cases (List.finRange (n - 2)).foldr
          (fun i acc => xor (vec (skipTwo u v huv i) && x (skipTwo u v huv i)) acc) false <;> rfl
  | skew p q hpq ap bp val =>
      dsimp only [substGate2]
      by_cases hpu : p = u
      · have hnp : unskipTwo u v huv p = none := by rw [hpu]; simp [unskipTwo]
        rw [hnp]
        by_cases hqv : q = v
        · have hnq : unskipTwo u v huv q = none := by rw [hqv]; simp [unskipTwo]
          rw [hnq]
          simp [Gate2Spec.eval, hpu, hqv, huv.symm, hxu, hxv]
        · have hqu : q ≠ u := fun h => hpq (hpu.trans h.symm)
          obtain ⟨q', hq', hq'eq⟩ := unskipTwo_some_spec u v huv q hqu hqv
          rw [hq']
          dsimp only [Gate2Spec.eval]
          rw [hpu, hxu]
          simp only [beq_self_eq_true, ↓reduceIte]
          cases ha : (a₀ == ap)
          · simp
          · simp only [↓reduceIte, f2Dot_unit_left, restrictTwo, hq'eq, Bool.true_and]
            cases bp <;> cases x q <;> cases val <;> rfl
      · by_cases hpv : p = v
        · have hnp : unskipTwo u v huv p = none := by rw [hpv]; simp [unskipTwo]
          rw [hnp]
          by_cases hqu : q = u
          · have hnq : unskipTwo u v huv q = none := by rw [hqu]; simp [unskipTwo]
            rw [hnq]
            simp [Gate2Spec.eval, hpv, hqu, huv.symm, hxu, hxv]
          · have hqv : q ≠ v := fun h => hpq (hpv.trans h.symm)
            obtain ⟨q', hq', hq'eq⟩ := unskipTwo_some_spec u v huv q hqu hqv
            rw [hq']
            dsimp only [Gate2Spec.eval]
            rw [hpv, hxv]
            have hvu : (v == u) = false := beq_false_of_ne huv.symm
            rw [hvu]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases hb : (b₀ == ap)
            · simp
            · simp only [↓reduceIte, f2Dot_unit_left, restrictTwo, hq'eq, Bool.true_and]
              cases bp <;> cases x q <;> cases val <;> rfl
        · obtain ⟨p', hp', hp'eq⟩ := unskipTwo_some_spec u v huv p hpu hpv
          rw [hp']
          by_cases hqu : q = u
          · have hnq : unskipTwo u v huv q = none := by rw [hqu]; simp [unskipTwo]
            rw [hnq]
            dsimp only [Gate2Spec.eval]
            rw [hqu, hxu]
            simp only [beq_self_eq_true, ↓reduceIte]
            cases ha : (a₀ == bp)
            · simp
            · simp only [↓reduceIte, f2Dot_unit_left, restrictTwo, hp'eq, Bool.and_true]
              cases ap <;> cases x p <;> cases val <;> rfl
          · by_cases hqv : q = v
            · have hnq : unskipTwo u v huv q = none := by rw [hqv]; simp [unskipTwo]
              rw [hnq]
              dsimp only [Gate2Spec.eval]
              rw [hqv, hxv]
              have hvu : (v == u) = false := beq_false_of_ne huv.symm
              rw [hvu]; simp only [Bool.false_eq_true, ↓reduceIte]
              cases hb : (b₀ == bp)
              · simp
              · simp only [↓reduceIte, f2Dot_unit_left, restrictTwo, hp'eq, Bool.and_true]
                cases ap <;> cases x p <;> cases val <;> rfl
            · obtain ⟨q', hq', hq'eq⟩ := unskipTwo_some_spec u v huv q hqu hqv
              rw [hq']
              have hpq' : p' ≠ q' := fun h => hpq (by rw [← hp'eq, ← hq'eq, h])
              simp only [hpq', ↓reduceDIte, Gate2Spec.eval, restrictTwo, hp'eq, hq'eq]

/-- Helper finding the first `.const` gate in a list. -/
private def findConstGate {n : Nat} : List (Gate2Spec n) → Option (Nat × Bool)
  | [] => none
  | .const b :: _ => some (0, b)
  | _ :: rest => (findConstGate rest).map fun (idx, b) => (idx + 1, b)

/-- Helper finding the first `.skew` gate in a list. -/
private def findSkewGate {n : Nat} :
    List (Gate2Spec n) → Option (Nat × Fin n × Fin n × Bool × Bool × Bool)
  | [] => none
  | .skew u v _ a₀ b₀ val :: _ => some (0, u, v, a₀, b₀, val)
  | _ :: rest => (findSkewGate rest).map fun (idx, r) => (idx + 1, r)

/-- Drop element at index `idx` from a list. -/
private def eraseIdxList {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, idx + 1 => x :: eraseIdxList xs idx

/-- Insert element `a` at index `idx` into a list. -/
private def insertIdxList {α : Type} (a : α) : List α → Nat → List α
  | xs, 0 => a :: xs
  | [], _ + 1 => [a]
  | x :: xs, idx + 1 => x :: insertIdxList a xs idx

private theorem eraseIdxList_length {α : Type} (xs : List α) (idx : Nat) (h : idx < xs.length) :
    (eraseIdxList xs idx).length = xs.length - 1 := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
      cases idx with
      | zero => simp [eraseIdxList]
      | succ k =>
          simp only [eraseIdxList, List.length_cons] at h ⊢
          rw [ih k (by omega)]
          omega

private theorem insertIdxList_length {α : Type} (a : α) (xs : List α) (idx : Nat)
    (h : idx ≤ xs.length) :
    (insertIdxList a xs idx).length = xs.length + 1 := by
  induction xs generalizing idx with
  | nil =>
      cases idx with
      | zero => rfl
      | succ k => simp at h
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ k =>
          simp only [insertIdxList, List.length_cons] at h ⊢
          rw [ih k (by omega)]

private theorem insertIdxList_getElem_self {α : Type} (a : α) (xs : List α) (idx : Nat)
    (h : idx ≤ xs.length) :
    let l := insertIdxList a xs idx
    l[idx]? = some a := by
  induction xs generalizing idx with
  | nil =>
      cases idx with
      | zero => rfl
      | succ k => simp at h
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ k => exact ih k (by simpa using h)

private theorem eraseIdxList_insertIdxList {α : Type} (a : α) (xs : List α) (idx : Nat)
    (h : idx ≤ xs.length) :
    eraseIdxList (insertIdxList a xs idx) idx = xs := by
  induction xs generalizing idx with
  | nil =>
      cases idx with
      | zero => rfl
      | succ k => simp at h
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ k =>
          simp only [insertIdxList, eraseIdxList]
          exact congrArg (x :: ·) (ih k (by simpa using h))

private theorem eraseIdxList_map {α β : Type} (f : α → β) (xs : List α) (idx : Nat) :
    eraseIdxList (xs.map f) idx = (eraseIdxList xs idx).map f := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ k => simp only [List.map_cons, eraseIdxList, ih]

/-- Extract the linear row of an affine `Gate2Spec` (or zero otherwise). -/
private def affineRowOf {n : Nat} : Gate2Spec n → F2Vec n
  | .affine vec _ => vec
  | _ => f2Zero n

/-- Extract the constant bias of an affine `Gate2Spec` (or `false` otherwise). -/
private def affineBiasOf {n : Nat} : Gate2Spec n → Bool
  | .affine _ b => b
  | _ => false

/-- Structurally recursive fuel-bounded helper for `solveGate2List` (reduces cleanly inside `decide`). -/
private def solveGate2ListAux : (fuel : Nat) → {n : Nat} → List (Gate2Spec n) → Word
  | 0, n, gs =>
      match findConstGate gs with
      | some (idx, b) =>
          (List.range gs.length).map (fun i => if i = idx then !b else false)
      | none =>
          let M : Fin gs.length → F2Vec n := fun j => affineRowOf gs[j.val]
          let bias : F2Vec gs.length := fun j => affineBiasOf gs[j.val]
          vecToWord (solveAffineAvoid M bias)
  | fuel + 1, n, gs =>
      match findConstGate gs with
      | some (idx, b) =>
          (List.range gs.length).map (fun i => if i = idx then !b else false)
      | none =>
          match findSkewGate gs with
          | some (idx, u, v, a₀, b₀, val) =>
              if huv : u = v then
                List.replicate gs.length false
              else
                let gs' := (eraseIdxList gs idx).map (substGate2 u v huv a₀ b₀)
                let y' := solveGate2ListAux fuel gs'
                insertIdxList val y' idx
          | none =>
              let M : Fin gs.length → F2Vec n := fun j => affineRowOf gs[j.val]
              let bias : F2Vec gs.length := fun j => affineBiasOf gs[j.val]
              vecToWord (solveAffineAvoid M bias)

/-- **Deterministic Polynomial-Time `NC⁰_2-AVOID` List Solver (`solveGate2List`):**
Given `n` variables and a list `gs` of `Gate2Spec n` with `n < gs.length`, returns a `Word`
of length `gs.length` avoiding `x ↦ gs.map (·.eval x)`. -/
def solveGate2List (n : Nat) (gs : List (Gate2Spec n)) : Word :=
  solveGate2ListAux n gs

private theorem findConstGate_spec {n : Nat} {gs : List (Gate2Spec n)} {idx : Nat} {b : Bool}
    (h : findConstGate gs = some (idx, b)) :
    ∃ hlt : idx < gs.length, gs[idx]'hlt = .const b := by
  induction gs generalizing idx with
  | nil => simp [findConstGate] at h
  | cons g gs ih =>
      cases g with
      | const c =>
          simp only [findConstGate, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨Nat.zero_lt_succ _, rfl⟩
      | affine _ _ | skew _ _ _ _ _ _ =>
          simp only [findConstGate, Option.map_eq_some_iff] at h
          obtain ⟨⟨k, c⟩, hk, heq⟩ := h
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          obtain ⟨hlt, hget⟩ := ih hk
          exact ⟨Nat.succ_lt_succ hlt, hget⟩

private theorem findConstGate_none {n : Nat} {gs : List (Gate2Spec n)}
    (h : findConstGate gs = none) : ∀ g ∈ gs, ∀ b, g ≠ .const b := by
  induction gs with
  | nil => intro _ hm; cases hm
  | cons g gs ih =>
      cases g with
      | const c => simp [findConstGate] at h
      | affine _ _ | skew _ _ _ _ _ _ =>
          simp only [findConstGate, Option.map_eq_none_iff] at h
          intro x hx b
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro hc; cases hc
          · exact ih h x hx' b

private theorem findSkewGate_spec {n : Nat} {gs : List (Gate2Spec n)}
    {idx : Nat} {u v : Fin n} {a₀ b₀ val : Bool}
    (h : findSkewGate gs = some (idx, u, v, a₀, b₀, val)) :
    ∃ (hlt : idx < gs.length) (huv : u ≠ v), gs[idx]'hlt = .skew u v huv a₀ b₀ val := by
  induction gs generalizing idx with
  | nil => simp [findSkewGate] at h
  | cons g gs ih =>
      cases g with
      | skew u' v' huv' a' b' val' =>
          simp only [findSkewGate, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.zero_lt_succ _, huv', rfl⟩
      | const _ | affine _ _ =>
          simp only [findSkewGate, Option.map_eq_some_iff] at h
          obtain ⟨⟨k, r⟩, hk, heq⟩ := h
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          obtain ⟨hlt, huv, hget⟩ := ih hk
          exact ⟨Nat.succ_lt_succ hlt, huv, hget⟩

private theorem findSkewGate_none {n : Nat} {gs : List (Gate2Spec n)}
    (h : findSkewGate gs = none) :
    ∀ g ∈ gs, ∀ u v huv a₀ b₀ val, g ≠ .skew u v huv a₀ b₀ val := by
  induction gs with
  | nil => intro _ hm; cases hm
  | cons g gs ih =>
      cases g with
      | skew _ _ _ _ _ _ => simp [findSkewGate] at h
      | const _ | affine _ _ =>
          simp only [findSkewGate, Option.map_eq_none_iff] at h
          intro x hx u v huv a₀ b₀ val
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro hc; cases hc
          · exact ih h x hx' u v huv a₀ b₀ val

private theorem solveGate2ListAux_sound :
    ∀ (fuel n : Nat) (gs : List (Gate2Spec n)), n ≤ fuel → n < gs.length →
      (solveGate2ListAux fuel gs).length = gs.length ∧
      ∀ x : F2Vec n, gs.map (fun g => g.eval x) ≠ solveGate2ListAux fuel gs := by
  intro fuel
  induction fuel with
  | zero =>
      intro n gs hn0 hng
      have hn : n = 0 := by omega
      subst hn
      dsimp only [solveGate2ListAux]
      cases hc : findConstGate gs with
      | some p =>
          rcases p with ⟨idx, b⟩
          obtain ⟨hlt, hget⟩ := findConstGate_spec hc
          refine ⟨by simp, fun x hEq => ?_⟩
          have hidx := congrArg (fun l => l[idx]?) hEq
          let l1 := gs.map (fun g => g.eval x)
          let l2 := (List.range gs.length).map (fun i => if i = idx then !b else false)
          have hl1 : l1[idx]? = some b := by
            dsimp only [l1]
            rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_map, hget]; rfl
          have hl2 : l2[idx]? = some (!b) := by
            dsimp only [l2]
            rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_map, List.getElem_range]
            simp
          change l1[idx]? = l2[idx]? at hidx
          rw [hl1, hl2] at hidx
          cases b <;> simp at hidx
      | none =>
          have hnoC := findConstGate_none hc
          refine ⟨by simp, fun x hEq => ?_⟩
          let M : Fin gs.length → F2Vec 0 := fun j => affineRowOf gs[j.val]
          let bias : F2Vec gs.length := fun j => affineBiasOf gs[j.val]
          apply solveAffineAvoid_sound M bias hng x
          funext j
          have hget := congrArg (fun l => l[j.val]?) hEq
          dsimp only [vecToWord] at hget
          rw [List.getElem?_eq_getElem (by simp), List.getElem_map,
            List.getElem?_eq_getElem (by simp), List.getElem_map,
            List.getElem_finRange] at hget
          have hev := Option.some.inj hget
          have hmem : gs[j.val] ∈ gs := List.getElem_mem j.isLt
          cases hg : gs[j.val] with
          | const b => exact absurd hg (hnoC _ hmem b)
          | skew u _ _ _ _ _ => exact Fin.elim0 u
          | affine vec b =>
              dsimp only [f2Add, evalLinear, M, bias]
              rw [hg] at hev ⊢
              exact hev
  | succ fuel ih =>
      intro n gs hnf hng
      dsimp only [solveGate2ListAux]
      cases hc : findConstGate gs with
      | some p =>
          rcases p with ⟨idx, b⟩
          obtain ⟨hlt, hget⟩ := findConstGate_spec hc
          refine ⟨by simp, fun x hEq => ?_⟩
          have hidx := congrArg (fun l => l[idx]?) hEq
          let l1 := gs.map (fun g => g.eval x)
          let l2 := (List.range gs.length).map (fun i => if i = idx then !b else false)
          have hl1 : l1[idx]? = some b := by
            dsimp only [l1]
            rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_map, hget]; rfl
          have hl2 : l2[idx]? = some (!b) := by
            dsimp only [l2]
            rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_map, List.getElem_range]
            simp
          change l1[idx]? = l2[idx]? at hidx
          rw [hl1, hl2] at hidx
          cases b <;> simp at hidx
      | none =>
          cases hsk : findSkewGate gs with
          | some p =>
              rcases p with ⟨idx, u, v, a₀, b₀, val⟩
              obtain ⟨hlt, huv, hget⟩ := findSkewGate_spec hsk
              simp only [huv, ↓reduceDIte]
              have hge2 : 2 ≤ n := by
                have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
                have := u.isLt; have := v.isLt; omega
              let gs' := (eraseIdxList gs idx).map (substGate2 u v huv a₀ b₀)
              have hgs'_len : gs'.length = gs.length - 1 := by
                dsimp only [gs']; rw [List.length_map, eraseIdxList_length gs idx hlt]
              have hng' : n - 2 < gs'.length := by omega
              obtain ⟨hy'_len, hy'_avoid⟩ := ih (n - 2) gs' (by omega) hng'
              have hidx_le : idx ≤ (solveGate2ListAux fuel gs').length := by omega
              refine ⟨by rw [insertIdxList_length _ _ _ hidx_le, hy'_len, hgs'_len]; omega, fun x hEq => ?_⟩
              have hval_eq : (gs[idx]'hlt).eval x = val := by
                have h1 := congrArg (fun l => l[idx]?) hEq
                let l1 := gs.map (fun g => g.eval x)
                let l2 := insertIdxList val (solveGate2ListAux fuel gs') idx
                have hl1 : l1[idx]? = some ((gs[idx]'hlt).eval x) := by
                  dsimp only [l1]
                  rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_map]
                have hl2 : l2[idx]? = some val :=
                  insertIdxList_getElem_self val (solveGate2ListAux fuel gs') idx hidx_le
                change l1[idx]? = l2[idx]? at h1
                rw [hl1, hl2] at h1
                exact Option.some.inj h1
              rw [hget] at hval_eq
              dsimp only [Gate2Spec.eval] at hval_eq
              have hboth : x u = a₀ ∧ x v = b₀ := by
                cases h1 : (x u == a₀) <;> cases h2 : (x v == b₀)
                · simp [h1, h2] at hval_eq
                · simp [h1, h2] at hval_eq
                · simp [h1, h2] at hval_eq
                · exact ⟨eq_of_beq h1, eq_of_beq h2⟩
              have herase := congrArg (fun l => eraseIdxList l idx) hEq
              rw [eraseIdxList_insertIdxList _ _ _ hidx_le, eraseIdxList_map] at herase
              have hmap_eq : gs'.map (fun g => g.eval (restrictTwo u v huv x)) =
                  (eraseIdxList gs idx).map (fun g => g.eval x) := by
                dsimp only [gs']
                rw [List.map_map]
                exact List.map_congr_left fun g _ => substGate2_eval u v huv a₀ b₀ g x hboth.1 hboth.2
              exact hy'_avoid (restrictTwo u v huv x) (hmap_eq.trans herase)
          | none =>
              have hnoC := findConstGate_none hc
              have hnoS := findSkewGate_none hsk
              refine ⟨by simp, fun x hEq => ?_⟩
              let M : Fin gs.length → F2Vec n := fun j => affineRowOf gs[j.val]
              let bias : F2Vec gs.length := fun j => affineBiasOf gs[j.val]
              have hav := solveAffineAvoid_sound M bias hng x
              apply hav
              funext j
              have hget := congrArg (fun l => l[j.val]?) hEq
              dsimp only [vecToWord] at hget
              rw [List.getElem?_eq_getElem (by simp), List.getElem_map,
                List.getElem?_eq_getElem (by simp), List.getElem_map,
                List.getElem_finRange] at hget
              have hev := Option.some.inj hget
              have hmem : gs[j.val] ∈ gs := List.getElem_mem j.isLt
              cases hg : gs[j.val] with
              | const b => exact absurd hg (hnoC _ hmem b)
              | skew u v huv a₀ b₀ val => exact absurd hg (hnoS _ hmem u v huv a₀ b₀ val)
              | affine vec b =>
                  dsimp only [f2Add, evalLinear, M, bias]
                  rw [hg] at hev ⊢
                  exact hev

/-- Soundness and length invariant for `solveGate2List`. -/
theorem solveGate2List_sound :
    ∀ (n : Nat) (gs : List (Gate2Spec n)), n < gs.length →
      (solveGate2List n gs).length = gs.length ∧
      ∀ x : F2Vec n, gs.map (fun g => g.eval x) ≠ solveGate2List n gs :=
  fun n gs hng => solveGate2ListAux_sound n n gs (Nat.le_refl n) hng

/-- **Explicit Deterministic Polynomial-Time `NC⁰_2-AVOID` Solver (`solveNC02Avoid`):**
Classifies every output gate of `C : NC0Circuit 2 n m` into `Gate2Spec n` and runs
`solveGate2List` (skewed-gate variable elimination + `𝔽₂` RREF dual kernel). -/
def solveNC02Avoid {n m : Nat} (C : NC0Circuit 2 n m) : F2Vec m :=
  let gs : List (Gate2Spec n) :=
    (List.finRange m).map fun j =>
      classifyGate2 (C.vars j ⟨0, by decide⟩) (C.vars j ⟨1, by decide⟩) (C.gate j)
  wordToVec m (solveGate2List n gs)

/-- **Exact `NC⁰_2 ∈ P` Range Avoidance Collapse (`solveNC02Avoid_sound`):**
For EVERY stretching `NC⁰_2` circuit `C : NC0Circuit 2 n m` (`n < m`), `solveNC02Avoid C`
deterministically produces a valid Range Avoidance witness `IsAvoidNC0 C (solveNC02Avoid C)`. -/
theorem solveNC02Avoid_sound {n m : Nat} (C : NC0Circuit 2 n m) (hnm : n < m) :
    IsAvoidNC0 C (solveNC02Avoid C) := by
  intro x hEq
  let gs : List (Gate2Spec n) :=
    (List.finRange m).map fun j =>
      classifyGate2 (C.vars j ⟨0, by decide⟩) (C.vars j ⟨1, by decide⟩) (C.gate j)
  have hgs_len : gs.length = m := by simp [gs]
  obtain ⟨hlen, havoid⟩ := solveGate2List_sound n gs (by omega)
  apply havoid x
  have hword : vecToWord (C.eval x) = solveGate2List n gs := by
    rw [hEq]
    dsimp only [solveNC02Avoid]
    exact vecToWord_wordToVec (hlen.trans hgs_len)
  rw [← hword]
  dsimp only [gs, vecToWord]
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  dsimp only [Function.comp_apply, NC0Circuit.eval]
  rw [classifyGate2_eval]
  exact congrArg (C.gate j) (pair2_eta (fun t => x (C.vars j t)))

/-! ## Section 3: Guruswami–Lyu–Wang (`ECCC TR22-102`) `GV -> NC⁰_4-AVOID` Reduction & Rank-2 Escape -/

/-- Auxiliary index `(j, r) ∈ Fin m × Fin k` encoded into `Fin (k + m * k)`. -/
def liftAuxIdx (k m : Nat) (j : Fin m) (r : Fin k) : Fin (k + m * k) :=
  ⟨k + j.val * k + r.val, by
    have hj : j.val + 1 ≤ m := j.isLt
    have hmul : j.val * k + k ≤ m * k := by
      have := Nat.mul_le_mul_right k hj
      rwa [Nat.add_mul, Nat.one_mul] at this
    omega⟩

/-- Input coordinate `i : Fin k` embedded into `Fin (k + m * k)`. -/
def liftInIdx (k m : Nat) (i : Fin k) : Fin (k + m * k) :=
  ⟨i.val, by omega⟩

/-- **GLW Prefix-XOR `NC⁰_4` Lift of Arbitrary Linear / `GV` Generator (`glwLinearLiftNC04`):**
Lifts any unbounded-fan-in `𝔽₂`-linear map `G : Fin m → F2Vec k` (`1 ≤ k`) into an explicit
`4`-local (in fact `3`-local) circuit `NC0Circuit 4 (k + m * k) (m + m * k)` with identical
stretch `(m + m * k) - (k + m * k) = m - k`. Output `j < m` outputs the final prefix accumulator
`a(j, k - 1)`; output `m + j * k + r` outputs the local parity check
`a(j, r) ⊕ a(j, r - 1) ⊕ (G j r ∧ x_r)`. -/
def glwLinearLiftNC04 {k m : Nat} (hk : 1 ≤ k) (G : Fin m → F2Vec k) :
    NC0Circuit 4 (k + m * k) (m + m * k) where
  vars := fun outIdx t =>
    if h : outIdx.val < m then
      liftAuxIdx k m ⟨outIdx.val, h⟩ ⟨k - 1, by omega⟩
    else
      let off := outIdx.val - m
      let j : Fin m := ⟨off / k, by
        have h1 : off < m * k := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
      let r : Fin k := ⟨off % k, Nat.mod_lt _ hk⟩
      if hr : r.val = 0 then
        if t.val = 0 then liftAuxIdx k m j r
        else liftInIdx k m r
      else
        if t.val = 0 then liftAuxIdx k m j r
        else if t.val = 1 then liftAuxIdx k m j ⟨r.val - 1, by omega⟩
        else liftInIdx k m r
  gate := fun outIdx b =>
    if _h : outIdx.val < m then
      b ⟨0, by decide⟩
    else
      let off := outIdx.val - m
      let j : Fin m := ⟨off / k, by
        have h1 : off < m * k := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
      let r : Fin k := ⟨off % k, Nat.mod_lt _ hk⟩
      if r.val = 0 then
        xor (b ⟨0, by decide⟩) (G j r && b ⟨1, by decide⟩)
      else
        xor (xor (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)) (G j r && b ⟨2, by decide⟩)

/-- Explicit polynomial-time folding map `foldLiftAvoid G : F2Vec (m + m * k) → F2Vec m`:
XORs output `j` with all `k` local parity-check outputs `m + j * k + r` (`r < k`). -/
def foldLiftAvoid (k m : Nat) (y : F2Vec (m + m * k)) : F2Vec m :=
  fun j =>
    xor (y ⟨j.val, by omega⟩)
      ((List.finRange k).foldr
        (fun r acc =>
          xor (y ⟨m + j.val * k + r.val, by
            have hj : j.val + 1 ≤ m := j.isLt
            have hmul : j.val * k + k ≤ m * k := by
              have := Nat.mul_le_mul_right k hj
              rwa [Nat.add_mul, Nat.one_mul] at this
            omega⟩) acc)
        false)

private theorem glwLift_out_aux {k m : Nat} (hk : 1 ≤ k) (G : Fin m → F2Vec k)
    (z : F2Vec (k + m * k)) (j : Fin m) (r : Fin k) :
    (glwLinearLiftNC04 hk G).eval z
        ⟨m + j.val * k + r.val, by
          have hj : j.val + 1 ≤ m := j.isLt
          have hmul : j.val * k + k ≤ m * k := by
            have := Nat.mul_le_mul_right k hj
            rwa [Nat.add_mul, Nat.one_mul] at this
          omega⟩ =
      if _hr : r.val = 0 then
        xor (z (liftAuxIdx k m j r)) (G j r && z (liftInIdx k m r))
      else
        xor (xor (z (liftAuxIdx k m j r)) (z (liftAuxIdx k m j ⟨r.val - 1, by omega⟩)))
          (G j r && z (liftInIdx k m r)) := by
  dsimp only [NC0Circuit.eval, glwLinearLiftNC04]
  have hnot : ¬(m + j.val * k + r.val < m) := by omega
  simp only [hnot, ↓reduceDIte]
  have hoff : m + j.val * k + r.val - m = j.val * k + r.val := by omega
  have hdiv : (m + j.val * k + r.val - m) / k = j.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmod : (m + j.val * k + r.val - m) % k = r.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hj_eq : (⟨(m + j.val * k + r.val - m) / k, by
      have h1 : m + j.val * k + r.val - m < k * m := by
        have hj : j.val + 1 ≤ m := j.isLt
        have hmul : j.val * k + k ≤ m * k := by
          have := Nat.mul_le_mul_right k hj
          rwa [Nat.add_mul, Nat.one_mul] at this
        rw [Nat.mul_comm k m]; omega
      exact Nat.div_lt_of_lt_mul h1⟩ : Fin m) = j := Fin.ext hdiv
  have hr_eq : (⟨(m + j.val * k + r.val - m) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext hmod
  simp only [hj_eq, hmod]
  by_cases hr : r.val = 0
  · have hr0 : r = ⟨0, hk⟩ := Fin.ext hr
    subst hr0
    simp
  · simp [hr]

private theorem foldr_prefix_telescope (k : Nat) (hk : 1 ≤ k) (a d : Fin k → Bool) :
    (List.finRange k).foldr
      (fun r acc =>
        xor (if _hr : r.val = 0 then xor (a r) (d r)
             else xor (xor (a r) (a ⟨r.val - 1, by omega⟩)) (d r)) acc)
      false =
      xor (a ⟨k - 1, by omega⟩) ((List.finRange k).foldr (fun r acc => xor (d r) acc) false) := by
  have hstep : ∀ (t : Nat) (ht : t < k),
      ((List.finRange (t + 1)).map (fun i : Fin (t + 1) => (⟨i.val, by omega⟩ : Fin k))).foldr
        (fun r acc =>
          xor (if hr : r.val = 0 then xor (a r) (d r)
               else xor (xor (a r) (a ⟨r.val - 1, by omega⟩)) (d r)) acc)
        false =
      xor (a ⟨t, ht⟩)
        (((List.finRange (t + 1)).map (fun i : Fin (t + 1) => (⟨i.val, by omega⟩ : Fin k))).foldr
          (fun r acc => xor (d r) acc) false) := by
    intro t
    induction t with
    | zero =>
        intro ht
        simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, Fin.val_zero, ↓reduceDIte, Bool.xor_false]
    | succ t ih =>
        intro ht
        have hperm := (finRange_succ_last (t + 1)).map
          (fun i : Fin (t + 2) => (⟨i.val, by omega⟩ : Fin k))
        rw [foldr_xor_perm hperm, foldr_xor_perm hperm]
        rw [List.map_append, List.map_map, List.map_singleton, List.foldr_append, List.foldr_append]
        have hfold : ∀ (α : Type) (l : List α) (f : α → Bool) (init : Bool),
            l.foldr (fun x acc => xor (f x) acc) init =
              xor (l.foldr (fun x acc => xor (f x) acc) false) init := by
          intro α l f init
          induction l with
          | nil => simp
          | cons x xs ihx => simp only [List.foldr_cons, ihx, Bool.xor_assoc]
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
        rw [hfold _ _ _ _, hfold _ _ _ (d ⟨t + 1, ht⟩)]
        have hmap_eq :
            List.map ((fun i : Fin (t + 2) => (⟨i.val, by omega⟩ : Fin k)) ∘
              fun i : Fin (t + 1) => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (t + 2)))
              (List.finRange (t + 1)) =
            List.map (fun i : Fin (t + 1) => (⟨i.val, by omega⟩ : Fin k)) (List.finRange (t + 1)) := rfl
        rw [hmap_eq, ih (by omega)]
        have hne0 : ¬((t + 1) = 0) := Nat.succ_ne_zero t
        simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel]
        generalize ((List.finRange (t + 1)).map (fun i : Fin (t + 1) => (⟨i.val, by omega⟩ : Fin k))).foldr
            (fun r acc => xor (d r) acc) false = sAcc
        cases a ⟨t, by omega⟩ <;> cases a ⟨t + 1, ht⟩ <;> cases d ⟨t + 1, ht⟩ <;> cases sAcc <;> rfl
  have hlast := hstep (k - 1) (by omega)
  have hfin_eq :
      ((List.finRange (k - 1 + 1)).map (fun i : Fin (k - 1 + 1) => (⟨i.val, by omega⟩ : Fin k))).Perm
        (List.finRange k) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map fun x y hxy =>
      Fin.ext (by simpa using congrArg Fin.val hxy)) (List.nodup_finRange k)).mpr fun r => ?_
    constructor
    · intro _; exact List.mem_finRange r
    · intro _; exact List.mem_map.mpr ⟨⟨r.val, by omega⟩, List.mem_finRange _, rfl⟩
  rw [foldr_xor_perm hfin_eq, foldr_xor_perm hfin_eq] at hlast
  exact hlast

private def solvePrefixAux {k m : Nat} (G : Fin m → F2Vec k) (x : F2Vec k)
    (y : F2Vec (m + m * k)) (j : Fin m) : (r : Nat) → (hr : r < k) → Bool
  | 0, hr =>
      xor (y ⟨m + j.val * k + 0, by
        have hj : j.val + 1 ≤ m := j.isLt
        have hmul : j.val * k + k ≤ m * k := by
          have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
        omega⟩) (G j ⟨0, hr⟩ && x ⟨0, hr⟩)
  | r + 1, hr =>
      xor (xor (y ⟨m + j.val * k + (r + 1), by
        have hj : j.val + 1 ≤ m := j.isLt
        have hmul : j.val * k + k ≤ m * k := by
          have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
        omega⟩) (solvePrefixAux G x y j r (by omega))) (G j ⟨r + 1, hr⟩ && x ⟨r + 1, hr⟩)

/-- **GLW (`ECCC TR22-102`) Exact `Linear/GV -> NC⁰_4-AVOID` Reduction Theorem
(`glw_lift_avoid_iff_linear_avoid`):**
`y` avoids the `4`-local stretching generator `glwLinearLiftNC04 hk G` **if and only if**
`foldLiftAvoid k m y` avoids the original unbounded-fan-in linear map `evalLinear G`. -/
theorem glw_lift_avoid_iff_linear_avoid {k m : Nat} (hk : 1 ≤ k) (G : Fin m → F2Vec k)
    (y : F2Vec (m + m * k)) :
    IsAvoidNC0 (glwLinearLiftNC04 hk G) y ↔ ∀ x : F2Vec k, evalLinear G x ≠ foldLiftAvoid k m y := by
  constructor
  · intro hav x hEq
    let z : F2Vec (k + m * k) := fun idx =>
      if h : idx.val < k then x ⟨idx.val, h⟩
      else
        let off := idx.val - k
        let j : Fin m := ⟨off / k, by
          have h1 : off < m * k := by omega
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
        let r : Fin k := ⟨off % k, Nat.mod_lt _ hk⟩
        solvePrefixAux G x y j r.val r.isLt
    have hz_in : ∀ i : Fin k, z (liftInIdx k m i) = x i := fun i => by
      simp [z, liftInIdx, i.isLt]
    have hz_aux : ∀ (j : Fin m) (r : Fin k), z (liftAuxIdx k m j r) =
        solvePrefixAux G x y j r.val r.isLt := fun j r => by
      dsimp only [z, liftAuxIdx]
      have hnot : ¬(k + j.val * k + r.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      have hoff : k + j.val * k + r.val - k = j.val * k + r.val := by omega
      have hdiv : (k + j.val * k + r.val - k) / k = j.val := by
        rw [hoff, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : (k + j.val * k + r.val - k) % k = r.val := by
        rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hj_eq : (⟨(k + j.val * k + r.val - k) / k, by
          have h1 : k + j.val * k + r.val - k < k * m := by
            have hj : j.val + 1 ≤ m := j.isLt
            have hmul : j.val * k + k ≤ m * k := by
              have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
            rw [Nat.mul_comm k m]; omega
          exact Nat.div_lt_of_lt_mul h1⟩ : Fin m) = j := Fin.ext hdiv
      simp only [hj_eq, hmod]
    have haux_match : ∀ (j : Fin m) (r : Fin k),
        (glwLinearLiftNC04 hk G).eval z
          ⟨m + j.val * k + r.val, by
            have hj : j.val + 1 ≤ m := j.isLt
            have hmul : j.val * k + k ≤ m * k := by
              have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
            omega⟩ =
        y ⟨m + j.val * k + r.val, by
          have hj : j.val + 1 ≤ m := j.isLt
          have hmul : j.val * k + k ≤ m * k := by
            have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
          omega⟩ := by
      intro j r
      rw [glwLift_out_aux hk G z j r]
      rcases r with ⟨rv, hrv⟩
      cases rv with
      | zero =>
          simp only [↓reduceDIte, hz_aux, hz_in, solvePrefixAux]
          cases y ⟨m + j.val * k + 0, _⟩ <;> cases (G j ⟨0, hrv⟩ && x ⟨0, hrv⟩) <;> rfl
      | succ rv' =>
          have hne : ¬(rv' + 1 = 0) := Nat.succ_ne_zero rv'
          simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, hz_aux, hz_in, solvePrefixAux]
          cases y ⟨m + j.val * k + (rv' + 1), _⟩ <;>
            cases solvePrefixAux G x y j rv' (by omega) <;>
            cases (G j ⟨rv' + 1, hrv⟩ && x ⟨rv' + 1, hrv⟩) <;> rfl
    apply hav z
    funext outIdx
    by_cases h : outIdx.val < m
    · let j : Fin m := ⟨outIdx.val, h⟩
      have hout : (glwLinearLiftNC04 hk G).eval z outIdx = z (liftAuxIdx k m j ⟨k - 1, by omega⟩) := by
        dsimp only [NC0Circuit.eval, glwLinearLiftNC04]; simp [h, j]
      rw [hout]
      have htel := foldr_prefix_telescope k hk
        (fun r => z (liftAuxIdx k m j r))
        (fun r => G j r && x r)
      have hfold_eq :
          (List.finRange k).foldr
            (fun r acc =>
              xor (if hr : r.val = 0 then xor (z (liftAuxIdx k m j r)) (G j r && x r)
                   else xor (xor (z (liftAuxIdx k m j r)) (z (liftAuxIdx k m j ⟨r.val - 1, by omega⟩)))
                     (G j r && x r)) acc)
            false =
          (List.finRange k).foldr
            (fun r acc =>
              xor (y ⟨m + j.val * k + r.val, by
                have hj : j.val + 1 ≤ m := j.isLt
                have hmul : j.val * k + k ≤ m * k := by
                  have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
                omega⟩) acc)
            false := by
        congr 1; funext r acc
        have hm := haux_match j r
        rw [glwLift_out_aux hk G z j r] at hm
        have hin : ∀ r' : Fin k, z (liftInIdx k m r') = x r' := hz_in
        rw [hin] at hm
        rw [hm]
      rw [hfold_eq] at htel
      have hrow := congrFun hEq j
      dsimp only [evalLinear, f2Dot, foldLiftAvoid] at hrow
      have hjeq : (⟨j.val, by omega⟩ : Fin (m + m * k)) = outIdx := Fin.ext rfl
      rw [hjeq] at hrow
      rw [hrow] at htel
      generalize (List.finRange k).foldr
          (fun r acc => xor (y ⟨m + j.val * k + r.val, by
            have hj : j.val + 1 ≤ m := j.isLt
            have hmul : j.val * k + k ≤ m * k := by
              have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
            omega⟩) acc) false = sAcc at htel
      cases h1 : z (liftAuxIdx k m j ⟨k - 1, by omega⟩) <;> cases h2 : y outIdx <;> cases sAcc <;>
        simp [h1, h2] at htel ⊢
    · let off := outIdx.val - m
      let j : Fin m := ⟨off / k, by
        have h1 : off < m * k := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
      let r : Fin k := ⟨off % k, Nat.mod_lt _ hk⟩
      have hidx_eq : (⟨m + j.val * k + r.val, by
          have hj : j.val + 1 ≤ m := j.isLt
          have hmul : j.val * k + k ≤ m * k := by
            have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
          omega⟩ : Fin (m + m * k)) = outIdx := by
        apply Fin.ext
        have hdm := Nat.div_add_mod off k
        dsimp only [j, r, off] at hdm ⊢
        rw [Nat.mul_comm] at hdm
        omega
      rw [← hidx_eq]
      exact haux_match j r
  · intro hlin z hEq
    let x : F2Vec k := fun i => z (liftInIdx k m i)
    apply hlin x
    funext j
    dsimp only [evalLinear, f2Dot, foldLiftAvoid]
    have htel := foldr_prefix_telescope k hk
      (fun r => z (liftAuxIdx k m j r))
      (fun r => G j r && x r)
    have hout_j : y ⟨j.val, by omega⟩ = z (liftAuxIdx k m j ⟨k - 1, by omega⟩) := by
      have h1 := congrFun hEq ⟨j.val, by omega⟩
      dsimp only [NC0Circuit.eval, glwLinearLiftNC04] at h1
      simp only [j.isLt, ↓reduceDIte] at h1
      exact h1.symm
    have hfold_eq :
        (List.finRange k).foldr
          (fun r acc =>
            xor (if hr : r.val = 0 then xor (z (liftAuxIdx k m j r)) (G j r && x r)
                 else xor (xor (z (liftAuxIdx k m j r)) (z (liftAuxIdx k m j ⟨r.val - 1, by omega⟩)))
                   (G j r && x r)) acc)
          false =
        (List.finRange k).foldr
          (fun r acc =>
            xor (y ⟨m + j.val * k + r.val, by
              have hj : j.val + 1 ≤ m := j.isLt
              have hmul : j.val * k + k ≤ m * k := by
                have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
              omega⟩) acc)
          false := by
      congr 1; funext r acc
      have h1 := congrFun hEq ⟨m + j.val * k + r.val, by
        have hj : j.val + 1 ≤ m := j.isLt
        have hmul : j.val * k + k ≤ m * k := by
          have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
        omega⟩
      rw [glwLift_out_aux hk G z j r] at h1
      exact congrArg (fun b => xor b acc) h1
    rw [hfold_eq] at htel
    rw [hout_j]
    generalize (List.finRange k).foldr (fun r acc => xor (G j r && x r) acc) false = sDot at htel ⊢
    generalize (List.finRange k).foldr
        (fun r acc => xor (y ⟨m + j.val * k + r.val, by
          have hj : j.val + 1 ≤ m := j.isLt
          have hmul : j.val * k + k ≤ m * k := by
            have := Nat.mul_le_mul_right k hj; rwa [Nat.add_mul, Nat.one_mul] at this
          omega⟩) acc) false = sY at htel ⊢
    cases h1 : z (liftAuxIdx k m j ⟨k - 1, by omega⟩) <;> cases sDot <;> cases sY <;>
      simp [h1] at htel ⊢

/-- Non-degenerate `4`-local bilinear Boolean gate `quad4Gate(a₁, b₁, a₂, b₂) = (a₁ ∧ b₁) ⊕ (a₂ ∧ b₂)`. -/
def quad4Gate (b : Fin 4 → Bool) : Bool :=
  xor (b ⟨0, by decide⟩ && b ⟨1, by decide⟩) (b ⟨2, by decide⟩ && b ⟨3, by decide⟩)

/-- `quad4Gate` is strictly non-affine over `𝔽₂` (violates `f(0) ⊕ f(u) ⊕ f(v) ⊕ f(u ⊕ v) = 0`). -/
theorem quad4Gate_not_affine :
    ¬ ∃ (v : F2Vec 4) (c : Bool), ∀ b : F2Vec 4, quad4Gate b = xor (f2Dot v b) c := by
  rintro ⟨v, c, h⟩
  have h0 := h (f2Zero 4)
  have he0 := h (f2Unit 4 ⟨0, by decide⟩)
  have he1 := h (f2Unit 4 ⟨1, by decide⟩)
  have h01 := h (f2Add (f2Unit 4 ⟨0, by decide⟩) (f2Unit 4 ⟨1, by decide⟩))
  rw [f2Dot_zero_right] at h0
  rw [f2Dot_unit_right] at he0 he1
  rw [f2Dot_add_right, f2Dot_unit_right, f2Dot_unit_right] at h01
  have hv0 : quad4Gate (f2Zero 4) = false := by decide
  have hv1 : quad4Gate (f2Unit 4 ⟨0, by decide⟩) = false := by decide
  have hv2 : quad4Gate (f2Unit 4 ⟨1, by decide⟩) = false := by decide
  have hv3 : quad4Gate (f2Add (f2Unit 4 ⟨0, by decide⟩) (f2Unit 4 ⟨1, by decide⟩)) = true := by decide
  rw [hv0] at h0; rw [hv1] at he0; rw [hv2] at he1; rw [hv3] at h01
  have hv0' : v ⟨0, by decide⟩ = true ∨ v ⟨0, by decide⟩ = false := Bool.eq_false_or_eq_true _
  have hv1' : v ⟨1, by decide⟩ = true ∨ v ⟨1, by decide⟩ = false := Bool.eq_false_or_eq_true _
  cases c <;> rcases hv0' with h_v0 | h_v0 <;> rcases hv1' with h_v1 | h_v1
  all_goals
    rw [h_v0] at he0 h01
    rw [h_v1] at he1 h01
    simp at h0 he0 he1 h01

/-- Every coordinate `i : Fin 4` is essential in `quad4Gate` (so no `≤ 3`-local or `NC⁰_2` gate
can compute `quad4Gate`). -/
theorem quad4Gate_essential_all_4 (i : Fin 4) :
    ∃ b : F2Vec 4, quad4Gate b ≠ quad4Gate (f2Add b (f2Unit 4 i)) := by
  fin_cases i
  · exact ⟨f2Unit 4 ⟨1, by decide⟩, by decide⟩
  · exact ⟨f2Unit 4 ⟨0, by decide⟩, by decide⟩
  · exact ⟨f2Unit 4 ⟨3, by decide⟩, by decide⟩
  · exact ⟨f2Unit 4 ⟨2, by decide⟩, by decide⟩

/-- **GLW Non-Degenerate `NC⁰_4` Bilinear Rank-2 Matrix Generator (`glwRank2BilinearNC04 p q`):**
Maps `(u₁, v₁, u₂, v₂) ∈ 𝔽₂^{p + q + p + q}` to the `p × q` binary matrix `u₁ v₁ᵀ ⊕ u₂ v₂ᵀ`
using `quad4Gate` at every output entry `(r, c)`. -/
def glwRank2BilinearNC04 (p q : Nat) (hq : 1 ≤ q) : NC0Circuit 4 (2 * (p + q)) (p * q) where
  vars := fun idx t =>
    let r := idx.val / q
    let c := idx.val % q
    have hr : r < p := Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)
    have hc : c < q := Nat.mod_lt _ hq
    if t.val = 0 then ⟨r, by omega⟩
    else if t.val = 1 then ⟨p + c, by omega⟩
    else if t.val = 2 then ⟨p + q + r, by omega⟩
    else ⟨p + q + p + c, by omega⟩
  gate := fun _ b => quad4Gate b

/-- `glwRank2BilinearNC04 p q` strictly stretches whenever `5 ≤ p` and `5 ≤ q`. -/
theorem glwRank2BilinearNC04_stretches (p q : Nat) (hp : 5 ≤ p) (hq : 5 ≤ q) :
    2 * (p + q) < p * q := by
  have h1 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp
  have h2 : p * 5 ≤ p * q := Nat.mul_le_mul_left p hq
  omega

/-- A `p × q` binary matrix `M` has `𝔽₂`-rank `≤ 2` iff it is a sum of two outer products
`u₁ v₁ᵀ ⊕ u₂ v₂ᵀ`. -/
def HasF2RankLe2 {p q : Nat} (M : Fin p → Fin q → Bool) : Prop :=
  ∃ (u₁ u₂ : F2Vec p) (v₁ v₂ : F2Vec q),
    ∀ (r : Fin p) (c : Fin q), M r c = xor (u₁ r && v₁ c) (u₂ r && v₂ c)

/-- Unflatten a vector `y : F2Vec (p * q)` into a `p × q` binary matrix. -/
def unflattenMat {p q : Nat} (y : F2Vec (p * q)) (r : Fin p) (c : Fin q) : Bool :=
  y ⟨r.val * q + c.val, by
    have hr : r.val + 1 ≤ p := r.isLt
    have hmul : r.val * q + q ≤ p * q := by
      have := Nat.mul_le_mul_right q hr; rwa [Nat.add_mul, Nat.one_mul] at this
    omega⟩

/-- **Exact Matrix-Rigidity / Rank-3 Characterization (`glwRank2_avoid_iff_not_rank_le_2`):**
`y : F2Vec (p * q)` avoids the `NC⁰_4` generator `glwRank2BilinearNC04 p q` **if and only if**
`unflattenMat y` does NOT have `𝔽₂`-rank `≤ 2` (i.e., has `𝔽₂`-rank `≥ 3`). -/
theorem glwRank2_avoid_iff_not_rank_le_2 {p q : Nat} (hq : 1 ≤ q) (y : F2Vec (p * q)) :
    IsAvoidNC0 (glwRank2BilinearNC04 p q hq) y ↔ ¬ HasF2RankLe2 (unflattenMat y) := by
  constructor
  · intro hav ⟨u₁, u₂, v₁, v₂, hM⟩
    let x : F2Vec (2 * (p + q)) := fun i =>
      if h1 : i.val < p then u₁ ⟨i.val, h1⟩
      else if h2 : i.val < p + q then v₁ ⟨i.val - p, by omega⟩
      else if h3 : i.val < p + q + p then u₂ ⟨i.val - (p + q), by omega⟩
      else v₂ ⟨i.val - (p + q + p), by omega⟩
    apply hav x
    funext idx
    let r : Fin p := ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)⟩
    let c : Fin q := ⟨idx.val % q, Nat.mod_lt _ hq⟩
    have hidx : (⟨r.val * q + c.val, by
        have hr : r.val + 1 ≤ p := r.isLt
        have hmul : r.val * q + q ≤ p * q := by
          have := Nat.mul_le_mul_right q hr; rwa [Nat.add_mul, Nat.one_mul] at this
        omega⟩ : Fin (p * q)) = idx := by
      apply Fin.ext
      have hdm := Nat.div_add_mod idx.val q
      dsimp only [r, c] at hdm ⊢
      rw [Nat.mul_comm] at hdm
      exact hdm
    have hrc := hM r c
    dsimp only [unflattenMat] at hrc
    rw [hidx] at hrc
    rw [hrc]
    dsimp only [NC0Circuit.eval, glwRank2BilinearNC04, quad4Gate, x]
    have h0 : idx.val / q < p := Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)
    have hc_lt : idx.val % q < q := Nat.mod_lt _ hq
    have h1 : ¬(p + idx.val % q < p) := by omega
    have h2 : p + idx.val % q < p + q := by omega
    have h3 : ¬(p + q + idx.val / q < p) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right p q) (Nat.le_add_right _ _))
    have h4 : ¬(p + q + idx.val / q < p + q) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have h5 : p + q + idx.val / q < p + q + p := by omega
    have h6 : ¬(p + q + p + idx.val % q < p) := by omega
    have h7 : ¬(p + q + p + idx.val % q < p + q) := by omega
    have h8 : ¬(p + q + p + idx.val % q < p + q + p) := by omega
    simp only [↓reduceIte,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceDIte, Nat.add_sub_cancel_left]
    rfl
  · intro hnr x hEq
    apply hnr
    refine ⟨fun r => x ⟨r.val, by omega⟩,
            fun r => x ⟨p + q + r.val, by omega⟩,
            fun c => x ⟨p + c.val, by omega⟩,
            fun c => x ⟨p + q + p + c.val, by omega⟩, fun r c => ?_⟩
    dsimp only [unflattenMat]
    have h1 := congrFun hEq ⟨r.val * q + c.val, by
      have hr : r.val + 1 ≤ p := r.isLt
      have hmul : r.val * q + q ≤ p * q := by
        have := Nat.mul_le_mul_right q hr; rwa [Nat.add_mul, Nat.one_mul] at this
      omega⟩
    rw [← h1]
    dsimp only [NC0Circuit.eval, glwRank2BilinearNC04, quad4Gate]
    have hdiv : (r.val * q + c.val) / q = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (r.val * q + c.val) % q = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, ↓reduceIte]
    rfl

/-- Concrete `5 × 5` binary identity matrix (embedded rank-3/rank-5 witness). -/
def concreteId5Vec : F2Vec (5 * 5) :=
  fun idx => decide (idx.val / 5 = idx.val % 5)

/-- **Concrete Rank-3 Avoidance Witness (`concrete_id5_avoids_glwRank2`):**
The `5 × 5` identity matrix `concreteId5Vec` provably avoids `glwRank2BilinearNC04 5 5`
(its first `3 × 3` principal minor is `I₃`, which cannot be factored as `u₁ v₁ᵀ ⊕ u₂ v₂ᵀ` over `𝔽₂`). -/
theorem concrete_id5_avoids_glwRank2 :
    IsAvoidNC0 (glwRank2BilinearNC04 5 5 (by decide)) concreteId5Vec := by
  rw [glwRank2_avoid_iff_not_rank_le_2]
  rintro ⟨u₁, u₂, v₁, v₂, hM⟩
  have hrow : ∀ r c : Fin 3,
      decide (r.val = c.val) =
        xor (u₁ ⟨r.val, by omega⟩ && v₁ ⟨c.val, by omega⟩)
            (u₂ ⟨r.val, by omega⟩ && v₂ ⟨c.val, by omega⟩) := by
    intro r c
    have hm := hM ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
    have hlt : r.val * 5 + c.val < 5 * 5 := by omega
    have hdiv : (r.val * 5 + c.val) / 5 = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (r.val * 5 + c.val) % 5 = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simpa [unflattenMat, concreteId5Vec, hdiv, hmod] using hm
  -- A row with `(u₁ r, u₂ r) = (false, false)` is identically `false`, contradicting diagonal `true`.
  have hnz : ∀ r : Fin 3, ¬(u₁ ⟨r.val, by omega⟩ = false ∧ u₂ ⟨r.val, by omega⟩ = false) := by
    intro r ⟨h1, h2⟩
    have hrr := hrow r r
    simp [h1, h2] at hrr
  -- Two distinct rows cannot share the same `(u₁, u₂)` pair, else their `r₁`-entries would agree.
  have hdist : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
      ¬(u₁ ⟨r₁.val, by omega⟩ = u₁ ⟨r₂.val, by omega⟩ ∧
        u₂ ⟨r₁.val, by omega⟩ = u₂ ⟨r₂.val, by omega⟩) := by
    intro r₁ r₂ hne ⟨h1, h2⟩
    have ha := hrow r₁ r₁
    have hb := hrow r₂ r₁
    rw [h1, h2] at ha
    have heq : decide (r₁.val = r₁.val) = decide (r₂.val = r₁.val) := ha.trans hb.symm
    have hne' : r₂.val ≠ r₁.val := fun h => hne (Fin.ext h.symm)
    simp [hne'] at heq
  -- The 3 rows must occupy the 3 nonzero pairs `(T,F), (F,T), (T,T)` in `𝔽₂²`, whose XOR is `(F,F)`.
  have hxor0 : xor (u₁ ⟨0, by decide⟩) (xor (u₁ ⟨1, by decide⟩) (u₁ ⟨2, by decide⟩)) = false ∧
      xor (u₂ ⟨0, by decide⟩) (xor (u₂ ⟨1, by decide⟩) (u₂ ⟨2, by decide⟩)) = false := by
    have hz0 := hnz ⟨0, by decide⟩
    have hz1 := hnz ⟨1, by decide⟩
    have hz2 := hnz ⟨2, by decide⟩
    have hd01 := hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hd02 := hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hd12 := hdist ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    clear hM hrow hnz hdist
    cases h0a : u₁ ⟨0, by decide⟩ <;> cases h0b : u₂ ⟨0, by decide⟩ <;>
      cases h1a : u₁ ⟨1, by decide⟩ <;> cases h1b : u₂ ⟨1, by decide⟩ <;>
      cases h2a : u₁ ⟨2, by decide⟩ <;> cases h2b : u₂ ⟨2, by decide⟩ <;>
      simp_all
  -- Evaluating column 0 gives `true ⊕ false ⊕ false = false`, contradiction!
  have hc0 := hrow ⟨0, by decide⟩ ⟨0, by decide⟩
  have hc1 := hrow ⟨1, by decide⟩ ⟨0, by decide⟩
  have hc2 := hrow ⟨2, by decide⟩ ⟨0, by decide⟩
  simp only [decide_true, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, decide_false] at hc0 hc1 hc2
  have hsum : xor true (xor false false) =
      xor (xor (u₁ ⟨0, by decide⟩) (xor (u₁ ⟨1, by decide⟩) (u₁ ⟨2, by decide⟩)) && v₁ ⟨0, by decide⟩)
          (xor (u₂ ⟨0, by decide⟩) (xor (u₂ ⟨1, by decide⟩) (u₂ ⟨2, by decide⟩)) && v₂ ⟨0, by decide⟩) := by
    have hcomb := congrArg₂ xor hc0 (congrArg₂ xor hc1 hc2)
    refine hcomb.trans ?_
    generalize u₁ ⟨0, by decide⟩ = a0; generalize u₁ ⟨1, by decide⟩ = a1; generalize u₁ ⟨2, by decide⟩ = a2
    generalize u₂ ⟨0, by decide⟩ = b0; generalize u₂ ⟨1, by decide⟩ = b1; generalize u₂ ⟨2, by decide⟩ = b2
    generalize v₁ ⟨0, by decide⟩ = c0; generalize v₂ ⟨0, by decide⟩ = d0
    clear * -
    cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
      cases c0 <;> cases d0 <;> rfl
  rw [hxor0.1, hxor0.2] at hsum
  simp at hsum

/-- Concrete `NC⁰_2` stretching circuit (`2 → 3`) combining a skewed `AND` gate and two `XOR`/literal gates. -/
def concreteNC02Circuit : NC0Circuit 2 2 3 where
  vars := fun j t =>
    if j.val = 0 then (if t.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    else if j.val = 1 then (if t.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    else ⟨0, by decide⟩
  gate := fun j b =>
    if j.val = 0 then b ⟨0, by decide⟩ && b ⟨1, by decide⟩
    else if j.val = 1 then xor (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)
    else !b ⟨0, by decide⟩

/-- Executable `decide` witness verifying `solveNC02Avoid concreteNC02Circuit` avoids every `x ∈ 𝔽₂^2`. -/
theorem witness_nc02_solver_exec :
    (allF2Vecs 2).all (fun x => decide (concreteNC02Circuit.eval x ≠ solveNC02Avoid concreteNC02Circuit)) = true := by
  decide

/-- Executable `decide` witness verifying the Gilbert–Varshamov volume condition `Vol₂(4, 1) < 2 ^ 3`. -/
theorem witness_gv_ball_bound :
    hammingBallSize 4 1 = 5 ∧ hammingBallSize 4 1 < 2 ^ 3 := by
  decide

/-- **Flagship GLW (`ECCC TR22-102`) Synthesis (`glw_gv_to_nc04_avoid_synthesis`):**
Unites constructive Gilbert–Varshamov code existence and `GV-AVOID` totality, deterministic
polynomial-time `NC⁰_2-AVOID` collapse via `𝔽₂` RREF, stretch-preserving `GV -> NC⁰_4` lifting,
strict non-affinity and 4-essentiality of `quad4Gate`, rank-3 characterization of
`glwRank2BilinearNC04`, and `MultiOutputCircuit` compilation equivalence. -/
theorem glw_gv_to_nc04_avoid_synthesis :
    (∀ r n d : Nat, hammingBallSize n (d - 1) < 2 ^ r →
      ∃ H : Fin r → F2Vec n, MinDistAtLeast H d) ∧
    (∀ {n m : Nat} (C : NC0Circuit 2 n m), n < m → IsAvoidNC0 C (solveNC02Avoid C)) ∧
    (∀ {k m : Nat} (hk : 1 ≤ k) (G : Fin m → F2Vec k) (y : F2Vec (m + m * k)),
      IsAvoidNC0 (glwLinearLiftNC04 hk G) y ↔ ∀ x : F2Vec k, evalLinear G x ≠ foldLiftAvoid k m y) ∧
    ((¬ ∃ (v : F2Vec 4) (c : Bool), ∀ b : F2Vec 4, quad4Gate b = xor (f2Dot v b) c) ∧
      (∀ i : Fin 4, ∃ b : F2Vec 4, quad4Gate b ≠ quad4Gate (f2Add b (f2Unit 4 i))) ∧
      IsAvoidNC0 (glwRank2BilinearNC04 5 5 (by decide)) concreteId5Vec) ∧
    (∀ {k n m : Nat} (C : NC0Circuit k n m) (y : F2Vec m),
      IsAvoidSolution (nc0ToMultiOutputCircuit C) (vecToWord y) ↔ IsAvoidNC0 C y) :=
  ⟨gilbert_varshamov_parity_check_exists,
   fun C h => solveNC02Avoid_sound C h,
   fun hk G y => glw_lift_avoid_iff_linear_avoid hk G y,
   ⟨quad4Gate_not_affine, quad4Gate_essential_all_4, concrete_id5_avoids_glwRank2⟩,
   fun C y => nc0ToMultiOutputCircuit_avoid_iff C y⟩

end PNP.GLWGVToNC0AvoidCore
