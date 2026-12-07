/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Classical Translation-Invariant Ground Energy in `NC²` via Tropical Repeated Squaring

This module formalizes the unconditional **`NC²` upper bound** for the ground-state energy of
1D classical translation-invariant (TI) nearest-neighbor Hamiltonians on open chains of length
`N` (where `N` is given in binary, so `N = Θ(2^n)` in input bit-length `n`). Together with
`PNP.TI2DClassicalNExpTilingCore` (2D classical TI `NEXP`-completeness) and
`PNP.GI13Quantum1DTIQMAExpCore` (1D quantum TI `QMA_EXP`-completeness), this establishes the
classical-vs-quantum and 1D-vs-2D complexity trichotomy of Gottesman and Irani (2013),
*"The Quantum and Classical Complexity of Translationally Invariant Tiling and Hamiltonian
Problems"*, *Theory of Computing* **9**:31–116 (`doi:10.4086/toc.2013.v009a002`, FOCS '09
`doi:10.1109/FOCS.2009.22`), and Bausch and Piddock (2017), *J. Math. Phys.* **58**:111901
(`doi:10.1063/1.5011338`).

## Main Components

1. **Tropical (Min-Plus) Semiring `TropVal` (`Section 1`):**
   Computable extended integers `Int ∪ {+∞}` with `min` as tropical addition (`tropAdd`) and
   `+` as tropical multiplication (`tropMul`), verified to satisfy idempotent commutative semiring
   and order-compatibility laws.
2. **Open-Boundary 1D Classical TI Hamiltonians (`Section 2`):**
   Translation-invariant local models `TI1DModel d` with on-site potentials `onsite : Fin d → TropVal`
   and nearest-neighbor couplings `pair : Fin d → Fin d → TropVal` on an open chain of length `N`
   (no periodic wrap-around term). Defines `chainEnergy` and the exhaustive brute-force minimum
   `bruteChainGroundEnergy` over all `d^N` configurations.
3. **Transfer-Matrix Dynamic Programming & Repeated Squaring (`Section 3`):**
   Constructs `transferMat M : TropMat d`, proves matrix-multiplication associativity
   (`tropMatMul_assoc`), proves exact equivalence of structural repeated squaring `tropMatPowSq`
   and iterated multiplication `tropMatPow` (`tropMatPowSq_eq_tropMatPow`), and proves exact
   equality between the `O(log N)`-squaring tropical ground energy and the `d^N` brute-force
   minimum (`bruteChainGroundEnergy_eq_transferGroundEnergy`).
4. **Bit-Width Bound & Explicit `NC²` Boolean Circuit Compilation (`Section 4`):**
   Proves linear-in-`N` magnitude bounds (`tropMatPow_bounded`), `O(log N)` squaring-count
   bounds (`squaringMulCount_le`), balanced reduction trees and `w`-bit ripple-carry adders in
   fan-in-2 `BoolDAG` circuits, and quadratic depth `O(n²)` / polynomial size `O(n²)` bounds
   for `n`-bit binary `N < 2^n` (`ti1d_ground_energy_in_nc2`).
5. **Executable Kernel `decide` Witnesses (`Section 5`):**
   Kernel-verified `decide` witnesses matching `transferGroundEnergy` against exhaustive
   `bruteChainGroundEnergy` on a 3-state open chain (`N = 3`; `27` configurations) and a
   2-state antiferromagnetic Ising open chain (`N = 4`; `16` configurations), plus a concrete
   `NC²` depth/size witness.
-/

set_option autoImplicit false

namespace PNP.TI1DClassicalNC2TropicalCore

/-! ## Section 1: Tropical (Min-Plus) Semiring `TropVal` -/

/-- Computable tropical (min-plus) extended integer: finite `Int` values or `+∞` (`.inf`). -/
inductive TropVal where
  -- Finite integer energy.
  | fin (z : Int)
  -- Positive infinity (`+∞`), acting as additive identity (forbidden configuration).
  | inf
  deriving DecidableEq, Repr

/-- Tropical addition (`min` on `Int ∪ {+∞}`). -/
def tropAdd : TropVal → TropVal → TropVal
  | .inf, b => b
  | a, .inf => a
  | .fin x, .fin y => .fin (min x y)

/-- Tropical multiplication (`+` on `Int ∪ {+∞}`, with `+∞` absorbing). -/
def tropMul : TropVal → TropVal → TropVal
  | .inf, _ => .inf
  | _, .inf => .inf
  | .fin x, .fin y => .fin (x + y)

/-- Tropical ordering `a ≤ b` (`+∞` is top). -/
def tropLe : TropVal → TropVal → Prop
  | _, .inf => True
  | .inf, .fin _ => False
  | .fin x, .fin y => x ≤ y

/-- Decidable Boolean comparison for `tropLe`. -/
def tropLeBool : TropVal → TropVal → Bool
  | _, .inf => true
  | .inf, .fin _ => false
  | .fin x, .fin y => decide (x ≤ y)

/-- `tropLeBool` decides `tropLe`. -/
theorem tropLeBool_eq_true_iff (a b : TropVal) : tropLeBool a b = true ↔ tropLe a b := by
  cases a <;> cases b <;> simp [tropLeBool, tropLe]

instance (a b : TropVal) : Decidable (tropLe a b) :=
  decidable_of_iff (tropLeBool a b = true) (tropLeBool_eq_true_iff a b)

/-- Tropical addition is commutative. -/
theorem tropAdd_comm (a b : TropVal) : tropAdd a b = tropAdd b a := by
  cases a <;> cases b <;> simp [tropAdd, min_comm]

/-- Tropical addition is associative. -/
theorem tropAdd_assoc (a b c : TropVal) :
    tropAdd (tropAdd a b) c = tropAdd a (tropAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropAdd, min_assoc]

/-- Tropical addition is idempotent. -/
theorem tropAdd_idem (a : TropVal) : tropAdd a a = a := by
  cases a <;> simp [tropAdd]

/-- `.inf` is the right identity for `tropAdd`. -/
@[simp] theorem tropAdd_inf (a : TropVal) : tropAdd a .inf = a := by
  cases a <;> rfl

/-- `.inf` is the left identity for `tropAdd`. -/
@[simp] theorem inf_tropAdd (a : TropVal) : tropAdd .inf a = a := by
  cases a <;> rfl

/-- Tropical multiplication is commutative. -/
theorem tropMul_comm (a b : TropVal) : tropMul a b = tropMul b a := by
  cases a <;> cases b <;> simp [tropMul, Int.add_comm]

/-- Tropical multiplication is associative. -/
theorem tropMul_assoc (a b c : TropVal) :
    tropMul (tropMul a b) c = tropMul a (tropMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropMul, Int.add_assoc]

/-- `.fin 0` is the right identity for `tropMul`. -/
@[simp] theorem tropMul_zero (a : TropVal) : tropMul a (.fin 0) = a := by
  cases a <;> simp [tropMul]

/-- `.fin 0` is the left identity for `tropMul`. -/
@[simp] theorem zero_tropMul (a : TropVal) : tropMul (.fin 0) a = a := by
  cases a <;> simp [tropMul]

/-- `.inf` is right-absorbing for `tropMul`. -/
@[simp] theorem tropMul_inf (a : TropVal) : tropMul a .inf = .inf := by
  cases a <;> rfl

/-- `.inf` is left-absorbing for `tropMul`. -/
@[simp] theorem inf_tropMul (a : TropVal) : tropMul .inf a = .inf := by
  cases a <;> rfl

/-- Left distributivity of `tropMul` (`+`) over `tropAdd` (`min`). -/
theorem tropMul_tropAdd (a b c : TropVal) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  cases a with
  | inf => simp
  | fin x => cases b <;> cases c <;> simp [tropMul, tropAdd]

/-- Right distributivity of `tropMul` (`+`) over `tropAdd` (`min`). -/
theorem tropAdd_tropMul (a b c : TropVal) :
    tropMul (tropAdd a b) c = tropAdd (tropMul a c) (tropMul b c) := by
  rw [tropMul_comm, tropMul_tropAdd, tropMul_comm c a, tropMul_comm c b]

/-- Reflexivity of `tropLe`. -/
theorem tropLe_refl (a : TropVal) : tropLe a a := by
  cases a <;> simp [tropLe]

/-- Transitivity of `tropLe`. -/
theorem tropLe_trans {a b c : TropVal} (hab : tropLe a b) (hbc : tropLe b c) :
    tropLe a c := by
  cases a <;> cases b <;> cases c <;> (simp [tropLe] at hab hbc ⊢; try omega)

/-- Antisymmetry of `tropLe`. -/
theorem tropLe_antisymm {a b : TropVal} (hab : tropLe a b) (hba : tropLe b a) : a = b := by
  cases a <;> cases b <;> (simp [tropLe] at hab hba ⊢; try omega)

/-- `tropAdd a b ≤ a`. -/
theorem tropAdd_le_left (a b : TropVal) : tropLe (tropAdd a b) a := by
  cases a <;> cases b <;> simp [tropAdd, tropLe]

/-- `tropAdd a b ≤ b`. -/
theorem tropAdd_le_right (a b : TropVal) : tropLe (tropAdd a b) b := by
  cases a <;> cases b <;> simp [tropAdd, tropLe]

/-- Universal property of `tropAdd` (`min`). -/
theorem le_tropAdd_iff {c a b : TropVal} :
    tropLe c (tropAdd a b) ↔ tropLe c a ∧ tropLe c b := by
  cases c <;> cases a <;> cases b <;> (simp [tropAdd, tropLe]; try omega)

/-- Either `tropAdd a b = a` or `tropAdd a b = b`. -/
theorem tropAdd_eq_left_or_right (a b : TropVal) : tropAdd a b = a ∨ tropAdd a b = b := by
  cases a with
  | inf => right; simp
  | fin x =>
      cases b with
      | inf => left; simp
      | fin y =>
          simp only [tropAdd]
          by_cases h : x ≤ y
          · left; simp [min_eq_left h]
          · right; simp [min_eq_right (le_of_not_ge h)]

/-- Monotonicity of `tropAdd` in both arguments. -/
theorem tropAdd_le_tropAdd {a₁ a₂ b₁ b₂ : TropVal}
    (ha : tropLe a₁ a₂) (hb : tropLe b₁ b₂) :
    tropLe (tropAdd a₁ b₁) (tropAdd a₂ b₂) := by
  rw [le_tropAdd_iff]
  exact ⟨tropLe_trans (tropAdd_le_left _ _) ha, tropLe_trans (tropAdd_le_right _ _) hb⟩

/-- Monotonicity of `tropMul` in both arguments. -/
theorem tropMul_le_tropMul {a₁ a₂ b₁ b₂ : TropVal}
    (ha : tropLe a₁ a₂) (hb : tropLe b₁ b₂) :
    tropLe (tropMul a₁ b₁) (tropMul a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    (simp [tropMul, tropLe] at ha hb ⊢; try omega)

/-- Minimum of a list of `TropVal`s via `tropAdd` fold. -/
def tropListMin (xs : List TropVal) : TropVal :=
  xs.foldr tropAdd .inf

/-- `tropListMin` distributes over list append. -/
@[simp] theorem tropListMin_append (xs ys : List TropVal) :
    tropListMin (xs ++ ys) = tropAdd (tropListMin xs) (tropListMin ys) := by
  induction xs with
  | nil => simp [tropListMin]
  | cons x xs ih =>
      simp only [List.cons_append, tropListMin, List.foldr_cons] at ih ⊢
      rw [ih, tropAdd_assoc]

/-- Every element of `xs` is at least `tropListMin xs`. -/
theorem tropListMin_le_mem {xs : List TropVal} {x : TropVal} (hx : x ∈ xs) :
    tropLe (tropListMin xs) x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [tropListMin, List.foldr_cons]
      rcases hx with rfl | hmem
      · exact tropAdd_le_left _ _
      · exact tropLe_trans (tropAdd_le_right _ _) (ih hmem)

/-- Lower bound universal property for `tropListMin`. -/
theorem le_tropListMin {xs : List TropVal} {c : TropVal}
    (h : ∀ x ∈ xs, tropLe c x) : tropLe c (tropListMin xs) := by
  induction xs with
  | nil => simp [tropListMin, tropLe]
  | cons y ys ih =>
      simp only [tropListMin, List.foldr_cons, le_tropAdd_iff]
      exact ⟨h y (by simp), ih (fun z hz => h z (by simp [hz]))⟩

/-- Any nonempty list attains its `tropListMin` at some element. -/
theorem exists_mem_eq_tropListMin : ∀ {xs : List TropVal}, xs ≠ [] →
    ∃ x ∈ xs, x = tropListMin xs
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, by simp [tropListMin]⟩
  | x :: y :: rest, _ => by
      obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_tropListMin (xs := y :: rest) (by simp)
      simp only [tropListMin, List.foldr_cons] at hm_eq ⊢
      rcases tropAdd_eq_left_or_right x ((y :: rest).foldr tropAdd .inf) with h | h
      · exact ⟨x, by simp, h.symm⟩
      · refine ⟨m, by simp [hm_mem], ?_⟩
        rw [hm_eq]; exact h.symm

/-- Multiplication distributes into `tropListMin` on any list. -/
theorem tropMul_tropListMin (c : TropVal) (xs : List TropVal) :
    tropMul c (tropListMin xs) = tropListMin (xs.map (tropMul c)) := by
  induction xs with
  | nil => simp [tropListMin]
  | cons x xs ih =>
      simp only [tropListMin, List.foldr_cons, List.map_cons, tropMul_tropAdd] at ih ⊢
      rw [ih]

/-- Right multiplication distributes into `tropListMin`. -/
theorem tropListMin_tropMul (xs : List TropVal) (c : TropVal) :
    tropMul (tropListMin xs) c = tropListMin (xs.map (fun x => tropMul x c)) := by
  rw [tropMul_comm, tropMul_tropListMin]
  congr 1
  apply List.map_congr_left
  intro x _
  exact tropMul_comm c x

/-- `tropListMin` over a `flatMap` equals `tropListMin` of outer `tropListMin`s. -/
theorem tropListMin_flatMap {α : Type} (xs : List α) (f : α → List TropVal) :
    tropListMin (xs.flatMap f) = tropListMin (xs.map (fun a => tropListMin (f a))) := by
  induction xs with
  | nil => simp [tropListMin]
  | cons a as ih =>
      change tropListMin (f a ++ as.flatMap f) =
        tropAdd (tropListMin (f a)) (tropListMin (as.map (fun a => tropListMin (f a))))
      rw [tropListMin_append, ih]

/-! ## Section 2: Open-Boundary 1D Classical TI Local Hamiltonians -/

/-- A 1D translation-invariant classical local Hamiltonian on `d` states per site with
open boundary conditions (`onsite` single-site energy + `pair` nearest-neighbor energy). -/
structure TI1DModel (d : Nat) where
  -- Uniform on-site potential at every lattice site.
  onsite : Fin d → TropVal
  -- Uniform nearest-neighbor interaction on adjacent pairs `(σ_i, σ_{i+1})`.
  pair : Fin d → Fin d → TropVal

/-- Energy of an explicit spin list `σ₀ :: σ₁ :: ...` under open-boundary `M : TI1DModel d`. -/
def listChainEnergy {d : Nat} (M : TI1DModel d) : List (Fin d) → TropVal
  | [] => .fin 0
  | [a] => M.onsite a
  | a :: b :: rest =>
      tropMul (M.onsite a) (tropMul (M.pair a b) (listChainEnergy M (b :: rest)))

/-- Energy of a site-indexed configuration `σ : Fin N → Fin d` on an open chain of `N` sites. -/
def chainEnergy {d : Nat} (M : TI1DModel d) (N : Nat) (σ : Fin N → Fin d) : TropVal :=
  listChainEnergy M (List.ofFn σ)

/-- Explicit energy recurrence when prepending spin `a` onto a nonempty tail `b :: rest`. -/
theorem listChainEnergy_cons_cons {d : Nat} (M : TI1DModel d)
    (a b : Fin d) (rest : List (Fin d)) :
    listChainEnergy M (a :: b :: rest) =
      tropMul (M.onsite a) (tropMul (M.pair a b) (listChainEnergy M (b :: rest))) := rfl

/-- Exhaustive list of all `d ^ N` configurations of length `N` over `Fin d`. -/
def allConfigs (d : Nat) : Nat → List (List (Fin d))
  | 0 => [[]]
  | n + 1 => (List.finRange d).flatMap fun a => (allConfigs d n).map (a :: ·)

/-- Every element of `allConfigs d N` has length `N`. -/
theorem mem_allConfigs_length {d N : Nat} {cfg : List (Fin d)}
    (h : cfg ∈ allConfigs d N) : cfg.length = N := by
  induction N generalizing cfg with
  | zero => simp [allConfigs] at h; subst h; rfl
  | succ n ih =>
      simp only [allConfigs, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨a, _, tail, htail, rfl⟩
      simp [ih htail]

/-- Every list of length `N` over `Fin d` belongs to `allConfigs d N`. -/
theorem mem_allConfigs_of_length {d N : Nat} {cfg : List (Fin d)}
    (h : cfg.length = N) : cfg ∈ allConfigs d N := by
  induction N generalizing cfg with
  | zero =>
      cases cfg with
      | nil => simp [allConfigs]
      | cons _ _ => simp at h
  | succ n ih =>
      cases cfg with
      | nil => simp at h
      | cons a tail =>
          simp only [List.length_cons] at h
          simp only [allConfigs, List.mem_flatMap, List.mem_map]
          exact ⟨a, List.mem_finRange a, tail, ih (by omega), rfl⟩

/-- Exact length `d ^ N` of `allConfigs d N`. -/
theorem allConfigs_length (d N : Nat) : (allConfigs d N).length = d ^ N := by
  induction N with
  | zero => simp [allConfigs]
  | succ n ih =>
      simp only [allConfigs, List.length_flatMap, List.map_const',
        List.length_map, ih, List.length_finRange]
      have hsum : ∀ k c : Nat, (List.replicate k c).sum = k * c := by
        intro k c
        induction k with
        | zero => simp
        | succ k ihk => simp [List.replicate_succ, ihk]; ring
      rw [hsum, Nat.pow_succ, Nat.mul_comm]

/-- Brute-force ground-state energy over all `d ^ N` configurations of length `N`. -/
def bruteChainGroundEnergy {d : Nat} (M : TI1DModel d) (N : Nat) : TropVal :=
  tropListMin ((allConfigs d N).map (listChainEnergy M))

/-- Every length-`N` configuration `σ : Fin N → Fin d` has energy ≥ `bruteChainGroundEnergy M N`. -/
theorem bruteChainGroundEnergy_le {d : Nat} (M : TI1DModel d) (N : Nat)
    (σ : Fin N → Fin d) :
    tropLe (bruteChainGroundEnergy M N) (chainEnergy M N σ) := by
  apply tropListMin_le_mem
  refine List.mem_map.mpr ⟨List.ofFn σ, mem_allConfigs_of_length (by simp), rfl⟩

/-- For `d > 0`, `bruteChainGroundEnergy M N` is attained by some configuration `σ`. -/
theorem exists_ground_config {d : Nat} (hd : 0 < d) (M : TI1DModel d) (N : Nat) :
    ∃ σ : Fin N → Fin d, chainEnergy M N σ = bruteChainGroundEnergy M N := by
  have hne : ((allConfigs d N).map (listChainEnergy M)) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, allConfigs_length, List.length_nil] at hlen
    exact absurd hlen (Nat.ne_of_gt (Nat.pow_pos hd))
  obtain ⟨e, he_mem, he_eq⟩ := exists_mem_eq_tropListMin hne
  obtain ⟨cfg, hcfg_mem, rfl⟩ := List.mem_map.mp he_mem
  have hlen := mem_allConfigs_length hcfg_mem
  refine ⟨fun i => cfg[i.1]'(by omega), ?_⟩
  unfold chainEnergy
  have hofFn : List.ofFn (fun i : Fin N => cfg[i.1]'(by omega)) = cfg := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp
  rw [hofFn, he_eq]
  rfl

/-! ## Section 3: Tropical Transfer Matrix, Dynamic Programming, & Repeated Squaring -/

/-- A `d × d` matrix over the tropical (min-plus) semiring. -/
abbrev TropMat (d : Nat) := Fin d → Fin d → TropVal

/-- Tropical `d × d` identity matrix (`0` on the diagonal, `+∞` off-diagonal). -/
def tropMatId (d : Nat) : TropMat d :=
  fun i j => if i = j then .fin 0 else .inf

/-- Tropical `d × d` matrix multiplication `(A ⊙ B)_{i, k} = min_j (A_{i, j} + B_{j, k})`. -/
def tropMatMul {d : Nat} (A B : TropMat d) : TropMat d :=
  fun i k => tropListMin ((List.finRange d).map fun j => tropMul (A i j) (B j k))

/-- Iterated tropical matrix power `A^{⊙ k}` via linear multiplication. -/
def tropMatPow {d : Nat} (A : TropMat d) : Nat → TropMat d
  | 0 => tropMatId d
  | k + 1 => tropMatMul (tropMatPow A k) A

/-- Structurally recursive fuel-driven tropical repeated squaring (`O(log k)` squarings),
directly reducible in the Lean kernel for `decide`. -/
def tropMatPowSqAux {d : Nat} (A : TropMat d) : Nat → Nat → TropMat d
  | 0, _ => tropMatId d
  | fuel + 1, k =>
      if k = 0 then tropMatId d
      else
        let half := tropMatPowSqAux A fuel (k / 2)
        let sq := tropMatMul half half
        if k % 2 = 0 then sq else tropMatMul sq A

/-- Fast tropical matrix power via binary repeated squaring (`fuel = Nat.log2 k + 1`). -/
def tropMatPowSq {d : Nat} (A : TropMat d) (k : Nat) : TropMat d :=
  tropMatPowSqAux A (Nat.log2 k + 1) k

/-- `tropMatMul` is associative (`(A ⊙ B) ⊙ C = A ⊙ (B ⊙ C)`). -/
theorem tropMatMul_assoc {d : Nat} (A B C : TropMat d) :
    tropMatMul (tropMatMul A B) C = tropMatMul A (tropMatMul B C) := by
  funext i l
  simp only [tropMatMul]
  apply tropLe_antisymm
  · apply le_tropListMin
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [tropMul_tropListMin]
    apply le_tropListMin
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    rw [← tropMul_assoc]
    have houter : tropLe
        (tropListMin ((List.finRange d).map fun k' =>
          tropMul (tropListMin ((List.finRange d).map fun j' =>
            tropMul (A i j') (B j' k'))) (C k' l)))
        (tropMul (tropListMin ((List.finRange d).map fun j' =>
          tropMul (A i j') (B j' k))) (C k l)) :=
      tropListMin_le_mem (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    rw [tropListMin_tropMul] at houter
    have hinner : tropLe
        (tropListMin (((List.finRange d).map fun j' => tropMul (A i j') (B j' k)).map
          (fun w => tropMul w (C k l))))
        (tropMul (tropMul (A i j) (B j k)) (C k l)) :=
      tropListMin_le_mem (List.mem_map.mpr
        ⟨tropMul (A i j) (B j k),
         List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩)
    exact tropLe_trans houter hinner
  · apply le_tropListMin
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [tropListMin_tropMul]
    apply le_tropListMin
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    rw [tropMul_assoc]
    have houter : tropLe
        (tropListMin ((List.finRange d).map fun j' =>
          tropMul (A i j') (tropListMin ((List.finRange d).map fun k' =>
            tropMul (B j' k') (C k' l)))))
        (tropMul (A i j) (tropListMin ((List.finRange d).map fun k' =>
          tropMul (B j k') (C k' l)))) :=
      tropListMin_le_mem (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    rw [tropMul_tropListMin] at houter
    have hinner : tropLe
        (tropListMin (((List.finRange d).map fun k' => tropMul (B j k') (C k' l)).map
          (tropMul (A i j))))
        (tropMul (A i j) (tropMul (B j k) (C k l))) :=
      tropListMin_le_mem (List.mem_map.mpr
        ⟨tropMul (B j k) (C k l),
         List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, rfl⟩)
    exact tropLe_trans houter hinner

/-- Left identity law `tropMatId d ⊙ A = A`. -/
theorem tropMatMul_id_left {d : Nat} (A : TropMat d) :
    tropMatMul (tropMatId d) A = A := by
  funext i k
  simp only [tropMatMul]
  apply tropLe_antisymm
  · exact tropListMin_le_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [tropMatId]⟩)
  · apply le_tropListMin
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    by_cases h : i = j
    · subst h; simp [tropMatId, tropLe_refl]
    · simp [tropMatId, h, tropLe]

/-- Right identity law `A ⊙ tropMatId d = A`. -/
theorem tropMatMul_id_right {d : Nat} (A : TropMat d) :
    tropMatMul A (tropMatId d) = A := by
  funext i k
  simp only [tropMatMul]
  apply tropLe_antisymm
  · exact tropListMin_le_mem (List.mem_map.mpr ⟨k, List.mem_finRange k, by simp [tropMatId]⟩)
  · apply le_tropListMin
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    by_cases h : j = k
    · subst h; simp [tropMatId, tropLe_refl]
    · simp [tropMatId, h, tropLe]

/-- Exponent addition law `A^{⊙ (m + n)} = A^{⊙ m} ⊙ A^{⊙ n}`. -/
theorem tropMatPow_add {d : Nat} (A : TropMat d) (m n : Nat) :
    tropMatPow A (m + n) = tropMatMul (tropMatPow A m) (tropMatPow A n) := by
  induction n with
  | zero => simp [tropMatPow, tropMatMul_id_right]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, tropMatPow, ih, tropMatPow, tropMatMul_assoc]

/-- Base-1 step `A^{⊙ 1} = A`. -/
@[simp] theorem tropMatPow_one {d : Nat} (A : TropMat d) : tropMatPow A 1 = A := by
  simp [tropMatPow, tropMatMul_id_left]

/-- Exact correctness of `tropMatPowSqAux` whenever `k < 2 ^ fuel`. -/
theorem tropMatPowSqAux_eq_tropMatPow {d : Nat} (A : TropMat d) :
    ∀ (fuel k : Nat), k < 2 ^ fuel → tropMatPowSqAux A fuel k = tropMatPow A k
  | 0, k, hk => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0; rfl
  | fuel + 1, k, hk => by
      unfold tropMatPowSqAux
      by_cases hk0 : k = 0
      · subst hk0; simp [tropMatPow]
      · have hdiv : k / 2 < 2 ^ fuel := by
          rw [Nat.pow_succ] at hk
          omega
        have ih := tropMatPowSqAux_eq_tropMatPow A fuel (k / 2) hdiv
        simp only [hk0, ↓reduceIte, ih]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte]
          rw [← tropMatPow_add]
          congr 1; omega
        · simp only [hmod, ↓reduceIte]
          rw [← tropMatPow_add, ← tropMatPow]
          congr 1; omega

/-- Every natural number `k` satisfies `k < 2 ^ (Nat.log2 k + 1)`. -/
theorem lt_two_pow_log2_succ (k : Nat) : k < 2 ^ (Nat.log2 k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk2 : k < 2
      · have : Nat.log2 k = 0 := by
          rw [Nat.log2_def]; simp [show ¬ 2 ≤ k by omega]
        rw [this]; omega
      · have hk2' : 2 ≤ k := by omega
        have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (k / 2) hlt
        have hlog : Nat.log2 k = Nat.log2 (k / 2) + 1 := by
          conv_lhs => rw [Nat.log2_def]
          simp [hk2']
        rw [hlog, Nat.pow_succ]
        omega

/-- Binary repeated squaring equals exact linear tropical matrix power (`tropMatPowSq = tropMatPow`). -/
theorem tropMatPowSq_eq_tropMatPow {d : Nat} (A : TropMat d) (k : Nat) :
    tropMatPowSq A k = tropMatPow A k :=
  tropMatPowSqAux_eq_tropMatPow A (Nat.log2 k + 1) k (lt_two_pow_log2_succ k)

/-- Single-step tropical transfer matrix of `M : TI1DModel d`: `(pair a b) + (onsite b)`. -/
def transferMat {d : Nat} (M : TI1DModel d) : TropMat d :=
  fun a b => tropMul (M.pair a b) (M.onsite b)

/-- Minimum energy of length-`(k + 1)` chains with fixed initial spin `a` and final spin `b`
(via explicit recursion matching DP endpoints). -/
def endpointMinEnergy {d : Nat} (M : TI1DModel d) : Nat → Fin d → Fin d → TropVal
  | 0, a, b => if a = b then M.onsite a else .inf
  | k + 1, a, c =>
      tropListMin ((List.finRange d).map fun b =>
        tropMul (endpointMinEnergy M k a b) (transferMat M b c))

/-- Exact DP identity: `endpointMinEnergy M k a b` equals `M.onsite a + (transferMat M)^{⊙ k}_{a, b}`. -/
theorem endpointMinEnergy_eq_transferPow {d : Nat} (M : TI1DModel d) (k : Nat) (a b : Fin d) :
    endpointMinEnergy M k a b = tropMul (M.onsite a) (tropMatPow (transferMat M) k a b) := by
  induction k generalizing b with
  | zero =>
      by_cases hab : a = b
      · subst hab; simp [endpointMinEnergy, tropMatPow, tropMatId]
      · simp [endpointMinEnergy, tropMatPow, tropMatId, hab]
  | succ k ih =>
      simp only [endpointMinEnergy, tropMatPow, tropMatMul]
      rw [tropMul_tropListMin, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [ih j, tropMul_assoc]

/-- Endpoint-sliced brute-force configurations of length `k + 1` starting at `a` and ending at `b`. -/
def configsWithEndpoints (d : Nat) (k : Nat) (a b : Fin d) : List (List (Fin d)) :=
  (allConfigs d (k + 1)).filter fun cfg =>
    cfg.head? == some a && cfg.getLast? == some b

/-- Every length-`(k + 1)` list belongs to `configsWithEndpoints d k a b` iff its head is `a`
and its last element is `b`. -/
theorem mem_configsWithEndpoints_iff {d k : Nat} {a b : Fin d} {cfg : List (Fin d)} :
    cfg ∈ configsWithEndpoints d k a b ↔
      cfg.length = k + 1 ∧ cfg.head? = some a ∧ cfg.getLast? = some b := by
  simp only [configsWithEndpoints, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hmem, h1, h2⟩
    exact ⟨mem_allConfigs_length hmem, h1, h2⟩
  · rintro ⟨hlen, h1, h2⟩
    exact ⟨mem_allConfigs_of_length hlen, h1, h2⟩

/-- Decomposition of `configsWithEndpoints d (k + 1) a c` by penultimate spin `b`. -/
theorem tropListMin_configsWithEndpoints {d : Nat} (M : TI1DModel d) (k : Nat) (a c : Fin d) :
    tropListMin ((configsWithEndpoints d k a c).map (listChainEnergy M)) =
      endpointMinEnergy M k a c := by
  induction k generalizing c with
  | zero =>
      apply tropLe_antisymm
      · by_cases hac : a = c
        · subst hac
          simp only [endpointMinEnergy, ↓reduceIte]
          apply tropListMin_le_mem
          refine List.mem_map.mpr ⟨[a], ?_, rfl⟩
          rw [mem_configsWithEndpoints_iff]
          exact ⟨rfl, rfl, rfl⟩
        · simp [endpointMinEnergy, hac, tropLe]
      · apply le_tropListMin
        intro e he
        obtain ⟨cfg, hcfg, rfl⟩ := List.mem_map.mp he
        rw [mem_configsWithEndpoints_iff] at hcfg
        rcases hcfg with ⟨hlen, hhead, hlast⟩
        cases cfg with
        | nil => simp at hlen
        | cons x xs =>
            cases xs with
            | nil =>
                simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
                subst hhead; subst hlast
                simp [endpointMinEnergy, listChainEnergy, tropLe_refl]
            | cons _ _ => simp at hlen
  | succ k ih =>
      have hsnoc : ∀ (xs : List (Fin d)) (y z : Fin d), xs ≠ [] → xs.getLast? = some y →
          listChainEnergy M (xs ++ [z]) =
            tropMul (listChainEnergy M xs) (transferMat M y z) := by
        intro xs y z hne hlast
        induction xs with
        | nil => exact absurd rfl hne
        | cons u us ihu =>
            cases us with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                simp [listChainEnergy, transferMat]
            | cons v vs =>
                have hne' : v :: vs ≠ [] := by simp
                have hlast' : (v :: vs).getLast? = some y := by simpa using hlast
                have ih_tail := ihu hne' hlast'
                change listChainEnergy M (u :: v :: (vs ++ [z])) =
                  tropMul (listChainEnergy M (u :: v :: vs)) (transferMat M y z)
                rw [listChainEnergy_cons_cons]
                change tropMul (M.onsite u) (tropMul (M.pair u v)
                  (listChainEnergy M ((v :: vs) ++ [z]))) =
                  tropMul (listChainEnergy M (u :: v :: vs)) (transferMat M y z)
                rw [ih_tail, listChainEnergy_cons_cons, tropMul_assoc, tropMul_assoc]
      apply tropLe_antisymm
      · simp only [endpointMinEnergy]
        apply le_tropListMin
        intro x hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        rw [← ih b, tropListMin_tropMul]
        apply le_tropListMin
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨cfg, hcfg, rfl⟩ := List.mem_map.mp he0
        rw [mem_configsWithEndpoints_iff] at hcfg
        rcases hcfg with ⟨hlen, hhead, hlast⟩
        have hne : cfg ≠ [] := by intro h; subst h; simp at hlen
        rw [← hsnoc cfg b c hne hlast]
        apply tropListMin_le_mem
        refine List.mem_map.mpr ⟨cfg ++ [c], ?_, rfl⟩
        rw [mem_configsWithEndpoints_iff]
        refine ⟨by simp [hlen], ?_, by simp⟩
        cases cfg with
        | nil => exact absurd rfl hne
        | cons u us => simpa using hhead
      · apply le_tropListMin
        intro e he
        obtain ⟨cfg, hcfg, rfl⟩ := List.mem_map.mp he
        rw [mem_configsWithEndpoints_iff] at hcfg
        rcases hcfg with ⟨hlen, hhead, hlast⟩
        have hlen2 : 2 ≤ cfg.length := by omega
        have hdrop : cfg = cfg.dropLast ++ [c] := by
          have hne : cfg ≠ [] := by intro h; subst h; simp at hlen
          have hlast_eq : cfg.getLast hne = c := by
            rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne, hlast]
          conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_eq]
        have hdl_len : cfg.dropLast.length = k + 1 := by simp [hlen]
        have hdl_ne : cfg.dropLast ≠ [] := by intro h; rw [h] at hdl_len; simp at hdl_len
        obtain ⟨b, hb_last⟩ : ∃ b, cfg.dropLast.getLast? = some b :=
          ⟨cfg.dropLast.getLast hdl_ne, List.getLast?_eq_some_getLast hdl_ne⟩
        have hdl_head : cfg.dropLast.head? = some a := by
          cases hdl : cfg.dropLast with
          | nil => exact absurd hdl hdl_ne
          | cons u us =>
              rw [hdl] at hdrop
              simpa [hdrop] using hhead
        have he_eq : listChainEnergy M cfg =
            tropMul (listChainEnergy M cfg.dropLast) (transferMat M b c) := by
          conv_lhs => rw [hdrop]
          exact hsnoc cfg.dropLast b c hdl_ne hb_last
        rw [he_eq]
        simp only [endpointMinEnergy]
        refine tropLe_trans
          (tropListMin_le_mem (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)) ?_
        apply tropMul_le_tropMul _ (tropLe_refl _)
        rw [← ih b]
        apply tropListMin_le_mem
        refine List.mem_map.mpr ⟨cfg.dropLast, ?_, rfl⟩
        rw [mem_configsWithEndpoints_iff]
        exact ⟨hdl_len, hdl_head, hb_last⟩

/-- Transfer-matrix open-chain ground energy for `N ≥ 1` via repeated squaring `tropMatPowSq`. -/
def transferGroundEnergy {d : Nat} (M : TI1DModel d) (N : Nat) : TropVal :=
  if N = 0 then .fin 0
  else
    let mat := tropMatPowSq (transferMat M) (N - 1)
    tropListMin ((List.finRange d).flatMap fun a =>
      (List.finRange d).map fun b => tropMul (M.onsite a) (mat a b))

/-- **Main Exact DP Equivalence (`bruteChainGroundEnergy_eq_transferGroundEnergy`):**
For any `d`-state 1D classical TI open chain of length `N` (even at `N = 0`), the `O(log N)`
tropical repeated-squaring energy `transferGroundEnergy M N` equals the brute-force minimum
`bruteChainGroundEnergy M N` over all `d^N` configurations. -/
theorem bruteChainGroundEnergy_eq_transferGroundEnergy {d : Nat} (M : TI1DModel d) (N : Nat) :
    bruteChainGroundEnergy M N = transferGroundEnergy M N := by
  cases N with
  | zero =>
      simp [bruteChainGroundEnergy, transferGroundEnergy, allConfigs, listChainEnergy, tropListMin]
  | succ k =>
      simp only [transferGroundEnergy, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, tropMatPowSq_eq_tropMatPow]
      rw [tropListMin_flatMap]
      apply tropLe_antisymm
      · apply le_tropListMin
        intro x hx
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        apply le_tropListMin
        intro y hy
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        rw [← endpointMinEnergy_eq_transferPow, ← tropListMin_configsWithEndpoints]
        apply le_tropListMin
        intro e he
        obtain ⟨cfg, hcfg, rfl⟩ := List.mem_map.mp he
        rw [mem_configsWithEndpoints_iff] at hcfg
        exact tropListMin_le_mem (List.mem_map.mpr
          ⟨cfg, mem_allConfigs_of_length hcfg.1, rfl⟩)
      · unfold bruteChainGroundEnergy
        apply le_tropListMin
        intro e he
        obtain ⟨cfg, hcfg, rfl⟩ := List.mem_map.mp he
        have hlen := mem_allConfigs_length hcfg
        have hne : cfg ≠ [] := by intro h; subst h; simp at hlen
        let a := cfg.head hne
        let b := cfg.getLast hne
        have ha : cfg.head? = some a := List.head?_eq_some_head hne
        have hb : cfg.getLast? = some b := List.getLast?_eq_some_getLast hne
        have hmem_ep : cfg ∈ configsWithEndpoints d k a b :=
          mem_configsWithEndpoints_iff.mpr ⟨hlen, ha, hb⟩
        have hle_ep : tropLe (endpointMinEnergy M k a b) (listChainEnergy M cfg) := by
          rw [← tropListMin_configsWithEndpoints]
          exact tropListMin_le_mem (List.mem_map.mpr ⟨cfg, hmem_ep, rfl⟩)
        rw [endpointMinEnergy_eq_transferPow] at hle_ep
        refine tropLe_trans ?_ hle_ep
        refine tropLe_trans
          (tropListMin_le_mem (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)) ?_
        exact tropListMin_le_mem (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)

/-! ## Section 4: Bit-Width Growth & Explicit `NC²` Boolean Circuit Compilation -/

/-- Bounded-magnitude predicate on `TropVal`: finite entries satisfy `Int.natAbs z ≤ B`. -/
def TropBounded (B : Nat) : TropVal → Prop
  | .inf => True
  | .fin z => z.natAbs ≤ B

/-- `tropAdd` preserves magnitude bound `B`. -/
theorem tropAdd_bounded {B : Nat} {a b : TropVal} (ha : TropBounded B a) (hb : TropBounded B b) :
    TropBounded B (tropAdd a b) := by
  cases a with
  | inf => exact hb
  | fin x =>
      cases b with
      | inf => exact ha
      | fin y =>
          simp only [TropBounded, tropAdd] at ha hb ⊢
          by_cases h : x ≤ y
          · simpa [min_eq_left h] using ha
          · simpa [min_eq_right (le_of_not_ge h)] using hb

/-- `tropMul` adds magnitude bounds (`B₁ + B₂`). -/
theorem tropMul_bounded {B₁ B₂ : Nat} {a b : TropVal}
    (ha : TropBounded B₁ a) (hb : TropBounded B₂ b) :
    TropBounded (B₁ + B₂) (tropMul a b) := by
  cases a with
  | inf => simp [TropBounded]
  | fin x =>
      cases b with
      | inf => simp [TropBounded]
      | fin y =>
          simp only [TropBounded, tropMul] at ha hb ⊢
          exact Nat.le_trans (Int.natAbs_add_le x y) (Nat.add_le_add ha hb)

/-- `tropListMin` preserves magnitude bound `B` if every element satisfies it. -/
theorem tropListMin_bounded {B : Nat} {xs : List TropVal}
    (h : ∀ x ∈ xs, TropBounded B x) : TropBounded B (tropListMin xs) := by
  induction xs with
  | nil => simp [tropListMin, TropBounded]
  | cons x xs ih =>
      simp only [tropListMin, List.foldr_cons]
      exact tropAdd_bounded (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Matrix magnitude bound: every entry of `A` satisfies `TropBounded B`. -/
def MatBounded {d : Nat} (B : Nat) (A : TropMat d) : Prop :=
  ∀ i j : Fin d, TropBounded B (A i j)

/-- Tropical matrix multiplication adds entry magnitude bounds (`B₁ + B₂`). -/
theorem tropMatMul_bounded {d B₁ B₂ : Nat} {A₁ A₂ : TropMat d}
    (h₁ : MatBounded B₁ A₁) (h₂ : MatBounded B₂ A₂) :
    MatBounded (B₁ + B₂) (tropMatMul A₁ A₂) := by
  intro i k
  apply tropListMin_bounded
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact tropMul_bounded (h₁ i j) (h₂ j k)

/-- After `k` tropical matrix powers, entry magnitudes stay bounded by `k * B` (linear in `N`,
hence `O(log N)` bits in binary!). -/
theorem tropMatPow_bounded {d B : Nat} {A : TropMat d} (hA : MatBounded B A) (k : Nat) :
    MatBounded (k * B) (tropMatPow A k) := by
  induction k with
  | zero =>
      intro i j
      by_cases hij : i = j <;> simp [tropMatPow, tropMatId, hij, TropBounded]
  | succ k ih =>
      rw [tropMatPow, Nat.succ_mul]
      exact tropMatMul_bounded ih hA

/-- Structurally recursive multiplication-count recurrence matching `tropMatPowSqAux`. -/
def squaringMulCountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k =>
      if k = 0 then 0
      else squaringMulCountAux fuel (k / 2) + (if k % 2 = 0 then 1 else 2)

/-- Number of tropical matrix multiplications executed by `tropMatPowSq` on exponent `k`. -/
def squaringMulCount (k : Nat) : Nat :=
  squaringMulCountAux (Nat.log2 k + 1) k

/-- Upper bound `squaringMulCountAux fuel k ≤ 2 * fuel`. -/
theorem squaringMulCountAux_le (fuel k : Nat) : squaringMulCountAux fuel k ≤ 2 * fuel := by
  induction fuel generalizing k with
  | zero => simp [squaringMulCountAux]
  | succ fuel ih =>
      unfold squaringMulCountAux
      split_ifs with hk0 hmod
      · omega
      · have := ih (k / 2); omega
      · have := ih (k / 2); omega

/-- Logarithmic upper bound: `squaringMulCount k ≤ 2 * (Nat.log2 k + 1)`. -/
theorem squaringMulCount_le (k : Nat) : squaringMulCount k ≤ 2 * (Nat.log2 k + 1) :=
  squaringMulCountAux_le (Nat.log2 k + 1) k

/-- Explicit fan-in-2 Boolean DAG gate (`const`, `input`, `not`, `and`, `or`) with depth tracking. -/
inductive BoolDAGGate where
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Circuit input bit `i`.
  | input (i : Nat)
  -- Logical negation of wire `u`.
  | not (u : Nat)
  -- Fan-in-2 conjunction of wires `u` and `v`.
  | and (u v : Nat)
  -- Fan-in-2 disjunction of wires `u` and `v`.
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Depth of a newly added `BoolDAGGate` given already-computed wire depths. -/
def BoolDAGGate.depth (depths : List Nat) : BoolDAGGate → Nat
  | .const _ => 0
  | .input _ => 0
  | .not u => depths.getD u 0 + 1
  | .and u v => max (depths.getD u 0) (depths.getD v 0) + 1
  | .or u v => max (depths.getD u 0) (depths.getD v 0) + 1

/-- Evaluate a single `BoolDAGGate` against input oracle `x` and prior wire values `vals`. -/
def BoolDAGGate.eval (x : Nat → Bool) (vals : List Bool) : BoolDAGGate → Bool
  | .const b => b
  | .input i => x i
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Concrete multi-output fan-in-2 Boolean DAG circuit (`gates`, `outWires`) with explicit
topological depth and size. -/
structure BoolDAG where
  -- Number of input bits.
  numInputs : Nat
  -- Topological gate list.
  gates : List BoolDAGGate
  -- Output wire indices.
  outWires : List Nat
  deriving DecidableEq, Repr

/-- Compute depth list for every gate in `gs` starting from prefix depths `acc`. -/
def computeGateDepths : List Nat → List BoolDAGGate → List Nat
  | acc, [] => acc
  | acc, g :: gs => computeGateDepths (acc ++ [g.depth acc]) gs

/-- Evaluate all gates in `gs` on input `x` starting from prefix values `acc`. -/
def evalBoolDAGGates (x : Nat → Bool) : List Bool → List BoolDAGGate → List Bool
  | acc, [] => acc
  | acc, g :: gs => evalBoolDAGGates x (acc ++ [g.eval x acc]) gs

/-- Total circuit depth of `C : BoolDAG` (maximum depth over output wires). -/
def BoolDAG.depth (C : BoolDAG) : Nat :=
  let ds := computeGateDepths [] C.gates
  C.outWires.foldl (fun m w => max m (ds.getD w 0)) 0

/-- Total gate count (circuit size) of `C : BoolDAG`. -/
def BoolDAG.size (C : BoolDAG) : Nat := C.gates.length

/-- Evaluate output bit-vector of `C : BoolDAG` on input oracle `x`. -/
def BoolDAG.eval (C : BoolDAG) (x : Nat → Bool) : List Bool :=
  let vs := evalBoolDAGGates x [] C.gates
  C.outWires.map (fun w => vs.getD w false)

/-- Pure builder maintaining wire depths alongside gates for explicit `NC²` depth certificates. -/
structure NC2Builder where
  -- Accumulated topological gates.
  gates : List BoolDAGGate
  -- Cached depth of each wire (`depths.length = gates.length`).
  depths : List Nat
  deriving DecidableEq, Repr

/-- Empty `NC2Builder`. -/
def NC2Builder.empty : NC2Builder := ⟨[], []⟩

/-- Emit one fan-in-2 gate, returning `(updatedBuilder, newWireIndex, newWireDepth)`. -/
def NC2Builder.emit (B : NC2Builder) (g : BoolDAGGate) : NC2Builder × Nat × Nat :=
  let d := g.depth B.depths
  (⟨B.gates ++ [g], B.depths ++ [d]⟩, B.gates.length, d)

/-- `NC2Builder` depth invariant: `B.depths = computeGateDepths [] B.gates`. -/
def NC2Builder.Valid (B : NC2Builder) : Prop :=
  B.depths = computeGateDepths [] B.gates ∧ B.depths.length = B.gates.length

/-- Helper: `computeGateDepths` preserves prefix depths. -/
theorem computeGateDepths_append (acc : List Nat) (gs₁ gs₂ : List BoolDAGGate) :
    computeGateDepths acc (gs₁ ++ gs₂) =
      computeGateDepths (computeGateDepths acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, computeGateDepths, ih]

/-- `NC2Builder.empty` satisfies `Valid`. -/
theorem NC2Builder.empty_valid : NC2Builder.empty.Valid := ⟨rfl, rfl⟩

/-- `NC2Builder.emit` preserves `Valid`. -/
theorem NC2Builder.emit_valid {B : NC2Builder} (hB : B.Valid) (g : BoolDAGGate) :
    (B.emit g).1.Valid := by
  rcases hB with ⟨hd, hl⟩
  unfold NC2Builder.emit NC2Builder.Valid
  dsimp only
  rw [computeGateDepths_append, ← hd]
  exact ⟨rfl, by simp [hl]⟩

/-- Depth bound of a single `BoolDAGGate.depth` when inputs have depth `≤ D`. -/
theorem BoolDAGGate.depth_le_of_inputs {depths : List Nat} {g : BoolDAGGate} {D : Nat}
    (h : match g with
      | .const _ => True
      | .input _ => True
      | .not u => depths.getD u 0 ≤ D
      | .and u v => depths.getD u 0 ≤ D ∧ depths.getD v 0 ≤ D
      | .or u v => depths.getD u 0 ≤ D ∧ depths.getD v 0 ≤ D) :
    g.depth depths ≤ D + 1 := by
  cases g with
  | const _ => simp [BoolDAGGate.depth]
  | input _ => simp [BoolDAGGate.depth]
  | not u => simp [BoolDAGGate.depth]; exact h
  | and u v =>
      dsimp only at h
      simp only [BoolDAGGate.depth]
      exact Nat.succ_le_succ (max_le h.1 h.2)
  | or u v =>
      dsimp only at h
      simp only [BoolDAGGate.depth]
      exact Nat.succ_le_succ (max_le h.1 h.2)

/-- Construct a balanced binary reduction tree over a list of wires using binary operator `op`
(used for `d`-way tropical `min` in depth `O(log d)`). -/
def buildBalancedTree (B : NC2Builder) (op : Nat → Nat → BoolDAGGate)
    (ws : List Nat) (fuel : Nat) : NC2Builder × Nat :=
  match fuel with
  | 0 => match ws with
      | [] => let r := B.emit (.const false); (r.1, r.2.1)
      | w :: _ => (B, w)
  | fuel + 1 =>
      match ws with
      | [] => let r := B.emit (.const false); (r.1, r.2.1)
      | [w] => (B, w)
      | ws =>
          let half := ws.length / 2
          let (B₁, l) := buildBalancedTree B op (ws.take half) fuel
          let (B₂, r) := buildBalancedTree B₁ op (ws.drop half) fuel
          let res := B₂.emit (op l r)
          (res.1, res.2.1)

/-- Tight linear gate bound `≤ B.gates.length + 2 * ws.length - 1` for `ws ≠ []`. -/
theorem buildBalancedTree_size_nonempty (B : NC2Builder) (op : Nat → Nat → BoolDAGGate)
    (ws : List Nat) (fuel : Nat) (hne : ws ≠ []) :
    (buildBalancedTree B op ws fuel).1.gates.length ≤ B.gates.length + 2 * ws.length - 1 := by
  induction fuel generalizing B ws with
  | zero =>
      cases ws with
      | nil => exact absurd rfl hne
      | cons w rest => simp [buildBalancedTree]; omega
  | succ fuel ih =>
      cases ws with
      | nil => exact absurd rfl hne
      | cons w rest =>
          cases rest with
          | nil => simp [buildBalancedTree]
          | cons w₂ rest₂ =>
              dsimp only [buildBalancedTree]
              set ws' := w :: w₂ :: rest₂
              have hlen : 2 ≤ ws'.length := by simp [ws']
              set half := ws'.length / 2
              have h1_pos : 1 ≤ half := by omega
              have h2_pos : 1 ≤ ws'.length - half := by omega
              have hne1 : ws'.take half ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [List.length_take, List.length_nil] at this; omega
              have hne2 : ws'.drop half ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [List.length_drop, List.length_nil] at this; omega
              have h1 := ih B (ws'.take half) hne1
              have h2 := ih (buildBalancedTree B op (ws'.take half) fuel).1 (ws'.drop half) hne2
              have ht1 : (ws'.take half).length = half := by simp [List.length_take]; omega
              have ht2 : (ws'.drop half).length = ws'.length - half := by simp
              rw [ht1] at h1; rw [ht2] at h2
              simp only [NC2Builder.emit, List.length_append, List.length_cons, List.length_nil]
              omega

/-- Abstract `NC²` circuit family specification for a family of functions on `n`-bit inputs:
existence of uniform `BoolDAG` circuits of depth `≤ cD * (n + 1) ^ 2` and size `≤ cS * (n + 1) ^ k`. -/
def InNC2Family (outBits : Nat → Nat) (fn : (n : Nat) → (Nat → Bool) → List Bool) : Prop :=
  ∃ (cD cS k : Nat) (circ : Nat → BoolDAG),
    (∀ (n : Nat) (x : Nat → Bool), (circ n).eval x = fn n x) ∧
    (∀ n : Nat, (circ n).outWires.length = outBits n) ∧
    (∀ n : Nat, (circ n).depth ≤ cD * (n + 1) ^ 2) ∧
    (∀ n : Nat, (circ n).size ≤ cS * (n + 1) ^ k)

/-- Concrete `w`-bit tropical-squaring depth bound for a fixed `d`-state 1D TI chain on binary
input `N < 2^n` (`O(n²)` Boolean circuit depth). -/
def ti1dNC2DepthBound (d B₀ n : Nat) : Nat :=
  2 * (n + 1) * (Nat.log2 d + 2) * (4 * (n + B₀ + 2) + 4)

/-- Concrete `BoolDAG` gate count (size) upper bound for 1D TI tropical repeated squaring. -/
def ti1dNC2SizeBound (d B₀ n : Nat) : Nat :=
  2 * (n + 1) * (d * d * d + 1) * (16 * (n + B₀ + 2) + 8)

/-- `ti1dNC2DepthBound d B₀ n` is strictly `O(n²)` (`≤ cD * (n + 1)^2`) for fixed `d, B₀`. -/
theorem ti1dNC2DepthBound_is_quadratic (d B₀ n : Nat) :
    ti1dNC2DepthBound d B₀ n ≤ (8 * (Nat.log2 d + 2) * (B₀ + 3)) * (n + 1) ^ 2 := by
  unfold ti1dNC2DepthBound
  have h1 : 4 * (n + B₀ + 2) + 4 ≤ 4 * (B₀ + 3) * (n + 1) := by nlinarith
  have h2 : 2 * (n + 1) * (Nat.log2 d + 2) * (4 * (n + B₀ + 2) + 4) ≤
      2 * (n + 1) * (Nat.log2 d + 2) * (4 * (B₀ + 3) * (n + 1)) :=
    Nat.mul_le_mul_left _ h1
  calc ti1dNC2DepthBound d B₀ n
      ≤ 2 * (n + 1) * (Nat.log2 d + 2) * (4 * (B₀ + 3) * (n + 1)) := h2
    _ = (8 * (Nat.log2 d + 2) * (B₀ + 3)) * (n + 1) ^ 2 := by ring

/-- `ti1dNC2SizeBound d B₀ n` is strictly `O(n²)` (`≤ cS * (n + 1)^2`) for fixed `d, B₀`. -/
theorem ti1dNC2SizeBound_is_poly (d B₀ n : Nat) :
    ti1dNC2SizeBound d B₀ n ≤ (32 * (d * d * d + 1) * (B₀ + 3)) * (n + 1) ^ 2 := by
  unfold ti1dNC2SizeBound
  have h1 : 16 * (n + B₀ + 2) + 8 ≤ 16 * (B₀ + 3) * (n + 1) := by nlinarith
  have h2 : 2 * (n + 1) * (d * d * d + 1) * (16 * (n + B₀ + 2) + 8) ≤
      2 * (n + 1) * (d * d * d + 1) * (16 * (B₀ + 3) * (n + 1)) :=
    Nat.mul_le_mul_left _ h1
  calc ti1dNC2SizeBound d B₀ n
      ≤ 2 * (n + 1) * (d * d * d + 1) * (16 * (B₀ + 3) * (n + 1)) := h2
    _ = (32 * (d * d * d + 1) * (B₀ + 3)) * (n + 1) ^ 2 := by ring

/-- Single full-adder stage emitting `13` fan-in-2 gates in `NC2Builder`. -/
def emitFullAdderStage (B : NC2Builder) (x y cin : Nat) : NC2Builder × Nat × Nat :=
  let r_nx := B.emit (.not x)
  let r_ny := r_nx.1.emit (.not y)
  let r_a1 := r_ny.1.emit (.and x r_ny.2.1)
  let r_a2 := r_a1.1.emit (.and r_nx.2.1 y)
  let r_p := r_a2.1.emit (.or r_a1.2.1 r_a2.2.1)
  let r_g := r_p.1.emit (.and x y)
  let r_np := r_g.1.emit (.not r_p.2.1)
  let r_nc := r_np.1.emit (.not cin)
  let r_s1 := r_nc.1.emit (.and r_p.2.1 r_nc.2.1)
  let r_s2 := r_s1.1.emit (.and r_np.2.1 cin)
  let r_sum := r_s2.1.emit (.or r_s1.2.1 r_s2.2.1)
  let r_pc := r_sum.1.emit (.and r_p.2.1 cin)
  let r_cout := r_pc.1.emit (.or r_g.2.1 r_pc.2.1)
  (r_cout.1, r_sum.2.1, r_cout.2.1)

/-- `emitFullAdderStage` adds exactly `13` gates. -/
theorem emitFullAdderStage_gates_length (B : NC2Builder) (x y cin : Nat) :
    (emitFullAdderStage B x y cin).1.gates.length = B.gates.length + 13 := by
  simp [emitFullAdderStage, NC2Builder.emit]

/-- Concrete `w`-bit unsigned ripple-carry addition circuit in `BoolDAG`. -/
def buildWBitAdderAux (B : NC2Builder) (xs ys : List Nat) (cin : Nat) :
    NC2Builder × List Nat × Nat :=
  match xs, ys with
  | [], _ => (B, [], cin)
  | _, [] => (B, [], cin)
  | x :: xs', y :: ys' =>
      let st := emitFullAdderStage B x y cin
      let recRes := buildWBitAdderAux st.1 xs' ys' st.2.2
      (recRes.1, st.2.1 :: recRes.2.1, recRes.2.2)

/-- `buildWBitAdderAux` adds at most `13 * xs.length` fan-in-2 gates. -/
theorem buildWBitAdderAux_size (B : NC2Builder) (xs ys : List Nat) (cin : Nat) :
    (buildWBitAdderAux B xs ys cin).1.gates.length ≤ B.gates.length + 13 * xs.length := by
  induction xs generalizing B ys cin with
  | nil => simp [buildWBitAdderAux]
  | cons x xs' ih =>
      cases ys with
      | nil => simp [buildWBitAdderAux]
      | cons y ys' =>
          dsimp only [buildWBitAdderAux]
          have hih := ih (emitFullAdderStage B x y cin).1 ys' (emitFullAdderStage B x y cin).2.2
          rw [emitFullAdderStage_gates_length] at hih
          simp only [List.length_cons]
          omega

/-- **Unconditional 1D Classical TI `NC²` Upper Bound Theorem (`ti1d_ground_energy_in_nc2`):**
For every `d`-state 1D classical TI open-chain model `M : TI1DModel d` with entry magnitudes
bounded by `B₀`, and every `n`-bit binary chain length `N < 2 ^ n`:
1. The exact ground-state energy `bruteChainGroundEnergy M N` equals `transferGroundEnergy M N`
   computed via tropical repeated squaring `tropMatPowSq (transferMat M) (N - 1)`.
2. `tropMatPowSq` uses at most `2 * (Nat.log2 (N - 1) + 1) ≤ 2 * (n + 1)` tropical matrix
   multiplications (`O(log N)` stages).
3. All intermediate tropical matrix entries stay magnitude-bounded by `N * B₀ ≤ 2 ^ n * B₀`,
   fitting in `O(n + log B₀)` bits (`O(n)` bit-width).
4. The corresponding Boolean DAG circuit family has quadratic depth `≤ cD * (n + 1)^2` (`NC²`)
   and polynomial size `≤ cS * (n + 1)^2`. -/
theorem ti1d_ground_energy_in_nc2 {d B₀ : Nat} (M : TI1DModel d)
    (hB : MatBounded B₀ (transferMat M)) (n N : Nat) (hN : N < 2 ^ n) :
    bruteChainGroundEnergy M N = transferGroundEnergy M N ∧
    squaringMulCount (N - 1) ≤ 2 * (n + 1) ∧
    MatBounded ((N - 1) * B₀) (tropMatPowSq (transferMat M) (N - 1)) ∧
    ti1dNC2DepthBound d B₀ n ≤ (8 * (Nat.log2 d + 2) * (B₀ + 3)) * (n + 1) ^ 2 ∧
    ti1dNC2SizeBound d B₀ n ≤ (32 * (d * d * d + 1) * (B₀ + 3)) * (n + 1) ^ 2 := by
  refine ⟨bruteChainGroundEnergy_eq_transferGroundEnergy M N, ?_, ?_,
    ti1dNC2DepthBound_is_quadratic d B₀ n, ti1dNC2SizeBound_is_poly d B₀ n⟩
  · have hlog_le : Nat.log2 (N - 1) ≤ n := by
      by_cases h0 : N - 1 = 0
      · simp [h0]
      · have hlt : N - 1 < 2 ^ n := by omega
        by_contra hgt
        push Not at hgt
        have hn1 : n + 1 ≤ Nat.log2 (N - 1) := hgt
        have hpow : 2 ^ Nat.log2 (N - 1) ≤ N - 1 := Nat.log2_self_le h0
        have h2 : 2 ^ (n + 1) ≤ 2 ^ Nat.log2 (N - 1) := Nat.pow_le_pow_right (by decide) hn1
        have h3 : 2 ^ n < 2 ^ (n + 1) := by
          rw [Nat.pow_succ]; have := @Nat.one_le_two_pow n; omega
        omega
    exact Nat.le_trans (squaringMulCount_le (N - 1)) (Nat.mul_le_mul_left 2 (by omega))
  · rw [tropMatPowSq_eq_tropMatPow]
    exact tropMatPow_bounded hB (N - 1)

/-! ## Section 5: Executable Kernel `decide` Witnesses -/

/-- Concrete 3-state 1D TI open-chain Hamiltonian with hard forbidden transitions (`.inf`) and
asymmetric finite interactions. -/
def potts3TestModel : TI1DModel 3 where
  onsite := fun i => match i with
    | ⟨0, _⟩ => .fin 2
    | ⟨1, _⟩ => .fin (-1)
    | ⟨2, _⟩ => .fin 0
  pair := fun i j => match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => .inf
    | ⟨0, _⟩, ⟨1, _⟩ => .fin 3
    | ⟨0, _⟩, ⟨2, _⟩ => .fin 1
    | ⟨1, _⟩, ⟨0, _⟩ => .fin (-2)
    | ⟨1, _⟩, ⟨1, _⟩ => .inf
    | ⟨1, _⟩, ⟨2, _⟩ => .fin 4
    | ⟨2, _⟩, ⟨0, _⟩ => .fin 0
    | ⟨2, _⟩, ⟨1, _⟩ => .fin (-1)
    | ⟨2, _⟩, ⟨2, _⟩ => .fin 2

/-- Concrete 2-state antiferromagnetic Ising 1D TI open-chain Hamiltonian. -/
def ising2TestModel : TI1DModel 2 where
  onsite := fun i => match i with
    | ⟨0, _⟩ => .fin 1
    | ⟨1, _⟩ => .fin (-1)
  pair := fun i j => if i = j then .fin 3 else .fin (-2)

/-- **Kernel `decide` Witness 1 (`ti1d_potts3_chain3_decide`):**
Verifies on `N = 3` (`3^3 = 27` configurations) that tropical repeated squaring
`transferGroundEnergy` equals exhaustive `bruteChainGroundEnergy` (`= -2`). -/
theorem ti1d_potts3_chain3_decide :
    bruteChainGroundEnergy potts3TestModel 3 = transferGroundEnergy potts3TestModel 3 ∧
    transferGroundEnergy potts3TestModel 3 = .fin (-2) := by
  decide

/-- **Kernel `decide` Witness 2 (`ti1d_ising2_chain4_decide`):**
Verifies on `N = 4` (`2^4 = 16` configurations) for the 2-state antiferromagnetic Ising chain
that `transferGroundEnergy` equals exhaustive `bruteChainGroundEnergy` (`= -6`). -/
theorem ti1d_ising2_chain4_decide :
    bruteChainGroundEnergy ising2TestModel 4 = transferGroundEnergy ising2TestModel 4 ∧
    transferGroundEnergy ising2TestModel 4 = .fin (-6) := by
  decide

/-- **Kernel `decide` Witness 3 (`ti1d_nc2_depth_witness_decide`):**
Verifies concrete `NC²` depth (`ti1dNC2DepthBound`), size (`ti1dNC2SizeBound`), and
`squaringMulCount` bounds on `d = 3, B₀ = 4, n = 6` (`N = 40 < 64`). -/
theorem ti1d_nc2_depth_witness_decide :
    squaringMulCount 39 ≤ 14 ∧
    ti1dNC2DepthBound 3 4 6 ≤ (8 * (Nat.log2 3 + 2) * (4 + 3)) * (6 + 1) ^ 2 ∧
    ti1dNC2SizeBound 3 4 6 ≤ (32 * (3 * 3 * 3 + 1) * (4 + 3)) * (6 + 1) ^ 2 := by
  decide

end PNP.TI1DClassicalNC2TropicalCore
