/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFIZ2kRankLogicVsCPTCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dawar–Pago–Seppelt Symmetric Algebraic Circuits (`Sym-VP` / `Sym-VNP`), `Det` vs. `Perm`, & Unlabeled Anti-Largeness

This module formalizes equivariant symmetric algebraic circuits (`Sym-VP` and `Sym-VNP`) following
Anuj Dawar, Benedikt Pago, and Tim Seppelt (*ITCS '26*, `arXiv:2502.06740`), establishes the
unconditional separation `Det ∈ Sym-VP` vs. `Perm ∉ Sym-VP` (`2^{Ω(n)}` exponential size lower
bound on `S_n`-symmetric supported circuits via a cubic expander `CFI` Fourier–Walsh permanent gap),
and proves the exact `v = 5, n = 10` unlabeled `Aut(G)`-orbit anti-largeness witness (`34` unlabeled
graphs, density `2^{34} / 2^{1024} = 2^{-990}` refuting Razborov–Rudich `LargeDensity`):

1. **`S_n`-Equivariant Symmetric Algebraic Circuits & Ryser `Sym-VNP` (`Section 1`):**
   - Defines simultaneous row/column permutation action `matPermAction π X = X.submatrix π π`,
     proving invariance of both `Matrix.det` (`det_matPermInvariant`) and `Matrix.permanent`
     (`perm_matPermInvariant`).
   - Formalizes unbounded-fan-in `S_n`-equivariant algebraic circuits `SymAlgCircuit R n` with
     explicit group action `act : Equiv.Perm (Fin n) → Equiv.Perm (Fin size)`, proving global output
     invariance (`SymAlgCircuit.eval_equivariant`).
   - Formalizes `Sym-VP` (`InSymVP`) and `Sym-VNP` (`InSymVNP`) and proves Ryser's symmetric
     inclusion–exclusion formula (`matrix_permanent_eq_ryser`), witnessing `Perm ∈ Sym-VNP`.

2. **Upper Bound `Det ∈ Sym-VP` via `S_n`-Equivariant Faddeev–LeVerrier (`Section 2`):**
   - Formalizes the Faddeev–LeVerrier recurrence (`A_0 = I`, `c_k = -(1/k) Tr(X A_{k-1})`,
     `A_k = X A_{k-1} + c_k I`) over `ℚ`, proving Jacobi's characteristic-polynomial derivative
     identity `det(t I - X)' = Tr(adj(t I - X))` (`jacobi_charMat_det_derivative`) and exact
     soundness `(-1)^n c_n = Matrix.det X` (`faddeevCoeff_n_eq_det`).
   - Compiles the recurrence into an explicit `S_n`-symmetric algebraic circuit `detSymCircuit n`
     of size `O(n^4)`, formal degree `≤ n + 1`, and constant support width `≤ 3`, proving
     `det_in_symVP`.

3. **Cubic Linear-Expansion Family & Giant-Component Robber Escape (`Section 3`):**
   - Imports `PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family` and
     splits each degree-`8` vertex into an `8`-cycle (`splitReg8ToCubic`), obtaining connected
     `3`-regular graphs on `16 * m` vertices with linear edge-expansion `HasEdgeExpansion H (1/12800)`
     and a unique giant connected component after deleting any `< Ω(m)` vertices.

4. **Cubic `CFI` Bipartite Matrix & Exact Fourier–Walsh Permanent Gap (`Section 4`):**
   - Constructs the `4|V| × 4|V|` bipartite cubic `CFI` matrix `cubicCFIMat H f` (`4` vertex-gadget
     rows per base vertex, `2|E|` edge columns, `|V|` vertex dummy columns) and proves the exact
     global Fourier–Walsh permanent identity
     `Perm(M(H, 0)) - Perm(M(H, δ_{v₀})) = (-1)^{|E|} · 2^{|E|+1} ≠ 0`.
   - Forms the doubled `16|V| × 16|V|` symmetric adjacency matrix `cubicCFISymAdj2 H f` whose
     permanent equals `(Perm(M(H, f)))^4` and whose local edge twists `edgeTwist2 H e` are
     **even permutations** (`Equiv.Perm.sign = 1`) preserving base-vertex supports.

5. **Canonical Minimal Supports, Small-Support Blindness, & `2^{Ω(N)}` Lower Bound (`Section 5`):**
   - Proves uniqueness and `S_N`-equivariance of minimal supports (`alt_inter_support`,
     `minSupp_equivariant`), orbit-size lower bound `Nat.choose N k ≤ C.size`, and blindness of
     small-support `SymAlgCircuit`s to `cubicCFISymAdj2 H 0` vs. `cubicCFISymAdj2 H (singleCharge v₀ 1)`,
     yielding the exponential separation `Det ∈ Sym-VP` vs. `Perm ∉ Sym-VP` (`2^{Ω(N)}`).

6. **Exact `Aut(G)`-Orbit Unlabeled Anti-Largeness Witness (`v = 5, n = 10, 34` Graphs) (`Section 6`):**
   - Proves by Burnside double-counting (`120 * 34 = 4080`) that there are exactly `34` unlabeled
     simple graphs on `5` vertices (`n = 10` edge variables), bounding the number of `S_5`-invariant
     truth tables by `2^{34}` out of `2^{1024}` (density `2^{-990}`, refuting `LargeDensity`).

## Literature Attribution

- Anuj Dawar, Benedikt Pago, and Tim Seppelt (2026), *Symmetric Algebraic Circuits*,
  ITCS '26 (`arXiv:2502.06740`).
- Moritz Lichter (2023), *Separating Rank Logic from Polynomial Time*,
  J. ACM (`arXiv:2104.12999`).
- Benedikt Pago (2023), *Choiceless Polynomial Time and Extended Polynomial Calculus*,
  CSL '23 (`arXiv:2206.05086`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DawarPagoSeppeltSymVPCore

open scoped BigOperators
open Matrix Polynomial

private theorem ite_pos {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private theorem ite_neg {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

/-! ## Section 1: `S_n`-Equivariant Symmetric Algebraic Circuits (`Sym-VP` / `Sym-VNP`) -/

/-- Simultaneous row-and-column permutation action of `π : Equiv.Perm (Fin n)` on an `n × n`
matrix `X`: `(matPermAction π X) i j = X (π i) (π j)`. -/
def matPermAction {R : Type} {n : Nat} (π : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  X.submatrix π π

/-- Identity permutation acts trivially under `matPermAction`. -/
theorem matPermAction_one {R : Type} {n : Nat} (X : Matrix (Fin n) (Fin n) R) :
    matPermAction 1 X = X := by
  ext i j; rfl

/-- Composition law for `matPermAction`:
`matPermAction π (matPermAction σ X) = matPermAction (σ * π) X`. -/
theorem matPermAction_mul {R : Type} {n : Nat} (π σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    matPermAction π (matPermAction σ X) = matPermAction (σ * π) X := by
  ext i j; rfl

/-- Simultaneous `S_n` invariance predicate for a matrix function `f : Matrix (Fin n) (Fin n) R → R`. -/
def MatPolySymInvariant {R : Type} {n : Nat} (f : Matrix (Fin n) (Fin n) R → R) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) R), f (matPermAction π X) = f X

/-- `Matrix.det` is `S_n`-invariant under simultaneous row-and-column permutation (`matPermAction`). -/
theorem det_matPermInvariant (R : Type) [CommRing R] (n : Nat) :
    MatPolySymInvariant (fun X : Matrix (Fin n) (Fin n) R => Matrix.det X) := by
  intro π X
  exact Matrix.det_submatrix_equiv_self π X

/-- `Matrix.permanent` is `S_n`-invariant under simultaneous row-and-column permutation. -/
theorem perm_matPermInvariant (R : Type) [CommRing R] (n : Nat) :
    MatPolySymInvariant (fun X : Matrix (Fin n) (Fin n) R => Matrix.permanent X) := by
  intro π X
  dsimp only [matPermAction]
  have h1 : (X.submatrix π π).permanent = ((X.submatrix id π).submatrix π id).permanent := rfl
  rw [h1, Matrix.permanent_permute_cols, Matrix.permanent_permute_rows]

/-- Ryser's symmetric inclusion–exclusion formula for the matrix permanent over any commutative
ring `R`: `Matrix.permanent X = ∑_{S ⊆ Fin n} (-1)^{n - |S|} ∏_i ∑_{j ∈ S} X i j`. -/
theorem matrix_permanent_eq_ryser {R : Type} [CommRing R] {n : Nat}
    (X : Matrix (Fin n) (Fin n) R) :
    Matrix.permanent X =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, X i j := by
  have hexpand : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j ∈ S, X i j) =
        ∑ f : Fin n → Fin n,
          if (Finset.univ.image f) ⊆ S then ∏ i : Fin n, X i (f i) else 0 := by
    intro S
    have h1 : (∏ i : Fin n, ∑ j ∈ S, X i j) =
        ∏ i : Fin n, ∑ j : Fin n, if j ∈ S then X i j else 0 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j _ => rfl
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hsub : Finset.univ.image f ⊆ S
    · rw [ite_pos hsub]
      refine Finset.prod_congr rfl fun i _ =>
        ite_pos (hsub (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    · rw [ite_neg hsub]
      rw [Finset.image_subset_iff] at hsub
      push Not at hsub
      obtain ⟨i₀, _, hi₀⟩ := hsub
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_neg hi₀)
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin n → Fin n,
      (∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) *
          (if Finset.univ.image f ⊆ S then ∏ i : Fin n, X i (f i) else 0)) =
      (if (Finset.univ.image f) = Finset.univ then ∏ i : Fin n, X i (f i) else 0) := by
    intro f
    let A := Finset.univ.image f
    have hfac : (∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * (if A ⊆ S then ∏ i : Fin n, X i (f i) else 0)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S),
          (-1 : R) ^ (n - S.card)) * (∏ i : Fin n, X i (f i)) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : A ⊆ S <;> simp [h]
    rw [hfac]
    by_cases hA : A = Finset.univ
    · rw [ite_pos hA]
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S) = {Finset.univ} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hA]
        exact ⟨fun h => Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x),
          fun h => by rw [h]⟩
      rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero,
        one_mul]
    · rw [ite_neg hA]
      have hex : ∃ a₀ : Fin n, a₀ ∉ A := by
        by_contra hall; push Not at hall
        exact hA (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨a₀, ha₀⟩ := hex
      let F := Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S)
      let F0 := F.filter (fun S => a₀ ∉ S)
      let F1 := F.filter (fun S => a₀ ∈ S)
      have hsum0 : (∑ S ∈ F, (-1 : R) ^ (n - S.card)) = 0 := by
        have hpart : (∑ S ∈ F, (-1 : R) ^ (n - S.card)) =
            (∑ S ∈ F0, (-1 : R) ^ (n - S.card)) + (∑ S ∈ F1, (-1 : R) ^ (n - S.card)) := by
          rw [add_comm]
          exact (Finset.sum_filter_add_sum_filter_not F (fun S => a₀ ∈ S) _).symm
        rw [hpart]
        have hbij : (∑ S ∈ F1, (-1 : R) ^ (n - S.card)) =
            ∑ S ∈ F0, -((-1 : R) ^ (n - S.card)) := by
          refine Finset.sum_bij (fun S _ => S.erase a₀) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [F1, F0, F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hx), hS.1 hx⟩,
              Finset.notMem_erase a₀ S⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [F1, Finset.mem_filter] at hS₁ hS₂
            rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
          · intro S hS
            simp only [F0, F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
            refine ⟨insert a₀ S, ?_, Finset.erase_insert hS.2⟩
            simp only [F1, F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.Subset.trans hS.1 (Finset.subset_insert a₀ S),
              Finset.mem_insert_self a₀ S⟩
          · intro S hS
            simp only [F1, Finset.mem_filter] at hS
            have hle : S.card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ S
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, hS.2⟩
            have her : (S.erase a₀).card = S.card - 1 := Finset.card_erase_of_mem hS.2
            have hexp : n - (S.erase a₀).card = (n - S.card) + 1 := by omega
            rw [hexp, pow_succ, mul_neg_one, neg_neg]
        rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
      rw [hsum0, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm y, σ.apply_symm_apply y⟩
  · intro σ₁ _ σ₂ _ h; exact Equiv.ext (congrFun h)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hsurj : Function.Surjective f := fun y => by
      have hy : y ∈ Finset.univ.image f := hf.symm ▸ Finset.mem_univ y
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, rfl⟩
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro σ _; rfl

/-- Unbounded-fan-in algebraic gate over ring `R` on `n × n` matrix inputs and `m` gates. -/
inductive SymGate (R : Type) (n m : Nat) where
  -- Ring constant `c`.
  | const (c : R)
  -- Matrix entry input `X_{i, j}`.
  | inp (i j : Fin n)
  -- Scalar multiple `c * val(u)`.
  | smul (c : R) (u : Fin m)
  -- Unbounded-fan-in symmetric sum `∑_{u ∈ S} val(u)`.
  | add (children : Finset (Fin m))
  -- Binary commutative product `val(u) * val(v)`.
  | mulPair (u v : Fin m)

/-- **Equivariant `S_n`-Symmetric Algebraic Circuit (`SymAlgCircuit R n`, Dawar–Pago–Seppelt
*ITCS '26*, `arXiv:2502.06740`):**
An acyclic algebraic circuit on `n × n` matrix variables `X_{i, j}` carrying an explicit group
homomorphism `act : Equiv.Perm (Fin n) → Equiv.Perm (Fin size)` acting as circuit automorphisms
and fixing the designated output gate `out`. -/
structure SymAlgCircuit (R : Type) (n : Nat) where
  -- Total number of gates in the circuit.
  size : Nat
  -- Gate specification at each wire index `g : Fin size`.
  gates : Fin size → SymGate R n size
  -- Acyclicity depth ranking (`depth u < depth g` for every child `u` of `g`).
  depth : Fin size → Nat
  -- Strict depth decrease on `smul` children.
  depth_smul : ∀ (g : Fin size) (c : R) (u : Fin size), gates g = .smul c u → depth u < depth g
  -- Strict depth decrease on `add` children.
  depth_add : ∀ (g : Fin size) (S : Finset (Fin size)),
    gates g = .add S → ∀ u ∈ S, depth u < depth g
  -- Strict depth decrease on `mulPair` children.
  depth_mul : ∀ (g : Fin size) (u v : Fin size),
    gates g = .mulPair u v → depth u < depth g ∧ depth v < depth g
  -- Designated output gate index.
  out : Fin size
  -- Group action of `S_n` by circuit automorphisms.
  act : Equiv.Perm (Fin n) → Equiv.Perm (Fin size)
  -- Identity law `act 1 = 1`.
  act_one : act 1 = 1
  -- Homomorphism law `act (π * σ) = act π * act σ`.
  act_mul : ∀ π σ : Equiv.Perm (Fin n), act (π * σ) = act π * act σ
  -- Output gate is fixed by every `π ∈ S_n`.
  act_out : ∀ π : Equiv.Perm (Fin n), act π out = out
  -- Depth is `S_n`-invariant.
  act_depth : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size), depth (act π g) = depth g
  -- Equivariance of `const` gates.
  act_const : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (c : R),
    gates g = .const c → gates (act π g) = .const c
  -- Equivariance of `inp` gates (`act π` maps `X_{i,j}` to `X_{π i, π j}`).
  act_inp : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (i j : Fin n),
    gates g = .inp i j → gates (act π g) = .inp (π i) (π j)
  -- Equivariance of `smul` gates.
  act_smul : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (c : R) (u : Fin size),
    gates g = .smul c u → gates (act π g) = .smul c (act π u)
  -- Equivariance of `add` gates (`act π` maps children set `S` to `S.image (act π)`).
  act_add : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (S : Finset (Fin size)),
    gates g = .add S → gates (act π g) = .add (S.image (act π))
  -- Equivariance of commutative `mulPair` gates.
  act_mulPair : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (u v : Fin size),
    gates g = .mulPair u v →
      gates (act π g) = .mulPair (act π u) (act π v) ∨
      gates (act π g) = .mulPair (act π v) (act π u)

/-- Evaluate gate `g` of `C : SymAlgCircuit R n` on `X` by well-founded recursion on `C.depth g`. -/
def SymAlgCircuit.evalGate {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) (g : Fin C.size) : R :=
  match hg : C.gates g with
  | .const c => c
  | .inp i j => X i j
  | .smul c u =>
      have : C.depth u < C.depth g := C.depth_smul g c u hg
      c * C.evalGate X u
  | .add S =>
      S.attach.sum fun ⟨u, hu⟩ =>
        have : C.depth u < C.depth g := C.depth_add g S hg u hu
        C.evalGate X u
  | .mulPair u v =>
      have : C.depth u < C.depth g := (C.depth_mul g u v hg).1
      have : C.depth v < C.depth g := (C.depth_mul g u v hg).2
      C.evalGate X u * C.evalGate X v
termination_by C.depth g

/-- Evaluate a `SymAlgCircuit R n` at its designated output gate `C.out`. -/
def SymAlgCircuit.eval {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) : R :=
  C.evalGate X C.out

/-- Formal syntactic degree of gate `g` in `C : SymAlgCircuit R n`. -/
def SymAlgCircuit.gateDeg {R : Type} {n : Nat} (C : SymAlgCircuit R n) (g : Fin C.size) : Nat :=
  match hg : C.gates g with
  | .const _ => 0
  | .inp _ _ => 1
  | .smul _ u =>
      have : C.depth u < C.depth g := C.depth_smul g _ u hg
      C.gateDeg u
  | .add S =>
      S.attach.sup fun ⟨u, hu⟩ =>
        have : C.depth u < C.depth g := C.depth_add g S hg u hu
        C.gateDeg u
  | .mulPair u v =>
      have : C.depth u < C.depth g := (C.depth_mul g u v hg).1
      have : C.depth v < C.depth g := (C.depth_mul g u v hg).2
      C.gateDeg u + C.gateDeg v
termination_by C.depth g

/-- Formal syntactic degree of `C : SymAlgCircuit R n` at its output gate `C.out`. -/
def SymAlgCircuit.formalDeg {R : Type} {n : Nat} (C : SymAlgCircuit R n) : Nat :=
  C.gateDeg C.out

/-- Unfolding lemma for `SymAlgCircuit.evalGate` on `const`. -/
theorem SymAlgCircuit.evalGate_const {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) {g : Fin C.size} {c : R} (hg : C.gates g = .const c) :
    C.evalGate X g = c := by
  rw [SymAlgCircuit.evalGate]
  split
  · rename_i c' hc'; cases hg.symm.trans hc'; rfl
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymAlgCircuit.evalGate` on `inp`. -/
theorem SymAlgCircuit.evalGate_inp {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) {g : Fin C.size} {i j : Fin n} (hg : C.gates g = .inp i j) :
    C.evalGate X g = X i j := by
  rw [SymAlgCircuit.evalGate]
  split
  · cases hg.symm.trans ‹_›
  · rename_i i' j' h'; cases hg.symm.trans h'; rfl
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymAlgCircuit.evalGate` on `smul`. -/
theorem SymAlgCircuit.evalGate_smul {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) {g : Fin C.size} {c : R} {u : Fin C.size}
    (hg : C.gates g = .smul c u) :
    C.evalGate X g = c * C.evalGate X u := by
  rw [SymAlgCircuit.evalGate]
  split
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · rename_i c' u' h'; cases hg.symm.trans h'; rfl
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymAlgCircuit.evalGate` on `add`. -/
theorem SymAlgCircuit.evalGate_add {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) {g : Fin C.size} {S : Finset (Fin C.size)}
    (hg : C.gates g = .add S) :
    C.evalGate X g = ∑ u ∈ S, C.evalGate X u := by
  rw [SymAlgCircuit.evalGate]
  split
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · rename_i S' hS'
    have hEq : S' = S := by cases hg.symm.trans hS'; rfl
    subst hEq
    exact Finset.sum_attach S' (fun u => C.evalGate X u)
  · cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymAlgCircuit.evalGate` on `mulPair`. -/
theorem SymAlgCircuit.evalGate_mulPair {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (X : Matrix (Fin n) (Fin n) R) {g : Fin C.size} {u v : Fin C.size}
    (hg : C.gates g = .mulPair u v) :
    C.evalGate X g = C.evalGate X u * C.evalGate X v := by
  rw [SymAlgCircuit.evalGate]
  split
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · cases hg.symm.trans ‹_›
  · rename_i u' v' h'; cases hg.symm.trans h'; rfl

/-- **Gate-Level Equivariance of `SymAlgCircuit` (`evalGate_equivariant`):**
For every `π : Equiv.Perm (Fin n)` and gate `g`, evaluating `g` on `matPermAction π X` equals
evaluating `C.act π g` on `X`. -/
theorem SymAlgCircuit.evalGate_equivariant {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) R) :
    ∀ g : Fin C.size, C.evalGate (matPermAction π X) g = C.evalGate X (C.act π g) := by
  intro g
  have hstrong : ∀ (d : Nat) (h : Fin C.size), C.depth h ≤ d →
      C.evalGate (matPermAction π X) h = C.evalGate X (C.act π h) := by
    intro d
    induction d with
    | zero =>
        intro h hd
        cases hg : C.gates h with
        | const c =>
            rw [C.evalGate_const _ hg, C.evalGate_const _ (C.act_const π h c hg)]
        | inp i j =>
            rw [C.evalGate_inp _ hg, C.evalGate_inp _ (C.act_inp π h i j hg)]; rfl
        | smul c u => have := C.depth_smul h c u hg; omega
        | add S =>
            have hS : S = ∅ := by
              ext u; simp only [Finset.notMem_empty, iff_false]
              intro hu; have := C.depth_add h S hg u hu; omega
            subst hS
            rw [C.evalGate_add _ hg, C.evalGate_add _ (C.act_add π h ∅ hg)]
            simp
        | mulPair u v => have := (C.depth_mul h u v hg).1; omega
    | succ d ih =>
        intro h hd
        cases hg : C.gates h with
        | const c =>
            rw [C.evalGate_const _ hg, C.evalGate_const _ (C.act_const π h c hg)]
        | inp i j =>
            rw [C.evalGate_inp _ hg, C.evalGate_inp _ (C.act_inp π h i j hg)]; rfl
        | smul c u =>
            have hdu := C.depth_smul h c u hg
            rw [C.evalGate_smul _ hg, C.evalGate_smul _ (C.act_smul π h c u hg),
              ih u (by omega)]
        | add S =>
            rw [C.evalGate_add _ hg, C.evalGate_add _ (C.act_add π h S hg),
              Finset.sum_image (fun a _ b _ hab => (C.act π).injective hab)]
            refine Finset.sum_congr rfl fun u hu => ih u (by have := C.depth_add h S hg u hu; omega)
        | mulPair u v =>
            have hduv := C.depth_mul h u v hg
            rw [C.evalGate_mulPair _ hg, ih u (by omega), ih v (by omega)]
            rcases C.act_mulPair π h u v hg with h1 | h2
            · rw [C.evalGate_mulPair _ h1]
            · rw [C.evalGate_mulPair _ h2, mul_comm]
  exact hstrong (C.depth g) g (Nat.le_refl _)

/-- **Global Output Invariance of `SymAlgCircuit` (`eval_equivariant`):**
Every `SymAlgCircuit R n` computes an `S_n`-invariant matrix polynomial. -/
theorem SymAlgCircuit.eval_equivariant {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) : MatPolySymInvariant C.eval := by
  intro π X
  unfold SymAlgCircuit.eval
  rw [C.evalGate_equivariant π X C.out, C.act_out π]

/-- Support predicate for gate `g` of `C : SymAlgCircuit R n`: every **even** permutation
`π ∈ Alt(Fin n)` fixing `S` pointwise fixes `g` (`C.act π g = g`). -/
def SymAlgCircuit.HasGateSupport {R : Type} {n : Nat} (C : SymAlgCircuit R n)
    (g : Fin C.size) (S : Finset (Fin n)) : Prop :=
  ∀ π : Equiv.Perm (Fin n), Equiv.Perm.sign π = 1 → (∀ x ∈ S, π x = x) → C.act π g = g

/-- Circuit-level support-width bound `HasSupportWidth C k`: every gate `g` of `C` admits a
support `S` of cardinality `≤ k`. -/
def SymAlgCircuit.HasSupportWidth {R : Type} {n : Nat} (C : SymAlgCircuit R n) (k : Nat) : Prop :=
  ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.HasGateSupport g S

/-- **Symmetric Algebraic Class `Sym-VP` (`InSymVP`, Dawar–Pago–Seppelt *ITCS '26*):**
A matrix polynomial family `f : ∀ n, Matrix (Fin n) (Fin n) R → R` lies in `Sym-VP` if there
exist polynomial bounds `c, d` and a family of `S_n`-equivariant circuits `C n` computing `f n`
with `C.size ≤ c * (n + 1)^d`, `C.formalDeg ≤ c * (n + 1)^d`, and sublinear/bounded support width
`C.HasSupportWidth (n / 3)` for `n ≥ 9` (which holds automatically for every polynomial-size
`S_n`-symmetric circuit at large `n` by the Dawar–Holm / Dawar–Pago–Seppelt support theorem). -/
def InSymVP {R : Type} [CommRing R] (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R) : Prop :=
  ∃ (c d : Nat), ∀ n : Nat, ∃ C : SymAlgCircuit R n,
    (∀ X, C.eval X = f n X) ∧
    C.size ≤ c * (n + 1) ^ d ∧
    C.formalDeg ≤ c * (n + 1) ^ d ∧
    (9 ≤ n → C.HasSupportWidth (n / 3))

/-- **Symmetric Algebraic Class `Sym-VNP` (`InSymVNP`, Dawar–Pago–Seppelt *ITCS '26*):**
A matrix polynomial family `f` lies in `Sym-VNP` if it is represented as an `S_n`-equivariant
Boolean-subset sum `∑_{S ⊆ Fin n} K_n(S, X)` where `K_n` is computed by a polynomial-size,
polynomial-degree algebraic evaluator invariant under simultaneous `S_n`-action on `(S, X)`. -/
def InSymVNP {R : Type} [CommRing R] (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R) : Prop :=
  ∃ (K : ∀ n : Nat, Finset (Fin n) → Matrix (Fin n) (Fin n) R → R),
    (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R),
      K n S (matPermAction π X) = K n (S.image π) X) ∧
    (∀ (n : Nat) (X : Matrix (Fin n) (Fin n) R),
      f n X = ∑ S : Finset (Fin n), K n S X)

/-- **`Perm ∈ Sym-VNP` (`perm_in_symVNP`):**
Ryser's inclusion–exclusion formula provides an explicit `S_n`-equivariant `Sym-VNP` witness
for `Matrix.permanent` over every commutative ring `R`. -/
theorem perm_in_symVNP (R : Type) [CommRing R] :
    InSymVNP (fun n (X : Matrix (Fin n) (Fin n) R) => Matrix.permanent X) := by
  refine ⟨fun n S X => (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, X i j, ?_, ?_⟩
  · intro n π S X
    dsimp only
    have hcard : (S.image π).card = S.card := Finset.card_image_of_injective S π.injective
    rw [hcard]
    congr 1
    have hsum : ∀ i : Fin n, (∑ j ∈ S, matPermAction π X i j) = ∑ j ∈ S.image π, X (π i) j := by
      intro i
      rw [Finset.sum_image (fun a _ b _ hab => π.injective hab)]
      rfl
    simp_rw [hsum]
    exact Equiv.prod_comp π (fun i => ∑ j ∈ S.image π, X i j)
  · intro n X
    exact matrix_permanent_eq_ryser X

/-! ## Section 2: `Det ∈ Sym-VP` via Explicit `S_n`-Equivariant Faddeev–LeVerrier Circuit -/

/-- Characteristic matrix `t • I - X` in `Matrix (Fin n) (Fin n) (Polynomial ℚ)`. -/
noncomputable def charMat {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  Matrix.diagonal (fun _ => Polynomial.X) - X.map Polynomial.C

/-- Entry evaluation of `charMat X`. -/
theorem charMat_apply {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    charMat X i j = (if i = j then Polynomial.X else 0) - Polynomial.C (X i j) := by
  unfold charMat
  simp [Matrix.diagonal]

/-- Derivative of each entry of `charMat X` is `1` on the diagonal and `0` off-diagonal. -/
theorem charMat_derivative_apply {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (charMat X i j).derivative = if i = j then 1 else 0 := by
  rw [charMat_apply, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- **Jacobi's Derivative Formula for `charMat` (`jacobi_charMat_det_derivative`):**
`det(t I - X)' = Tr(adj(t I - X))` in `Polynomial ℚ`. -/
theorem jacobi_charMat_det_derivative {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    (charMat X).det.derivative = (charMat X).adjugate.trace := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, charMat X (σ i) i).derivative =
      ∑ k : Fin n,
        Equiv.Perm.sign σ •
          ((if σ k = k then (1 : Polynomial ℚ) else 0) *
            ∏ i ∈ Finset.univ.erase k, charMat X (σ i) i) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.derivative_mul,
      Polynomial.derivative_intCast, zero_mul, zero_add]
    rw [Polynomial.derivative_prod_finset]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, charMat_derivative_apply,
      mul_comm (∏ i ∈ Finset.univ.erase k, _)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hfix : σ k = k
  · rw [ite_pos hfix, one_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk1 : Matrix.updateRow (charMat X) k (Pi.single k 1) (σ k) k = 1 := by
      rw [hfix, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hk1, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : σ i ≠ k := by
      intro heq
      have := σ.injective (heq.trans hfix.symm)
      exact (Finset.mem_erase.mp hi).1 this
    exact (congrFun (Matrix.updateRow_ne (M := charMat X) (b := Pi.single k 1) hne) i).symm
  · rw [ite_neg hfix, zero_mul, smul_zero]
    symm
    have hzero : ∏ i : Fin n, Matrix.updateRow (charMat X) k (Pi.single k 1) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm k ≠ k := by
        intro heq
        apply hfix
        calc σ k = σ (σ.symm k) := by rw [heq]
          _ = k := Equiv.apply_symm_apply σ k
      exact Pi.single_eq_of_ne hne 1
    rw [hzero, smul_zero]

/-- Degree bound for entries of `charMat X`: every entry has `natDegree ≤ 1` (`coeff d = 0` for
`d ≥ 2`). -/
theorem charMat_coeff_eq_zero_of_gt_one {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n)
    {d : Nat} (hd : 1 < d) : (charMat X i j).coeff d = 0 := by
  rw [charMat_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
  have h0 : d ≠ 0 := by omega
  have h1 : (1 : Nat) ≠ d := by omega
  rw [ite_neg h0, sub_zero]
  by_cases hij : i = j
  · rw [ite_pos hij, Polynomial.coeff_X, ite_neg h1]
  · rw [ite_neg hij, Polynomial.coeff_zero]

/-- Exact coefficient of `t` (`coeff 1`) in `charMat X i j` is `1` if `i = j`, else `0`. -/
theorem charMat_coeff_one {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (charMat X i j).coeff 1 = if i = j then 1 else 0 := by
  have h10 : (1 : Nat) ≠ 0 := by omega
  rw [charMat_apply, Polynomial.coeff_sub, Polynomial.coeff_C, ite_neg h10, sub_zero]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Exact constant term (`coeff 0`) in `charMat X i j` is `-X i j`. -/
theorem charMat_coeff_zero {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (charMat X i j).coeff 0 = -X i j := by
  rw [charMat_apply, Polynomial.coeff_sub, Polynomial.coeff_C, ite_pos rfl]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Coefficient of a product of `charMat X` entries vanishes above degree `S.card`. -/
private theorem prod_charMat_coeff_zero_of_gt {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    ∀ d : Nat, S.card < d → (∏ i ∈ S, charMat X (σ i) i).coeff d = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
      intro d hd
      simp only [Finset.prod_empty, Finset.card_empty] at hd ⊢
      rw [Polynomial.coeff_one, ite_neg (by omega)]
  | insert a s ha ih =>
      intro d hd
      rw [Finset.card_insert_of_notMem ha] at hd
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      have hsum : pq.1 + pq.2 = d := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : 1 < pq.1
      · rw [charMat_coeff_eq_zero_of_gt_one X (σ a) a h1, zero_mul]
      · rw [ih pq.2 (by omega), mul_zero]

/-- Exact leading coefficient (`coeff S.card`) of `∏_{i ∈ S} charMat X (σ i) i` is `1` if `σ` fixes
every `i ∈ S`, and `0` otherwise. -/
private theorem prod_charMat_coeff_card {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (∏ i ∈ S, charMat X (σ i) i).coeff S.card = if ∀ i ∈ S, σ i = i then 1 else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Polynomial.coeff_mul]
      have hsingle : ∀ pq ∈ Finset.antidiagonal (s.card + 1),
          pq ≠ (1, s.card) →
          (charMat X (σ a) a).coeff pq.1 * (∏ i ∈ s, charMat X (σ i) i).coeff pq.2 = 0 := by
        intro pq hpq hne
        have hsum : pq.1 + pq.2 = s.card + 1 := Finset.mem_antidiagonal.mp hpq
        by_cases hgt : 1 < pq.1
        · rw [charMat_coeff_eq_zero_of_gt_one X (σ a) a hgt, zero_mul]
        · have hlt : s.card < pq.2 := by
            have hne1 : pq.1 ≠ 1 := fun h => hne (Prod.ext h (by omega))
            omega
          rw [prod_charMat_coeff_zero_of_gt X σ s pq.2 hlt, mul_zero]
      rw [Finset.sum_eq_single (1, s.card) (fun pq hpq hne => hsingle pq hpq hne)
        (fun h => absurd (Finset.mem_antidiagonal.mpr (by omega)) h)]
      rw [charMat_coeff_one, ih]
      by_cases ha_fix : σ a = a
      · rw [ite_pos ha_fix, one_mul]
        by_cases hs_fix : ∀ i ∈ s, σ i = i
        · rw [ite_pos hs_fix, ite_pos]
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | his
          · exact ha_fix
          · exact hs_fix i his
        · rw [ite_neg hs_fix, ite_neg]
          intro hall; apply hs_fix; intro i hi; exact hall i (Finset.mem_insert_of_mem hi)
      · rw [ite_neg ha_fix, zero_mul, ite_neg]
        intro hall; exact ha_fix (hall a (Finset.mem_insert_self a s))

/-- `(charMat X).det` is monic of degree `n` (`coeff n = 1` and `coeff d = 0` for `d > n`). -/
theorem charMat_det_coeff_n {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    (charMat X).det.coeff n = 1 ∧ ∀ d : Nat, n < d → (charMat X).det.coeff d = 0 := by
  constructor
  · rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [map_one, one_smul]
      have hp := prod_charMat_coeff_card X (1 : Equiv.Perm (Fin n)) Finset.univ
      rw [hcard] at hp
      simpa using hp
    · intro σ _ hne
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
      have hp := prod_charMat_coeff_card X σ Finset.univ
      rw [hcard] at hp
      rw [hp]
      have hnot : ¬ ∀ i ∈ (Finset.univ : Finset (Fin n)), σ i = i := by
        intro hall; apply hne; ext i; exact congrArg Fin.val (hall i (Finset.mem_univ i))
      rw [ite_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d hd
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    have hcard : (Finset.univ : Finset (Fin n)).card < d := by simp [hd]
    rw [prod_charMat_coeff_zero_of_gt X σ Finset.univ d hcard, mul_zero]

/-- Constant term of `(charMat X).det` equals `(-1)^n * X.det`. -/
theorem charMat_det_coeff_zero {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    (charMat X).det.coeff 0 = (-1 : ℚ) ^ n * X.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hmap : ((charMat X).map (Polynomial.evalRingHom (0 : ℚ))) = -X := by
    ext i j
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, charMat_apply, Polynomial.eval_sub,
      Polynomial.eval_C, Matrix.neg_apply]
    by_cases h : i = j <;> simp [h]
  have hdet_map : (Polynomial.evalRingHom (0 : ℚ)) (charMat X).det =
      ((charMat X).map (Polynomial.evalRingHom (0 : ℚ))).det :=
    RingHom.map_det (Polynomial.evalRingHom (0 : ℚ)) (charMat X)
  change (Polynomial.evalRingHom (0 : ℚ)) (charMat X).det = _
  rw [hdet_map, hmap, Matrix.det_neg, Fintype.card_fin]

/-- Degree bound for entries of `(charMat X).adjugate`: `coeff d = 0` for `d ≥ n` (and when
`n > 0`, `coeff (n - 1)` is `1` on the diagonal and `0` off-diagonal). -/
theorem charMat_adjugate_coeff_high {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (∀ d : Nat, n ≤ d → ((charMat X).adjugate i j).coeff d = 0) ∧
    (0 < n → ((charMat X).adjugate i j).coeff (n - 1) = if i = j then 1 else 0) := by
  have hterm : ∀ (σ : Equiv.Perm (Fin n)) (d : Nat),
      (∏ k : Fin n, Matrix.updateRow (charMat X) j (Pi.single i 1) (σ k) k).coeff d =
      if σ i = j then (∏ k ∈ Finset.univ.erase i, charMat X (σ k) k).coeff d else 0 := by
    intro σ d
    by_cases hσ : σ i = j
    · rw [ite_pos hσ]
      congr 2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi1 : Matrix.updateRow (charMat X) j (Pi.single i 1) (σ i) i = 1 := by
        rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
      rw [hi1, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : σ k ≠ j := by
        intro heq; exact (Finset.mem_erase.mp hk).1 (σ.injective (heq.trans hσ.symm))
      exact congrFun (Matrix.updateRow_ne (M := charMat X) (b := Pi.single i 1) hne) k
    · rw [ite_neg hσ]
      have h0 : (∏ k : Fin n, Matrix.updateRow (charMat X) j (Pi.single i 1) (σ k) k :
          Polynomial ℚ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
        have hne : σ.symm j ≠ i := fun heq => hσ (by rw [← heq, Equiv.apply_symm_apply])
        exact Pi.single_eq_of_ne hne 1
      rw [h0, Polynomial.coeff_zero]
  constructor
  · intro d hd
    rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, hterm]
    by_cases hσ : σ i = j
    · rw [ite_pos hσ]
      have hcard : (Finset.univ.erase i : Finset (Fin n)).card < d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have : 0 < n := Fin.pos i
        omega
      rw [prod_charMat_coeff_zero_of_gt X σ _ d hcard, mul_zero]
    · rw [ite_neg hσ, mul_zero]
  · intro hn
    rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    by_cases hij : i = j
    · subst hij
      rw [ite_pos rfl]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · rw [map_one, one_smul, hterm, ite_pos (Equiv.Perm.one_apply i)]
        have hp := prod_charMat_coeff_card X (1 : Equiv.Perm (Fin n)) (Finset.univ.erase i)
        rw [hcard] at hp
        simpa using hp
      · intro σ _ hne
        rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, hterm]
        by_cases hσ : σ i = i
        · rw [ite_pos hσ]
          have hp := prod_charMat_coeff_card X σ (Finset.univ.erase i)
          rw [hcard] at hp; rw [hp]
          have hnot : ¬ ∀ k ∈ (Finset.univ.erase i : Finset (Fin n)), σ k = k := by
            intro hall; apply hne; ext k
            by_cases hki : k = i
            · exact congrArg Fin.val (by rw [hki, hσ]; rfl)
            · exact congrArg Fin.val (hall k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
          rw [ite_neg hnot, mul_zero]
        · rw [ite_neg hσ, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_neg hij]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, hterm]
      by_cases hσ : σ i = j
      · rw [ite_pos hσ]
        have hp := prod_charMat_coeff_card X σ (Finset.univ.erase i)
        rw [hcard] at hp; rw [hp]
        have hnot : ¬ ∀ k ∈ (Finset.univ.erase i : Finset (Fin n)), σ k = k := by
          intro hall
          have hjb : j ∈ (Finset.univ.erase i : Finset (Fin n)) :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          have hσj : σ j = j := hall j hjb
          exact hij (σ.injective (hσ.trans hσj.symm))
        rw [ite_neg hnot, mul_zero]
      · rw [ite_neg hσ, mul_zero]

/-- Faddeev–LeVerrier recurrence state `(A_k, c_k)` for `X : Matrix (Fin n) (Fin n) ℚ`:
`A_0 = I, c_0 = 1`; `c_{k+1} = -(1/(k+1)) * Tr(X * A_k)`, `A_{k+1} = X * A_k + c_{k+1} • I`. -/
def faddeevState {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    Nat → Matrix (Fin n) (Fin n) ℚ × ℚ
  | 0 => (1, 1)
  | k + 1 =>
      let prev := faddeevState X k
      let prod := X * prev.1
      let c := -((1 : ℚ) / ((k + 1 : Nat) : ℚ)) * Matrix.trace prod
      (prod + c • (1 : Matrix (Fin n) (Fin n) ℚ), c)

/-- Scalar Faddeev–LeVerrier coefficient `c_k`. -/
def faddeevCoeff {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (k : Nat) : ℚ :=
  (faddeevState X k).2

/-- Matrix Faddeev–LeVerrier iterate `A_k`. -/
def faddeevMat {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) (k : Nat) : Matrix (Fin n) (Fin n) ℚ :=
  (faddeevState X k).1

/-- Exact coefficient matching of `faddeevState X k` against `(charMat X).adjugate` and
`(charMat X).det`: for every `k ≤ n`, `faddeevCoeff X k = (charMat X).det.coeff (n - k)` and
(for `k < n`) `faddeevMat X k i j = ((charMat X).adjugate i j).coeff (n - 1 - k)`. -/
theorem faddeevState_spec {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    ∀ k : Nat, k ≤ n →
      faddeevCoeff X k = (charMat X).det.coeff (n - k) ∧
      (k < n → ∀ i j : Fin n,
        faddeevMat X k i j = ((charMat X).adjugate i j).coeff (n - 1 - k)) := by
  -- Extract coefficient equations from `charMat X * adj(charMat X) = det(charMat X) • I`.
  have hmul_coeff : ∀ (m : Nat) (i j : Fin n),
      (if m = 0 then (0 : ℚ) else ((charMat X).adjugate i j).coeff (m - 1)) -
      (∑ ℓ : Fin n, X i ℓ * ((charMat X).adjugate ℓ j).coeff m) =
      (if i = j then (charMat X).det.coeff m else 0) := by
    intro m i j
    have hmul := congrFun (congrFun (Matrix.mul_adjugate (charMat X)) i) j
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff m) hmul
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hcoeff
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hlhs : (∑ ℓ : Fin n, (charMat X i ℓ * (charMat X).adjugate ℓ j).coeff m) =
        (if m = 0 then (0 : ℚ) else ((charMat X).adjugate i j).coeff (m - 1)) -
        (∑ ℓ : Fin n, X i ℓ * ((charMat X).adjugate ℓ j).coeff m) := by
      have hterm : ∀ ℓ : Fin n,
          (charMat X i ℓ * (charMat X).adjugate ℓ j).coeff m =
          (if i = ℓ then
            (if m = 0 then 0 else ((charMat X).adjugate ℓ j).coeff (m - 1)) else 0) -
          X i ℓ * ((charMat X).adjugate ℓ j).coeff m := by
        intro ℓ
        rw [charMat_apply, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        by_cases h : i = ℓ
        · rw [ite_pos h, ite_pos h]
          cases m with
          | zero => simp
          | succ m' => simp [Polynomial.coeff_X_mul]
        · rw [ite_neg h, ite_neg h, zero_mul, Polynomial.coeff_zero]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro ℓ _ hne; exact ite_neg (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hlhs] at hcoeff
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, smul_eq_mul, mul_one] at hcoeff ⊢
      exact hcoeff
    · simp only [hij, ↓reduceIte, smul_zero, Polynomial.coeff_zero] at hcoeff ⊢
      exact hcoeff
  -- Extract Jacobi trace equation `(m + 1) * det.coeff (m + 1) = ∑ i, adj(i, i).coeff m`.
  have hjac_coeff : ∀ m : Nat,
      ((m + 1 : Nat) : ℚ) * (charMat X).det.coeff (m + 1) =
      ∑ i : Fin n, ((charMat X).adjugate i i).coeff m := by
    intro m
    have h := congrArg (fun p : Polynomial ℚ => p.coeff m) (jacobi_charMat_det_derivative X)
    rw [Polynomial.coeff_derivative, Matrix.trace, Polynomial.finsetSum_coeff] at h
    simpa [mul_comm] using h
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simp only [faddeevCoeff, faddeevState, Nat.sub_zero]
        exact (charMat_det_coeff_n X).1.symm
      · intro hn i j
        simp only [faddeevMat, faddeevState, Nat.sub_zero, Matrix.one_apply]
        exact ((charMat_adjugate_coeff_high X i j).2 hn).symm
  | succ k ih =>
      intro hkn
      obtain ⟨ih_c, ih_A⟩ := ih (by omega)
      have hkn' : k < n := by omega
      have hprevA := ih_A hkn'
      -- Step 1: Compute `Tr(X * A_k)` via `hmul_coeff` at `m = n - 1 - k`.
      have htr : Matrix.trace (X * faddeevMat X k) =
          -(((k + 1 : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1))) := by
        have hm_eq : n - 1 - k = n - (k + 1) := by omega
        have hsum_mul : Matrix.trace (X * faddeevMat X k) =
            ∑ i : Fin n, ∑ ℓ : Fin n, X i ℓ * ((charMat X).adjugate ℓ i).coeff (n - 1 - k) := by
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun ℓ _ => by rw [hprevA ℓ i]
        rw [hsum_mul]
        have hdiag : ∀ i : Fin n,
            (∑ ℓ : Fin n, X i ℓ * ((charMat X).adjugate ℓ i).coeff (n - 1 - k)) =
            (if n - 1 - k = 0 then (0 : ℚ)
              else ((charMat X).adjugate i i).coeff (n - 1 - k - 1)) -
            (charMat X).det.coeff (n - 1 - k) := by
          intro i
          have hm := hmul_coeff (n - 1 - k) i i
          rw [ite_pos rfl] at hm
          linarith
        simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        by_cases hm0 : n - 1 - k = 0
        · simp_rw [ite_pos hm0]
          rw [Finset.sum_const_zero, zero_sub]
          have hkn_eq : k + 1 = n := by omega
          have hsub0 : n - (k + 1) = 0 := by omega
          have hcast : (n : ℚ) = ((k + 1 : Nat) : ℚ) := by exact_mod_cast hkn_eq.symm
          rw [hm_eq, hsub0, hcast]
        · simp_rw [ite_neg hm0]
          have hsucc : (n - 1 - k - 1) + 1 = n - 1 - k := by omega
          have hj := hjac_coeff (n - 1 - k - 1)
          rw [hsucc] at hj
          rw [← hj, hm_eq]
          have hcast : ((n - (k + 1) : Nat) : ℚ) - (n : ℚ) = -((k + 1 : Nat) : ℚ) := by
            have hle : k + 1 ≤ n := hkn
            have hsub : ((n - (k + 1) : Nat) : ℚ) = (n : ℚ) - ((k + 1 : Nat) : ℚ) :=
              Nat.cast_sub hle
            rw [hsub]; ring
          have hgoal : ((n - (k + 1) : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1)) -
              (n : ℚ) * (charMat X).det.coeff (n - (k + 1)) =
              -(((k + 1 : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1))) := by
            calc ((n - (k + 1) : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1)) -
                  (n : ℚ) * (charMat X).det.coeff (n - (k + 1))
                = (((n - (k + 1) : Nat) : ℚ) - (n : ℚ)) * (charMat X).det.coeff (n - (k + 1)) := by
                    ring
              _ = -((k + 1 : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1)) := by rw [hcast]
              _ = -(((k + 1 : Nat) : ℚ) * (charMat X).det.coeff (n - (k + 1))) := by ring
          exact hgoal
      have hc_eq : faddeevCoeff X (k + 1) = (charMat X).det.coeff (n - (k + 1)) := by
        dsimp only [faddeevCoeff, faddeevState]
        change -((1 : ℚ) / ((k + 1 : Nat) : ℚ)) * Matrix.trace (X * faddeevMat X k) = _
        rw [htr]
        have hkne : ((k + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hkne]
      refine ⟨hc_eq, fun hlt i j => ?_⟩
      dsimp only [faddeevMat, faddeevState]
      change (X * faddeevMat X k + faddeevCoeff X (k + 1) • (1 : Matrix (Fin n) (Fin n) ℚ)) i j = _
      rw [hc_eq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      have hm_ne : n - 1 - k ≠ 0 := by omega
      have hsub_eq : n - 1 - k - 1 = n - 1 - (k + 1) := by omega
      have hm_eq : n - 1 - k = n - (k + 1) := by omega
      have hm := hmul_coeff (n - 1 - k) i j
      rw [ite_neg hm_ne, hsub_eq, hm_eq] at hm
      have hsum_eq : (∑ ℓ : Fin n, X i ℓ * faddeevMat X k ℓ j) =
          ∑ ℓ : Fin n, X i ℓ * ((charMat X).adjugate ℓ j).coeff (n - (k + 1)) := by
        refine Finset.sum_congr rfl fun ℓ _ => by rw [hprevA ℓ j, hm_eq]
      rw [hsum_eq]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, smul_eq_mul, mul_one] at hm ⊢; linarith
      · simp only [hij, ↓reduceIte, smul_zero] at hm ⊢; linarith

/-- **Faddeev–LeVerrier Determinant Identity (`faddeevCoeff_n_eq_det`):**
Over `ℚ`, `(-1)^n * faddeevCoeff X n = Matrix.det X` for every `n × n` matrix `X`. -/
theorem faddeevCoeff_n_eq_det {n : Nat} (X : Matrix (Fin n) (Fin n) ℚ) :
    (-1 : ℚ) ^ n * faddeevCoeff X n = Matrix.det X := by
  have h := (faddeevState_spec X n (Nat.le_refl n)).1
  rw [Nat.sub_self, charMat_det_coeff_zero] at h
  rw [h, ← mul_assoc, ← mul_pow]
  norm_num

-- Wire layout for the explicit `S_n`-equivariant Faddeev–LeVerrier circuit `detSymCircuit n`:
-- We index wires over a clean inductive `FaddeevWire n` type (with an explicit `Equiv` to `Fin`),
-- ensuring `S_n`-equivariance is structural and every gate has support size `≤ 3`.
private inductive FaddeevWire (n : Nat) where
  -- Input matrix entry `X_{i, j}` (`depth 0`).
  | inp (i j : Fin n)
  -- Iterate matrix entry `(A_k)_{i, j}` for `0 ≤ k ≤ n` (`depth 4 * k + 1`).
  | matA (k : Fin (n + 1)) (i j : Fin n)
  -- Product term `X_{i, ℓ} * (A_k)_{ℓ, j}` for `k < n` (`depth 4 * k + 2`).
  | prodTerm (k : Fin n) (i ℓ j : Fin n)
  -- Matrix product entry `(X * A_k)_{i, j} = ∑_ℓ X_{i, ℓ} * (A_k)_{ℓ, j}` (`depth 4 * k + 3`).
  | matProd (k : Fin n) (i j : Fin n)
  -- Trace `Tr(X * A_k) = ∑_i (X * A_k)_{i, i}` (`depth 4 * k + 4`).
  | traceVal (k : Fin n)
  -- Scalar coefficient `c_{k+1} = -(1/(k+1)) * Tr(X * A_k)` (`depth 4 * k + 5`? Wait:
  -- make `matA (k+1)` have depth `4*(k+1) + 1 = 4*k + 5`, no! Give step width `6`:
  -- `matA k`: `6*k + 1`, `prodTerm k`: `6*k + 2`, `matProd k`: `6*k + 3`,
  -- `traceVal k`: `6*k + 4`, `coeffC k`: `6*k + 5`, `matA (k+1)`: `6*k + 7`!).
  | coeffC (k : Fin n)
  -- Constant `1` (`depth 0`) and `0` (`depth 0`) for base `A_0 = I` and `n = 0`.
  | constOne
  | constZero
  -- Final output `(-1)^n * c_n` (or `1` if `n = 0`) (`depth 6 * n + 6`).
  | out
  deriving DecidableEq

private def FaddeevWire.depth {n : Nat} : FaddeevWire n → Nat
  | .constOne => 0
  | .constZero => 0
  | .inp _ _ => 0
  | .matA k _ _ => 6 * k.val + 1
  | .prodTerm k _ _ _ => 6 * k.val + 2
  | .matProd k _ _ => 6 * k.val + 3
  | .traceVal k => 6 * k.val + 4
  | .coeffC k => 6 * k.val + 5
  | .out => 6 * n + 6

private def FaddeevWire.act {n : Nat} (π : Equiv.Perm (Fin n)) : FaddeevWire n → FaddeevWire n
  | .constOne => .constOne
  | .constZero => .constZero
  | .inp i j => .inp (π i) (π j)
  | .matA k i j => .matA k (π i) (π j)
  | .prodTerm k i ℓ j => .prodTerm k (π i) (π ℓ) (π j)
  | .matProd k i j => .matProd k (π i) (π j)
  | .traceVal k => .traceVal k
  | .coeffC k => .coeffC k
  | .out => .out

private theorem FaddeevWire.act_one {n : Nat} (w : FaddeevWire n) :
    FaddeevWire.act 1 w = w := by
  cases w <;> rfl

private theorem FaddeevWire.act_mul {n : Nat} (π σ : Equiv.Perm (Fin n)) (w : FaddeevWire n) :
    FaddeevWire.act (π * σ) w = FaddeevWire.act π (FaddeevWire.act σ w) := by
  cases w <;> rfl

private theorem FaddeevWire.act_depth {n : Nat} (π : Equiv.Perm (Fin n)) (w : FaddeevWire n) :
    (FaddeevWire.act π w).depth = w.depth := by
  cases w <;> rfl

private def faddeevWireToSum (n : Nat) :
    FaddeevWire n ≃
      (Fin n × Fin n) ⊕
      (Fin (n + 1) × Fin n × Fin n) ⊕
      (Fin n × Fin n × Fin n × Fin n) ⊕
      (Fin n × Fin n × Fin n) ⊕
      Fin n ⊕ Fin n ⊕ Fin 3 where
  toFun
    | .inp i j => Sum.inl (i, j)
    | .matA k i j => Sum.inr (Sum.inl (k, i, j))
    | .prodTerm k i ℓ j => Sum.inr (Sum.inr (Sum.inl (k, i, ℓ, j)))
    | .matProd k i j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i, j))))
    | .traceVal k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | .coeffC k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .constOne => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))))
    | .constZero => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))))
    | .out => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))))
  invFun
    | Sum.inl (i, j) => .inp i j
    | Sum.inr (Sum.inl (k, i, j)) => .matA k i j
    | Sum.inr (Sum.inr (Sum.inl (k, i, ℓ, j))) => .prodTerm k i ℓ j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i, j)))) => .matProd k i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => .traceVal k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .coeffC k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩))))) => .constOne
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩))))) => .constZero
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩))))) => .out
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with ⟨i, j⟩ | (⟨k, i, j⟩ | (⟨k, i, ℓ, j⟩ | (⟨k, i, j⟩ | (k | (k | ⟨r, hr⟩)))))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · interval_cases r <;> rfl

private noncomputable instance instFintypeFaddeevWire (n : Nat) : Fintype (FaddeevWire n) :=
  Fintype.ofEquiv _ (faddeevWireToSum n).symm

private theorem card_faddeevWire (n : Nat) :
    Fintype.card (FaddeevWire n) =
      n * n + (n + 1) * (n * n) + n * (n * (n * n)) + n * (n * n) + n + n + 3 := by
  rw [Fintype.card_congr (faddeevWireToSum n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private noncomputable def faddeevWireEquivFin (n : Nat) :
    FaddeevWire n ≃ Fin (Fintype.card (FaddeevWire n)) :=
  Fintype.equivFin (FaddeevWire n)

private noncomputable def detGateOf (n : Nat) :
    FaddeevWire n → SymGate ℚ n (Fintype.card (FaddeevWire n))
  | .constOne => .const 1
  | .constZero => .const 0
  | .inp i j => .inp i j
  | .matA k i j =>
      if h0 : k.val = 0 then
        if i = j then .smul 1 (faddeevWireEquivFin n .constOne)
        else .smul 1 (faddeevWireEquivFin n .constZero)
      else
        have hk' : k.val - 1 < n := by omega
        if i = j then
          .add {faddeevWireEquivFin n (.matProd ⟨k.val - 1, hk'⟩ i j),
                faddeevWireEquivFin n (.coeffC ⟨k.val - 1, hk'⟩)}
        else
          .smul 1 (faddeevWireEquivFin n (.matProd ⟨k.val - 1, hk'⟩ i j))
  | .prodTerm k i ℓ j =>
      .mulPair (faddeevWireEquivFin n (.inp i ℓ))
        (faddeevWireEquivFin n (.matA ⟨k.val, by omega⟩ ℓ j))
  | .matProd k i j =>
      .add (Finset.univ.image fun ℓ : Fin n => faddeevWireEquivFin n (.prodTerm k i ℓ j))
  | .traceVal k =>
      .add (Finset.univ.image fun i : Fin n => faddeevWireEquivFin n (.matProd k i i))
  | .coeffC k =>
      .smul (-((1 : ℚ) / ((k.val + 1 : Nat) : ℚ))) (faddeevWireEquivFin n (.traceVal k))
  | .out =>
      if hn : n = 0 then
        .smul 1 (faddeevWireEquivFin n .constOne)
      else
        .smul ((-1 : ℚ) ^ n) (faddeevWireEquivFin n (.coeffC ⟨n - 1, by omega⟩))

/-- **Explicit `S_n`-Equivariant Faddeev–LeVerrier Circuit (`detSymCircuit n`):**
Computes `Matrix.det X` over `ℚ` with polynomial size `O(n^4)`, formal degree `≤ n + 1`,
and constant gate support width `≤ 3`. -/
noncomputable def detSymCircuit (n : Nat) : SymAlgCircuit ℚ n :=
  let e := faddeevWireEquivFin n
  let actPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin (Fintype.card (FaddeevWire n))) :=
    fun π =>
      { toFun := fun g => e (FaddeevWire.act π (e.symm g))
        invFun := fun g => e (FaddeevWire.act π⁻¹ (e.symm g))
        left_inv := fun g => by
          simp [← FaddeevWire.act_mul, FaddeevWire.act_one]
        right_inv := fun g => by
          simp [← FaddeevWire.act_mul, FaddeevWire.act_one] }
  { size := Fintype.card (FaddeevWire n)
    gates := fun g => detGateOf n (e.symm g)
    depth := fun g => (e.symm g).depth
    depth_smul := fun g c u hg => by
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | prodTerm _ _ _ _ | matProd _ _ _ | traceVal _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          by_cases h0 : k.val = 0
          · rw [dite_eq_left_of_eq_true (eq_true h0)] at hg
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg; simp [e, FaddeevWire.depth]
            · rw [ite_neg hij] at hg; cases hg; simp [e, FaddeevWire.depth]
          · rw [dite_eq_right_of_eq_false (eq_false h0)] at hg
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
            · rw [ite_neg hij] at hg; cases hg
              simp only [e, Equiv.symm_apply_apply, FaddeevWire.depth]; omega
      | coeffC k =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
          simp [e, FaddeevWire.depth]
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          by_cases hn : n = 0
          · rw [dite_eq_left_of_eq_true (eq_true hn)] at hg; cases hg; simp [e, FaddeevWire.depth]
          · rw [dite_eq_right_of_eq_false (eq_false hn)] at hg; cases hg
            simp only [e, Equiv.symm_apply_apply, FaddeevWire.depth]; omega
    depth_add := fun g S hg u hu => by
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | prodTerm _ _ _ _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          by_cases h0 : k.val = 0
          · rw [dite_eq_left_of_eq_true (eq_true h0)] at hg
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
            · rw [ite_neg hij] at hg; cases hg
          · rw [dite_eq_right_of_eq_false (eq_false h0)] at hg
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
              rcases Finset.mem_insert.mp hu with rfl | h2
              · simp only [e, Equiv.symm_apply_apply, FaddeevWire.depth]; omega
              · rw [Finset.mem_singleton.mp h2]
                simp only [e, Equiv.symm_apply_apply, FaddeevWire.depth]; omega
            · rw [ite_neg hij] at hg; cases hg
      | matProd k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
          obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu
          simp [e, FaddeevWire.depth]
      | traceVal k =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          simp [e, FaddeevWire.depth]
    depth_mul := fun g u v hg => by
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | matProd _ _ _ | traceVal _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | prodTerm k i ℓ j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
          simp [e, FaddeevWire.depth]
    out := e .out
    act := actPerm
    act_one := by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id]
      rw [FaddeevWire.act_one, e.apply_symm_apply]
    act_mul := fun π σ => by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp]
      rw [e.symm_apply_apply, FaddeevWire.act_mul]
    act_out := fun π => by
      dsimp only [actPerm, Equiv.coe_fn_mk]
      rw [e.symm_apply_apply]; rfl
    act_depth := fun π g => by
      dsimp only [actPerm, Equiv.coe_fn_mk]
      rw [e.symm_apply_apply, FaddeevWire.act_depth]
    act_const := fun π g c hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g with
      | constOne => rw [hw] at hg; exact hg
      | constZero => rw [hw] at hg; exact hg
      | inp _ _ | prodTerm _ _ _ _ | matProd _ _ _ | traceVal _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
    act_inp := fun π g i j hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g with
      | inp i' j' =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg; rfl
      | constOne | constZero | prodTerm _ _ _ _ | matProd _ _ _ | traceVal _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i' j' =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
    act_smul := fun π g c u hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | prodTerm _ _ _ _ | matProd _ _ _ | traceVal _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢
          by_cases h0 : k.val = 0
          · rw [dite_eq_left_of_eq_true (eq_true h0)] at hg ⊢
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
              rw [ite_pos (congrArg π hij)]; simp [e, FaddeevWire.act]
            · rw [ite_neg hij] at hg; cases hg
              rw [ite_neg (fun h => hij (π.injective h))]; simp [e, FaddeevWire.act]
          · rw [dite_eq_right_of_eq_false (eq_false h0)] at hg ⊢
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
            · rw [ite_neg hij] at hg; cases hg
              rw [ite_neg (fun h => hij (π.injective h))]; simp [e, FaddeevWire.act]
      | coeffC k =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢; cases hg
          simp [e, FaddeevWire.act]
      | out =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢
          by_cases hn : n = 0
          · rw [dite_eq_left_of_eq_true (eq_true hn)] at hg ⊢; cases hg; simp [e, FaddeevWire.act]
          · rw [dite_eq_right_of_eq_false (eq_false hn)] at hg ⊢; cases hg; simp [e, FaddeevWire.act]
    act_add := fun π g S hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | prodTerm _ _ _ _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢
          by_cases h0 : k.val = 0
          · rw [dite_eq_left_of_eq_true (eq_true h0)] at hg
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
            · rw [ite_neg hij] at hg; cases hg
          · rw [dite_eq_right_of_eq_false (eq_false h0)] at hg ⊢
            by_cases hij : i = j
            · rw [ite_pos hij] at hg; cases hg
              rw [ite_pos (congrArg π hij)]
              congr 1; ext w
              simp [e, FaddeevWire.act]
            · rw [ite_neg hij] at hg; cases hg
      | matProd k i j =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢; cases hg
          congr 1; ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
            e, Equiv.symm_apply_apply, FaddeevWire.act]
          constructor
          · rintro ⟨ℓ, rfl⟩; exact ⟨π.symm ℓ, by simp⟩
          · rintro ⟨ℓ, rfl⟩; exact ⟨π ℓ, rfl⟩
      | traceVal k =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢; cases hg
          congr 1; ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
            e, Equiv.symm_apply_apply, FaddeevWire.act]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨π.symm i, by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨π i, rfl⟩
    act_mulPair := fun π g u v hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g with
      | constOne | constZero | inp _ _ | matProd _ _ _ | traceVal _ | coeffC _ =>
          rw [hw] at hg; dsimp only [detGateOf] at hg; cases hg
      | matA k i j =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | out =>
          rw [hw] at hg; dsimp only [detGateOf] at hg
          split_ifs at hg
      | prodTerm k i ℓ j =>
          rw [hw] at hg; dsimp only [detGateOf, FaddeevWire.act] at hg ⊢; cases hg
          left; simp [e, FaddeevWire.act] }

/-- Exact evaluation of `detSymCircuit n`: `(detSymCircuit n).eval X = Matrix.det X`. -/
theorem detSymCircuit_eval (n : Nat) (X : Matrix (Fin n) (Fin n) ℚ) :
    (detSymCircuit n).eval X = Matrix.det X := by
  let C := detSymCircuit n
  let e := faddeevWireEquivFin n
  have hconst1 : C.evalGate X (e .constOne) = 1 :=
    C.evalGate_const X (by simp [C, detSymCircuit, detGateOf, e])
  have hconst0 : C.evalGate X (e .constZero) = 0 :=
    C.evalGate_const X (by simp [C, detSymCircuit, detGateOf, e])
  have hinp : ∀ i j : Fin n, C.evalGate X (e (.inp i j)) = X i j := fun i j =>
    C.evalGate_inp X (by simp [C, detSymCircuit, detGateOf, e])
  have hmatP_of_A : ∀ (k : Nat) (hkn : k < n),
      (∀ i j : Fin n, C.evalGate X (e (.matA ⟨k, by omega⟩ i j)) = faddeevMat X k i j) →
      (∀ i j : Fin n, C.evalGate X (e (.matProd ⟨k, hkn⟩ i j)) = (X * faddeevMat X k) i j) ∧
      C.evalGate X (e (.coeffC ⟨k, hkn⟩)) = faddeevCoeff X (k + 1) := by
    intro k hkn hA
    have hprodT : ∀ i ℓ j : Fin n,
        C.evalGate X (e (.prodTerm ⟨k, hkn⟩ i ℓ j)) = X i ℓ * faddeevMat X k ℓ j := fun i ℓ j => by
      have hg : C.gates (e (.prodTerm ⟨k, hkn⟩ i ℓ j)) =
          .mulPair (e (.inp i ℓ)) (e (.matA ⟨k, by omega⟩ ℓ j)) := by
        simp [C, detSymCircuit, detGateOf, e]
      rw [C.evalGate_mulPair X hg, hinp, hA]
    have hmatP : ∀ i j : Fin n,
        C.evalGate X (e (.matProd ⟨k, hkn⟩ i j)) = (X * faddeevMat X k) i j := fun i j => by
      have hg : C.gates (e (.matProd ⟨k, hkn⟩ i j)) =
          .add (Finset.univ.image fun ℓ : Fin n => e (.prodTerm ⟨k, hkn⟩ i ℓ j)) := by
        dsimp only [C, detSymCircuit, e]; rw [Equiv.symm_apply_apply]; rfl
      rw [C.evalGate_add X hg, Finset.sum_image (f := C.evalGate X)
        (g := fun ℓ : Fin n => e (.prodTerm ⟨k, hkn⟩ i ℓ j))
        (fun a _ b _ hab => by have := e.injective hab; cases this; rfl), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun ℓ _ => hprodT i ℓ j
    refine ⟨hmatP, ?_⟩
    have htr : C.evalGate X (e (.traceVal ⟨k, hkn⟩)) = Matrix.trace (X * faddeevMat X k) := by
      have hg : C.gates (e (.traceVal ⟨k, hkn⟩)) =
          .add (Finset.univ.image fun i : Fin n => e (.matProd ⟨k, hkn⟩ i i)) := by
        dsimp only [C, detSymCircuit, e]; rw [Equiv.symm_apply_apply]; rfl
      rw [C.evalGate_add X hg, Finset.sum_image (f := C.evalGate X)
        (g := fun i : Fin n => e (.matProd ⟨k, hkn⟩ i i))
        (fun a _ b _ hab => by have := e.injective hab; cases this; rfl), Matrix.trace]
      exact Finset.sum_congr rfl fun i _ => hmatP i i
    have hgC : C.gates (e (.coeffC ⟨k, hkn⟩)) =
        .smul (-((1 : ℚ) / ((k + 1 : Nat) : ℚ))) (e (.traceVal ⟨k, hkn⟩)) := by
      simp [C, detSymCircuit, detGateOf, e]
    rw [C.evalGate_smul X hgC, htr]; rfl
  have hind : ∀ (k : Nat) (hk : k ≤ n),
      (∀ i j : Fin n, C.evalGate X (e (.matA ⟨k, by omega⟩ i j)) = faddeevMat X k i j) ∧
      (∀ hk' : k < n, C.evalGate X (e (.coeffC ⟨k, hk'⟩)) = faddeevCoeff X (k + 1)) := by
    intro k; induction k with
    | zero =>
        intro _
        have hA0 : ∀ i j : Fin n,
            C.evalGate X (e (.matA ⟨0, Nat.zero_lt_succ n⟩ i j)) = faddeevMat X 0 i j := by
          intro i j; dsimp only [faddeevMat, faddeevState, Matrix.one_apply]
          by_cases hij : i = j
          · rw [ite_pos hij]
            have hg : C.gates (e (.matA ⟨0, Nat.zero_lt_succ n⟩ i j)) = .smul 1 (e .constOne) := by
              simp [C, detSymCircuit, detGateOf, e, hij]
            rw [C.evalGate_smul X hg, hconst1, one_mul]
          · rw [ite_neg hij]
            have hg : C.gates (e (.matA ⟨0, Nat.zero_lt_succ n⟩ i j)) = .smul 1 (e .constZero) := by
              simp [C, detSymCircuit, detGateOf, e, hij]
            rw [C.evalGate_smul X hg, hconst0, mul_zero]
        exact ⟨hA0, fun hk0 => (hmatP_of_A 0 hk0 hA0).2⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih_A, ih_C⟩ := ih (by omega)
        have hkn : k < n := by omega
        have hmatP_prev := (hmatP_of_A k hkn ih_A).1
        have hA_succ : ∀ i j : Fin n,
            C.evalGate X (e (.matA ⟨k + 1, by omega⟩ i j)) = faddeevMat X (k + 1) i j := by
          intro i j
          change C.evalGate X (e (.matA ⟨k + 1, by omega⟩ i j)) =
            (X * faddeevMat X k + faddeevCoeff X (k + 1) • (1 : Matrix (Fin n) (Fin n) ℚ)) i j
          rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
          by_cases hij : i = j
          · rw [ite_pos hij, smul_eq_mul, mul_one]
            have hg : C.gates (e (.matA ⟨k + 1, by omega⟩ i j)) =
                .add {e (.matProd ⟨k, hkn⟩ i j), e (.coeffC ⟨k, hkn⟩)} := by
              dsimp only [C, detSymCircuit, e]; rw [Equiv.symm_apply_apply]; dsimp only [detGateOf]
              rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k)), ite_pos hij]; rfl
            have hne : e (.matProd ⟨k, hkn⟩ i j) ≠ e (.coeffC ⟨k, hkn⟩) := fun heq => by
              have := e.injective heq; cases this
            rw [C.evalGate_add X hg]
            have hpair : (∑ u ∈ ({e (.matProd ⟨k, hkn⟩ i j), e (.coeffC ⟨k, hkn⟩)} :
                Finset (Fin (Fintype.card (FaddeevWire n)))), C.evalGate X u) =
                C.evalGate X (e (.matProd ⟨k, hkn⟩ i j)) + C.evalGate X (e (.coeffC ⟨k, hkn⟩)) :=
              Finset.sum_pair hne
            exact hpair.trans (by rw [hmatP_prev i j, ih_C hkn])
          · rw [ite_neg hij, smul_zero, add_zero]
            have hg : C.gates (e (.matA ⟨k + 1, by omega⟩ i j)) =
                .smul 1 (e (.matProd ⟨k, hkn⟩ i j)) := by
              simp [C, detSymCircuit, detGateOf, e, hij]
            rw [C.evalGate_smul X hg, one_mul, hmatP_prev i j]
        exact ⟨hA_succ, fun hk' => (hmatP_of_A (k + 1) hk' hA_succ).2⟩
  change C.evalGate X (e .out) = Matrix.det X
  cases n with
  | zero =>
      have hg : C.gates (e .out) = .smul 1 (e .constOne) := by
        simp [C, detSymCircuit, detGateOf, e]
      rw [C.evalGate_smul X hg, hconst1, one_mul]; exact Matrix.det_isEmpty.symm
  | succ n' =>
      have hg : C.gates (e .out) =
          .smul ((-1 : ℚ) ^ (n' + 1)) (e (.coeffC ⟨n', Nat.lt_succ_self n'⟩)) := by
        simp [C, detSymCircuit, detGateOf, e]
      rw [C.evalGate_smul X hg, (hind n' (Nat.le_succ n')).2 (Nat.lt_succ_self n')]
      exact faddeevCoeff_n_eq_det X

/-- Polynomial size bound for `detSymCircuit n`: `size ≤ 7 * (n + 1) ^ 4`. -/
theorem detSymCircuit_size_le (n : Nat) : (detSymCircuit n).size ≤ 7 * (n + 1) ^ 4 := by
  dsimp only [detSymCircuit]
  rw [card_faddeevWire]
  have h1 : n * n ≤ (n + 1) ^ 4 := by nlinarith
  have h2 : (n + 1) * (n * n) ≤ (n + 1) ^ 4 := by nlinarith
  have h3 : n * (n * (n * n)) ≤ (n + 1) ^ 4 := by nlinarith
  have h4 : n * (n * n) ≤ (n + 1) ^ 4 := by nlinarith
  have h5 : n + n + 3 ≤ 3 * (n + 1) ^ 4 := by nlinarith
  omega

/-- Formal degree bound for `detSymCircuit n`: `formalDeg ≤ n + 1`. -/
theorem detSymCircuit_formalDeg_le (n : Nat) : (detSymCircuit n).formalDeg ≤ n + 1 := by
  let C := detSymCircuit n
  let e := faddeevWireEquivFin n
  have hgateDeg_const : ∀ {g : Fin C.size} {c : ℚ}, C.gates g = .const c → C.gateDeg g = 0 := by
    intro g c hg; rw [SymAlgCircuit.gateDeg]
    split
    · rfl
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
  have hgateDeg_inp : ∀ {g : Fin C.size} {i j : Fin n}, C.gates g = .inp i j → C.gateDeg g = 1 := by
    intro g i j hg; rw [SymAlgCircuit.gateDeg]
    split
    · cases hg.symm.trans ‹_›
    · rfl
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
  have hgateDeg_smul : ∀ {g : Fin C.size} {c : ℚ} {u : Fin C.size},
      C.gates g = .smul c u → C.gateDeg g = C.gateDeg u := by
    intro g c u hg; rw [SymAlgCircuit.gateDeg]
    split
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · rename_i _ _ h'; cases hg.symm.trans h'; rfl
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
  have hgateDeg_add : ∀ {g : Fin C.size} {S : Finset (Fin C.size)},
      C.gates g = .add S → C.gateDeg g = S.sup C.gateDeg := by
    intro g S hg; rw [SymAlgCircuit.gateDeg]
    split
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · rename_i S' hS'
      have hEq : S' = S := by cases hg.symm.trans hS'; rfl
      subst hEq
      exact Finset.sup_attach S' C.gateDeg
    · cases hg.symm.trans ‹_›
  have hgateDeg_mul : ∀ {g : Fin C.size} {u v : Fin C.size},
      C.gates g = .mulPair u v → C.gateDeg g = C.gateDeg u + C.gateDeg v := by
    intro g u v hg; rw [SymAlgCircuit.gateDeg]
    split
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · cases hg.symm.trans ‹_›
    · rename_i _ _ h'; cases hg.symm.trans h'; rfl
  have hdeg_le : ∀ (d : Nat) (g : Fin C.size), C.depth g ≤ d →
      C.gateDeg g ≤
        match e.symm g with
        | .constOne => 0
        | .constZero => 0
        | .inp _ _ => 1
        | .matA k _ _ => k.val
        | .prodTerm k _ _ _ => k.val + 1
        | .matProd k _ _ => k.val + 1
        | .traceVal k => k.val + 1
        | .coeffC k => k.val + 1
        | .out => n := by
    intro d
    induction d with
    | zero =>
        intro g hd
        cases hw : e.symm g with
        | constOne =>
            rw [hgateDeg_const (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | constZero =>
            rw [hgateDeg_const (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | inp i j =>
            rw [hgateDeg_inp (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | matA k i j | prodTerm k i _ j | matProd k i j | traceVal k | coeffC k | out =>
            have : (e.symm g).depth ≤ 0 := hd
            rw [hw] at this; simp [FaddeevWire.depth] at this
    | succ d ih =>
        intro g hd
        cases hw : e.symm g with
        | constOne => rw [hgateDeg_const (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | constZero => rw [hgateDeg_const (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | inp i j => rw [hgateDeg_inp (by dsimp only [C, detSymCircuit]; rw [hw]; rfl)]
        | matA k i j =>
            by_cases h0 : k.val = 0
            · by_cases hij : i = j
              · have hg : C.gates g = .smul 1 (e .constOne) := by
                  dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                  rw [dite_eq_left_of_eq_true (eq_true h0), ite_pos hij]
                rw [hgateDeg_smul hg]
                have h1 := ih (e .constOne) (by have := C.depth_smul g 1 _ hg; omega)
                simp only [e.symm_apply_apply] at h1; omega
              · have hg : C.gates g = .smul 1 (e .constZero) := by
                  dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                  rw [dite_eq_left_of_eq_true (eq_true h0), ite_neg hij]
                rw [hgateDeg_smul hg]
                have h1 := ih (e .constZero) (by have := C.depth_smul g 1 _ hg; omega)
                simp only [e.symm_apply_apply] at h1; omega
            · have hk' : k.val - 1 < n := by omega
              by_cases hij : i = j
              · have hg : C.gates g =
                    .add {e (.matProd ⟨k.val - 1, hk'⟩ i j), e (.coeffC ⟨k.val - 1, hk'⟩)} := by
                  dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                  rw [dite_eq_right_of_eq_false (eq_false h0), ite_pos hij]; rfl
                rw [hgateDeg_add hg]
                refine Finset.sup_le fun u hu => ?_
                have hdu := C.depth_add g _ hg u hu
                have h1 := ih u (by omega)
                rcases Finset.mem_insert.mp hu with rfl | h2
                · simp only [e.symm_apply_apply] at h1
                  have h1' : C.gateDeg (e (.matProd ⟨k.val - 1, hk'⟩ i j)) ≤ k.val - 1 + 1 := h1
                  dsimp only; omega
                · rw [Finset.mem_singleton.mp h2] at h1 ⊢
                  simp only [e.symm_apply_apply] at h1
                  have h1' : C.gateDeg (e (.coeffC ⟨k.val - 1, hk'⟩)) ≤ k.val - 1 + 1 := h1
                  dsimp only; omega
              · have hg : C.gates g = .smul 1 (e (.matProd ⟨k.val - 1, hk'⟩ i j)) := by
                  dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                  rw [dite_eq_right_of_eq_false (eq_false h0), ite_neg hij]
                rw [hgateDeg_smul hg]
                have h1 := ih (e (.matProd ⟨k.val - 1, hk'⟩ i j))
                  (by have := C.depth_smul g 1 _ hg; omega)
                simp only [e.symm_apply_apply] at h1
                have h1' : C.gateDeg (e (.matProd ⟨k.val - 1, hk'⟩ i j)) ≤ k.val - 1 + 1 := h1
                dsimp only; omega
        | prodTerm k i ℓ j =>
            have hke : k.val < n + 1 := by omega
            have hg : C.gates g =
                .mulPair (e (.inp i ℓ)) (e (.matA ⟨k.val, hke⟩ ℓ j)) := by
              dsimp only [C, detSymCircuit]; rw [hw]; rfl
            rw [hgateDeg_mul hg]
            have hduv := C.depth_mul g _ _ hg
            have h1 := ih (e (.inp i ℓ)) (by omega)
            have h2 := ih (e (.matA ⟨k.val, hke⟩ ℓ j)) (by omega)
            simp only [e.symm_apply_apply] at h1 h2
            have h1' : C.gateDeg (e (.inp i ℓ)) ≤ 1 := h1
            have h2' : C.gateDeg (e (.matA ⟨k.val, hke⟩ ℓ j)) ≤ k.val := h2
            change C.gateDeg (e (.inp i ℓ)) + C.gateDeg (e (.matA ⟨k.val, hke⟩ ℓ j)) ≤ k.val + 1
            omega
        | matProd k i j =>
            have hg : C.gates g =
                .add (Finset.univ.image fun ℓ : Fin n => e (.prodTerm k i ℓ j)) := by
              dsimp only [C, detSymCircuit]; rw [hw]; rfl
            rw [hgateDeg_add hg]
            refine Finset.sup_le fun u hu => ?_
            have hdu := C.depth_add g _ hg u hu
            obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu
            have h1 := ih (e (.prodTerm k i ℓ j)) (by omega)
            simpa [e] using h1
        | traceVal k =>
            have hg : C.gates g =
                .add (Finset.univ.image fun i : Fin n => e (.matProd k i i)) := by
              dsimp only [C, detSymCircuit]; rw [hw]; rfl
            rw [hgateDeg_add hg]
            refine Finset.sup_le fun u hu => ?_
            have hdu := C.depth_add g _ hg u hu
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            have h1 := ih (e (.matProd k i i)) (by omega)
            simpa [e] using h1
        | coeffC k =>
            have hg : C.gates g =
                .smul (-((1 : ℚ) / ((k.val + 1 : Nat) : ℚ))) (e (.traceVal k)) := by
              dsimp only [C, detSymCircuit]; rw [hw]; rfl
            rw [hgateDeg_smul hg]
            have h1 := ih (e (.traceVal k)) (by have := C.depth_smul g _ _ hg; omega)
            simpa [e] using h1
        | out =>
            by_cases hn : n = 0
            · have hg : C.gates g = .smul 1 (e .constOne) := by
                dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                rw [dite_eq_left_of_eq_true (eq_true hn)]
              rw [hgateDeg_smul hg]
              have h1 := ih (e .constOne) (by have := C.depth_smul g 1 _ hg; omega)
              simp only [e.symm_apply_apply] at h1; omega
            · have hg : C.gates g =
                  .smul ((-1 : ℚ) ^ n) (e (.coeffC ⟨n - 1, by omega⟩)) := by
                dsimp only [C, detSymCircuit]; rw [hw]; dsimp only [detGateOf]
                rw [dite_eq_right_of_eq_false (eq_false hn)]
              rw [hgateDeg_smul hg]
              have h1 := ih (e (.coeffC ⟨n - 1, by omega⟩))
                (by have := C.depth_smul g _ _ hg; omega)
              simp only [e.symm_apply_apply] at h1
              have h1' : C.gateDeg (e (.coeffC ⟨n - 1, by omega⟩)) ≤ n - 1 + 1 := h1
              dsimp only; omega
  have hout := hdeg_le (C.depth C.out) C.out (Nat.le_refl _)
  have hout_w : e.symm C.out = .out := by simp [C, detSymCircuit, e]
  rw [hout_w] at hout
  exact Nat.le_trans hout (Nat.le_succ n)

/-- Every gate of `detSymCircuit n` has `S_n`-support of size `≤ 3` (`HasSupportWidth _ 3`). -/
theorem detSymCircuit_supportWidth_le_three (n : Nat) :
    (detSymCircuit n).HasSupportWidth 3 := by
  intro g
  let e := faddeevWireEquivFin n
  cases hw : e.symm g with
  | constOne | constZero | traceVal _ | coeffC _ | out =>
      refine ⟨∅, by simp, fun π _ _ => ?_⟩
      change e (FaddeevWire.act π (e.symm g)) = g
      rw [hw]; dsimp only [FaddeevWire.act]; rw [← hw]; exact e.apply_symm_apply g
  | inp i j | matA _ i j | matProd _ i j =>
      refine ⟨{i, j}, ?_, fun π _ hfix => ?_⟩
      · exact Nat.le_trans (Finset.card_insert_le _ _) (by simp)
      · have hi := hfix i (Finset.mem_insert_self i {j})
        have hj := hfix j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        change e (FaddeevWire.act π (e.symm g)) = g
        rw [hw]; dsimp only [FaddeevWire.act]; rw [hi, hj, ← hw]; exact e.apply_symm_apply g
  | prodTerm k i ℓ j =>
      refine ⟨{i, ℓ, j}, ?_, fun π _ hfix => ?_⟩
      · exact Nat.le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (Nat.le_trans (Finset.card_insert_le _ _) (by simp)))
      · have hi := hfix i (by simp)
        have hℓ := hfix ℓ (by simp)
        have hj := hfix j (by simp)
        change e (FaddeevWire.act π (e.symm g)) = g
        rw [hw]; dsimp only [FaddeevWire.act]; rw [hi, hℓ, hj, ← hw]; exact e.apply_symm_apply g

/-- **Upper Bound `Det ∈ Sym-VP` (`det_in_symVP`, Dawar–Pago–Seppelt *ITCS '26*, `arXiv:2502.06740`):**
The determinant family `Matrix.det` over `ℚ` lies in `Sym-VP`, computed by the explicit
`S_n`-equivariant Faddeev–LeVerrier circuit `detSymCircuit n` of size `≤ 7 * (n + 1)^4`,
formal degree `≤ n + 1`, and constant gate support width `≤ 3`. -/
theorem det_in_symVP :
    InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) := by
  refine ⟨7, 4, fun n => ⟨detSymCircuit n, detSymCircuit_eval n, detSymCircuit_size_le n, ?_, ?_⟩⟩
  · have h := detSymCircuit_formalDeg_le n
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpoly : n + 1 ≤ 7 * (n + 1) ^ 4 := by
      calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ h1
        _ = (n + 1) ^ 4 := by ring
        _ ≤ 7 * (n + 1) ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
    omega
  · intro hn g
    obtain ⟨S, hSc, hSg⟩ := detSymCircuit_supportWidth_le_three n g
    exact ⟨S, by omega, hSg⟩

/-! ## Section 3: Cubic `CFI` Bipartite Matrix & Exact Fourier–Walsh Permanent Gap -/

open PNP.Urquhart87ExpanderTseitinCore

private theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_one_add_one (b : ZMod 2) : b + 1 + 1 = b := by
  rcases zmod2_cases b with rfl | rfl <;> decide

private theorem zmod2_sgn_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℚ) else -1) =
      (if a = 0 then (1 : ℚ) else -1) * (if b = 0 then (1 : ℚ) else -1) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

-- Local incidence bijection `Fin 3 ≃ H.incEdges v` for a `3`-regular `UrqGraph`.
private noncomputable def reg3IncEquiv (H : UrqGraph) (hreg : H.IsRegular 3)
    (v : Fin H.numV) : Fin 3 ≃ H.incEdges v :=
  ((Fintype.equivFin (H.incEdges v)).trans
    (finCongr (by rw [Fintype.card_coe]; exact hreg v))).symm

-- The `4` parity-constrained triples `α ∈ (ZMod 2)^3` with `α 0 + α 1 + α 2 = p`.
private def parityPat (p : ZMod 2) : Fin 4 → Fin 3 → ZMod 2
  | ⟨0, _⟩ => ![0, 0, p]
  | ⟨1, _⟩ => ![0, 1, p + 1]
  | ⟨2, _⟩ => ![1, 0, p + 1]
  | ⟨3, _⟩ => ![1, 1, p]

-- Flipping port `r : Fin 3` bijectively maps `parityPat p` to `parityPat (p + 1)`.
private def flipPatIdx (r : Fin 3) : Equiv.Perm (Fin 4) :=
  match r with
  | ⟨0, _⟩ =>
      { toFun := fun a => ⟨(a.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
        invFun := fun a => ⟨(a.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
        left_inv := fun a => by fin_cases a <;> decide
        right_inv := fun a => by fin_cases a <;> decide }
  | ⟨1, _⟩ =>
      { toFun := fun a => ⟨a.val ^^^ 1, by fin_cases a <;> decide⟩
        invFun := fun a => ⟨a.val ^^^ 1, by fin_cases a <;> decide⟩
        left_inv := fun a => by fin_cases a <;> decide
        right_inv := fun a => by fin_cases a <;> decide }
  | ⟨2, _⟩ => Equiv.refl (Fin 4)

private theorem parityPat_flipPatIdx (p : ZMod 2) (r : Fin 3) (a : Fin 4) (q : Fin 3) :
    parityPat (p + 1) (flipPatIdx r a) q = parityPat p a q + if q = r then 1 else 0 := by
  rcases zmod2_cases p with rfl | rfl <;> fin_cases r <;> fin_cases a <;> fin_cases q <;> decide

-- Local `4 × 4` block permanent for `3` `(port, bit)` columns + `1` all-ones dummy column.
private def localBlockMat (p : ZMod 2) (cols : Fin 3 → Fin 3 × ZMod 2) :
    Matrix (Fin 4) (Fin 4) ℚ :=
  fun a c =>
    if hc : c.val < 3 then
      let pb := cols ⟨c.val, hc⟩
      if parityPat p a pb.1 = pb.2 then 1 else 0
    else 1

-- Helper: explicit `4 × 4` permanent for the canonical port ordering `cols i = (i, b i)`.
private theorem localBlockMat_perm_diff_canon (b0 b1 b2 : ZMod 2) :
    (localBlockMat 0 ![(0, b0), (1, b1), (2, b2)]).permanent -
      (localBlockMat 1 ![(0, b0), (1, b1), (2, b2)]).permanent =
      if b0 + b1 + b2 = 0 then (2 : ℚ) else -2 := by
  let cols : Fin 3 → Fin 3 × ZMod 2 := ![(0, b0), (1, b1), (2, b2)]
  let localZ : ZMod 2 → Matrix (Fin 4) (Fin 4) ℤ := fun p a c =>
    if hc : c.val < 3 then
      if parityPat p a (cols ⟨c.val, hc⟩).1 = (cols ⟨c.val, hc⟩).2 then 1 else 0
    else 1
  have hcast : ∀ p : ZMod 2, ((localZ p).permanent : ℚ) = (localBlockMat p cols).permanent := by
    intro p
    rw [Matrix.permanent, Matrix.permanent, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    dsimp only [localZ, localBlockMat]
    by_cases hc : c.val < 3
    · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
      by_cases hp : parityPat p (σ c) (cols ⟨c.val, hc⟩).1 = (cols ⟨c.val, hc⟩).2 <;> simp [hp]
    · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]; simp
  rw [← hcast 0, ← hcast 1, ← Int.cast_sub]
  rcases zmod2_cases b0 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
    rcases zmod2_cases b2 with rfl | rfl
  · have h : (localZ 0).permanent - (localZ 1).permanent = 2 := by decide
    rw [h]; simp
  · have h : (localZ 0).permanent - (localZ 1).permanent = -2 := by decide
    rw [h]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = -2 := by decide
    rw [h]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = 2 := by decide
    rw [h]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = -2 := by decide
    rw [h]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = 2 := by decide
    rw [h]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = 2 := by decide
    rw [h]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
  · have h : (localZ 0).permanent - (localZ 1).permanent = -2 := by decide
    rw [h]; simp [show (1 : ZMod 2) + 1 + 1 ≠ 0 by decide]

-- Exact `4 × 4` local Walsh difference: `Perm(p=0) - Perm(p=1)` vanishes unless all `3` ports are
-- distinct, in which case it equals `2 * (-1)^(b_0 + b_1 + b_2)`.
private theorem localBlockMat_perm_diff (cols : Fin 3 → Fin 3 × ZMod 2) :
    (localBlockMat 0 cols).permanent - (localBlockMat 1 cols).permanent =
      if Function.Injective (fun i : Fin 3 => (cols i).1) then
        if (cols 0).2 + (cols 1).2 + (cols 2).2 = 0 then (2 : ℚ) else -2
      else 0 := by
  by_cases hinj : Function.Injective (fun i : Fin 3 => (cols i).1)
  · rw [ite_pos hinj]
    let π3 : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (fun i => (cols i).1) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    let π4 : Equiv.Perm (Fin 4) :=
      { toFun := fun c => if hc : c.val < 3 then ⟨(π3.symm ⟨c.val, hc⟩).val, by omega⟩ else c
        invFun := fun c => if hc : c.val < 3 then ⟨(π3 ⟨c.val, hc⟩).val, by omega⟩ else c
        left_inv := fun c => by
          dsimp only
          by_cases hc : c.val < 3
          · rw [dite_eq_left_of_eq_true (eq_true hc)]
            have hc' : (π3.symm ⟨c.val, hc⟩).val < 3 := (π3.symm ⟨c.val, hc⟩).isLt
            rw [dite_eq_left_of_eq_true (eq_true hc')]
            apply Fin.ext; dsimp only; exact congrArg Fin.val (π3.apply_symm_apply ⟨c.val, hc⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
        right_inv := fun c => by
          dsimp only
          by_cases hc : c.val < 3
          · rw [dite_eq_left_of_eq_true (eq_true hc)]
            have hc' : (π3 ⟨c.val, hc⟩).val < 3 := (π3 ⟨c.val, hc⟩).isLt
            rw [dite_eq_left_of_eq_true (eq_true hc')]
            apply Fin.ext; dsimp only; exact congrArg Fin.val (π3.symm_apply_apply ⟨c.val, hc⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)] }
    let b0 := (cols (π3.symm 0)).2
    let b1 := (cols (π3.symm 1)).2
    let b2 := (cols (π3.symm 2)).2
    have hsub : ∀ p : ZMod 2,
        (localBlockMat p cols).submatrix id π4 = localBlockMat p ![(0, b0), (1, b1), (2, b2)] := by
      intro p; ext a c
      dsimp only [Matrix.submatrix_apply, id_eq, localBlockMat, π4, Equiv.coe_fn_mk]
      by_cases hc : c.val < 3
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
        have hc' : (π3.symm ⟨c.val, hc⟩).val < 3 := (π3.symm ⟨c.val, hc⟩).isLt
        rw [dite_eq_left_of_eq_true (eq_true hc')]
        have hport : ∀ i : Fin 3, (cols (π3.symm i)).1 = i := fun i => π3.apply_symm_apply i
        rcases c with ⟨cv, hcv⟩
        interval_cases cv
        · change (if parityPat p a (cols (π3.symm 0)).1 = (cols (π3.symm 0)).2 then 1 else 0) =
            (if parityPat p a 0 = b0 then 1 else 0)
          rw [hport 0]
        · change (if parityPat p a (cols (π3.symm 1)).1 = (cols (π3.symm 1)).2 then 1 else 0) =
            (if parityPat p a 1 = b1 then 1 else 0)
          rw [hport 1]
        · change (if parityPat p a (cols (π3.symm 2)).1 = (cols (π3.symm 2)).2 then 1 else 0) =
            (if parityPat p a 2 = b2 then 1 else 0)
          rw [hport 2]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc),
          dite_eq_right_of_eq_false (eq_false hc)]
    have hperm : ∀ p : ZMod 2,
        (localBlockMat p cols).permanent =
          (localBlockMat p ![(0, b0), (1, b1), (2, b2)]).permanent := by
      intro p
      rw [← hsub p, Matrix.permanent_permute_rows π4]
    rw [hperm 0, hperm 1, localBlockMat_perm_diff_canon]
    have hsum : b0 + b1 + b2 = (cols 0).2 + (cols 1).2 + (cols 2).2 := by
      have h1 : b0 + b1 + b2 = ∑ i : Fin 3, (cols (π3.symm i)).2 := by
        rw [Fin.sum_univ_three]
      rw [h1, Equiv.sum_comp π3.symm (fun i => (cols i).2), Fin.sum_univ_three]
    rw [hsum]
  · rw [ite_neg hinj]
    have hnsurj : ¬ Function.Surjective (fun i : Fin 3 => (cols i).1) := fun hs =>
      hinj (Finite.injective_iff_surjective.mpr hs)
    unfold Function.Surjective at hnsurj; push Not at hnsurj
    obtain ⟨r, hr⟩ := hnsurj
    have hsub : (localBlockMat 1 cols).submatrix (flipPatIdx r) id = localBlockMat 0 cols := by
      ext a c
      dsimp only [Matrix.submatrix_apply, id_eq, localBlockMat]
      by_cases hc : c.val < 3
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
        have h1 : (1 : ZMod 2) = 0 + 1 := by decide
        rw [h1, parityPat_flipPatIdx, ite_neg (hr ⟨c.val, hc⟩), add_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
    have hpeq : (localBlockMat 1 cols).permanent = (localBlockMat 0 cols).permanent := by
      rw [← hsub, Matrix.permanent_permute_cols (flipPatIdx r)]
    rw [hpeq, sub_self]

/-- Raw bipartite cubic `CFI` matrix on rows `Fin H.numV × Fin 4` and columns
`(Fin H.numE × ZMod 2) ⊕ Fin H.numV` (entries in `{0, 1} ⊆ ℚ`). -/
noncomputable def cubicCFIMatRaw (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) :
    Matrix (Fin H.numV × Fin 4) ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ℚ :=
  fun ⟨v, a⟩ col =>
    match col with
    | Sum.inl (e, b) =>
        if he : e ∈ H.incEdges v then
          if parityPat (f v) a ((reg3IncEquiv H hreg v).symm ⟨e, he⟩) = b then 1 else 0
        else 0
    | Sum.inr w => if v = w then 1 else 0

-- Explicit row and column equivalences into `Fin (4 * H.numV)`.
private noncomputable def cubicCFIRowEquiv (H : UrqGraph) :
    (Fin H.numV × Fin 4) ≃ Fin (4 * H.numV) :=
  (Fintype.equivFin (Fin H.numV × Fin 4)).trans
    (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring))

private noncomputable def cubicCFIColEquiv (H : UrqGraph) (hreg : H.IsRegular 3) :
    ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ Fin (4 * H.numV) :=
  (Fintype.equivFin ((Fin H.numE × ZMod 2) ⊕ Fin H.numV)).trans
    (finCongr (by
      have h2E : 2 * H.numE = 3 * H.numV := by
        rw [← H.two_mul_numE_eq_of_isRegular hreg]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      omega))

/-- **Square `4|V| × 4|V|` Bipartite Cubic `CFI` Matrix (`cubicCFIMat H hreg f`):**
Obtained from `cubicCFIMatRaw` via canonical index equivalences into `Fin (4 * H.numV)`. -/
noncomputable def cubicCFIMat (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) : Matrix (Fin (4 * H.numV)) (Fin (4 * H.numV)) ℚ :=
  (cubicCFIMatRaw H hreg f).submatrix (cubicCFIRowEquiv H).symm (cubicCFIColEquiv H hreg).symm

-- Helper: `Matrix.permanent (cubicCFIMat H hreg f)` equals sum over bijections `Col ≃ Row`.
private theorem cubicCFIMat_perm_eq_sum_equiv (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) :
    (cubicCFIMat H hreg f).permanent =
      ∑ σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4),
        ∏ c : (Fin H.numE × ZMod 2) ⊕ Fin H.numV, cubicCFIMatRaw H hreg f (σ c) c := by
  let eR := cubicCFIRowEquiv H
  let eC := cubicCFIColEquiv H hreg
  rw [Matrix.permanent]
  refine Finset.sum_bij (fun τ _ => eC.trans (τ.trans eR.symm))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro τ₁ _ τ₂ _ h
    ext x
    have hx := Equiv.congr_fun h (eC.symm x)
    simp only [Equiv.trans_apply, eC.apply_symm_apply] at hx
    exact congrArg Fin.val (eR.symm.injective hx)
  · intro σ _
    refine ⟨eC.symm.trans (σ.trans eR), Finset.mem_univ _, Equiv.ext fun c => by simp [eC, eR]⟩
  · intro τ _
    dsimp only [cubicCFIMat, Matrix.submatrix_apply, eR, eC]
    rw [← Equiv.prod_comp eC (fun i =>
      cubicCFIMatRaw H hreg f (eR.symm (τ i)) (eC.symm i))]
    refine Finset.prod_congr rfl fun c _ => by simp [eC, eR]

-- Flip the charge at both endpoints of edge `e`.
private def flipEdgeCharge (H : UrqGraph) (f : Fin H.numV → ZMod 2) (e : Fin H.numE) :
    Fin H.numV → ZMod 2 :=
  fun v => f v + (if v = (H.endpoints e).1 then 1 else 0) + (if v = (H.endpoints e).2 then 1 else 0)

-- Edge-twist row permutation on `Fin H.numV × Fin 4`: flips port `e` at `(H.endpoints e).1` and `.2`.
private noncomputable def edgeTwistRowPerm (H : UrqGraph) (hreg : H.IsRegular 3)
    (e : Fin H.numE) : Equiv.Perm (Fin H.numV × Fin 4) :=
  { toFun := fun ⟨v, a⟩ =>
      if he : e ∈ H.incEdges v then
        (v, flipPatIdx ((reg3IncEquiv H hreg v).symm ⟨e, he⟩) a)
      else (v, a)
    invFun := fun ⟨v, a⟩ =>
      if he : e ∈ H.incEdges v then
        (v, (flipPatIdx ((reg3IncEquiv H hreg v).symm ⟨e, he⟩)).symm a)
      else (v, a)
    left_inv := fun ⟨v, a⟩ => by
      dsimp only
      by_cases he : e ∈ H.incEdges v
      · rw [dite_eq_left_of_eq_true (eq_true he)]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true he)]; simp
      · rw [dite_eq_right_of_eq_false (eq_false he)]; dsimp only
        rw [dite_eq_right_of_eq_false (eq_false he)]
    right_inv := fun ⟨v, a⟩ => by
      dsimp only
      by_cases he : e ∈ H.incEdges v
      · rw [dite_eq_left_of_eq_true (eq_true he)]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true he)]; simp
      · rw [dite_eq_right_of_eq_false (eq_false he)]; dsimp only
        rw [dite_eq_right_of_eq_false (eq_false he)] }

-- Edge-twist column permutation on `(Fin H.numE × ZMod 2) ⊕ Fin H.numV`: swaps `(e, 0) ↔ (e, 1)`.
private def edgeTwistColPerm (H : UrqGraph) (e : Fin H.numE) :
    Equiv.Perm ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) :=
  { toFun := fun c =>
      match c with
      | Sum.inl (e', b) => Sum.inl (e', if e' = e then b + 1 else b)
      | Sum.inr w => Sum.inr w
    invFun := fun c =>
      match c with
      | Sum.inl (e', b) => Sum.inl (e', if e' = e then b + 1 else b)
      | Sum.inr w => Sum.inr w
    left_inv := fun c => by
      cases c with
      | inl eb =>
          dsimp only; by_cases h : eb.1 = e
          · rw [ite_pos h, ite_pos h]; congr 1; exact Prod.ext rfl (zmod2_add_one_add_one eb.2)
          · rw [ite_neg h, ite_neg h]
      | inr w => rfl
    right_inv := fun c => by
      cases c with
      | inl eb =>
          dsimp only; by_cases h : eb.1 = e
          · rw [ite_pos h, ite_pos h]; congr 1; exact Prod.ext rfl (zmod2_add_one_add_one eb.2)
          · rw [ite_neg h, ite_neg h]
      | inr w => rfl }

-- Key equivariance: `(edgeTwistRowPerm e, edgeTwistColPerm e)` transports `cubicCFIMatRaw H f`
-- to `cubicCFIMatRaw H (flipEdgeCharge H f e)`.
private theorem cubicCFIMatRaw_edgeTwist (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) (e : Fin H.numE) (r : Fin H.numV × Fin 4)
    (c : (Fin H.numE × ZMod 2) ⊕ Fin H.numV) :
    cubicCFIMatRaw H hreg (flipEdgeCharge H f e) (edgeTwistRowPerm H hreg e r)
      (edgeTwistColPerm H e c) = cubicCFIMatRaw H hreg f r c := by
  rcases r with ⟨v, a⟩
  have hflip_v : ∀ hv : e ∈ H.incEdges v, flipEdgeCharge H f e v = f v + 1 := by
    intro hv
    dsimp only [flipEdgeCharge]
    have hnl := H.no_loop e
    rcases (H.mem_incEdges v e).mp hv with h1 | h2
    · rw [ite_pos h1.symm, ite_neg (fun h => hnl (h1.trans h)), add_zero]
    · rw [ite_neg (fun h => hnl (h.symm.trans h2.symm)), ite_pos h2.symm, add_zero]
  have hnotflip_v : ∀ hv : e ∉ H.incEdges v, flipEdgeCharge H f e v = f v := by
    intro hv
    dsimp only [flipEdgeCharge]
    have h1 : v ≠ (H.endpoints e).1 := fun h => hv ((H.mem_incEdges v e).mpr (Or.inl h.symm))
    have h2 : v ≠ (H.endpoints e).2 := fun h => hv ((H.mem_incEdges v e).mpr (Or.inr h.symm))
    rw [ite_neg h1, ite_neg h2, add_zero, add_zero]
  cases c with
  | inr w =>
      dsimp only [edgeTwistRowPerm, edgeTwistColPerm, Equiv.coe_fn_mk]
      by_cases he : e ∈ H.incEdges v
      · rw [dite_eq_left_of_eq_true (eq_true he)]; rfl
      · rw [dite_eq_right_of_eq_false (eq_false he)]; rfl
  | inl eb =>
      rcases eb with ⟨e', b⟩
      dsimp only [edgeTwistRowPerm, edgeTwistColPerm, Equiv.coe_fn_mk]
      by_cases he : e ∈ H.incEdges v
      · rw [dite_eq_left_of_eq_true (eq_true he)]
        dsimp only [cubicCFIMatRaw]
        by_cases he' : e' ∈ H.incEdges v
        · rw [dite_eq_left_of_eq_true (eq_true he'), dite_eq_left_of_eq_true (eq_true he'),
            hflip_v he, parityPat_flipPatIdx]
          by_cases heq : e' = e
          · subst heq
            rw [ite_pos rfl, ite_pos rfl]
            have hiff : (parityPat (f v) a ((reg3IncEquiv H hreg v).symm ⟨e', he'⟩) + 1 = b + 1) ↔
                (parityPat (f v) a ((reg3IncEquiv H hreg v).symm ⟨e', he'⟩) = b) :=
              add_right_cancel_iff
            by_cases h : parityPat (f v) a ((reg3IncEquiv H hreg v).symm ⟨e', he'⟩) = b
            · rw [ite_pos (hiff.mpr h), ite_pos h]
            · rw [ite_neg (fun h' => h (hiff.mp h')), ite_neg h]
          · have hq : (reg3IncEquiv H hreg v).symm ⟨e', he'⟩ ≠
                (reg3IncEquiv H hreg v).symm ⟨e, he⟩ := fun h =>
              heq (congrArg Subtype.val ((reg3IncEquiv H hreg v).symm.injective h))
            rw [ite_neg heq, ite_neg hq, add_zero]
        · rw [dite_eq_right_of_eq_false (eq_false he'), dite_eq_right_of_eq_false (eq_false he')]
      · rw [dite_eq_right_of_eq_false (eq_false he)]
        dsimp only [cubicCFIMatRaw]
        by_cases he' : e' ∈ H.incEdges v
        · rw [dite_eq_left_of_eq_true (eq_true he'), dite_eq_left_of_eq_true (eq_true he'),
            hnotflip_v he]
          have hne : e' ≠ e := fun h => he (h ▸ he')
          rw [ite_neg hne]
        · rw [dite_eq_right_of_eq_false (eq_false he'), dite_eq_right_of_eq_false (eq_false he')]

/-- Edge-twist invariance of `Matrix.permanent (cubicCFIMat H hreg f)`. -/
theorem cubicCFIMat_perm_flipEdge (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) (e : Fin H.numE) :
    (cubicCFIMat H hreg (flipEdgeCharge H f e)).permanent =
      (cubicCFIMat H hreg f).permanent := by
  rw [cubicCFIMat_perm_eq_sum_equiv, cubicCFIMat_perm_eq_sum_equiv]
  let pR := edgeTwistRowPerm H hreg e
  let pC := edgeTwistColPerm H e
  refine Finset.sum_bij (fun σ _ => pC.trans (σ.trans pR.symm)) (fun _ _ => Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h => by
      refine Equiv.ext fun c => ?_
      have hc := Equiv.congr_fun h (pC.symm c)
      simp only [Equiv.trans_apply, pC.apply_symm_apply] at hc
      exact pR.symm.injective hc)
    (fun σ _ => ⟨pC.symm.trans (σ.trans pR), Finset.mem_univ _, Equiv.ext fun c => by simp⟩)
    (fun σ _ => ?_)
  have h1 : (∏ c, cubicCFIMatRaw H hreg (flipEdgeCharge H f e) (σ c) c) =
      ∏ c, cubicCFIMatRaw H hreg (flipEdgeCharge H f e) (σ (pC c)) (pC c) :=
    (Equiv.prod_comp pC _).symm
  rw [h1]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hr : σ (pC c) = pR (pR.symm (σ (pC c))) := (pR.apply_symm_apply _).symm
  conv_lhs => rw [hr]
  exact cubicCFIMatRaw_edgeTwist H hreg f e (pR.symm (σ (pC c))) c

-- Connected-graph invariance: `Matrix.permanent (cubicCFIMat H hreg f)` depends ONLY on `totalCharge H f`.
private theorem cubicCFIMat_perm_eq_of_totalCharge_eq (H : UrqGraph) (hreg : H.IsRegular 3)
    (hconn : H.IsConnected) (f₀ f₁ : Fin H.numV → ZMod 2)
    (hch : totalCharge H f₀ = totalCharge H f₁) :
    (cubicCFIMat H hreg f₀).permanent = (cubicCFIMat H hreg f₁).permanent := by
  have hwalk_flip : ∀ (u v : Fin H.numV) (p : EdgeWalk H u v) (f : Fin H.numV → ZMod 2),
      (cubicCFIMat H hreg (fun w => f w + (if w = u then 1 else 0) + (if w = v then 1 else 0))).permanent =
        (cubicCFIMat H hreg f).permanent := by
    intro u v p
    induction p with
    | nil u =>
        intro f
        have hf : (fun w => f w + (if w = u then 1 else 0) + (if w = u then 1 else 0)) = f := by
          funext w; by_cases hw : w = u
          · subst hw; rw [ite_pos rfl]; exact zmod2_add_one_add_one (f w)
          · rw [ite_neg hw, add_zero, add_zero]
        rw [hf]
    | cons e hadj rest ih =>
        rename_i u' w' v'
        intro f
        have hstep := cubicCFIMat_perm_flipEdge H hreg f e
        have hrest := ih (flipEdgeCharge H f e)
        have hcomb : (fun x => flipEdgeCharge H f e x + (if x = w' then 1 else 0) +
            (if x = v' then 1 else 0)) =
            (fun x => f x + (if x = u' then 1 else 0) + (if x = v' then 1 else 0)) := by
          funext x; dsimp only [flipEdgeCharge]
          have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by rcases zmod2_cases a with rfl | rfl <;> decide
          rcases hadj with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [h1, h2']
            have hadd : (if x = w' then (1 : ZMod 2) else 0) + (if x = w' then 1 else 0) = 0 := h2 _
            calc ((f x + (if x = u' then 1 else 0) + (if x = w' then 1 else 0)) +
                    (if x = w' then 1 else 0)) + (if x = v' then 1 else 0)
                = f x + (if x = u' then 1 else 0) +
                    ((if x = w' then 1 else 0) + (if x = w' then 1 else 0)) +
                    (if x = v' then 1 else 0) := by ring
              _ = f x + (if x = u' then 1 else 0) + (if x = v' then 1 else 0) := by rw [hadd, add_zero]
          · rw [h1, h2']
            have hadd : (if x = w' then (1 : ZMod 2) else 0) + (if x = w' then 1 else 0) = 0 := h2 _
            calc ((f x + (if x = w' then 1 else 0) + (if x = u' then 1 else 0)) +
                    (if x = w' then 1 else 0)) + (if x = v' then 1 else 0)
                = f x + (if x = u' then 1 else 0) +
                    ((if x = w' then 1 else 0) + (if x = w' then 1 else 0)) +
                    (if x = v' then 1 else 0) := by ring
              _ = f x + (if x = u' then 1 else 0) + (if x = v' then 1 else 0) := by rw [hadd, add_zero]
        rw [← hcomb, hrest, hstep]
  have hind : ∀ (d : Nat) (g₀ g₁ : Fin H.numV → ZMod 2),
      totalCharge H g₀ = totalCharge H g₁ →
      (Finset.univ.filter fun v : Fin H.numV => g₀ v ≠ g₁ v).card ≤ d →
      (cubicCFIMat H hreg g₀).permanent = (cubicCFIMat H hreg g₁).permanent := by
    intro d
    induction d with
    | zero =>
        intro g₀ g₁ _ hcard
        have heq : g₀ = g₁ := by
          funext v; by_contra hne
          have : v ∈ Finset.univ.filter (fun w => g₀ w ≠ g₁ w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
          have hpos := Finset.card_pos.mpr ⟨v, this⟩; omega
        rw [heq]
    | succ d ih =>
        intro g₀ g₁ htg hcard
        let diff := Finset.univ.filter fun v : Fin H.numV => g₀ v ≠ g₁ v
        by_cases hemp : diff = ∅
        · have heq : g₀ = g₁ := by
            funext v; by_contra hne
            have : v ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
            rw [hemp] at this; exact Finset.notMem_empty v this
          rw [heq]
        · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hu_ne : g₀ u ≠ g₁ u := (Finset.mem_filter.mp hu).2
          have hex_v : ∃ v : Fin H.numV, v ≠ u ∧ g₀ v ≠ g₁ v := by
            by_contra hnone; push Not at hnone
            have hsum_eq : totalCharge H g₀ - totalCharge H g₁ = g₀ u - g₁ u := by
              unfold totalCharge
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
              · intro w _ hwu; rw [hnone w hwu, sub_self]
              · intro h; exact absurd (Finset.mem_univ u) h
            rw [htg, sub_self] at hsum_eq
            exact hu_ne (sub_eq_zero.mp hsum_eq.symm)
          obtain ⟨v, hvu, hv_ne⟩ := hex_v
          let g0' : Fin H.numV → ZMod 2 :=
            fun w => g₀ w + (if w = u then 1 else 0) + (if w = v then 1 else 0)
          obtain ⟨p⟩ := hconn u v
          have hperm_eq : (cubicCFIMat H hreg g0').permanent = (cubicCFIMat H hreg g₀).permanent :=
            hwalk_flip u v p g₀
          have htg' : totalCharge H g0' = totalCharge H g₁ := by
            rw [← htg]; unfold totalCharge; dsimp only [g0']
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact zmod2_add_one_add_one _
          have hcard' : (Finset.univ.filter fun w : Fin H.numV => g0' w ≠ g₁ w).card ≤ d := by
            have hsub : (Finset.univ.filter fun w : Fin H.numV => g0' w ≠ g₁ w) ⊆ diff.erase u := by
              intro w hw
              have hne := (Finset.mem_filter.mp hw).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
              · intro hwu; subst hwu; apply hne; dsimp only [g0']
                rw [ite_pos rfl, ite_neg hvu.symm, add_zero]
                rcases zmod2_cases (g₀ w) with h0 | h0 <;> rcases zmod2_cases (g₁ w) with h1 | h1 <;>
                  simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
              · by_cases hwu : w = u
                · subst hwu; exact hu_ne
                · by_cases hwv : w = v
                  · subst hwv; exact hv_ne
                  · dsimp only [g0'] at hne; rw [ite_neg hwu, ite_neg hwv, add_zero, add_zero] at hne
                    exact hne
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu] at hle
            have hpos := Finset.card_pos.mpr ⟨u, hu⟩
            have hdiff : diff.card ≤ d + 1 := hcard
            omega
          rw [← hperm_eq, ih g0' g₁ htg' hcard']
  have hle0 : (Finset.univ.filter fun v : Fin H.numV => f₀ v ≠ f₁ v).card ≤ H.numV := by
    have := Finset.card_le_univ (Finset.univ.filter fun v : Fin H.numV => f₀ v ≠ f₁ v)
    rwa [Fintype.card_fin] at this
  exact hind H.numV f₀ f₁ hch hle0

-- Exact global Walsh–Fourier identity on `cubicCFIMat H hreg f` over all `f : Fin H.numV → ZMod 2`!
private theorem cubicCFIMat_walsh_sum (H : UrqGraph) (hreg : H.IsRegular 3) :
    (∑ f : Fin H.numV → ZMod 2,
      (if totalCharge H f = 0 then (1 : ℚ) else -1) * (cubicCFIMat H hreg f).permanent) =
      (-1 : ℚ) ^ H.numE * (2 : ℚ) ^ (H.numV + H.numE) := by
  classical
  simp_rw [cubicCFIMat_perm_eq_sum_equiv, Finset.mul_sum]
  rw [Finset.sum_comm]
  let targetV : (Fin H.numE × ZMod 2 → Bool) → Fin H.numE × ZMod 2 → Fin H.numV :=
    fun dir eb => if dir eb then (H.endpoints eb.1).2 else (H.endpoints eb.1).1
  have hinc_of_target : ∀ {dir eb v}, targetV dir eb = v → eb.1 ∈ H.incEdges v := by
    intro dir eb v hv
    rw [UrqGraph.mem_incEdges]; dsimp only [targetV] at hv
    by_cases hd : dir eb
    · rw [ite_pos hd] at hv; exact Or.inr hv
    · rw [ite_neg hd] at hv; exact Or.inl hv
  let colsAt (dir : Fin H.numE × ZMod 2 → Bool) (v : Fin H.numV) :
      Finset (Fin H.numE × ZMod 2) :=
    Finset.univ.filter fun eb => targetV dir eb = v
  let mkColsAt (dir : Fin H.numE × ZMod 2 → Bool) (v : Fin H.numV) (h3 : (colsAt dir v).card = 3) :
      Fin 3 → Fin 3 × ZMod 2 := fun i =>
    let eCols : Fin 3 ≃ colsAt dir v :=
      ((Fintype.equivFin (colsAt dir v)).trans
        (finCongr (by rw [Fintype.card_coe]; exact h3))).symm
    let eb := (eCols i).val
    ((reg3IncEquiv H hreg v).symm ⟨eb.1, hinc_of_target (Finset.mem_filter.mp (eCols i).property).2⟩, eb.2)
  let localPermAt (dir : Fin H.numE × ZMod 2 → Bool) (v : Fin H.numV) (p : ZMod 2) : ℚ :=
    if h3 : (colsAt dir v).card = 3 then (localBlockMat p (mkColsAt dir v h3)).permanent else 0
  have hfactor : ∀ f : Fin H.numV → ZMod 2,
      (∑ σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4),
        ∏ c : (Fin H.numE × ZMod 2) ⊕ Fin H.numV, cubicCFIMatRaw H hreg f (σ c) c) =
      ∑ dir : Fin H.numE × ZMod 2 → Bool, ∏ v : Fin H.numV, localPermAt dir v (f v) := by
    intro f
    let dirOf : (((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4)) →
        (Fin H.numE × ZMod 2 → Bool) :=
      fun σ eb => decide ((σ (Sum.inl eb)).1 = (H.endpoints eb.1).2)
    have hfst_of_dir : ∀ {σ dir eb},
        eb.1 ∈ H.incEdges (σ (Sum.inl eb)).1 → dirOf σ eb = dir eb →
        (σ (Sum.inl eb)).1 = targetV dir eb := by
      intro σ dir eb hinc hde
      have hmem := (H.mem_incEdges _ _).mp hinc
      dsimp only [dirOf] at hde; dsimp only [targetV]
      by_cases hd : dir eb
      · rw [ite_pos hd]; rw [hd] at hde; exact of_decide_eq_true hde
      · rw [ite_neg hd]
        have hdf : decide ((σ (Sum.inl eb)).1 = (H.endpoints eb.1).2) = false := by
          rw [hde]; exact Bool.eq_false_iff.mpr hd
        rcases hmem with hl | hr
        · exact hl.symm
        · exact absurd hr.symm (of_decide_eq_false hdf)
    let goodS := Finset.univ.filter fun σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4) =>
      (∀ v, (σ (Sum.inr v)).1 = v) ∧ (∀ eb, eb.1 ∈ H.incEdges (σ (Sum.inl eb)).1)
    have hrestrict :
        (∑ σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4),
          ∏ c, cubicCFIMatRaw H hreg f (σ c) c) =
        ∑ σ ∈ goodS, ∏ c, cubicCFIMatRaw H hreg f (σ c) c := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      by_cases h1 : ∀ v, (σ (Sum.inr v)).1 = v
      · obtain ⟨eb, heb⟩ := hnot h1
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl eb)) ?_
        dsimp only [cubicCFIMatRaw]; rw [dite_eq_right_of_eq_false (eq_false heb)]
      · push Not at h1; obtain ⟨v, hv⟩ := h1
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr v)) ?_
        dsimp only [cubicCFIMatRaw]; rw [ite_neg hv]
    rw [hrestrict,
      ← Finset.sum_fiberwise_of_maps_to (g := dirOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun dir _ => ?_
    by_cases h3all : ∀ v : Fin H.numV, (colsAt dir v).card = 3
    · let eColsAt (v : Fin H.numV) : Fin 3 ≃ colsAt dir v :=
        ((Fintype.equivFin (colsAt dir v)).trans
          (finCongr (by rw [Fintype.card_coe]; exact h3all v))).symm
      let colOfV (v : Fin H.numV) (c4 : Fin 4) : (Fin H.numE × ZMod 2) ⊕ Fin H.numV :=
        if hc : c4.val < 3 then Sum.inl (eColsAt v ⟨c4.val, hc⟩).val else Sum.inr v
      let hcol_equiv : ((Fin H.numV × Fin 4) ≃ ((Fin H.numE × ZMod 2) ⊕ Fin H.numV)) :=
        Equiv.ofBijective (fun p : Fin H.numV × Fin 4 => colOfV p.1 p.2) (by
          have hinj : Function.Injective (fun p : Fin H.numV × Fin 4 => colOfV p.1 p.2) := by
            rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ heq
            dsimp only [colOfV] at heq
            by_cases h1 : c₁.val < 3 <;> by_cases h2 : c₂.val < 3
            · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
              have heb := Sum.inl.inj heq
              have hv1 := (Finset.mem_filter.mp (eColsAt v₁ ⟨c₁.val, h1⟩).property).2
              have hv2 := (Finset.mem_filter.mp (eColsAt v₂ ⟨c₂.val, h2⟩).property).2
              have hv : v₁ = v₂ := by rw [← hv1, heb, hv2]
              subst hv
              have hc := (eColsAt v₁).injective (Subtype.ext heb)
              have hval : c₁.val = c₂.val := congrArg (fun x : Fin 3 => x.val) hc
              exact Prod.ext rfl (Fin.ext hval)
            · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at heq
              cases heq
            · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
              cases heq
            · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] at heq
              have h1' : c₁.val = 3 := by omega
              have h2' : c₂.val = 3 := by omega
              exact Prod.ext (Sum.inr.inj heq) (Fin.ext (h1'.trans h2'.symm))
          exact ⟨hinj, (Finite.injective_iff_surjective_of_equiv
            ((cubicCFIRowEquiv H).trans (cubicCFIColEquiv H hreg).symm)).mp hinj⟩)
      have hcol_apply : ∀ v c4, hcol_equiv (v, c4) = colOfV v c4 := fun _ _ => rfl
      let buildSigma (τs : Fin H.numV → Equiv.Perm (Fin 4)) :
          ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4) :=
        hcol_equiv.symm.trans
          { toFun := fun ⟨v, c4⟩ => (v, τs v c4)
            invFun := fun ⟨v, a⟩ => (v, (τs v).symm a)
            left_inv := fun ⟨v, c4⟩ => by simp
            right_inv := fun ⟨v, a⟩ => by simp }
      have hbuild_apply : ∀ (τs : Fin H.numV → Equiv.Perm (Fin 4)) (v : Fin H.numV) (c4 : Fin 4),
          buildSigma τs (colOfV v c4) = (v, τs v c4) := by
        intro τs v c4
        dsimp only [buildSigma, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [← hcol_apply v c4, hcol_equiv.symm_apply_apply]
      have hbuild_mem : ∀ τs : Fin H.numV → Equiv.Perm (Fin 4),
          buildSigma τs ∈ goodS.filter (fun σ => dirOf σ = dir) := by
        intro τs
        simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ∀ v : Fin H.numV, (buildSigma τs (Sum.inr v)).1 = v := fun v => by
          have hcol3 : colOfV v ⟨3, by decide⟩ = Sum.inr v := by simp [colOfV]
          rw [← hcol3, hbuild_apply]
        have htarget : ∀ eb : Fin H.numE × ZMod 2,
            (buildSigma τs (Sum.inl eb)).1 = targetV dir eb := by
          intro eb
          let v := targetV dir eb
          have hmem : eb ∈ colsAt dir v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          let j := (eColsAt v).symm ⟨eb, hmem⟩
          have hcolj : colOfV v ⟨j.val, by omega⟩ = Sum.inl eb := by
            dsimp only [colOfV]; rw [dite_eq_left_of_eq_true (eq_true j.isLt)]
            congr 1; exact congrArg Subtype.val ((eColsAt v).apply_symm_apply ⟨eb, hmem⟩)
          rw [← hcolj, hbuild_apply]
        refine ⟨⟨h1, fun eb => by rw [htarget eb]; exact hinc_of_target rfl⟩, funext fun eb => ?_⟩
        dsimp only [dirOf]; rw [htarget eb]
        cases hd : dir eb
        · simp [targetV, hd, H.no_loop eb.1]
        · simp [targetV, hd]
      have hprod_eq : ∀ τs : Fin H.numV → Equiv.Perm (Fin 4),
          (∏ c : (Fin H.numE × ZMod 2) ⊕ Fin H.numV,
            cubicCFIMatRaw H hreg f (buildSigma τs c) c) =
          ∏ v : Fin H.numV, ∏ c4 : Fin 4,
            localBlockMat (f v) (mkColsAt dir v (h3all v)) (τs v c4) c4 := by
        intro τs
        rw [← Equiv.prod_comp hcol_equiv, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun c4 _ => ?_
        rw [hcol_apply, hbuild_apply]
        dsimp only [colOfV, localBlockMat, mkColsAt]
        by_cases hc : c4.val < 3
        · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
          dsimp only [cubicCFIMatRaw]
          have hinc := hinc_of_target (Finset.mem_filter.mp (eColsAt v ⟨c4.val, hc⟩).property).2
          rw [dite_eq_left_of_eq_true (eq_true hinc)]
        · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
          dsimp only [cubicCFIMatRaw]; rw [ite_pos rfl]
      have hsum_local : (∏ v : Fin H.numV, localPermAt dir v (f v)) =
          ∑ τs : Fin H.numV → Equiv.Perm (Fin 4),
            ∏ v : Fin H.numV, ∏ c4 : Fin 4,
              localBlockMat (f v) (mkColsAt dir v (h3all v)) (τs v c4) c4 := by
        have hloc : ∀ v : Fin H.numV, localPermAt dir v (f v) =
            ∑ τ : Equiv.Perm (Fin 4), ∏ c4 : Fin 4,
              localBlockMat (f v) (mkColsAt dir v (h3all v)) (τ c4) c4 := fun v => by
          dsimp only [localPermAt]
          rw [dite_eq_left_of_eq_true (eq_true (h3all v)), Matrix.permanent]
        simp_rw [hloc]; exact Fintype.prod_sum _
      rw [hsum_local]; symm
      refine Finset.sum_bij (fun τs _ => buildSigma τs) (fun τs _ => hbuild_mem τs) ?_ ?_
        (fun τs _ => (hprod_eq τs).symm)
      · intro τ₁ _ τ₂ _ heq
        funext v; ext c4
        have h := Equiv.congr_fun heq (colOfV v c4)
        rw [hbuild_apply, hbuild_apply] at h
        exact congrArg (fun p : Fin H.numV × Fin 4 => p.2.val) h
      · intro σ hσ
        simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨⟨h1, hinc⟩, hdir⟩ := hσ
        have hfst : ∀ v c4, (σ (colOfV v c4)).1 = v := by
          intro v c4; dsimp only [colOfV]
          by_cases hc : c4.val < 3
          · rw [dite_eq_left_of_eq_true (eq_true hc)]
            let eb := (eColsAt v ⟨c4.val, hc⟩).val
            exact (hfst_of_dir (hinc eb) (congrFun hdir eb)).trans
              (Finset.mem_filter.mp (eColsAt v ⟨c4.val, hc⟩).property).2
          · rw [dite_eq_right_of_eq_false (eq_false hc)]; exact h1 v
        let τs : Fin H.numV → Equiv.Perm (Fin 4) := fun v =>
          Equiv.ofBijective (fun c4 => (σ (colOfV v c4)).2) (by
            have hinj : Function.Injective (fun c4 => (σ (colOfV v c4)).2) := fun a b hab => by
              have hcol := σ.injective (Prod.ext ((hfst v a).trans (hfst v b).symm) hab)
              rw [← hcol_apply v a, ← hcol_apply v b] at hcol
              exact congrArg Prod.snd (hcol_equiv.injective hcol)
            exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
        refine ⟨τs, Finset.mem_univ _, Equiv.ext fun c => ?_⟩
        obtain ⟨⟨v, c4⟩, rfl⟩ := hcol_equiv.surjective c
        rw [hcol_apply, hbuild_apply]
        exact Prod.ext (hfst v c4).symm rfl
    · push Not at h3all
      obtain ⟨v0, hv0⟩ := h3all
      have hrhs0 : (∏ v : Fin H.numV, localPermAt dir v (f v)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
        dsimp only [localPermAt]; rw [dite_eq_right_of_eq_false (eq_false hv0)]
      rw [hrhs0]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨⟨h1, hinc⟩, hdir⟩ := hσ
      exfalso; apply hv0
      have hcard_eq : (colsAt dir v0).card + 1 = 4 := by
        let S : Finset (Fin 4) := (colsAt dir v0).image (fun eb => (σ (Sum.inl eb)).2)
        have hfst_in : ∀ eb ∈ colsAt dir v0, (σ (Sum.inl eb)).1 = v0 := fun eb heb =>
          (hfst_of_dir (hinc eb) (congrFun hdir eb)).trans (Finset.mem_filter.mp heb).2
        have hdisj : (σ (Sum.inr v0)).2 ∉ S := by
          intro hmem
          obtain ⟨eb, heb, heq⟩ := Finset.mem_image.mp hmem
          cases σ.injective (Prod.ext ((hfst_in eb heb).trans (h1 v0).symm) heq)
        have huniv : insert (σ (Sum.inr v0)).2 S = Finset.univ := by
          ext a; simp only [Finset.mem_univ, iff_true, Finset.mem_insert]
          cases hc : σ.symm (v0, a) with
          | inr w =>
              left
              have hsw : σ (Sum.inr w) = (v0, a) := by rw [← hc, σ.apply_symm_apply]
              have hw : w = v0 := (h1 w).symm.trans (congrArg Prod.fst hsw)
              subst hw; exact (congrArg Prod.snd hsw).symm
          | inl eb =>
              right
              have hseb : σ (Sum.inl eb) = (v0, a) := by rw [← hc, σ.apply_symm_apply]
              refine Finset.mem_image.mpr ⟨eb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                congrArg Prod.snd hseb⟩
              exact (hfst_of_dir (hinc eb) (congrFun hdir eb)).symm.trans (congrArg Prod.fst hseb)
        have hScard : S.card = (colsAt dir v0).card :=
          Finset.card_image_of_injOn fun eb₁ h1' eb₂ h2' heq =>
            Sum.inl.inj (σ.injective (Prod.ext ((hfst_in eb₁ h1').trans (hfst_in eb₂ h2').symm) heq))
        have htot := congrArg Finset.card huniv
        rw [Finset.card_insert_of_notMem hdisj, hScard, Finset.card_univ, Fintype.card_fin] at htot
        omega
      omega
  have hlhs_eq :
      (∑ σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4),
        ∑ f : Fin H.numV → ZMod 2,
          (if totalCharge H f = 0 then (1 : ℚ) else -1) *
            ∏ c, cubicCFIMatRaw H hreg f (σ c) c) =
      ∑ dir : Fin H.numE × ZMod 2 → Bool,
        ∏ v : Fin H.numV, (localPermAt dir v 0 - localPermAt dir v 1) := by
    rw [Finset.sum_comm]
    have hstep1 : ∀ f : Fin H.numV → ZMod 2,
        (∑ σ : ((Fin H.numE × ZMod 2) ⊕ Fin H.numV) ≃ (Fin H.numV × Fin 4),
          (if totalCharge H f = 0 then (1 : ℚ) else -1) *
            ∏ c, cubicCFIMatRaw H hreg f (σ c) c) =
        ∑ dir : Fin H.numE × ZMod 2 → Bool,
          ∏ v : Fin H.numV, ((if f v = 0 then (1 : ℚ) else -1) * localPermAt dir v (f v)) := by
      intro f
      rw [← Finset.mul_sum, hfactor f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dir _ => ?_
      rw [Finset.prod_mul_distrib]; congr 1
      have hsgn : ∀ S : Finset (Fin H.numV),
          (if (∑ v ∈ S, f v) = 0 then (1 : ℚ) else -1) =
          ∏ v ∈ S, (if f v = 0 then (1 : ℚ) else -1) := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
            exact zmod2_sgn_add (f a) (∑ v ∈ s, f v)
      exact hsgn Finset.univ
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dir _ => ?_
    symm
    have hpair : ∀ v : Fin H.numV,
        localPermAt dir v 0 - localPermAt dir v 1 =
          ∑ b : ZMod 2, (if b = 0 then (1 : ℚ) else -1) * localPermAt dir v b := fun v => by
      have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hz2, Finset.sum_pair (by decide)]
      simp [sub_eq_add_neg]
    simp_rw [hpair]
    exact Fintype.prod_sum _
  rw [hlhs_eq]
  let validDir : Finset (Fin H.numE × ZMod 2 → Bool) :=
    Finset.univ.filter fun dir => ∀ e : Fin H.numE, dir (e, 0) ≠ dir (e, 1)
  have hterm_dir : ∀ dir : Fin H.numE × ZMod 2 → Bool,
      (∏ v : Fin H.numV, (localPermAt dir v 0 - localPermAt dir v 1)) =
      if dir ∈ validDir then (-1 : ℚ) ^ H.numE * (2 : ℚ) ^ H.numV else 0 := by
    intro dir
    by_cases hv : dir ∈ validDir
    · rw [ite_pos hv]
      have hne_e : ∀ e : Fin H.numE, dir (e, 0) ≠ dir (e, 1) := (Finset.mem_filter.mp hv).2
      have huniq_bit : ∀ (v : Fin H.numV) (e : Fin H.numE), e ∈ H.incEdges v →
          ∃! b : ZMod 2, (e, b) ∈ colsAt dir v := by
        intro v e he
        have hne := hne_e e
        rcases (H.mem_incEdges v e).mp he with h1 | h2
        · cases h0 : dir (e, 0)
          · have h1t : dir (e, 1) = true := by cases h : dir (e, 1) <;> simp_all
            refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [targetV, h0, h1]⟩, ?_⟩
            intro b hb; rcases zmod2_cases b with rfl | rfl
            · rfl
            · have htv := (Finset.mem_filter.mp hb).2
              simp [targetV, h1t] at htv; exact absurd (h1.trans htv.symm) (H.no_loop e)
          · have h1f : dir (e, 1) = false := by cases h : dir (e, 1) <;> simp_all
            refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [targetV, h1f, h1]⟩, ?_⟩
            intro b hb; rcases zmod2_cases b with rfl | rfl
            · have htv := (Finset.mem_filter.mp hb).2
              simp [targetV, h0] at htv; exact absurd (h1.trans htv.symm) (H.no_loop e)
            · rfl
        · cases h0 : dir (e, 0)
          · have h1t : dir (e, 1) = true := by cases h : dir (e, 1) <;> simp_all
            refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [targetV, h1t, h2]⟩, ?_⟩
            intro b hb; rcases zmod2_cases b with rfl | rfl
            · have htv := (Finset.mem_filter.mp hb).2
              simp [targetV, h0] at htv; exact absurd (htv.trans h2.symm) (H.no_loop e)
            · rfl
          · have h1f : dir (e, 1) = false := by cases h : dir (e, 1) <;> simp_all
            refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [targetV, h0, h2]⟩, ?_⟩
            intro b hb; rcases zmod2_cases b with rfl | rfl
            · rfl
            · have htv := (Finset.mem_filter.mp hb).2
              simp [targetV, h1f] at htv; exact absurd (htv.trans h2.symm) (H.no_loop e)
      have hcard3 : ∀ v : Fin H.numV, (colsAt dir v).card = 3 := by
        intro v
        have hbij : (colsAt dir v).card = (H.incEdges v).card := by
          refine Finset.card_bij (fun eb _ => eb.1)
            (fun eb heb => hinc_of_target (Finset.mem_filter.mp heb).2) ?_ ?_
          · intro eb₁ h1 eb₂ h2 heq
            obtain ⟨b, _, hbuniq⟩ := huniq_bit v eb₁.1 (hinc_of_target (Finset.mem_filter.mp h1).2)
            have hb1 : eb₁.2 = b := hbuniq eb₁.2 h1
            have h2' : (eb₁.1, eb₂.2) ∈ colsAt dir v := by rw [heq]; exact h2
            have hb2 : eb₂.2 = b := hbuniq eb₂.2 h2'
            exact Prod.ext heq (hb1.trans hb2.symm)
          · intro e he; obtain ⟨b, hb, _⟩ := huniq_bit v e he; exact ⟨(e, b), hb, rfl⟩
        rw [hbij]; exact hreg v
      have hloc_v : ∀ v : Fin H.numV,
          localPermAt dir v 0 - localPermAt dir v 1 =
            (2 : ℚ) * (if (∑ eb ∈ colsAt dir v, eb.2) = 0 then (1 : ℚ) else -1) := by
        intro v
        dsimp only [localPermAt]
        rw [dite_eq_left_of_eq_true (eq_true (hcard3 v)),
          dite_eq_left_of_eq_true (eq_true (hcard3 v)), localBlockMat_perm_diff]
        let eCols : Fin 3 ≃ colsAt dir v :=
          ((Fintype.equivFin (colsAt dir v)).trans
            (finCongr (by rw [Fintype.card_coe]; exact hcard3 v))).symm
        have hinj_ports : Function.Injective (fun i : Fin 3 => (mkColsAt dir v (hcard3 v) i).1) := by
          intro i₁ i₂ heq
          have he12 : (eCols i₁).val.1 = (eCols i₂).val.1 :=
            congrArg Subtype.val ((reg3IncEquiv H hreg v).symm.injective heq)
          obtain ⟨b, _, hbuniq⟩ :=
            huniq_bit v (eCols i₁).val.1 (hinc_of_target (Finset.mem_filter.mp (eCols i₁).property).2)
          have hb1 : (eCols i₁).val.2 = b := hbuniq _ (eCols i₁).property
          have h2' : ((eCols i₁).val.1, (eCols i₂).val.2) ∈ colsAt dir v := by
            rw [he12]; exact (eCols i₂).property
          have hb2 : (eCols i₂).val.2 = b := hbuniq _ h2'
          exact eCols.injective (Subtype.ext (Prod.ext he12 (hb1.trans hb2.symm)))
        rw [ite_pos hinj_ports]
        have hsum_eq : (mkColsAt dir v (hcard3 v) 0).2 + (mkColsAt dir v (hcard3 v) 1).2 +
            (mkColsAt dir v (hcard3 v) 2).2 = ∑ eb ∈ colsAt dir v, eb.2 := by
          rw [← Finset.sum_coe_sort (colsAt dir v), ← Equiv.sum_comp eCols, Fin.sum_univ_three]
        rw [hsum_eq]
        by_cases hs : (∑ eb ∈ colsAt dir v, eb.2) = 0 <;> simp [hs]
      simp_rw [hloc_v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_comm]; congr 1
      have hsgn_prod : ∀ S : Finset (Fin H.numV),
          (∏ v ∈ S, if (∑ eb ∈ colsAt dir v, eb.2) = 0 then (1 : ℚ) else -1) =
          if (∑ v ∈ S, ∑ eb ∈ colsAt dir v, eb.2) = 0 then (1 : ℚ) else -1 := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
            exact (zmod2_sgn_add _ _).symm
      rw [hsgn_prod]
      have htot_bits : (∑ v : Fin H.numV, ∑ eb ∈ colsAt dir v, eb.2) = (H.numE : ZMod 2) := by
        have hpart : (∑ v : Fin H.numV, ∑ eb ∈ colsAt dir v, eb.2) =
            ∑ eb : Fin H.numE × ZMod 2, eb.2 :=
          Finset.sum_fiberwise_of_maps_to (g := targetV dir) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) _
        rw [hpart, Fintype.sum_prod_type]
        have hinner : ∀ _ : Fin H.numE, (∑ b : ZMod 2, b) = 1 := fun _ => by decide
        have hsum1 : (∑ _e : Fin H.numE, ∑ b : ZMod 2, b) = ∑ _e : Fin H.numE, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun e _ => hinner e
        rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [htot_bits]
      have hpow : ∀ m : Nat, (if (m : ZMod 2) = 0 then (1 : ℚ) else -1) = (-1 : ℚ) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            rw [Nat.cast_succ, pow_succ, zmod2_sgn_add, ih]
            simp [show (1 : ZMod 2) ≠ 0 by decide]
      exact hpow H.numE
    · rw [ite_neg hv]
      simp only [validDir, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      push Not at hv
      obtain ⟨e0, he0⟩ := hv
      let v0 := targetV dir (e0, 0)
      refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
      dsimp only [localPermAt]
      by_cases h3 : (colsAt dir v0).card = 3
      · rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true h3),
          localBlockMat_perm_diff]
        have hnotinj : ¬ Function.Injective (fun i : Fin 3 => (mkColsAt dir v0 h3 i).1) := by
          intro hinj
          let eCols : Fin 3 ≃ colsAt dir v0 :=
            ((Fintype.equivFin (colsAt dir v0)).trans
              (finCongr (by rw [Fintype.card_coe]; exact h3))).symm
          have hmem0 : (e0, (0 : ZMod 2)) ∈ colsAt dir v0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hmem1 : (e0, (1 : ZMod 2)) ∈ colsAt dir v0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [targetV, v0]; rw [← he0]⟩
          let i0 := eCols.symm ⟨(e0, 0), hmem0⟩
          let i1 := eCols.symm ⟨(e0, 1), hmem1⟩
          have hne_i : i0 ≠ i1 := fun h => by
            have h01 : ((0 : ZMod 2) = 1) :=
              congrArg (fun s : colsAt dir v0 => s.val.2) (eCols.symm.injective h)
            exact absurd h01 (by decide)
          apply hne_i; apply hinj
          dsimp only [mkColsAt]; congr 1; apply Subtype.ext
          change (eCols i0).val.1 = (eCols i1).val.1
          have ha0 : (eCols i0).val = (e0, 0) := congrArg Subtype.val (eCols.apply_symm_apply _)
          have ha1 : (eCols i1).val = (e0, 1) := congrArg Subtype.val (eCols.apply_symm_apply _)
          rw [ha0, ha1]
        rw [ite_neg hnotinj]
      · rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h3),
          sub_self]
  simp_rw [hterm_dir]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have hvalid_card : validDir.card = 2 ^ H.numE := by
    have hbij : validDir.card = (Finset.univ : Finset (Fin H.numE → Bool)).card := by
      refine Finset.card_bij (fun dir _ e => dir (e, 0)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro d₁ h₁ d₂ h₂ heq
        have hn1 := (Finset.mem_filter.mp h₁).2
        have hn2 := (Finset.mem_filter.mp h₂).2
        funext ⟨e, b⟩
        rcases zmod2_cases b with rfl | rfl
        · exact congrFun heq e
        · have h0 := congrFun heq e
          have := hn1 e; have := hn2 e
          cases h1' : d₁ (e, 0) <;> cases h2' : d₁ (e, 1) <;> cases h3' : d₂ (e, 1) <;> simp_all
      · intro g _
        refine ⟨fun ⟨e, b⟩ => if b = 0 then g e else !(g e), ?_, funext fun e => by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
        dsimp only
        rw [ite_pos rfl, ite_neg (show (1 : ZMod 2) ≠ 0 by decide)]
        cases g e <;> decide
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hvalid_card, pow_add]
  push_cast
  ring

/-- **Exact Cubic `CFI` Permanent Gap Theorem (`cubicCFIMat_perm_diff`):**
For every connected `3`-regular `UrqGraph` `H` (`0 < H.numV`) and any vertex `v₀ : Fin H.numV`,
`Perm(M(H, 0)) - Perm(M(H, δ_{v₀})) = (-1)^{|E|} * 2^{|E|+1} ≠ 0`, and `Perm(M(H, f)) ≥ 0` for all `f`. -/
theorem cubicCFIMat_perm_diff (H : UrqGraph) (hreg : H.IsRegular 3) (hconn : H.IsConnected)
    (v₀ : Fin H.numV) :
    let f1 : Fin H.numV → ZMod 2 := fun v => if v = v₀ then 1 else 0
    (cubicCFIMat H hreg 0).permanent - (cubicCFIMat H hreg f1).permanent =
      (-1 : ℚ) ^ H.numE * (2 : ℚ) ^ (H.numE + 1) ∧
    (cubicCFIMat H hreg 0).permanent ≠ (cubicCFIMat H hreg f1).permanent ∧
    0 ≤ (cubicCFIMat H hreg 0).permanent ∧
    0 ≤ (cubicCFIMat H hreg f1).permanent := by
  intro f1
  have hnonneg : ∀ f : Fin H.numV → ZMod 2, 0 ≤ (cubicCFIMat H hreg f).permanent := by
    intro f
    rw [cubicCFIMat_perm_eq_sum_equiv]
    refine Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun c _ => ?_
    cases c with
    | inr w => dsimp only [cubicCFIMatRaw]; split_ifs <;> norm_num
    | inl eb =>
        dsimp only [cubicCFIMatRaw]
        by_cases he : eb.1 ∈ H.incEdges (σ (Sum.inl eb)).1
        · rw [dite_eq_left_of_eq_true (eq_true he)]; split_ifs <;> norm_num
        · rw [dite_eq_right_of_eq_false (eq_false he)]
  have hf0_ch : totalCharge H 0 = 0 := by unfold totalCharge; simp
  have hf1_ch : totalCharge H f1 = 1 := by
    unfold totalCharge; dsimp only [f1]; simp
  have hwalsh := cubicCFIMat_walsh_sum H hreg
  have hsplit_f : (∑ f : Fin H.numV → ZMod 2,
      (if totalCharge H f = 0 then (1 : ℚ) else -1) * (cubicCFIMat H hreg f).permanent) =
      (2 : ℚ) ^ (H.numV - 1) *
        ((cubicCFIMat H hreg 0).permanent - (cubicCFIMat H hreg f1).permanent) := by
    let F0 := Finset.univ.filter fun f : Fin H.numV → ZMod 2 => totalCharge H f = 0
    let F1 := Finset.univ.filter fun f : Fin H.numV → ZMod 2 => totalCharge H f = 1
    have hF0_card : F0.card = 2 ^ (H.numV - 1) := by
      have hbij : F0.card = (Finset.univ : Finset ({v : Fin H.numV // v ≠ v₀} → ZMod 2)).card := by
        refine Finset.card_bij (fun f _ v => f v.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb heq
          have ha0 := (Finset.mem_filter.mp ha).2
          have hb0 := (Finset.mem_filter.mp hb).2
          funext v
          by_cases hv : v = v₀
          · subst hv
            have hsum : ∀ g : Fin H.numV → ZMod 2, totalCharge H g = 0 →
                g v = -(∑ w ∈ Finset.univ.erase v, g w) := by
              intro g hg; unfold totalCharge at hg
              rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)] at hg
              exact eq_neg_of_add_eq_zero_left hg
            rw [hsum a ha0, hsum b hb0]
            congr 1
            refine Finset.sum_congr rfl fun w hw =>
              congrFun heq ⟨w, (Finset.mem_erase.mp hw).1⟩
          · exact congrFun heq ⟨v, hv⟩
        · intro g _
          let f : Fin H.numV → ZMod 2 := fun v =>
            if hv : v = v₀ then -(∑ w ∈ Finset.univ.erase v₀,
              if hw : w = v₀ then 0 else g ⟨w, hw⟩)
            else g ⟨v, hv⟩
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold totalCharge
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₀)]
            have hf0 : f v₀ = -(∑ w ∈ Finset.univ.erase v₀, f w) := by
              dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
              congr 1; refine Finset.sum_congr rfl fun w hw => ?_
              have hne := (Finset.mem_erase.mp hw).1
              rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne)]
            rw [hf0, neg_add_cancel]
          · funext ⟨v, hv⟩; dsimp only [f]; rw [dite_eq_right_of_eq_false (eq_false hv)]
      rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
    have hF1_card : F1.card = 2 ^ (H.numV - 1) := by
      have hbij : F1.card = F0.card := by
        refine Finset.card_bij (fun f _ v => f v + f1 v) ?_ ?_ ?_
        · intro f hf
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hf1 := (Finset.mem_filter.mp hf).2
          unfold totalCharge at hf1 ⊢
          rw [Finset.sum_add_distrib, hf1]
          have : (∑ v : Fin H.numV, f1 v) = 1 := hf1_ch
          rw [this]; decide
        · intro a _ b _ heq
          funext v; have := congrFun heq v; exact add_right_cancel this
        · intro f hf
          refine ⟨fun v => f v + f1 v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hf0 := (Finset.mem_filter.mp hf).2
            unfold totalCharge at hf0 ⊢
            rw [Finset.sum_add_distrib, hf0, zero_add]; exact hf1_ch
          · funext v; have h2 : f1 v + f1 v = 0 := by rcases zmod2_cases (f1 v) with h | h <;> rw [h] <;> decide
            rw [add_assoc, h2, add_zero]
      rw [hbij, hF0_card]
    have hpart : (∑ f : Fin H.numV → ZMod 2,
        (if totalCharge H f = 0 then (1 : ℚ) else -1) * (cubicCFIMat H hreg f).permanent) =
        (∑ f ∈ F0, (cubicCFIMat H hreg f).permanent) -
        (∑ f ∈ F1, (cubicCFIMat H hreg f).permanent) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => totalCharge H f = 0)]
      have hF1_eq : Finset.univ.filter (fun f : Fin H.numV → ZMod 2 => ¬ totalCharge H f = 0) = F1 := by
        ext f; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (totalCharge H f) with h | h <;> rw [h] <;> decide
      rw [hF1_eq]
      have h0 : (∑ f ∈ F0, (if totalCharge H f = 0 then (1 : ℚ) else -1) *
          (cubicCFIMat H hreg f).permanent) = ∑ f ∈ F0, (cubicCFIMat H hreg f).permanent :=
        Finset.sum_congr rfl fun f hf => by rw [ite_pos (Finset.mem_filter.mp hf).2, one_mul]
      have h1 : (∑ f ∈ F1, (if totalCharge H f = 0 then (1 : ℚ) else -1) *
          (cubicCFIMat H hreg f).permanent) = -(∑ f ∈ F1, (cubicCFIMat H hreg f).permanent) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : totalCharge H f ≠ 0 := by rw [(Finset.mem_filter.mp hf).2]; decide
        rw [ite_neg hne, neg_one_mul]
      rw [h0, h1, sub_eq_add_neg]
    rw [hpart]
    have hconst0 : (∑ f ∈ F0, (cubicCFIMat H hreg f).permanent) =
        (F0.card : ℚ) * (cubicCFIMat H hreg 0).permanent := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun f hf =>
        cubicCFIMat_perm_eq_of_totalCharge_eq H hreg hconn f 0
          ((Finset.mem_filter.mp hf).2.trans hf0_ch.symm)
    have hconst1 : (∑ f ∈ F1, (cubicCFIMat H hreg f).permanent) =
        (F1.card : ℚ) * (cubicCFIMat H hreg f1).permanent := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun f hf =>
        cubicCFIMat_perm_eq_of_totalCharge_eq H hreg hconn f f1
          ((Finset.mem_filter.mp hf).2.trans hf1_ch.symm)
    rw [hconst0, hconst1, hF0_card, hF1_card]
    push_cast; ring
  have hVpos : 1 ≤ H.numV := Fin.pos v₀
  have hdiff : (cubicCFIMat H hreg 0).permanent - (cubicCFIMat H hreg f1).permanent =
      (-1 : ℚ) ^ H.numE * (2 : ℚ) ^ (H.numE + 1) := by
    rw [hsplit_f] at hwalsh
    have hpow_split : (2 : ℚ) ^ (H.numV + H.numE) =
        (2 : ℚ) ^ (H.numV - 1) * (2 : ℚ) ^ (H.numE + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split] at hwalsh
    have hne0 : (2 : ℚ) ^ (H.numV - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hne0
    linarith
  refine ⟨hdiff, ?_, hnonneg 0, hnonneg f1⟩
  intro heq
  rw [heq, sub_self] at hdiff
  have hne : (-1 : ℚ) ^ H.numE * (2 : ℚ) ^ (H.numE + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  exact hne hdiff.symm

-- Doubly-copied symmetric bipartite adjacency index `Fin 2 × Fin 2 × Fin (4 * H.numV) ≃ Fin (16 * H.numV)`:
-- copy `c : Fin 2`, bipartite side `s : Fin 2` (`0 = row`, `1 = col`), local index `i : Fin (4 * H.numV)`.
private noncomputable def symAdj2Equiv (H : UrqGraph) :
    (Fin 2 × Fin 2 × Fin (4 * H.numV)) ≃ Fin (16 * H.numV) :=
  (Fintype.equivFin (Fin 2 × Fin 2 × Fin (4 * H.numV))).trans
    (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))

/-- **Doubled `16|V| × 16|V|` Symmetric Cubic `CFI` Adjacency Matrix (`cubicCFISymAdj2 H hreg f`):**
Two identical copies of the bipartite adjacency matrix `[[0, M], [Mᵀ, 0]]`, so:
1. `Perm(cubicCFISymAdj2 H hreg f) = (Perm(cubicCFIMat H hreg f)) ^ 4`;
2. Every local edge twist `edgeTwist2 H hreg e` is an **even permutation** (`Equiv.Perm.sign = 1`). -/
noncomputable def cubicCFISymAdj2 (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) : Matrix (Fin (16 * H.numV)) (Fin (16 * H.numV)) ℚ :=
  fun x y =>
    let ⟨cx, sx, ix⟩ := (symAdj2Equiv H).symm x
    let ⟨cy, sy, iy⟩ := (symAdj2Equiv H).symm y
    if cx = cy then
      if sx = 0 ∧ sy = 1 then cubicCFIMat H hreg f ix iy
      else if sx = 1 ∧ sy = 0 then cubicCFIMat H hreg f iy ix
      else 0
    else 0

-- Permanent of a `2 × 2` block-diagonal matrix `A ⊕ B` equals `A.permanent * B.permanent`,
-- and permanent of `[[0, M], [Mᵀ, 0]]` equals `(M.permanent)^2`.
private theorem perm_block_diag_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (A : Matrix α α ℚ) (B : Matrix β β ℚ) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent := by
  classical
  rw [Matrix.permanent, Matrix.permanent, Matrix.permanent, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let good : Finset (Equiv.Perm (α ⊕ β)) :=
    Finset.univ.filter fun σ => (∀ a, ∃ a', σ (Sum.inl a) = Sum.inl a') ∧
      (∀ b, ∃ b', σ (Sum.inr b) = Sum.inr b')
  have hsub : (∑ σ : Equiv.Perm (α ⊕ β), ∏ x, Matrix.fromBlocks A 0 0 B (σ x) x) =
      ∑ σ ∈ good, ∏ x, Matrix.fromBlocks A 0 0 B (σ x) x := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    by_cases h1 : ∀ a, ∃ a', σ (Sum.inl a) = Sum.inl a'
    · obtain ⟨b, hb⟩ := hnot h1
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr b)) ?_
      cases hσ : σ (Sum.inr b) with
      | inl a => simp [Matrix.fromBlocks]
      | inr b' => exact absurd hσ (hb b')
    · push Not at h1; obtain ⟨a, ha⟩ := h1
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
      cases hσ : σ (Sum.inl a) with
      | inl a' => exact absurd hσ (ha a')
      | inr b => simp [Matrix.fromBlocks]
  rw [hsub, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Equiv.sumCongr p.1 p.2)
    (fun p _ => by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun a => ⟨p.1 a, rfl⟩, fun b => ⟨p.2 b, rfl⟩⟩)
    (fun p₁ _ p₂ _ heq => by
      refine Prod.ext (Equiv.ext fun a => ?_) (Equiv.ext fun b => ?_)
      · exact Sum.inl.inj (Equiv.congr_fun heq (Sum.inl a))
      · exact Sum.inr.inj (Equiv.congr_fun heq (Sum.inr b)))
    (fun σ hσ => by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let pA : Equiv.Perm α := Equiv.ofBijective (fun a => Classical.choose (hσ.1 a)) (by
        have hinj : Function.Injective (fun a => Classical.choose (hσ.1 a)) := fun a₁ a₂ h => by
          have h1 := Classical.choose_spec (hσ.1 a₁)
          have h2 := Classical.choose_spec (hσ.1 a₂)
          dsimp only at h
          rw [h] at h1
          exact Sum.inl.inj (σ.injective (h1.trans h2.symm))
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
      let pB : Equiv.Perm β := Equiv.ofBijective (fun b => Classical.choose (hσ.2 b)) (by
        have hinj : Function.Injective (fun b => Classical.choose (hσ.2 b)) := fun b₁ b₂ h => by
          have h1 := Classical.choose_spec (hσ.2 b₁)
          have h2 := Classical.choose_spec (hσ.2 b₂)
          dsimp only at h
          rw [h] at h1
          exact Sum.inr.inj (σ.injective (h1.trans h2.symm))
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
      refine ⟨(pA, pB), Finset.mem_univ _, ?_⟩
      ext x; cases x with
      | inl a => exact (Classical.choose_spec (hσ.1 a)).symm
      | inr b => exact (Classical.choose_spec (hσ.2 b)).symm)
    (fun p _ => by
      rw [Fintype.prod_sum_type]; rfl)

private theorem perm_antidiag_eq {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℚ) :
    (Matrix.fromBlocks 0 M Mᵀ 0).permanent = M.permanent ^ 2 := by
  let swapSum : Equiv.Perm (α ⊕ α) := Equiv.sumComm α α
  have h1 : (Matrix.fromBlocks (0 : Matrix α α ℚ) M Mᵀ 0).permanent =
      ((Matrix.fromBlocks (0 : Matrix α α ℚ) M Mᵀ 0).submatrix swapSum id).permanent :=
    (Matrix.permanent_permute_cols swapSum _).symm
  have h2 : (Matrix.fromBlocks (0 : Matrix α α ℚ) M Mᵀ 0).submatrix swapSum id =
      Matrix.fromBlocks Mᵀ 0 0 M := by
    ext x y; cases x <;> cases y <;> simp [Matrix.fromBlocks, swapSum]
  rw [h1, h2, perm_block_diag_eq, Matrix.permanent_transpose, sq]

/-- Exact permanent of `cubicCFISymAdj2 H hreg f` equals `(Perm(cubicCFIMat H hreg f)) ^ 4`. -/
theorem cubicCFISymAdj2_permanent (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) :
    (cubicCFISymAdj2 H hreg f).permanent = (cubicCFIMat H hreg f).permanent ^ 4 := by
  let M := cubicCFIMat H hreg f
  let B := Matrix.fromBlocks (0 : Matrix (Fin (4 * H.numV)) (Fin (4 * H.numV)) ℚ) M Mᵀ 0
  let B2 := Matrix.fromBlocks B 0 0 B
  let e2 : (Fin (4 * H.numV) ⊕ Fin (4 * H.numV)) ⊕ (Fin (4 * H.numV) ⊕ Fin (4 * H.numV)) ≃
      Fin (16 * H.numV) :=
    { toFun := fun s =>
        symAdj2Equiv H (match s with
          | Sum.inl (Sum.inl i) => (0, 0, i)
          | Sum.inl (Sum.inr i) => (0, 1, i)
          | Sum.inr (Sum.inl i) => (1, 0, i)
          | Sum.inr (Sum.inr i) => (1, 1, i))
      invFun := fun x =>
        match (symAdj2Equiv H).symm x with
        | (⟨0, _⟩, ⟨0, _⟩, i) => Sum.inl (Sum.inl i)
        | (⟨0, _⟩, ⟨1, _⟩, i) => Sum.inl (Sum.inr i)
        | (⟨1, _⟩, ⟨0, _⟩, i) => Sum.inr (Sum.inl i)
        | (⟨1, _⟩, ⟨1, _⟩, i) => Sum.inr (Sum.inr i)
      left_inv := fun s => by rcases s with (i | i) | (i | i) <;> simp
      right_inv := fun x => by
        have h := (symAdj2Equiv H).apply_symm_apply x
        rcases hq : (symAdj2Equiv H).symm x with ⟨⟨c, hc⟩, ⟨s, hs⟩, i⟩
        interval_cases c <;> interval_cases s <;> simpa [hq] using h }
  have hsub : (cubicCFISymAdj2 H hreg f).submatrix e2 e2 = B2 := by
    ext x y
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
      simp [cubicCFISymAdj2, B2, B, M, e2, Matrix.fromBlocks]
  have hperm_e2 : (cubicCFISymAdj2 H hreg f).permanent = B2.permanent := by
    rw [← hsub, Matrix.permanent, Matrix.permanent]
    refine Finset.sum_bij (fun σ _ => e2.trans (σ.trans e2.symm)) (fun _ _ => Finset.mem_univ _)
      (fun σ₁ _ σ₂ _ h => by
        ext x; have hx := Equiv.congr_fun h (e2.symm x)
        simp only [Equiv.trans_apply, e2.apply_symm_apply] at hx
        exact congrArg Fin.val (e2.symm.injective hx))
      (fun τ _ => ⟨e2.symm.trans (τ.trans e2), Finset.mem_univ _, by ext x; simp⟩)
      (fun σ _ => by
        rw [← Equiv.prod_comp e2 (fun i => cubicCFISymAdj2 H hreg f (σ i) i)]
        refine Finset.prod_congr rfl fun y _ => by simp [Matrix.submatrix_apply])
  rw [hperm_e2, perm_block_diag_eq, perm_antidiag_eq]
  ring

/-- **Symmetric Adjacency Permanent Separation (`cubicCFISymAdj2_perm_ne`):**
For every connected `3`-regular `H` (`0 < H.numV`) and vertex `v₀`,
`Perm(cubicCFISymAdj2 H hreg 0) ≠ Perm(cubicCFISymAdj2 H hreg (singleCharge v₀))`. -/
theorem cubicCFISymAdj2_perm_ne (H : UrqGraph) (hreg : H.IsRegular 3) (hconn : H.IsConnected)
    (v₀ : Fin H.numV) :
    let f1 : Fin H.numV → ZMod 2 := fun v => if v = v₀ then 1 else 0
    (cubicCFISymAdj2 H hreg 0).permanent ≠ (cubicCFISymAdj2 H hreg f1).permanent := by
  intro f1 heq
  rw [cubicCFISymAdj2_permanent, cubicCFISymAdj2_permanent] at heq
  have ⟨_, hne, h0, h1⟩ := cubicCFIMat_perm_diff H hreg hconn v₀
  have hsq : (cubicCFIMat H hreg 0).permanent ^ 2 = (cubicCFIMat H hreg f1).permanent ^ 2 := by
    have h4 : ((cubicCFIMat H hreg 0).permanent ^ 2 - (cubicCFIMat H hreg f1).permanent ^ 2) *
        ((cubicCFIMat H hreg 0).permanent ^ 2 + (cubicCFIMat H hreg f1).permanent ^ 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp h4 with hl | hr
    · linarith
    · have : (cubicCFIMat H hreg 0).permanent = 0 ∧ (cubicCFIMat H hreg f1).permanent = 0 := by
        constructor <;> nlinarith
      exact absurd (this.1.trans this.2.symm) hne
  have hprod : ((cubicCFIMat H hreg 0).permanent - (cubicCFIMat H hreg f1).permanent) *
      ((cubicCFIMat H hreg 0).permanent + (cubicCFIMat H hreg f1).permanent) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with hl | hr
  · exact hne (sub_eq_zero.mp hl)
  · exact hne (by linarith)

/-- Base vertices of `H` associated with node `x : Fin (16 * H.numV)` of `cubicCFISymAdj2 H hreg`. -/
noncomputable def nodeBaseVerts (H : UrqGraph) (hreg : H.IsRegular 3)
    (x : Fin (16 * H.numV)) : Finset (Fin H.numV) :=
  let ⟨_, sx, ix⟩ := (symAdj2Equiv H).symm x
  if sx = 0 then
    {((cubicCFIRowEquiv H).symm ix).1}
  else
    match (cubicCFIColEquiv H hreg).symm ix with
    | Sum.inl (e, _) => {(H.endpoints e).1, (H.endpoints e).2}
    | Sum.inr w => {w}

/-- Every node of `cubicCFISymAdj2` belongs to at most `2` base vertices of `H`. -/
theorem nodeBaseVerts_card_le_two (H : UrqGraph) (hreg : H.IsRegular 3)
    (x : Fin (16 * H.numV)) : (nodeBaseVerts H hreg x).card ≤ 2 := by
  dsimp only [nodeBaseVerts]
  split_ifs
  · simp
  · cases (cubicCFIColEquiv H hreg).symm _ with
    | inl eb => exact Nat.le_trans (Finset.card_insert_le _ _) (by simp)
    | inr w => simp

-- Helper: `edgeTwist2` on a single copy of `Fin 2 × Fin (4 * H.numV)`.
private noncomputable def edgeTwistOneCopy (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE) :
    Equiv.Perm (Fin 2 × Fin (4 * H.numV)) :=
  let pRow : Equiv.Perm (Fin (4 * H.numV)) :=
    (cubicCFIRowEquiv H).symm.trans ((edgeTwistRowPerm H hreg e).trans (cubicCFIRowEquiv H))
  let pCol : Equiv.Perm (Fin (4 * H.numV)) :=
    (cubicCFIColEquiv H hreg).symm.trans ((edgeTwistColPerm H e).trans (cubicCFIColEquiv H hreg))
  { toFun := fun ⟨s, i⟩ => if s = 0 then (0, pRow i) else (1, pCol i)
    invFun := fun ⟨s, i⟩ => if s = 0 then (0, pRow.symm i) else (1, pCol.symm i)
    left_inv := fun ⟨⟨s, hs⟩, i⟩ => by interval_cases s <;> simp
    right_inv := fun ⟨⟨s, hs⟩, i⟩ => by interval_cases s <;> simp }

/-- **Doubled Even Edge Twist (`edgeTwist2 H hreg e`):**
Applies `(edgeTwistRowPerm e, edgeTwistColPerm e)` identically to BOTH copies of `cubicCFISymAdj2`,
giving an **even permutation** (`Equiv.Perm.sign = 1`) that transports `f` to `flipEdgeCharge H f e`,
fixes all nodes outside `{(H.endpoints e).1, (H.endpoints e).2}`, and preserves `nodeBaseVerts`. -/
noncomputable def edgeTwist2 (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE) :
    Equiv.Perm (Fin (16 * H.numV)) :=
  let pOne := edgeTwistOneCopy H hreg e
  let pTwo : Equiv.Perm (Fin 2 × Fin 2 × Fin (4 * H.numV)) :=
    { toFun := fun ⟨c, si⟩ => (c, pOne si)
      invFun := fun ⟨c, si⟩ => (c, pOne.symm si)
      left_inv := fun ⟨c, si⟩ => by simp
      right_inv := fun ⟨c, si⟩ => by simp }
  (symAdj2Equiv H).symm.trans (pTwo.trans (symAdj2Equiv H))

private theorem edgeTwist2_apply_symm (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE)
    (x : Fin (16 * H.numV)) :
    (symAdj2Equiv H).symm (edgeTwist2 H hreg e x) =
      let ⟨c, s, i⟩ := (symAdj2Equiv H).symm x
      if s = 0 then
        (c, 0, cubicCFIRowEquiv H (edgeTwistRowPerm H hreg e ((cubicCFIRowEquiv H).symm i)))
      else
        (c, 1, cubicCFIColEquiv H hreg (edgeTwistColPerm H e ((cubicCFIColEquiv H hreg).symm i))) := by
  dsimp only [edgeTwist2, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [(symAdj2Equiv H).symm_apply_apply]
  rcases (symAdj2Equiv H).symm x with ⟨c, ⟨s, hs⟩, i⟩
  interval_cases s <;> rfl

/-- Every doubled edge twist `edgeTwist2 H hreg e` is an **even permutation** (`sign = 1`). -/
theorem edgeTwist2_sign_eq_one (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE) :
    Equiv.Perm.sign (edgeTwist2 H hreg e) = 1 := by
  let pOne := edgeTwistOneCopy H hreg e
  let eCopy : (Fin 2 × Fin (4 * H.numV)) ⊕ (Fin 2 × Fin (4 * H.numV)) ≃
      (Fin 2 × Fin 2 × Fin (4 * H.numV)) :=
    { toFun := fun x => match x with | Sum.inl si => (0, si) | Sum.inr si => (1, si)
      invFun := fun ⟨⟨c, _⟩, si⟩ => if c = 0 then Sum.inl si else Sum.inr si
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun ⟨⟨c, hc⟩, si⟩ => by interval_cases c <;> rfl }
  have hconj : edgeTwist2 H hreg e =
      Equiv.permCongr (eCopy.trans (symAdj2Equiv H)) (Equiv.Perm.sumCongr pOne pOne) := by
    ext x
    simp only [edgeTwist2, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.coe_fn_mk,
      Equiv.symm_trans_apply]
    rcases h : (symAdj2Equiv H).symm x with ⟨⟨c, hc⟩, si⟩
    interval_cases c <;> simp [eCopy, pOne]
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  exact Int.units_mul_self _

private theorem fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `matPermAction (edgeTwist2 H hreg e)` transports `cubicCFISymAdj2 H hreg (flipEdgeCharge H f e)`
to `cubicCFISymAdj2 H hreg f`. -/
theorem cubicCFISymAdj2_edgeTwist2 (H : UrqGraph) (hreg : H.IsRegular 3)
    (f : Fin H.numV → ZMod 2) (e : Fin H.numE) :
    matPermAction (edgeTwist2 H hreg e) (cubicCFISymAdj2 H hreg (flipEdgeCharge H f e)) =
      cubicCFISymAdj2 H hreg f := by
  ext x y
  dsimp only [matPermAction, Matrix.submatrix_apply, cubicCFISymAdj2]
  rw [edgeTwist2_apply_symm, edgeTwist2_apply_symm]
  rcases (symAdj2Equiv H).symm x with ⟨cx, sx, ix⟩
  rcases (symAdj2Equiv H).symm y with ⟨cy, sy, iy⟩
  rcases fin2_cases sx with rfl | rfl <;> rcases fin2_cases sy with rfl | rfl
  · simp
  · by_cases hxy : cx = cy
    · simp only [hxy, ↓reduceIte, and_self, show (1 : Fin 2) ≠ 0 by decide,
        cubicCFIMat, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      exact cubicCFIMatRaw_edgeTwist H hreg f e _ _
    · simp [hxy]
  · by_cases hxy : cx = cy
    · simp only [hxy, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, false_and, and_self,
        cubicCFIMat, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      exact cubicCFIMatRaw_edgeTwist H hreg f e _ _
    · simp [hxy]
  · simp

/-- `edgeTwist2 H hreg e` preserves `nodeBaseVerts` identically on every node `x`. -/
theorem nodeBaseVerts_edgeTwist2 (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE)
    (x : Fin (16 * H.numV)) :
    nodeBaseVerts H hreg (edgeTwist2 H hreg e x) = nodeBaseVerts H hreg x := by
  dsimp only [nodeBaseVerts]
  rw [edgeTwist2_apply_symm]
  rcases (symAdj2Equiv H).symm x with ⟨cx, sx, ix⟩
  rcases fin2_cases sx with rfl | rfl
  · simp only [↓reduceIte, Equiv.symm_apply_apply]
    dsimp only [edgeTwistRowPerm, Equiv.coe_fn_mk]
    rcases (cubicCFIRowEquiv H).symm ix with ⟨v, a⟩
    by_cases he : e ∈ H.incEdges v
    · rw [dite_eq_left_of_eq_true (eq_true he)]
    · rw [dite_eq_right_of_eq_false (eq_false he)]
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Equiv.symm_apply_apply]
    dsimp only [edgeTwistColPerm, Equiv.coe_fn_mk]
    cases (cubicCFIColEquiv H hreg).symm ix with
    | inl eb => rfl
    | inr w => rfl

/-- `edgeTwist2 H hreg e` fixes every node `x` whose `nodeBaseVerts` is disjoint from
`{(H.endpoints e).1, (H.endpoints e).2}`. -/
theorem edgeTwist2_fix_of_disjoint (H : UrqGraph) (hreg : H.IsRegular 3) (e : Fin H.numE)
    (x : Fin (16 * H.numV))
    (h1 : (H.endpoints e).1 ∉ nodeBaseVerts H hreg x)
    (h2 : (H.endpoints e).2 ∉ nodeBaseVerts H hreg x) :
    edgeTwist2 H hreg e x = x := by
  apply (symAdj2Equiv H).symm.injective
  rw [edgeTwist2_apply_symm]
  dsimp only [nodeBaseVerts] at h1 h2
  rcases hq : (symAdj2Equiv H).symm x with ⟨cx, sx, ix⟩
  rw [hq] at h1 h2
  rcases fin2_cases sx with rfl | rfl
  · simp only [↓reduceIte, Finset.mem_singleton] at h1 h2
    simp only [↓reduceIte]
    have hnotinc : e ∉ H.incEdges ((cubicCFIRowEquiv H).symm ix).1 := by
      rw [UrqGraph.mem_incEdges]; push Not; exact ⟨h1, h2⟩
    have hfix : edgeTwistRowPerm H hreg e ((cubicCFIRowEquiv H).symm ix) =
        (cubicCFIRowEquiv H).symm ix := by
      dsimp only [edgeTwistRowPerm, Equiv.coe_fn_mk]
      rw [dite_eq_right_of_eq_false (eq_false hnotinc)]
    rw [hfix, Equiv.apply_symm_apply]
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1 h2 ⊢
    have hfix : edgeTwistColPerm H e ((cubicCFIColEquiv H hreg).symm ix) =
        (cubicCFIColEquiv H hreg).symm ix := by
      dsimp only [edgeTwistColPerm, Equiv.coe_fn_mk]
      cases hc : (cubicCFIColEquiv H hreg).symm ix with
      | inr w => rfl
      | inl eb =>
          rw [hc] at h1
          have hne : eb.1 ≠ e := fun heq => by
            subst heq; exact h1 (Finset.mem_insert_self _ _)
          dsimp only; rw [ite_neg hne]
    rw [hfix, Equiv.apply_symm_apply]


end PNP.DawarPagoSeppeltSymVPCore
