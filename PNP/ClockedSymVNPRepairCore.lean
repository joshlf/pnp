/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DawarPagoSeppeltSymVPCore
import PNP.DawarPagoSeppeltSymVPOrbitCore
import PNP.SymmetricCircuitAndEPCAtlas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Clean-Room Bounded Equivariant `Sym-VNP` (`ClockedInSymVNP`) & Non-Collapse Repair

Additive soundness repair for `DawarPagoSeppeltSymVPCore.InSymVNP` (Dawar, Pago, and Seppelt,
`https://doi.org/10.48550/arXiv.2502.06740`), without modifying any existing repository file:
1. **Legacy Collapse (`Section 1`):** `DawarPagoSeppeltSymVPCore.InSymVNP` allows an arbitrary `K`, so
   every `S_n`-invariant family collapses into it (`f_step`, `f_exp`).
2. **Bounded Equivariant Kernel Circuits (`Section 2`):** `SymKernelGate` adds `.inSet` and `.mulSet`
   while retaining `.mulPair` (`mulPair_self_ne_mulSet_singleton`); `SymAlgCircuit.toSymKernelCircuit`
   establishes `inSymVP_subset_clockedInSymVNP`.
3. **Constructive Ryser Witness (`Section 3`):** `ryserKernelCircuit` witnesses `clocked_perm_in_symVNP`
   over any `[CommRing R]` (`clocked_det_in_symVP_and_perm_in_symVNP_not_symVP`).
4. **Unconditional Non-Collapse (`Section 4`):** `eval_diag_poly` for arbitrary `n : Nat` applies
   `Polynomial.card_roots'` to separate `¬ ClockedInSymVNP f_step` and `¬ ClockedInSymVNP f_exp`.

## References & Honest Scope

- Leslie G. Valiant, *Completeness Classes in Algebra*, *Theor. Comput. Sci.* **8**(2):189–201
  (1979), `https://doi.org/10.1016/0304-3975(79)90044-6`.
- Anuj Dawar, Benedikt Pago, and Tim Seppelt, *Symmetric Algebraic Circuits* (2025),
  `https://doi.org/10.48550/arXiv.2502.06740`.
- Proves `Sym-VP ⊆ ClockedInSymVNP`, `Det ∈ Sym-VP`, `Perm ∈ ClockedInSymVNP`, `Perm ∉ Sym-VP`, and
  strict non-collapse; `VP` vs. `VNP` and `P` vs. `NP` remain open.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedSymVNPRepairCore

open scoped BigOperators
open Matrix Polynomial
open PNP.DawarPagoSeppeltSymVPCore
open PNP.DawarPagoSeppeltSymVPOrbitCore

private theorem ite_pos' {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with | isFalse h => exact absurd hc h | isTrue _ => rfl

private theorem ite_neg' {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with | isTrue h => exact absurd h hc | isFalse _ => rfl

private theorem sum_image_perm_eq {n : Nat} {β : Type _} [AddCommMonoid β]
    (π : Equiv.Perm (Fin n)) (g : Finset (Fin n) → β) :
    (∑ S : Finset (Fin n), g (S.image π)) = ∑ S : Finset (Fin n), g S := by
  refine Finset.sum_bij (fun S _ => S.image π) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro S₁ _ S₂ _ heq
    ext x
    have hmem : π x ∈ S₁.image π ↔ π x ∈ S₂.image π := by rw [heq]
    simpa [Finset.mem_image, π.injective.eq_iff] using hmem
  · intro T _
    refine ⟨T.image π.symm, Finset.mem_univ _, ?_⟩
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, hxy⟩
      have : z = y := by simpa using hxy
      exact this ▸ hz
    · intro hy
      exact ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩

private theorem image_univ_comp_perm {α β : Type _} [Fintype α] [DecidableEq β]
    (π : Equiv.Perm α) (f : α → β) :
    (Finset.univ.image fun j => f (π j)) = Finset.univ.image f := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨π j, hj⟩, fun ⟨j, hj⟩ => ⟨π.symm j, by simpa using hj⟩⟩

/-! ## Section 1: Refutation of Legacy `InSymVNP` Total Collapse -/

/-- Simultaneous `S_n`-invariant discontinuous zero-indicator function `f_step`: evaluates to `1`
on the zero matrix and `0` everywhere else over `ℚ`. -/
noncomputable def f_step (n : Nat) (X : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  letI := Classical.propDecidable
  if X = 0 then 1 else 0

/-- Simultaneous `S_n`-invariant exponential-degree diagonal monomial family `f_exp`: evaluates to
`∏ i : Fin n, (X i i) ^ (2 ^ n)` over `ℚ`. -/
def f_exp (n : Nat) (X : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∏ i : Fin n, (X i i) ^ (2 ^ n)

private theorem matPermAction_eq_zero_iff {R : Type} [Zero R] {n : Nat}
    (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) R) :
    matPermAction π X = 0 ↔ X = 0 := by
  constructor
  · intro h; ext i j
    have hij := congrFun (congrFun h (π.symm i)) (π.symm j)
    simpa [matPermAction] using hij
  · intro h; subst h; ext i j; rfl

/-- `f_step n` is `S_n`-invariant under simultaneous row-and-column permutation. -/
theorem f_step_matPermInvariant (n : Nat) : MatPolySymInvariant (f_step n) := by
  intro π X; dsimp only [f_step]
  by_cases hX : X = 0
  · rw [ite_pos' ((matPermAction_eq_zero_iff π X).mpr hX), ite_pos' hX]
  · rw [ite_neg' (mt (matPermAction_eq_zero_iff π X).mp hX), ite_neg' hX]

/-- `f_exp n` is `S_n`-invariant under simultaneous row-and-column permutation. -/
theorem f_exp_matPermInvariant (n : Nat) : MatPolySymInvariant (f_exp n) := by
  intro π X; dsimp only [f_exp, matPermAction, Matrix.submatrix_apply]
  exact Equiv.prod_comp π (fun i => (X i i) ^ (2 ^ n))

/-- **Total Collapse of Legacy `InSymVNP` (`symvnp_legacy_collapses_all_invariant`):**
Every `S_n`-invariant matrix family `f` satisfies `DawarPagoSeppeltSymVPCore.InSymVNP f`,
witnessed trivially by concentrating all weight on `S = ∅`. -/
theorem symvnp_legacy_collapses_all_invariant {R : Type} [CommRing R]
    (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R)
    (hf : ∀ n : Nat, MatPolySymInvariant (f n)) :
    InSymVNP f := by
  refine ⟨fun n S X => if S = ∅ then f n X else 0, ?_, ?_⟩
  · intro n π S X; dsimp only
    by_cases hS : S = ∅
    · subst hS; simp [hf n π X]
    · rw [ite_neg' hS, ite_neg' (by simpa [Finset.image_eq_empty] using hS)]
  · intro n X
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro S _ hS; exact ite_neg' hS
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every legacy `InSymVNP` family is `S_n`-invariant (`InSymVNP f ↔ ∀ n, MatPolySymInvariant (f n)`). -/
theorem symvnp_legacy_implies_invariant {R : Type} [CommRing R]
    (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R) (hf : InSymVNP f) :
    ∀ n : Nat, MatPolySymInvariant (f n) := by
  obtain ⟨K, hKeqv, hKsum⟩ := hf
  intro n π X
  rw [hKsum n (matPermAction π X), hKsum n X]
  rw [Finset.sum_congr rfl fun S _ => hKeqv n π S X]
  exact sum_image_perm_eq π (fun S => K n S X)

/-- Concrete refutation witness: legacy `InSymVNP` accepts the discontinuous step function `f_step`. -/
theorem symvnp_legacy_accepts_step_fn : InSymVNP f_step :=
  symvnp_legacy_collapses_all_invariant f_step f_step_matPermInvariant

/-- Concrete refutation witness: legacy `InSymVNP` accepts the exponential-degree family `f_exp`. -/
theorem symvnp_legacy_accepts_exp_degree : InSymVNP f_exp :=
  symvnp_legacy_collapses_all_invariant f_exp f_exp_matPermInvariant

/-! ## Section 2: Bounded Equivariant Kernel Circuits (`SymKernelCircuit`) & `ClockedInSymVNP` -/

/-- Algebraic kernel-circuit gate over ring `R` on `n × n` matrix variables `X_{i, j}` and
subset membership variables `Y_k = ⟦k ∈ S⟧` (`m` wires). Binary `.mulPair u v` is preserved
explicitly alongside unbounded `.mulSet` so squaring wires `u = v` never collapse via
`Finset` deduplication `{u, u} = {u}`. -/
inductive SymKernelGate (R : Type) (n m : Nat) where
  -- Ring constant `c`.
  | const (c : R)
  -- Matrix entry input `X_{i, j}`.
  | inp (i j : Fin n)
  -- Subset membership indicator `1` if `k ∈ S` else `0`.
  | inSet (k : Fin n)
  -- Scalar multiple `c * val(u)`.
  | smul (c : R) (u : Fin m)
  -- Unbounded-fan-in symmetric sum `∑_{u ∈ children} val(u)`.
  | add (children : Finset (Fin m))
  -- Binary commutative product `val(u) * val(v)` (preserving `u = v` squaring).
  | mulPair (u v : Fin m)
  -- Unbounded-fan-in symmetric product `∏_{u ∈ children} val(u)`.
  | mulSet (children : Finset (Fin m))

/-- **Bounded Equivariant `S_n`-Symmetric Kernel Circuit (`SymKernelCircuit R n`):**
Acyclic algebraic circuit on matrix entries `X_{i, j}` and subset indicators `inSet k`, with an
automorphism action `act : Equiv.Perm (Fin n) → Equiv.Perm (Fin size)` fixing `out`. -/
structure SymKernelCircuit (R : Type) (n : Nat) where
  size : Nat
  gates : Fin size → SymKernelGate R n size
  depth : Fin size → Nat
  -- Strict acyclicity: children have strictly smaller `depth` than their parent gate.
  depth_smul : ∀ (g : Fin size) (c : R) (u : Fin size), gates g = .smul c u → depth u < depth g
  depth_add : ∀ (g : Fin size) (C : Finset (Fin size)),
    gates g = .add C → ∀ u ∈ C, depth u < depth g
  depth_mulPair : ∀ (g : Fin size) (u v : Fin size),
    gates g = .mulPair u v → depth u < depth g ∧ depth v < depth g
  depth_mulSet : ∀ (g : Fin size) (C : Finset (Fin size)),
    gates g = .mulSet C → ∀ u ∈ C, depth u < depth g
  out : Fin size
  -- Explicit `S_n`-automorphism homomorphism fixing `out` and preserving `depth` and gate semantics.
  act : Equiv.Perm (Fin n) → Equiv.Perm (Fin size)
  act_one : act 1 = 1
  act_mul : ∀ π σ : Equiv.Perm (Fin n), act (π * σ) = act π * act σ
  act_out : ∀ π : Equiv.Perm (Fin n), act π out = out
  act_depth : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size), depth (act π g) = depth g
  act_const : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (c : R),
    gates g = .const c → gates (act π g) = .const c
  act_inp : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (i j : Fin n),
    gates g = .inp i j → gates (act π g) = .inp (π i) (π j)
  act_inSet : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (k : Fin n),
    gates g = .inSet k → gates (act π g) = .inSet (π k)
  act_smul : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (c : R) (u : Fin size),
    gates g = .smul c u → gates (act π g) = .smul c (act π u)
  act_add : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (C : Finset (Fin size)),
    gates g = .add C → gates (act π g) = .add (C.image (act π))
  act_mulPair : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (u v : Fin size),
    gates g = .mulPair u v →
      gates (act π g) = .mulPair (act π u) (act π v) ∨
      gates (act π g) = .mulPair (act π v) (act π u)
  act_mulSet : ∀ (π : Equiv.Perm (Fin n)) (g : Fin size) (C : Finset (Fin size)),
    gates g = .mulSet C → gates (act π g) = .mulSet (C.image (act π))

/-- Evaluate gate `g` of `C : SymKernelCircuit R n` on subset `S` and matrix `X`. -/
def SymKernelCircuit.evalGate {R : Type} [CommRing R] {n : Nat} (C : SymKernelCircuit R n)
    (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R) (g : Fin C.size) : R :=
  match hg : C.gates g with
  | .const c => c
  | .inp i j => X i j
  | .inSet k => if k ∈ S then 1 else 0
  | .smul c u => have : C.depth u < C.depth g := C.depth_smul g c u hg; c * C.evalGate S X u
  | .add T => T.attach.sum fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_add g T hg u hu; C.evalGate S X u
  | .mulPair u v =>
      have : C.depth u < C.depth g := (C.depth_mulPair g u v hg).1
      have : C.depth v < C.depth g := (C.depth_mulPair g u v hg).2
      C.evalGate S X u * C.evalGate S X v
  | .mulSet T => T.attach.prod fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_mulSet g T hg u hu; C.evalGate S X u
termination_by C.depth g

/-- Evaluate `C : SymKernelCircuit R n` at its designated output gate `C.out` on `(S, X)`. -/
def SymKernelCircuit.eval {R : Type} [CommRing R] {n : Nat} (C : SymKernelCircuit R n)
    (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R) : R :=
  C.evalGate S X C.out

/-- Formal syntactic degree of gate `g` in `C : SymKernelCircuit R n` (`inSet` has degree `1`). -/
def SymKernelCircuit.gateDeg {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    (g : Fin C.size) : Nat :=
  match hg : C.gates g with
  | .const _ => 0
  | .inp _ _ => 1
  | .inSet _ => 1
  | .smul _ u => have : C.depth u < C.depth g := C.depth_smul g _ u hg; C.gateDeg u
  | .add T => T.attach.sup fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_add g T hg u hu; C.gateDeg u
  | .mulPair u v =>
      have : C.depth u < C.depth g := (C.depth_mulPair g u v hg).1
      have : C.depth v < C.depth g := (C.depth_mulPair g u v hg).2
      C.gateDeg u + C.gateDeg v
  | .mulSet T => T.attach.sum fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_mulSet g T hg u hu; C.gateDeg u
termination_by C.depth g

/-- Formal syntactic degree of `C : SymKernelCircuit R n` at its output gate `C.out`. -/
def SymKernelCircuit.formalDeg {R : Type} {n : Nat} (C : SymKernelCircuit R n) : Nat :=
  C.gateDeg C.out

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `const`. -/
theorem SymKernelCircuit.evalGate_const {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {c : R} (hg : C.gates g = .const c) : C.evalGate S X g = c := by
  rw [SymKernelCircuit.evalGate]; split <;>
    first | (rename_i _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `inp`. -/
theorem SymKernelCircuit.evalGate_inp {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {i j : Fin n} (hg : C.gates g = .inp i j) : C.evalGate S X g = X i j := by
  rw [SymKernelCircuit.evalGate]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `inSet`. -/
theorem SymKernelCircuit.evalGate_inSet {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {k : Fin n} (hg : C.gates g = .inSet k) :
    C.evalGate S X g = if k ∈ S then 1 else 0 := by
  rw [SymKernelCircuit.evalGate]; split <;>
    first | (rename_i _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `smul`. -/
theorem SymKernelCircuit.evalGate_smul {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {c : R} {u : Fin C.size} (hg : C.gates g = .smul c u) :
    C.evalGate S X g = c * C.evalGate S X u := by
  rw [SymKernelCircuit.evalGate]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `add`. -/
theorem SymKernelCircuit.evalGate_add {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .add T) :
    C.evalGate S X g = ∑ u ∈ T, C.evalGate S X u := by
  rw [SymKernelCircuit.evalGate]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.sum_attach _ _)

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `mulPair`. -/
theorem SymKernelCircuit.evalGate_mulPair {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {u v : Fin C.size} (hg : C.gates g = .mulPair u v) :
    C.evalGate S X g = C.evalGate S X u * C.evalGate S X v := by
  rw [SymKernelCircuit.evalGate]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

/-- Unfolding lemma for `SymKernelCircuit.evalGate` on `mulSet`. -/
theorem SymKernelCircuit.evalGate_mulSet {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R)
    {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .mulSet T) :
    C.evalGate S X g = ∏ u ∈ T, C.evalGate S X u := by
  rw [SymKernelCircuit.evalGate]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.prod_attach _ _)

private theorem SymKernelCircuit.gateDeg_const {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {c : R} (hg : C.gates g = .const c) : C.gateDeg g = 0 := by
  rw [SymKernelCircuit.gateDeg]; split <;> first | rfl | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDeg_inp {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {i j : Fin n} (hg : C.gates g = .inp i j) : C.gateDeg g = 1 := by
  rw [SymKernelCircuit.gateDeg]; split <;> first | rfl | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDeg_inSet {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {k : Fin n} (hg : C.gates g = .inSet k) : C.gateDeg g = 1 := by
  rw [SymKernelCircuit.gateDeg]; split <;> first | rfl | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDeg_smul {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {c : R} {u : Fin C.size} (hg : C.gates g = .smul c u) : C.gateDeg g = C.gateDeg u := by
  rw [SymKernelCircuit.gateDeg]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDeg_add {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .add T) : C.gateDeg g = T.sup C.gateDeg := by
  rw [SymKernelCircuit.gateDeg]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.sup_attach _ _)

private theorem SymKernelCircuit.gateDeg_mulPair {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {u v : Fin C.size} (hg : C.gates g = .mulPair u v) :
    C.gateDeg g = C.gateDeg u + C.gateDeg v := by
  rw [SymKernelCircuit.gateDeg]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDeg_mulSet {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .mulSet T) :
    C.gateDeg g = ∑ u ∈ T, C.gateDeg u := by
  rw [SymKernelCircuit.gateDeg]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.sum_attach _ _)

/-- **Gate-Level Equivariance of `SymKernelCircuit` (`evalGate_equivariant`):**
For every `π : Equiv.Perm (Fin n)` and gate `g`, evaluating `g` at `(S, matPermAction π X)` equals
evaluating `C.act π g` at `(S.image π, X)`. -/
theorem SymKernelCircuit.evalGate_equivariant {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    ∀ g : Fin C.size, C.evalGate S (matPermAction π X) g = C.evalGate (S.image π) X (C.act π g) := by
  have hstrong : ∀ (d : Nat) (h : Fin C.size), C.depth h ≤ d →
      C.evalGate S (matPermAction π X) h = C.evalGate (S.image π) X (C.act π h) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro h hd
        cases hg : C.gates h with
        | const c => rw [C.evalGate_const S _ hg, C.evalGate_const _ _ (C.act_const π h c hg)]
        | inp i j => rw [C.evalGate_inp S _ hg, C.evalGate_inp _ _ (C.act_inp π h i j hg)]; rfl
        | inSet k =>
            rw [C.evalGate_inSet S _ hg, C.evalGate_inSet _ _ (C.act_inSet π h k hg)]
            simp only [show π k ∈ S.image π ↔ k ∈ S by simp [Finset.mem_image, π.injective.eq_iff]]
        | smul c u =>
            have hdu := C.depth_smul h c u hg
            rw [C.evalGate_smul S _ hg, C.evalGate_smul _ _ (C.act_smul π h c u hg),
              ih (C.depth u) (by omega) u (le_refl _)]
        | add T =>
            rw [C.evalGate_add S _ hg, C.evalGate_add _ _ (C.act_add π h T hg),
              Finset.sum_image (fun _ _ _ _ hab => (C.act π).injective hab)]
            exact Finset.sum_congr rfl fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_add h T hg u hu) hd) u (le_refl _)
        | mulPair u v =>
            have hduv := C.depth_mulPair h u v hg
            rw [C.evalGate_mulPair S _ hg, ih (C.depth u) (by omega) u (le_refl _),
              ih (C.depth v) (by omega) v (le_refl _)]
            rcases C.act_mulPair π h u v hg with h1 | h2
            · rw [C.evalGate_mulPair _ _ h1]
            · rw [C.evalGate_mulPair _ _ h2, mul_comm]
        | mulSet T =>
            rw [C.evalGate_mulSet S _ hg, C.evalGate_mulSet _ _ (C.act_mulSet π h T hg),
              Finset.prod_image (fun _ _ _ _ hab => (C.act π).injective hab)]
            exact Finset.prod_congr rfl fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_mulSet h T hg u hu) hd) u (le_refl _)
  exact fun g => hstrong (C.depth g) g (le_refl _)

/-- **Global Output Equivariance of `SymKernelCircuit` (`eval_equivariant`):**
For every `π ∈ S_n`, `C.eval S (matPermAction π X) = C.eval (S.image π) X`. -/
theorem SymKernelCircuit.eval_equivariant {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    C.eval S (matPermAction π X) = C.eval (S.image π) X := by
  unfold SymKernelCircuit.eval
  rw [C.evalGate_equivariant π S X C.out, C.act_out π]

/-- Summing `C.eval S X` over all `S ⊆ Fin n` yields an `S_n`-invariant matrix polynomial. -/
theorem SymKernelCircuit.sum_eval_invariant {R : Type} [CommRing R] {n : Nat}
    (C : SymKernelCircuit R n) :
    MatPolySymInvariant (fun X : Matrix (Fin n) (Fin n) R => ∑ S : Finset (Fin n), C.eval S X) := by
  intro π X
  change (∑ S : Finset (Fin n), C.eval S (matPermAction π X)) = ∑ S : Finset (Fin n), C.eval S X
  rw [Finset.sum_congr rfl fun S _ => C.eval_equivariant π S X]
  exact sum_image_perm_eq π (fun S => C.eval S X)

/-- Support predicate for gate `g` of `C : SymKernelCircuit R n`: every even permutation
`π ∈ Alt(Fin n)` fixing `S` pointwise fixes `g` (`C.act π g = g`). -/
def SymKernelCircuit.HasGateSupport {R : Type} {n : Nat} (C : SymKernelCircuit R n)
    (g : Fin C.size) (S : Finset (Fin n)) : Prop :=
  ∀ π : Equiv.Perm (Fin n), Equiv.Perm.sign π = 1 → (∀ x ∈ S, π x = x) → C.act π g = g

/-- Circuit-level support-width bound `HasSupportWidth C k`: every gate `g` of `C` admits a
support `S` of cardinality `≤ k`. -/
def SymKernelCircuit.HasSupportWidth {R : Type} {n : Nat} (C : SymKernelCircuit R n) (k : Nat) : Prop :=
  ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.HasGateSupport g S

/-- **Repaired Symmetric Algebraic Class `Sym-VNP` (`ClockedInSymVNP`, Dawar–Pago–Seppelt,
`https://doi.org/10.48550/arXiv.2502.06740`):**
A matrix polynomial family `f` lies in `ClockedInSymVNP` if there exist polynomial bounds `c, d`
and `S_n`-equivariant bounded kernel circuits `C : SymKernelCircuit R n` summing to `f n X`
with `C.size ≤ c * (n + 1)^d`, `C.formalDeg ≤ c * (n + 1)^d`, and `C.HasSupportWidth (n / 3)`
for `n ≥ 9`. -/
def ClockedInSymVNP {R : Type} [CommRing R]
    (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R) : Prop :=
  ∃ (c d : Nat), ∀ n : Nat, ∃ C : SymKernelCircuit R n,
    (∀ X : Matrix (Fin n) (Fin n) R, (∑ S : Finset (Fin n), C.eval S X) = f n X) ∧
    C.size ≤ c * (n + 1) ^ d ∧ C.formalDeg ≤ c * (n + 1) ^ d ∧
    (9 ≤ n → C.HasSupportWidth (n / 3))

/-- Every function in `ClockedInSymVNP` is automatically `S_n`-invariant. -/
theorem clockedInSymVNP_implies_matPolySymInvariant {R : Type} [CommRing R]
    {f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R} (hf : ClockedInSymVNP f) :
    ∀ n : Nat, MatPolySymInvariant (f n) := by
  obtain ⟨_, _, h⟩ := hf; intro n π X; obtain ⟨C, hev, _⟩ := h n
  rw [← hev (matPermAction π X), ← hev X]; exact C.sum_eval_invariant π X

/-- Regression witness demonstrating why `SymKernelGate` retains binary `.mulPair` alongside
`.mulSet`: squaring wire `u` (`X_{0,0} = 3`) with `.mulPair u u` evaluates to `9`, whereas
replacing `.mulPair u u` with `.mulSet {u, u} = .mulSet {u}` drops the multiplicity (`3 ≠ 9`). -/
theorem mulPair_self_ne_mulSet_singleton :
    ∃ (C_pair C_set : SymKernelCircuit ℚ 1),
      (∃ u : Fin C_pair.size, C_pair.gates C_pair.out = .mulPair u u) ∧
      (∃ u : Fin C_set.size, C_set.gates C_set.out = .mulSet {u, u}) ∧
      (let X : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 3
       C_pair.eval ∅ X = 9 ∧ C_set.eval ∅ X = 3 ∧ C_pair.eval ∅ X ≠ C_set.eval ∅ X) := by
  let w0 : Fin 2 := ⟨0, by decide⟩
  let gPair : Fin 2 → SymKernelGate ℚ 1 2
    | ⟨0, _⟩ => .inp 0 0 | ⟨1, _⟩ => .mulPair w0 w0
  let gSet : Fin 2 → SymKernelGate ℚ 1 2
    | ⟨0, _⟩ => .inp 0 0 | ⟨1, _⟩ => .mulSet ({w0, w0} : Finset (Fin 2))
  have hperm1 : ∀ (π : Equiv.Perm (Fin 1)) (i : Fin 1), π i = i := fun π i =>
    Subsingleton.elim (π i) i
  let C_pair : SymKernelCircuit ℚ 1 :=
    { size := 2, gates := gPair, depth := fun g => g.val
      depth_smul := fun g _ _ hg => by fin_cases g <;> cases hg
      depth_add := fun g _ hg _ _ => by fin_cases g <;> cases hg
      depth_mulPair := fun g _ _ hg => by fin_cases g <;> cases hg; decide
      depth_mulSet := fun g _ hg _ _ => by fin_cases g <;> cases hg
      out := ⟨1, by decide⟩, act := fun _ => 1
      act_one := rfl, act_mul := fun _ _ => rfl, act_out := fun _ => rfl, act_depth := fun _ _ => rfl
      act_const := fun _ g _ hg => by fin_cases g <;> cases hg
      act_inp := fun π g _ _ hg => by fin_cases g <;> cases hg; simp [gPair, hperm1 π 0]
      act_inSet := fun _ g _ hg => by fin_cases g <;> cases hg
      act_smul := fun _ g _ _ hg => by fin_cases g <;> cases hg
      act_add := fun _ g _ hg => by fin_cases g <;> cases hg
      act_mulPair := fun _ g _ _ hg => by fin_cases g <;> cases hg; left; rfl
      act_mulSet := fun _ g _ hg => by fin_cases g <;> cases hg }
  let C_set : SymKernelCircuit ℚ 1 :=
    { size := 2, gates := gSet, depth := fun g => g.val
      depth_smul := fun g _ _ hg => by fin_cases g <;> cases hg
      depth_add := fun g _ hg _ _ => by fin_cases g <;> cases hg
      depth_mulPair := fun g _ _ hg => by fin_cases g <;> cases hg
      depth_mulSet := fun g _ hg u hu => by
        fin_cases g <;> cases hg
        rcases Finset.mem_insert.mp hu with rfl | h2
        · decide
        · rw [Finset.mem_singleton.mp h2]; decide
      out := ⟨1, by decide⟩, act := fun _ => 1
      act_one := rfl, act_mul := fun _ _ => rfl, act_out := fun _ => rfl, act_depth := fun _ _ => rfl
      act_const := fun _ g _ hg => by fin_cases g <;> cases hg
      act_inp := fun π g _ _ hg => by fin_cases g <;> cases hg; simp [gSet, hperm1 π 0]
      act_inSet := fun _ g _ hg => by fin_cases g <;> cases hg
      act_smul := fun _ g _ _ hg => by fin_cases g <;> cases hg
      act_add := fun _ g _ hg => by fin_cases g <;> cases hg
      act_mulPair := fun _ g _ _ hg => by fin_cases g <;> cases hg
      act_mulSet := fun _ g _ hg => by fin_cases g <;> cases hg; simp [gSet] }
  refine ⟨C_pair, C_set, ⟨w0, rfl⟩, ⟨w0, rfl⟩, ?_⟩
  let X : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 3
  have hpair : C_pair.eval ∅ X = 9 := by
    have h0 : C_pair.evalGate ∅ X w0 = 3 := C_pair.evalGate_inp ∅ X rfl
    have h1 : C_pair.evalGate ∅ X ⟨1, by decide⟩ =
        C_pair.evalGate ∅ X w0 * C_pair.evalGate ∅ X w0 := C_pair.evalGate_mulPair ∅ X rfl
    change C_pair.evalGate ∅ X ⟨1, by decide⟩ = 9; rw [h1, h0]; norm_num
  have hset : C_set.eval ∅ X = 3 := by
    have h0 : C_set.evalGate ∅ X w0 = 3 := C_set.evalGate_inp ∅ X rfl
    have h1 : C_set.evalGate ∅ X ⟨1, by decide⟩ =
        ∏ u ∈ ({w0, w0} : Finset (Fin 2)), C_set.evalGate ∅ X u := C_set.evalGate_mulSet ∅ X rfl
    change C_set.evalGate ∅ X ⟨1, by decide⟩ = 3
    rw [h1, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _), Finset.prod_singleton, h0]
  have hne : C_pair.eval ∅ X ≠ C_set.eval ∅ X := by rw [hpair, hset]; norm_num
  exact ⟨hpair, hset, hne⟩

private inductive ToKernelWire (n m : Nat) where
  | orig (g : Fin m) | constOne | inSet (j : Fin n) | negInSet (j : Fin n)
  | oneMinus (j : Fin n) | prodEmpty | out
  deriving DecidableEq

private def ToKernelWire.depth {R : Type} {n : Nat} (C : SymAlgCircuit R n) :
    ToKernelWire n C.size → Nat
  | .orig g => C.depth g | .constOne => 0 | .inSet _ => 0 | .negInSet _ => 1
  | .oneMinus _ => 2 | .prodEmpty => 3 | .out => max (C.depth C.out) 3 + 1

private def ToKernelWire.act {R : Type} {n : Nat} (C : SymAlgCircuit R n)
    (π : Equiv.Perm (Fin n)) : ToKernelWire n C.size → ToKernelWire n C.size
  | .orig g => .orig (C.act π g) | .constOne => .constOne | .inSet j => .inSet (π j)
  | .negInSet j => .negInSet (π j) | .oneMinus j => .oneMinus (π j)
  | .prodEmpty => .prodEmpty | .out => .out

private theorem ToKernelWire.act_one {R : Type} {n : Nat} (C : SymAlgCircuit R n)
    (w : ToKernelWire n C.size) : ToKernelWire.act C 1 w = w :=
  by cases w with | orig _ => simp [ToKernelWire.act, C.act_one] | _ => rfl

private theorem ToKernelWire.act_mul {R : Type} {n : Nat} (C : SymAlgCircuit R n)
    (π σ : Equiv.Perm (Fin n)) (w : ToKernelWire n C.size) :
    ToKernelWire.act C (π * σ) w = ToKernelWire.act C π (ToKernelWire.act C σ w) :=
  by cases w with | orig _ => simp [ToKernelWire.act, C.act_mul] | _ => rfl

private theorem ToKernelWire.act_depth {R : Type} {n : Nat} (C : SymAlgCircuit R n)
    (π : Equiv.Perm (Fin n)) (w : ToKernelWire n C.size) :
    (ToKernelWire.act C π w).depth C = w.depth C :=
  by cases w with | orig _ => simp [ToKernelWire.act, ToKernelWire.depth, C.act_depth] | _ => rfl

private def toKernelWireToSum (n m : Nat) :
    ToKernelWire n m ≃ Fin m ⊕ Fin 3 ⊕ (Fin 3 × Fin n) where
  toFun
    | .orig g => Sum.inl g | .constOne => Sum.inr (Sum.inl 0)
    | .prodEmpty => Sum.inr (Sum.inl 1) | .out => Sum.inr (Sum.inl 2)
    | .inSet j => Sum.inr (Sum.inr (0, j)) | .negInSet j => Sum.inr (Sum.inr (1, j))
    | .oneMinus j => Sum.inr (Sum.inr (2, j))
  invFun
    | Sum.inl g => .orig g | Sum.inr (Sum.inl ⟨0, _⟩) => .constOne
    | Sum.inr (Sum.inl ⟨1, _⟩) => .prodEmpty | Sum.inr (Sum.inl ⟨2, _⟩) => .out
    | Sum.inr (Sum.inr (⟨0, _⟩, j)) => .inSet j | Sum.inr (Sum.inr (⟨1, _⟩, j)) => .negInSet j
    | Sum.inr (Sum.inr (⟨2, _⟩, j)) => .oneMinus j
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with g | (⟨r, hr⟩ | ⟨⟨r, hr⟩, j⟩)
    · rfl
    · interval_cases r <;> rfl
    · interval_cases r <;> rfl

private noncomputable instance instFintypeToKernelWire (n m : Nat) : Fintype (ToKernelWire n m) :=
  Fintype.ofEquiv _ (toKernelWireToSum n m).symm

private theorem card_toKernelWire (n m : Nat) :
    Fintype.card (ToKernelWire n m) = m + 3 + 3 * n := by
  rw [Fintype.card_congr (toKernelWireToSum n m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private noncomputable def toKernelWireEquivFin (n m : Nat) :
    ToKernelWire n m ≃ Fin (Fintype.card (ToKernelWire n m)) :=
  Fintype.equivFin (ToKernelWire n m)

private noncomputable def liftSymGate {R : Type} [CommRing R] {n m : Nat}
    (e : ToKernelWire n m ≃ Fin (Fintype.card (ToKernelWire n m))) :
    SymGate R n m → SymKernelGate R n (Fintype.card (ToKernelWire n m))
  | .const c => .const c | .inp i j => .inp i j | .smul c u => .smul c (e (.orig u))
  | .add T => .add (T.image fun u => e (.orig u))
  | .mulPair u v => .mulPair (e (.orig u)) (e (.orig v))

private noncomputable def toKernelGateOf {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) :
    ToKernelWire n C.size → SymKernelGate R n (Fintype.card (ToKernelWire n C.size))
  | .orig g => liftSymGate (toKernelWireEquivFin n C.size) (C.gates g)
  | .constOne => .const 1 | .inSet j => .inSet j
  | .negInSet j => .smul (-1) (toKernelWireEquivFin n C.size (.inSet j))
  | .oneMinus j => .add {toKernelWireEquivFin n C.size .constOne,
      toKernelWireEquivFin n C.size (.negInSet j)}
  | .prodEmpty => .mulSet (Finset.univ.image fun j : Fin n =>
      toKernelWireEquivFin n C.size (.oneMinus j))
  | .out => .mulPair (toKernelWireEquivFin n C.size (.orig C.out))
      (toKernelWireEquivFin n C.size .prodEmpty)

/-- **Compiler from `SymAlgCircuit` to `SymKernelCircuit` (`SymAlgCircuit.toSymKernelCircuit`):**
Embeds every gate of `C : SymAlgCircuit R n` faithfully (preserving `.mulPair`) and multiplies
`C.out` by `∏ j, (1 - inSet j)` so summing over `S ⊆ Fin n` recovers `C.eval X` over any `[CommRing R]`. -/
noncomputable def SymAlgCircuit.toSymKernelCircuit {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) : SymKernelCircuit R n :=
  let e := toKernelWireEquivFin n C.size
  let actPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin (Fintype.card (ToKernelWire n C.size))) :=
    fun π =>
      { toFun := fun g => e (ToKernelWire.act C π (e.symm g))
        invFun := fun g => e (ToKernelWire.act C π⁻¹ (e.symm g))
        left_inv := fun g => by simp [← ToKernelWire.act_mul, ToKernelWire.act_one]
        right_inv := fun g => by simp [← ToKernelWire.act_mul, ToKernelWire.act_one] }
  { size := Fintype.card (ToKernelWire n C.size)
    gates := fun g => toKernelGateOf C (e.symm g), depth := fun g => (e.symm g).depth C
    depth_smul := fun g c u hg => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        simpa [e, ToKernelWire.depth] using C.depth_smul _ _ _ hcg
      · simp [e, ToKernelWire.depth]
    depth_add := fun g T hg u hu => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
        simpa [e, ToKernelWire.depth] using C.depth_add _ _ hcg u₀ hu₀
      · rcases Finset.mem_insert.mp hu with rfl | h2
        · simp [e, ToKernelWire.depth]
        · rw [Finset.mem_singleton.mp h2]; simp [e, ToKernelWire.depth]
    depth_mulPair := fun g u v hg => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        simpa [e, ToKernelWire.depth] using C.depth_mul _ _ _ hcg
      · simp only [e, Equiv.symm_apply_apply, ToKernelWire.depth]; omega
    depth_mulSet := fun g T hg u hu => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; simp [e, ToKernelWire.depth]
    out := e .out, act := actPerm
    act_one := by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id]
      rw [ToKernelWire.act_one, e.apply_symm_apply]
    act_mul := fun π σ => by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp]
      rw [e.symm_apply_apply, ToKernelWire.act_mul]
    act_out := fun π => by dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]; rfl
    act_depth := fun π g => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply, ToKernelWire.act_depth]
    act_const := fun π g c hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        dsimp only [ToKernelWire.act, toKernelGateOf]; rw [C.act_const π _ c hcg]; rfl
      · rfl
    act_inp := fun π g i j hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
      dsimp only [ToKernelWire.act, toKernelGateOf]; rw [C.act_inp π _ i j hcg]; rfl
    act_inSet := fun π g k hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
      · rfl
    act_smul := fun π g c u hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        dsimp only [ToKernelWire.act, toKernelGateOf]; rw [C.act_smul π _ c _ hcg]
        simp [e, liftSymGate, ToKernelWire.act]
      · simp [e, ToKernelWire.act, toKernelGateOf]
    act_add := fun π g T hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        dsimp only [ToKernelWire.act, toKernelGateOf]; rw [C.act_add π _ _ hcg]
        dsimp only [liftSymGate]; congr 1; ext w; simp [e, ToKernelWire.act]
      · dsimp only [ToKernelWire.act, toKernelGateOf]; congr 1; ext w; simp [e, ToKernelWire.act]
    act_mulPair := fun π g u v hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
        dsimp only [ToKernelWire.act, toKernelGateOf]
        rcases C.act_mulPair π _ _ _ hcg with h1 | h2
        · left; rw [h1]; simp [e, liftSymGate, ToKernelWire.act]
        · right; rw [h2]; simp [e, liftSymGate, ToKernelWire.act]
      · left; simp [e, ToKernelWire.act, toKernelGateOf, C.act_out π]
    act_mulSet := fun π g T hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [toKernelGateOf] at hg; try cases hg)
      · cases hcg : C.gates _ <;> (rw [hcg] at hg; dsimp only [liftSymGate] at hg; try cases hg)
      · dsimp only [ToKernelWire.act, toKernelGateOf]; congr 1
        rw [Finset.image_image, ← image_univ_comp_perm π]
        exact Finset.image_congr fun _ _ => by
          dsimp only [Function.comp]; rw [e.symm_apply_apply] }

private noncomputable def kIdx {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (w : ToKernelWire n C.size) : Fin (SymAlgCircuit.toSymKernelCircuit C).size :=
  toKernelWireEquivFin n C.size w

private theorem kIdx_inj {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n) :
    Function.Injective (kIdx C) := by
  intro a b hab; exact (toKernelWireEquivFin n C.size).injective hab

private theorem kIdx_orig_const {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    {g : Fin C.size} {c : R} (h : C.gates g = .const c) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C (.orig g)) = .const c := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]; rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  dsimp only [toKernelGateOf]; rw [h]; rfl

private theorem kIdx_orig_inp {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    {g : Fin C.size} {i j : Fin n} (h : C.gates g = .inp i j) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C (.orig g)) = .inp i j := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]; rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  dsimp only [toKernelGateOf]; rw [h]; rfl

private theorem kIdx_orig_smul {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    {g : Fin C.size} {c : R} {u : Fin C.size} (h : C.gates g = .smul c u) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C (.orig g)) = .smul c (kIdx C (.orig u)) := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]; rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  dsimp only [toKernelGateOf]; rw [h]; rfl

private theorem kIdx_orig_add {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    {g : Fin C.size} {T : Finset (Fin C.size)} (h : C.gates g = .add T) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C (.orig g)) =
      .add (T.image fun u => kIdx C (.orig u)) := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]; rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  dsimp only [toKernelGateOf]; rw [h]; rfl

private theorem kIdx_orig_mulPair {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    {g : Fin C.size} {u v : Fin C.size} (h : C.gates g = .mulPair u v) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C (.orig g)) =
      .mulPair (kIdx C (.orig u)) (kIdx C (.orig v)) := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]; rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  dsimp only [toKernelGateOf]; rw [h]; rfl

private theorem kIdx_gates {R : Type} [CommRing R] {n : Nat} (C : SymAlgCircuit R n)
    (w : ToKernelWire n C.size) :
    (SymAlgCircuit.toSymKernelCircuit C).gates (kIdx C w) =
      match w with
      | .orig g => liftSymGate (toKernelWireEquivFin n C.size) (C.gates g)
      | .constOne => .const 1 | .inSet j => .inSet j
      | .negInSet j => .smul (-1) (kIdx C (.inSet j))
      | .oneMinus j => .add {kIdx C .constOne, kIdx C (.negInSet j)}
      | .prodEmpty => .mulSet (Finset.univ.image fun j => kIdx C (.oneMinus j))
      | .out => .mulPair (kIdx C (.orig C.out)) (kIdx C .prodEmpty) := by
  dsimp only [kIdx, SymAlgCircuit.toSymKernelCircuit]
  rw [(toKernelWireEquivFin n C.size).symm_apply_apply]
  cases w <;> rfl

/-- Exact evaluation of `SymAlgCircuit.toSymKernelCircuit C`: evaluates to `C.eval X` at `S = ∅`
and `0` whenever `S ≠ ∅`. -/
theorem SymAlgCircuit.toSymKernelCircuit_eval {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R) :
    (SymAlgCircuit.toSymKernelCircuit C).eval S X = if S = ∅ then C.eval X else 0 := by
  let K := SymAlgCircuit.toSymKernelCircuit C
  have horig : ∀ (d : Nat) (g : Fin C.size), C.depth g ≤ d →
      K.evalGate S X (kIdx C (.orig g)) = C.evalGate X g := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro g hd
        cases hcg : C.gates g with
        | const c => rw [K.evalGate_const S X (kIdx_orig_const C hcg), C.evalGate_const X hcg]
        | inp i j => rw [K.evalGate_inp S X (kIdx_orig_inp C hcg), C.evalGate_inp X hcg]
        | smul c u =>
            have hdu := C.depth_smul g c u hcg
            rw [K.evalGate_smul S X (kIdx_orig_smul C hcg), C.evalGate_smul X hcg,
              ih (C.depth u) (by omega) u (le_refl _)]
        | add T =>
            rw [K.evalGate_add S X (kIdx_orig_add C hcg), C.evalGate_add X hcg,
              Finset.sum_image (fun _ _ _ _ hab => by have := kIdx_inj C hab; cases this; rfl)]
            exact Finset.sum_congr rfl fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_add g T hcg u hu) hd) u (le_refl _)
        | mulPair u v =>
            have hduv := C.depth_mul g u v hcg
            rw [K.evalGate_mulPair S X (kIdx_orig_mulPair C hcg), C.evalGate_mulPair X hcg,
              ih (C.depth u) (by omega) u (le_refl _), ih (C.depth v) (by omega) v (le_refl _)]
  have hconst1 : K.evalGate S X (kIdx C .constOne) = 1 :=
    K.evalGate_const S X (kIdx_gates C .constOne)
  have hinSet : ∀ j : Fin n, K.evalGate S X (kIdx C (.inSet j)) = if j ∈ S then 1 else 0 :=
    fun j => K.evalGate_inSet S X (kIdx_gates C (.inSet j))
  have hnegInSet : ∀ j : Fin n, K.evalGate S X (kIdx C (.negInSet j)) =
      -(if j ∈ S then (1 : R) else 0) := fun j => by
    rw [K.evalGate_smul S X (kIdx_gates C (.negInSet j)), hinSet j, neg_one_mul]
  have honeMinus : ∀ j : Fin n, K.evalGate S X (kIdx C (.oneMinus j)) = if j ∈ S then 0 else 1 :=
    fun j => by
      have hne : kIdx C .constOne ≠ kIdx C (.negInSet j) := fun h => by
        have := kIdx_inj C h; cases this
      rw [K.evalGate_add S X (kIdx_gates C (.oneMinus j)), Finset.sum_pair hne, hconst1, hnegInSet j]
      by_cases hj : j ∈ S
      · rw [ite_pos' hj, ite_pos' hj, add_neg_cancel]
      · rw [ite_neg' hj, ite_neg' hj, neg_zero, add_zero]
  have hprod : K.evalGate S X (kIdx C .prodEmpty) = if S = ∅ then 1 else 0 := by
    rw [K.evalGate_mulSet S X (kIdx_gates C .prodEmpty),
      Finset.prod_image (fun _ _ _ _ hab => by have := kIdx_inj C hab; cases this; rfl)]
    by_cases hS : S = ∅
    · subst hS; rw [ite_pos' rfl]
      exact Finset.prod_eq_one fun j _ => by rw [honeMinus j, ite_neg' (Finset.notMem_empty j)]
    · rw [ite_neg' hS]
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [honeMinus j₀, ite_pos' hj₀])
  change K.evalGate S X (kIdx C .out) = _
  rw [K.evalGate_mulPair S X (kIdx_gates C .out), horig (C.depth C.out) C.out (le_refl _), hprod]
  by_cases hS : S = ∅
  · rw [ite_pos' hS, ite_pos' hS, mul_one]; rfl
  · rw [ite_neg' hS, ite_neg' hS, mul_zero]

/-- Summing `(SymAlgCircuit.toSymKernelCircuit C).eval S X` over all `S ⊆ Fin n` yields `C.eval X`. -/
theorem SymAlgCircuit.toSymKernelCircuit_sum_eval {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) (X : Matrix (Fin n) (Fin n) R) :
    (∑ S : Finset (Fin n), (SymAlgCircuit.toSymKernelCircuit C).eval S X) = C.eval X := by
  simp_rw [SymAlgCircuit.toSymKernelCircuit_eval]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S _ hS; exact ite_neg' hS
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Size bound for `SymAlgCircuit.toSymKernelCircuit C`: `size = C.size + 3 + 3 * n`. -/
theorem SymAlgCircuit.toSymKernelCircuit_size {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) : (SymAlgCircuit.toSymKernelCircuit C).size = C.size + 3 + 3 * n :=
  card_toKernelWire n C.size

/-- Formal degree bound for `SymAlgCircuit.toSymKernelCircuit C`: `formalDeg ≤ C.formalDeg + n`. -/
theorem SymAlgCircuit.toSymKernelCircuit_formalDeg_le {R : Type} [CommRing R] {n : Nat}
    (C : SymAlgCircuit R n) :
    (SymAlgCircuit.toSymKernelCircuit C).formalDeg ≤ C.formalDeg + n := by
  let K := SymAlgCircuit.toSymKernelCircuit C
  have horig : ∀ (d : Nat) (g : Fin C.size), C.depth g ≤ d →
      K.gateDeg (kIdx C (.orig g)) ≤ C.gateDeg g := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro g hd
        cases hcg : C.gates g with
        | const c => rw [K.gateDeg_const (kIdx_orig_const C hcg)]; exact Nat.zero_le _
        | inp i j =>
            rw [K.gateDeg_inp (kIdx_orig_inp C hcg), SymAlgCircuit.gateDeg]
            split <;> first | exact le_rfl | cases hcg.symm.trans ‹_›
        | smul c u =>
            have hdu := C.depth_smul g c u hcg; rw [K.gateDeg_smul (kIdx_orig_smul C hcg)]
            have hcu : C.gateDeg g = C.gateDeg u := by
              rw [SymAlgCircuit.gateDeg]; split <;>
                first | (rename_i _ _ h'; cases hcg.symm.trans h'; rfl) | cases hcg.symm.trans ‹_›
            rw [hcu]; exact ih (C.depth u) (by omega) u (le_refl _)
        | add T =>
            rw [K.gateDeg_add (kIdx_orig_add C hcg)]
            have hcg_deg : C.gateDeg g = T.sup C.gateDeg := by
              rw [SymAlgCircuit.gateDeg]; split <;>
                (cases hcg.symm.trans ‹_›; try exact Finset.sup_attach _ _)
            rw [hcg_deg]
            refine Finset.sup_le fun w hw => ?_
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
            exact le_trans (ih (C.depth u) (lt_of_lt_of_le (C.depth_add g T hcg u hu) hd) u
              (le_refl _)) (Finset.le_sup hu)
        | mulPair u v =>
            have hduv := C.depth_mul g u v hcg; rw [K.gateDeg_mulPair (kIdx_orig_mulPair C hcg)]
            have hcg_deg : C.gateDeg g = C.gateDeg u + C.gateDeg v := by
              rw [SymAlgCircuit.gateDeg]; split <;>
                first | (rename_i _ _ h'; cases hcg.symm.trans h'; rfl) | cases hcg.symm.trans ‹_›
            rw [hcg_deg]
            exact Nat.add_le_add (ih (C.depth u) (by omega) u (le_refl _))
              (ih (C.depth v) (by omega) v (le_refl _))
  have hconst1 : K.gateDeg (kIdx C .constOne) = 0 := K.gateDeg_const (kIdx_gates C .constOne)
  have hinSet : ∀ j : Fin n, K.gateDeg (kIdx C (.inSet j)) = 1 :=
    fun j => K.gateDeg_inSet (kIdx_gates C (.inSet j))
  have hnegInSet : ∀ j : Fin n, K.gateDeg (kIdx C (.negInSet j)) = 1 := fun j => by
    rw [K.gateDeg_smul (kIdx_gates C (.negInSet j)), hinSet j]
  have honeMinus : ∀ j : Fin n, K.gateDeg (kIdx C (.oneMinus j)) ≤ 1 := fun j => by
    rw [K.gateDeg_add (kIdx_gates C (.oneMinus j))]
    refine Finset.sup_le fun w hw => ?_
    rcases Finset.mem_insert.mp hw with rfl | h2
    · rw [hconst1]; omega
    · rw [Finset.mem_singleton.mp h2, hnegInSet j]
  have hprod : K.gateDeg (kIdx C .prodEmpty) ≤ n := by
    rw [K.gateDeg_mulSet (kIdx_gates C .prodEmpty)]
    have hle := Finset.sum_le_card_nsmul (Finset.univ.image fun j : Fin n => kIdx C (.oneMinus j))
      (fun w => K.gateDeg w) 1 fun w hw => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact honeMinus j
    have hcard : (Finset.univ.image fun j : Fin n => kIdx C (.oneMinus j)).card ≤ n := by
      simpa [Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun j => kIdx C (.oneMinus j)))
    simp only [smul_eq_mul, mul_one] at hle
    exact le_trans hle hcard
  change K.gateDeg (kIdx C .out) ≤ C.gateDeg C.out + n
  rw [K.gateDeg_mulPair (kIdx_gates C .out)]
  exact Nat.add_le_add (horig (C.depth C.out) C.out (le_refl _)) hprod

/-- Support-width preservation for `SymAlgCircuit.toSymKernelCircuit C`: for any `k ≥ 1`,
`C.HasSupportWidth k` implies `(SymAlgCircuit.toSymKernelCircuit C).HasSupportWidth k`. -/
theorem SymAlgCircuit.toSymKernelCircuit_supportWidth {R : Type} [CommRing R] {n k : Nat}
    (C : SymAlgCircuit R n) (hk : 1 ≤ k) (hw : C.HasSupportWidth k) :
    (SymAlgCircuit.toSymKernelCircuit C).HasSupportWidth k := by
  let e : ToKernelWire n C.size ≃ Fin (SymAlgCircuit.toSymKernelCircuit C).size :=
    toKernelWireEquivFin n C.size
  intro g
  cases hg : e.symm g with
  | orig g₀ =>
      obtain ⟨S, hSc, hSs⟩ := hw g₀; refine ⟨S, hSc, fun π hπ_sgn hfix => ?_⟩
      change e (ToKernelWire.act C π (e.symm g)) = g
      rw [hg]; dsimp only [ToKernelWire.act]; rw [hSs π hπ_sgn hfix, ← hg]; exact e.apply_symm_apply g
  | constOne | prodEmpty | out =>
      refine ⟨∅, by simp, fun π _ _ => ?_⟩; change e (ToKernelWire.act C π (e.symm g)) = g
      rw [hg]; dsimp only [ToKernelWire.act]; rw [← hg]; exact e.apply_symm_apply g
  | inSet j | negInSet j | oneMinus j =>
      refine ⟨{j}, by simpa, fun π _ hfix => ?_⟩; have hj := hfix j (Finset.mem_singleton_self j)
      change e (ToKernelWire.act C π (e.symm g)) = g
      rw [hg]; dsimp only [ToKernelWire.act]; rw [hj, ← hg]; exact e.apply_symm_apply g

/-- **Inclusion `Sym-VP ⊆ ClockedSymVNP` (`inSymVP_subset_clockedInSymVNP`):**
Every matrix polynomial family in `DawarPagoSeppeltSymVPCore.InSymVP` lies in `ClockedInSymVNP`. -/
theorem inSymVP_subset_clockedInSymVNP {R : Type} [CommRing R]
    {f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R} (hf : InSymVP f) :
    ClockedInSymVNP f := by
  obtain ⟨c, d, hsym⟩ := hf
  refine ⟨c + 3, max d 1, fun n => ?_⟩
  obtain ⟨C, hev, hsz, hdeg, hsw⟩ := hsym n
  have hpow1 : (n + 1) ^ d ≤ (n + 1) ^ max d 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d 1)
  have hpow2 : n + 1 ≤ (n + 1) ^ max d 1 := by
    conv_lhs => rw [← Nat.pow_one (n + 1)]
    exact Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d 1)
  refine ⟨SymAlgCircuit.toSymKernelCircuit C,
    fun X => (SymAlgCircuit.toSymKernelCircuit_sum_eval C X).trans (hev X), ?_, ?_, ?_⟩
  · rw [SymAlgCircuit.toSymKernelCircuit_size C]
    have hC : C.size ≤ c * (n + 1) ^ max d 1 := le_trans hsz (Nat.mul_le_mul_left c hpow1); nlinarith
  · have hfd := SymAlgCircuit.toSymKernelCircuit_formalDeg_le C
    have hD : C.formalDeg ≤ c * (n + 1) ^ max d 1 := le_trans hdeg (Nat.mul_le_mul_left c hpow1)
    nlinarith
  · intro hn; exact SymAlgCircuit.toSymKernelCircuit_supportWidth C (by omega) (hsw hn)

/-! ## Section 3: Constructive Ryser Witness (`Perm ∈ ClockedInSymVNP`) -/

private inductive RyserWire (n : Nat) where
  | constNegOne | inp (i j : Fin n) | inSet (j : Fin n) | twoInSet (j : Fin n)
  | signFac (j : Fin n) | signProd | term (i j : Fin n) | rowSum (i : Fin n) | rowProd | out
  deriving DecidableEq

private def RyserWire.depth {n : Nat} : RyserWire n → Nat
  | .constNegOne => 0 | .inp _ _ => 0 | .inSet _ => 0 | .twoInSet _ => 1
  | .signFac _ => 2 | .signProd => 3 | .term _ _ => 1 | .rowSum _ => 2 | .rowProd => 3 | .out => 4

private def RyserWire.act {n : Nat} (π : Equiv.Perm (Fin n)) : RyserWire n → RyserWire n
  | .constNegOne => .constNegOne | .inp i j => .inp (π i) (π j) | .inSet j => .inSet (π j)
  | .twoInSet j => .twoInSet (π j) | .signFac j => .signFac (π j) | .signProd => .signProd
  | .term i j => .term (π i) (π j) | .rowSum i => .rowSum (π i) | .rowProd => .rowProd | .out => .out

private theorem RyserWire.act_one {n : Nat} (w : RyserWire n) : RyserWire.act 1 w = w :=
  by cases w <;> rfl

private theorem RyserWire.act_mul {n : Nat} (π σ : Equiv.Perm (Fin n)) (w : RyserWire n) :
    RyserWire.act (π * σ) w = RyserWire.act π (RyserWire.act σ w) := by cases w <;> rfl

private theorem RyserWire.act_depth {n : Nat} (π : Equiv.Perm (Fin n)) (w : RyserWire n) :
    (RyserWire.act π w).depth = w.depth := by cases w <;> rfl

private def ryserWireToSum (n : Nat) :
    RyserWire n ≃ Fin 4 ⊕ (Fin 2 × Fin n × Fin n) ⊕ (Fin 4 × Fin n) where
  toFun
    | .constNegOne => Sum.inl 0 | .signProd => Sum.inl 1 | .rowProd => Sum.inl 2 | .out => Sum.inl 3
    | .inp i j => Sum.inr (Sum.inl (0, i, j)) | .term i j => Sum.inr (Sum.inl (1, i, j))
    | .inSet j => Sum.inr (Sum.inr (0, j)) | .twoInSet j => Sum.inr (Sum.inr (1, j))
    | .signFac j => Sum.inr (Sum.inr (2, j)) | .rowSum i => Sum.inr (Sum.inr (3, i))
  invFun
    | Sum.inl ⟨0, _⟩ => .constNegOne | Sum.inl ⟨1, _⟩ => .signProd
    | Sum.inl ⟨2, _⟩ => .rowProd | Sum.inl ⟨3, _⟩ => .out
    | Sum.inr (Sum.inl (⟨0, _⟩, i, j)) => .inp i j | Sum.inr (Sum.inl (⟨1, _⟩, i, j)) => .term i j
    | Sum.inr (Sum.inr (⟨0, _⟩, j)) => .inSet j | Sum.inr (Sum.inr (⟨1, _⟩, j)) => .twoInSet j
    | Sum.inr (Sum.inr (⟨2, _⟩, j)) => .signFac j | Sum.inr (Sum.inr (⟨3, _⟩, i)) => .rowSum i
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with ⟨r, hr⟩ | (⟨⟨r, hr⟩, i, j⟩ | ⟨⟨r, hr⟩, j⟩) <;> (interval_cases r <;> rfl)

private noncomputable instance instFintypeRyserWire (n : Nat) : Fintype (RyserWire n) :=
  Fintype.ofEquiv _ (ryserWireToSum n).symm

private theorem card_ryserWire (n : Nat) :
    Fintype.card (RyserWire n) = 2 * n * n + 4 * n + 4 := by
  rw [Fintype.card_congr (ryserWireToSum n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private noncomputable def ryserWireEquivFin (n : Nat) :
    RyserWire n ≃ Fin (Fintype.card (RyserWire n)) :=
  Fintype.equivFin (RyserWire n)

private noncomputable def ryserGateOf (R : Type) [CommRing R] (n : Nat) :
    RyserWire n → SymKernelGate R n (Fintype.card (RyserWire n))
  | .constNegOne => .const (-1) | .inp i j => .inp i j | .inSet j => .inSet j
  | .twoInSet j => .smul 2 (ryserWireEquivFin n (.inSet j))
  | .signFac j => .add {ryserWireEquivFin n (.twoInSet j), ryserWireEquivFin n .constNegOne}
  | .signProd => .mulSet (Finset.univ.image fun j : Fin n => ryserWireEquivFin n (.signFac j))
  | .term i j => .mulPair (ryserWireEquivFin n (.inp i j)) (ryserWireEquivFin n (.inSet j))
  | .rowSum i => .add (Finset.univ.image fun j : Fin n => ryserWireEquivFin n (.term i j))
  | .rowProd => .mulSet (Finset.univ.image fun i : Fin n => ryserWireEquivFin n (.rowSum i))
  | .out => .mulPair (ryserWireEquivFin n .signProd) (ryserWireEquivFin n .rowProd)

/-- **Constructive `S_n`-Equivariant Ryser Kernel Circuit (`ryserKernelCircuit R n`):**
Computes `(-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, X i j` over any `[CommRing R]`,
using `(-1 : R) ^ (n - |S|) = ∏ j, (2 * inSet j - 1)` without dividing by `2`. -/
noncomputable def ryserKernelCircuit (R : Type) [CommRing R] (n : Nat) : SymKernelCircuit R n :=
  let e := ryserWireEquivFin n
  let actPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin (Fintype.card (RyserWire n))) :=
    fun π =>
      { toFun := fun g => e (RyserWire.act π (e.symm g))
        invFun := fun g => e (RyserWire.act π⁻¹ (e.symm g))
        left_inv := fun g => by simp [← RyserWire.act_mul, RyserWire.act_one]
        right_inv := fun g => by simp [← RyserWire.act_mul, RyserWire.act_one] }
  { size := Fintype.card (RyserWire n)
    gates := fun g => ryserGateOf R n (e.symm g), depth := fun g => (e.symm g).depth
    depth_smul := fun g _ _ hg => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg)
      simp [e, RyserWire.depth]
    depth_add := fun g _ hg u hu => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg)
      · rcases Finset.mem_insert.mp hu with rfl | h2
        · simp [e, RyserWire.depth]
        · rw [Finset.mem_singleton.mp h2]; simp [e, RyserWire.depth]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; simp [e, RyserWire.depth]
    depth_mulPair := fun g _ _ hg => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg) <;>
        simp [e, RyserWire.depth]
    depth_mulSet := fun g _ hg u hu => by
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg) <;>
        (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu; simp [e, RyserWire.depth])
    out := e .out, act := actPerm
    act_one := by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id]
      rw [RyserWire.act_one, e.apply_symm_apply]
    act_mul := fun π σ => by
      ext g; dsimp only [actPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp]
      rw [e.symm_apply_apply, RyserWire.act_mul]
    act_out := fun π => by dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]; rfl
    act_depth := fun π g => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply, RyserWire.act_depth]
    act_const := fun π g _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg); rfl
    act_inp := fun π g _ _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg); rfl
    act_inSet := fun π g _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg); rfl
    act_smul := fun π g _ _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg)
      simp [e, RyserWire.act, ryserGateOf]
    act_add := fun π g _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg)
      · dsimp only [RyserWire.act, ryserGateOf]; congr 1; ext w; simp [e, RyserWire.act]
      · dsimp only [RyserWire.act, ryserGateOf]; congr 1
        rw [Finset.image_image, ← image_univ_comp_perm π]
        exact Finset.image_congr fun _ _ => by
          dsimp only [Function.comp]; rw [e.symm_apply_apply]
    act_mulPair := fun π g _ _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg) <;>
        (left; simp [e, RyserWire.act, ryserGateOf])
    act_mulSet := fun π g _ hg => by
      dsimp only [actPerm, Equiv.coe_fn_mk]; rw [e.symm_apply_apply]
      cases hw : e.symm g <;> (rw [hw] at hg; dsimp only [ryserGateOf] at hg; try cases hg)
      · dsimp only [RyserWire.act, ryserGateOf]; congr 1
        rw [Finset.image_image, ← image_univ_comp_perm π]
        exact Finset.image_congr fun _ _ => by
          dsimp only [Function.comp]; rw [e.symm_apply_apply]
      · dsimp only [RyserWire.act, ryserGateOf]; congr 1
        rw [Finset.image_image, ← image_univ_comp_perm π]
        exact Finset.image_congr fun _ _ => by
          dsimp only [Function.comp]; rw [e.symm_apply_apply] }

private noncomputable def rIdx (R : Type) [CommRing R] (n : Nat) (w : RyserWire n) :
    Fin (ryserKernelCircuit R n).size :=
  ryserWireEquivFin n w

private theorem rIdx_inj (R : Type) [CommRing R] (n : Nat) : Function.Injective (rIdx R n) := by
  intro a b hab; exact (ryserWireEquivFin n).injective hab

private theorem rIdx_gates (R : Type) [CommRing R] (n : Nat) (w : RyserWire n) :
    (ryserKernelCircuit R n).gates (rIdx R n w) =
      match w with
      | .constNegOne => .const (-1) | .inp i j => .inp i j | .inSet j => .inSet j
      | .twoInSet j => .smul 2 (rIdx R n (.inSet j))
      | .signFac j => .add {rIdx R n (.twoInSet j), rIdx R n .constNegOne}
      | .signProd => .mulSet (Finset.univ.image fun j => rIdx R n (.signFac j))
      | .term i j => .mulPair (rIdx R n (.inp i j)) (rIdx R n (.inSet j))
      | .rowSum i => .add (Finset.univ.image fun j => rIdx R n (.term i j))
      | .rowProd => .mulSet (Finset.univ.image fun i => rIdx R n (.rowSum i))
      | .out => .mulPair (rIdx R n .signProd) (rIdx R n .rowProd) := by
  dsimp only [rIdx, ryserKernelCircuit]
  rw [(ryserWireEquivFin n).symm_apply_apply]
  cases w <;> rfl

/-- Exact evaluation of `ryserKernelCircuit R n` at `(S, X)` over any commutative ring `R`. -/
theorem ryserKernelCircuit_eval (R : Type) [CommRing R] (n : Nat)
    (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R) :
    (ryserKernelCircuit R n).eval S X =
      (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, X i j := by
  let C := ryserKernelCircuit R n
  have hneg1 : C.evalGate S X (rIdx R n .constNegOne) = -1 :=
    C.evalGate_const S X (rIdx_gates R n .constNegOne)
  have hinp : ∀ i j : Fin n, C.evalGate S X (rIdx R n (.inp i j)) = X i j := fun i j =>
    C.evalGate_inp S X (rIdx_gates R n (.inp i j))
  have hinSet : ∀ j : Fin n, C.evalGate S X (rIdx R n (.inSet j)) = if j ∈ S then 1 else 0 :=
    fun j => C.evalGate_inSet S X (rIdx_gates R n (.inSet j))
  have htwo : ∀ j : Fin n,
      C.evalGate S X (rIdx R n (.twoInSet j)) = (2 : R) * (if j ∈ S then 1 else 0) := fun j => by
    rw [C.evalGate_smul S X (rIdx_gates R n (.twoInSet j)), hinSet j]
  have hsignFac : ∀ j : Fin n,
      C.evalGate S X (rIdx R n (.signFac j)) = if j ∈ S then (1 : R) else -1 := fun j => by
    have hne : rIdx R n (.twoInSet j) ≠ rIdx R n .constNegOne := fun h => by
      have := rIdx_inj R n h; cases this
    rw [C.evalGate_add S X (rIdx_gates R n (.signFac j)), Finset.sum_pair hne, htwo j, hneg1]
    by_cases hj : j ∈ S
    · rw [ite_pos' hj, ite_pos' hj]; ring
    · rw [ite_neg' hj, ite_neg' hj]; ring
  have hsignProd : C.evalGate S X (rIdx R n .signProd) = (-1 : R) ^ (n - S.card) := by
    rw [C.evalGate_mulSet S X (rIdx_gates R n .signProd),
      Finset.prod_image (fun _ _ _ _ hab => by have := rIdx_inj R n hab; cases this; rfl)]
    simp_rw [hsignFac]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun j => j ∈ S)]
    have hpos : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ S),
        if j ∈ S then (1 : R) else -1) = 1 :=
      Finset.prod_eq_one fun _ hj => ite_pos' (Finset.mem_filter.mp hj).2
    have hneg : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ S),
        if j ∈ S then (1 : R) else -1) = (-1 : R) ^ (n - S.card) := by
      have hconst : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ S),
          if j ∈ S then (1 : R) else (-1 : R)) =
          ∏ _ ∈ Finset.univ.filter (fun j : Fin n => j ∉ S), (-1 : R) :=
        Finset.prod_congr rfl fun _ hj => ite_neg' (Finset.mem_filter.mp hj).2
      rw [hconst, Finset.prod_const, show Finset.univ.filter (fun j : Fin n => j ∉ S) = Sᶜ from by
        ext; simp, Finset.card_compl, Fintype.card_fin]
    rw [hpos, hneg, one_mul]
  have hterm : ∀ i j : Fin n,
      C.evalGate S X (rIdx R n (.term i j)) = if j ∈ S then X i j else 0 := fun i j => by
    rw [C.evalGate_mulPair S X (rIdx_gates R n (.term i j)), hinp i j, hinSet j]
    by_cases hj : j ∈ S
    · rw [ite_pos' hj, ite_pos' hj, mul_one]
    · rw [ite_neg' hj, ite_neg' hj, mul_zero]
  have hrowSum : ∀ i : Fin n, C.evalGate S X (rIdx R n (.rowSum i)) = ∑ j ∈ S, X i j := fun i => by
    rw [C.evalGate_add S X (rIdx_gates R n (.rowSum i)),
      Finset.sum_image (fun _ _ _ _ hab => by have := rIdx_inj R n hab; cases this; rfl)]
    simp_rw [hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hrowProd : C.evalGate S X (rIdx R n .rowProd) = ∏ i : Fin n, ∑ j ∈ S, X i j := by
    rw [C.evalGate_mulSet S X (rIdx_gates R n .rowProd),
      Finset.prod_image (fun _ _ _ _ hab => by have := rIdx_inj R n hab; cases this; rfl)]
    exact Finset.prod_congr rfl fun i _ => hrowSum i
  change C.evalGate S X (rIdx R n .out) = _
  rw [C.evalGate_mulPair S X (rIdx_gates R n .out), hsignProd, hrowProd]

/-- Size bound for `ryserKernelCircuit R n`: `size ≤ 2 * n ^ 2 + 6 * n + 5`. -/
theorem ryserKernelCircuit_size_le (R : Type) [CommRing R] (n : Nat) :
    (ryserKernelCircuit R n).size ≤ 2 * n ^ 2 + 6 * n + 5 := by
  dsimp only [ryserKernelCircuit]; rw [card_ryserWire]
  have hsq : n * n = n ^ 2 := (sq n).symm; nlinarith

/-- Formal degree bound for `ryserKernelCircuit R n`: `formalDeg ≤ 3 * n`. -/
theorem ryserKernelCircuit_formalDeg_le (R : Type) [CommRing R] (n : Nat) :
    (ryserKernelCircuit R n).formalDeg ≤ 3 * n := by
  let C := ryserKernelCircuit R n
  have hneg1 : C.gateDeg (rIdx R n .constNegOne) = 0 :=
    C.gateDeg_const (rIdx_gates R n .constNegOne)
  have hinp : ∀ i j : Fin n, C.gateDeg (rIdx R n (.inp i j)) = 1 :=
    fun i j => C.gateDeg_inp (rIdx_gates R n (.inp i j))
  have hinSet : ∀ j : Fin n, C.gateDeg (rIdx R n (.inSet j)) = 1 :=
    fun j => C.gateDeg_inSet (rIdx_gates R n (.inSet j))
  have htwo : ∀ j : Fin n, C.gateDeg (rIdx R n (.twoInSet j)) = 1 := fun j => by
    rw [C.gateDeg_smul (rIdx_gates R n (.twoInSet j)), hinSet j]
  have hsignFac : ∀ j : Fin n, C.gateDeg (rIdx R n (.signFac j)) ≤ 1 := fun j => by
    rw [C.gateDeg_add (rIdx_gates R n (.signFac j))]
    refine Finset.sup_le fun w hw => ?_
    rcases Finset.mem_insert.mp hw with rfl | h2
    · rw [htwo j]
    · rw [Finset.mem_singleton.mp h2, hneg1]; omega
  have hsignProd : C.gateDeg (rIdx R n .signProd) ≤ n := by
    rw [C.gateDeg_mulSet (rIdx_gates R n .signProd)]
    have hle := Finset.sum_le_card_nsmul (Finset.univ.image fun j : Fin n => rIdx R n (.signFac j))
      (fun w => C.gateDeg w) 1 fun w hw => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hsignFac j
    have hcard : (Finset.univ.image fun j : Fin n => rIdx R n (.signFac j)).card ≤ n := by
      simpa [Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun j => rIdx R n (.signFac j)))
    simp only [smul_eq_mul, mul_one] at hle
    exact le_trans hle hcard
  have hterm : ∀ i j : Fin n, C.gateDeg (rIdx R n (.term i j)) = 2 := fun i j => by
    rw [C.gateDeg_mulPair (rIdx_gates R n (.term i j)), hinp i j, hinSet j]
  have hrowSum : ∀ i : Fin n, C.gateDeg (rIdx R n (.rowSum i)) ≤ 2 := fun i => by
    rw [C.gateDeg_add (rIdx_gates R n (.rowSum i))]
    refine Finset.sup_le fun w hw => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; rw [hterm i j]
  have hrowProd : C.gateDeg (rIdx R n .rowProd) ≤ 2 * n := by
    rw [C.gateDeg_mulSet (rIdx_gates R n .rowProd)]
    have hle := Finset.sum_le_card_nsmul (Finset.univ.image fun i : Fin n => rIdx R n (.rowSum i))
      (fun w => C.gateDeg w) 2 fun w hw => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hrowSum i
    have hcard : (Finset.univ.image fun i : Fin n => rIdx R n (.rowSum i)).card ≤ n := by
      simpa [Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => rIdx R n (.rowSum i)))
    rw [smul_eq_mul, mul_comm _ 2] at hle
    exact le_trans hle (Nat.mul_le_mul_left 2 hcard)
  change C.gateDeg (rIdx R n .out) ≤ 3 * n
  rw [C.gateDeg_mulPair (rIdx_gates R n .out)]; omega

/-- Constant support width `HasSupportWidth _ 2` for `ryserKernelCircuit R n`. -/
theorem ryserKernelCircuit_supportWidth_le_two (R : Type) [CommRing R] (n : Nat) :
    (ryserKernelCircuit R n).HasSupportWidth 2 := by
  intro g
  let e : RyserWire n ≃ Fin (ryserKernelCircuit R n).size := ryserWireEquivFin n
  cases hw : e.symm g with
  | constNegOne | signProd | rowProd | out =>
      refine ⟨∅, by simp, fun π _ _ => ?_⟩; change e (RyserWire.act π (e.symm g)) = g
      rw [hw]; dsimp only [RyserWire.act]; rw [← hw]; exact e.apply_symm_apply g
  | inSet j | twoInSet j | signFac j | rowSum j =>
      refine ⟨{j}, by simp, fun π _ hfix => ?_⟩; have hj := hfix j (Finset.mem_singleton_self j)
      change e (RyserWire.act π (e.symm g)) = g
      rw [hw]; dsimp only [RyserWire.act]; rw [hj, ← hw]; exact e.apply_symm_apply g
  | inp i j | term i j =>
      refine ⟨{i, j}, Nat.le_trans (Finset.card_insert_le _ _) (by simp), fun π _ hfix => ?_⟩
      have hi := hfix i (Finset.mem_insert_self i {j})
      have hj := hfix j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      change e (RyserWire.act π (e.symm g)) = g
      rw [hw]; dsimp only [RyserWire.act]; rw [hi, hj, ← hw]; exact e.apply_symm_apply g

/-- **Repaired Membership `Perm ∈ ClockedSymVNP` (`clocked_perm_in_symVNP`,
Valiant 1979 `https://doi.org/10.1016/0304-3975(79)90044-6`, Dawar–Pago–Seppelt
`https://doi.org/10.48550/arXiv.2502.06740`):**
Over every commutative ring `R`, `Matrix.permanent` lies in `ClockedInSymVNP`, witnessed by
`ryserKernelCircuit R n` of size `≤ 5 * (n + 1)^2`, formal degree `≤ 3 * n`, and support `≤ 2`. -/
theorem clocked_perm_in_symVNP (R : Type) [CommRing R] :
    ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) R) => Matrix.permanent X) := by
  refine ⟨5, 2, fun n => ⟨ryserKernelCircuit R n, ?_, ?_, ?_, ?_⟩⟩
  · intro X; simp_rw [ryserKernelCircuit_eval]; exact (matrix_permanent_eq_ryser X).symm
  · have hsz := ryserKernelCircuit_size_le R n; nlinarith
  · have hdeg := ryserKernelCircuit_formalDeg_le R n; nlinarith
  · intro _ g; obtain ⟨S, hSc, hSg⟩ := ryserKernelCircuit_supportWidth_le_two R n g
    exact ⟨S, by omega, hSg⟩

/-- **Repaired `Sym-VP` vs. `ClockedSymVNP` Separation
(`clocked_det_in_symVP_and_perm_in_symVNP_not_symVP`):**
Over `ℚ`, `Matrix.det` lies in `Sym-VP ⊆ ClockedInSymVNP`, `Matrix.permanent` lies in
`ClockedInSymVNP`, and `Matrix.permanent ∉ Sym-VP`. -/
theorem clocked_det_in_symVP_and_perm_in_symVNP_not_symVP :
    InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
    ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
    ¬ InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X) ∧
    ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X) :=
  ⟨det_in_symVP, inSymVP_subset_clockedInSymVNP det_in_symVP,
   det_in_symVP_and_perm_not_in_symVP.2.1, clocked_perm_in_symVNP ℚ⟩

/-! ## Section 4: Unconditional Non-Collapse via Univariate Roots -/

/-- Univariate specialization of gate `g` of `C : SymKernelCircuit ℚ n` on diagonal matrices
`t • (1 : Matrix (Fin n) (Fin n) ℚ)` as a polynomial in `Polynomial ℚ` for arbitrary `n : Nat`. -/
noncomputable def SymKernelCircuit.gateDiagPoly {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) (g : Fin C.size) : Polynomial ℚ :=
  match hg : C.gates g with
  | .const c => Polynomial.C c
  | .inp i j => if i = j then Polynomial.X else 0
  | .inSet k => if k ∈ S then 1 else 0
  | .smul c u => have : C.depth u < C.depth g := C.depth_smul g c u hg; Polynomial.C c * C.gateDiagPoly S u
  | .add T => T.attach.sum fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_add g T hg u hu; C.gateDiagPoly S u
  | .mulPair u v =>
      have : C.depth u < C.depth g := (C.depth_mulPair g u v hg).1
      have : C.depth v < C.depth g := (C.depth_mulPair g u v hg).2
      C.gateDiagPoly S u * C.gateDiagPoly S v
  | .mulSet T => T.attach.prod fun ⟨u, hu⟩ =>
      have : C.depth u < C.depth g := C.depth_mulSet g T hg u hu; C.gateDiagPoly S u
termination_by C.depth g

/-- Univariate diagonal specialization `t ↦ C.eval S (t • 1)` for arbitrary `(C : SymKernelCircuit ℚ n)`
and `S : Finset (Fin n)`. -/
noncomputable def SymKernelCircuit.eval_diag_poly {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) : Polynomial ℚ := C.gateDiagPoly S C.out

private theorem SymKernelCircuit.gateDiagPoly_const {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {c : ℚ} (hg : C.gates g = .const c) :
    C.gateDiagPoly S g = Polynomial.C c := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;>
    first | (rename_i _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDiagPoly_inp {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {i j : Fin n} (hg : C.gates g = .inp i j) :
    C.gateDiagPoly S g = if i = j then Polynomial.X else 0 := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDiagPoly_inSet {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {k : Fin n} (hg : C.gates g = .inSet k) :
    C.gateDiagPoly S g = if k ∈ S then 1 else 0 := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;>
    first | (rename_i _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDiagPoly_smul {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {c : ℚ} {u : Fin C.size} (hg : C.gates g = .smul c u) :
    C.gateDiagPoly S g = Polynomial.C c * C.gateDiagPoly S u := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDiagPoly_add {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .add T) :
    C.gateDiagPoly S g = ∑ u ∈ T, C.gateDiagPoly S u := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.sum_attach _ _)

private theorem SymKernelCircuit.gateDiagPoly_mulPair {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {u v : Fin C.size} (hg : C.gates g = .mulPair u v) :
    C.gateDiagPoly S g = C.gateDiagPoly S u * C.gateDiagPoly S v := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;>
    first | (rename_i _ _ h'; cases hg.symm.trans h'; rfl) | cases hg.symm.trans ‹_›

private theorem SymKernelCircuit.gateDiagPoly_mulSet {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) {g : Fin C.size} {T : Finset (Fin C.size)} (hg : C.gates g = .mulSet T) :
    C.gateDiagPoly S g = ∏ u ∈ T, C.gateDiagPoly S u := by
  rw [SymKernelCircuit.gateDiagPoly]; split <;> (cases hg.symm.trans ‹_›; try exact Finset.prod_attach _ _)

private theorem SymKernelCircuit.gateDiagPoly_eval {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) (t : ℚ) :
    ∀ g : Fin C.size,
      (C.gateDiagPoly S g).eval t = C.evalGate S (t • (1 : Matrix (Fin n) (Fin n) ℚ)) g := by
  have hstrong : ∀ (d : Nat) (h : Fin C.size), C.depth h ≤ d →
      (C.gateDiagPoly S h).eval t = C.evalGate S (t • (1 : Matrix (Fin n) (Fin n) ℚ)) h := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro h hd
        cases hg : C.gates h with
        | const c => rw [C.gateDiagPoly_const S hg, C.evalGate_const S _ hg]; simp
        | inp i j =>
            rw [C.gateDiagPoly_inp S hg, C.evalGate_inp S _ hg]
            by_cases hij : i = j <;> simp [hij, Matrix.smul_apply, Matrix.one_apply]
        | inSet k =>
            rw [C.gateDiagPoly_inSet S hg, C.evalGate_inSet S _ hg]
            by_cases hk : k ∈ S <;> simp [hk]
        | smul c u =>
            have hdu := C.depth_smul h c u hg
            rw [C.gateDiagPoly_smul S hg, C.evalGate_smul S _ hg,
              Polynomial.eval_mul, Polynomial.eval_C, ih (C.depth u) (by omega) u (le_refl _)]
        | add T =>
            rw [C.gateDiagPoly_add S hg, C.evalGate_add S _ hg, Polynomial.eval_finsetSum]
            exact Finset.sum_congr rfl fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_add h T hg u hu) hd) u (le_refl _)
        | mulPair u v =>
            have hduv := C.depth_mulPair h u v hg
            rw [C.gateDiagPoly_mulPair S hg, C.evalGate_mulPair S _ hg, Polynomial.eval_mul,
              ih (C.depth u) (by omega) u (le_refl _), ih (C.depth v) (by omega) v (le_refl _)]
        | mulSet T =>
            rw [C.gateDiagPoly_mulSet S hg, C.evalGate_mulSet S _ hg, Polynomial.eval_prod]
            exact Finset.prod_congr rfl fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_mulSet h T hg u hu) hd) u (le_refl _)
  exact fun g => hstrong (C.depth g) g (le_refl _)

/-- Evaluation correctness of `SymKernelCircuit.eval_diag_poly` at any `t : ℚ`. -/
theorem SymKernelCircuit.eval_diag_poly_eval {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) (t : ℚ) :
    (C.eval_diag_poly S).eval t = C.eval S (t • (1 : Matrix (Fin n) (Fin n) ℚ)) :=
  C.gateDiagPoly_eval S t C.out

private theorem SymKernelCircuit.gateDiagPoly_natDegree_le {n : Nat} (C : SymKernelCircuit ℚ n)
    (S : Finset (Fin n)) :
    ∀ g : Fin C.size, (C.gateDiagPoly S g).natDegree ≤ C.gateDeg g := by
  have hstrong : ∀ (d : Nat) (h : Fin C.size), C.depth h ≤ d →
      (C.gateDiagPoly S h).natDegree ≤ C.gateDeg h := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
        intro h hd
        cases hg : C.gates h with
        | const c => rw [C.gateDiagPoly_const S hg, C.gateDeg_const hg]; simp
        | inp i j =>
            rw [C.gateDiagPoly_inp S hg, C.gateDeg_inp hg]
            by_cases hij : i = j <;> simp [hij]
        | inSet k =>
            rw [C.gateDiagPoly_inSet S hg, C.gateDeg_inSet hg]
            by_cases hk : k ∈ S <;> simp [hk]
        | smul c u =>
            have hdu := C.depth_smul h c u hg
            rw [C.gateDiagPoly_smul S hg, C.gateDeg_smul hg]
            exact le_trans (Polynomial.natDegree_C_mul_le c _) (ih (C.depth u) (by omega) u (le_refl _))
        | add T =>
            rw [C.gateDiagPoly_add S hg, C.gateDeg_add hg]
            exact Polynomial.natDegree_sum_le_of_forall_le T _ fun u hu =>
              le_trans (ih (C.depth u) (lt_of_lt_of_le (C.depth_add h T hg u hu) hd) u (le_refl _))
                (Finset.le_sup hu)
        | mulPair u v =>
            have hduv := C.depth_mulPair h u v hg
            rw [C.gateDiagPoly_mulPair S hg, C.gateDeg_mulPair hg]
            exact le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (ih (C.depth u) (by omega) u (le_refl _))
                (ih (C.depth v) (by omega) v (le_refl _)))
        | mulSet T =>
            rw [C.gateDiagPoly_mulSet S hg, C.gateDeg_mulSet hg]
            exact le_trans (Polynomial.natDegree_prod_le T _) (Finset.sum_le_sum fun u hu =>
              ih (C.depth u) (lt_of_lt_of_le (C.depth_mulSet h T hg u hu) hd) u (le_refl _))
  exact fun g => hstrong (C.depth g) g (le_refl _)

/-- Degree bound for `SymKernelCircuit.eval_diag_poly`: `(C.eval_diag_poly S).natDegree ≤ C.formalDeg`. -/
theorem SymKernelCircuit.eval_diag_poly_natDegree_le {n : Nat} (C : SymKernelCircuit ℚ n) (S : Finset (Fin n)) :
    (C.eval_diag_poly S).natDegree ≤ C.formalDeg := C.gateDiagPoly_natDegree_le S C.out

/-- Summed diagonal specialization `∑_{S ⊆ Fin n} C.eval_diag_poly S` in `Polynomial ℚ`. -/
noncomputable def SymKernelCircuit.totalDiagPoly {n : Nat} (C : SymKernelCircuit ℚ n) : Polynomial ℚ :=
  ∑ S : Finset (Fin n), C.eval_diag_poly S

/-- Evaluation correctness of `C.totalDiagPoly`. -/
theorem SymKernelCircuit.totalDiagPoly_eval {n : Nat} (C : SymKernelCircuit ℚ n) (t : ℚ) :
    C.totalDiagPoly.eval t = ∑ S : Finset (Fin n), C.eval S (t • (1 : Matrix (Fin n) (Fin n) ℚ)) := by
  dsimp only [SymKernelCircuit.totalDiagPoly]; rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun S _ => C.eval_diag_poly_eval S t

/-- Degree bound for `C.totalDiagPoly`: `C.totalDiagPoly.natDegree ≤ C.formalDeg`. -/
theorem SymKernelCircuit.totalDiagPoly_natDegree_le {n : Nat} (C : SymKernelCircuit ℚ n) :
    C.totalDiagPoly.natDegree ≤ C.formalDeg :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => C.eval_diag_poly_natDegree_le S

/-- **Non-Collapse Against Discontinuous `f_step` (`clocked_symVNP_not_collapse_step`):**
`f_step ∉ ClockedInSymVNP` by applying `Polynomial.card_roots'` to `C.totalDiagPoly` at `n = 1`. -/
theorem clocked_symVNP_not_collapse_step : ¬ ClockedInSymVNP f_step := by
  rintro ⟨_, _, h⟩
  obtain ⟨C, hev, _⟩ := h 1
  let P := C.totalDiagPoly
  have hP0 : P.eval 0 = 1 := by
    dsimp only [P]; rw [C.totalDiagPoly_eval 0, hev (0 • (1 : Matrix (Fin 1) (Fin 1) ℚ))]; simp [f_step]
  have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hP0; norm_num at hP0
  have hP_roots : ∀ k : Fin (C.formalDeg + 1), P.eval ((k.val + 1 : Nat) : ℚ) = 0 := by
    intro k; dsimp only [P]
    rw [C.totalDiagPoly_eval, hev (((k.val + 1 : Nat) : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))]
    have hmat_ne : (((k.val + 1 : Nat) : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) ≠ 0 := by
      intro hz; have h00 := congrFun (congrFun hz 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
        Nat.cast_eq_zero] at h00; omega
    dsimp only [f_step]; exact ite_neg' hmat_ne
  let Z : Finset ℚ := Finset.univ.image (fun k : Fin (C.formalDeg + 1) => ((k.val + 1 : Nat) : ℚ))
  have hZ_sub : Z.val ⊆ P.roots := fun r hr => by
    have hr' : r ∈ Z := hr; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr'
    exact (Polynomial.mem_roots hP_ne).mpr (hP_roots k)
  have hcard_roots : Z.card ≤ C.formalDeg := by
    have h1 := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hZ_sub)
    have h2 : Multiset.card Z.val = Z.card := rfl; rw [h2] at h1
    exact le_trans (le_trans h1 (Polynomial.card_roots' P)) C.totalDiagPoly_natDegree_le
  have hcard_Z : Z.card = C.formalDeg + 1 := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := Nat.cast_injective hab; omega)), Finset.card_fin]
  omega

/-- **Non-Collapse Against Exponential-Degree `f_exp` (`clocked_symVNP_not_collapse_exp`):**
For large `n`, `C.formalDeg ≤ c * (n + 1)^d < 2^n ≤ n * 2^n` and specializing
`C.totalDiagPoly - X ^ (n * 2^n)` contradicts `Polynomial.card_roots'`. -/
theorem clocked_symVNP_not_collapse_exp : ¬ ClockedInSymVNP f_exp := by
  rintro ⟨c, d, h⟩
  let M : Nat := c * (d + 2) ^ d + 1
  let n : Nat := (d + 1) * M
  have hM_pos : 1 ≤ M := by omega
  have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.succ_pos d) hM_pos
  obtain ⟨C, hev, _, hdeg, _⟩ := h n
  have hn1_le : n + 1 ≤ (d + 2) * M := by dsimp only [n]; nlinarith
  have hdeg_lt_pow2 : c * (n + 1) ^ d < 2 ^ n := by
    calc c * (n + 1) ^ d ≤ c * ((d + 2) * M) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn1_le d)
      _ = (c * (d + 2) ^ d) * M ^ d := by rw [mul_pow]; ring
      _ < M * M ^ d := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hM_pos)
      _ = M ^ (d + 1) := by ring
      _ < (2 ^ M) ^ (d + 1) := Nat.pow_lt_pow_left (Nat.lt_pow_self Nat.one_lt_two) (Nat.succ_ne_zero d)
      _ = 2 ^ n := by dsimp only [n]; rw [mul_comm, pow_mul]
  have hdeg_lt : C.totalDiagPoly.natDegree < n * 2 ^ n :=
    lt_of_le_of_lt (le_trans C.totalDiagPoly_natDegree_le hdeg)
      (lt_of_lt_of_le hdeg_lt_pow2 (Nat.le_mul_of_pos_left (2 ^ n) hn_pos))
  let Q : Polynomial ℚ := C.totalDiagPoly - Polynomial.X ^ (n * 2 ^ n)
  have hXdeg : (Polynomial.X ^ (n * 2 ^ n) : Polynomial ℚ).natDegree = n * 2 ^ n :=
    Polynomial.natDegree_X_pow (n * 2 ^ n)
  have hQ_ne : Q ≠ 0 := fun h0 => by
    have hdeq := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
    rw [hXdeg] at hdeq; omega
  have hQ_deg : Q.natDegree = n * 2 ^ n := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [hXdeg]; exact hdeg_lt), hXdeg]
  have hfexp_diag : ∀ t : ℚ, f_exp n (t • (1 : Matrix (Fin n) (Fin n) ℚ)) = t ^ (n * 2 ^ n) := fun t => by
    dsimp only [f_exp]
    have hterm : ∀ i : Fin n, ((t • (1 : Matrix (Fin n) (Fin n) ℚ)) i i) ^ (2 ^ n) = t ^ (2 ^ n) :=
      fun i => by simp [Matrix.smul_apply, Matrix.one_apply_eq]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hQ_roots : ∀ k : Fin (n * 2 ^ n + 1), Q.eval (k.val : ℚ) = 0 := fun k => by
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      C.totalDiagPoly_eval, hev ((k.val : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)), hfexp_diag, sub_self]
  let Z : Finset ℚ := Finset.univ.image (fun k : Fin (n * 2 ^ n + 1) => (k.val : ℚ))
  have hZ_sub : Z.val ⊆ Q.roots := fun r hr => by
    have hr' : r ∈ Z := hr; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr'
    exact (Polynomial.mem_roots hQ_ne).mpr (hQ_roots k)
  have hcard_roots : Z.card ≤ Q.natDegree := by
    have h1 := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hZ_sub)
    have h2 : Multiset.card Z.val = Z.card := rfl; rw [h2] at h1
    exact le_trans h1 (Polynomial.card_roots' Q)
  have hcard_Z : Z.card = n * 2 ^ n + 1 := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Nat.cast_injective hab)), Finset.card_fin]
  omega

/-- **Strict Non-Collapse Contrast (`clocked_symVNP_strictly_stronger_than_legacy`):**
Witnesses two explicit `S_n`-invariant families (`f_step`, `f_exp`) accepted by legacy
`DawarPagoSeppeltSymVPCore.InSymVNP` yet unconditionally excluded from `ClockedInSymVNP`. -/
theorem clocked_symVNP_strictly_stronger_than_legacy :
    InSymVNP f_step ∧ ¬ ClockedInSymVNP f_step ∧
    InSymVNP f_exp ∧ ¬ ClockedInSymVNP f_exp :=
  ⟨symvnp_legacy_accepts_step_fn, clocked_symVNP_not_collapse_step,
   symvnp_legacy_accepts_exp_degree, clocked_symVNP_not_collapse_exp⟩

end PNP.ClockedSymVNPRepairCore
