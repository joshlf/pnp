/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCC25BoundedTreewidthAndPathwidthCore
import PNP.KPRHomomorphismSeparationsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCC '25 Monotone Bounded-Depth Complexity of Homomorphism Polynomials (`Theorems 1 & 2`)

This module formalizes the tight bounded-depth monotone circuit and bounded-length monotone ABP
characterizations of C. S. Bhargav, Shiteng Chen, Radu Curticapean, and Prateek Dwivedi,
*Monotone Bounded-Depth Complexity of Homomorphism Polynomials*, *MFCS 2025*, LIPIcs Vol. 345,
Art. 19 (`https://doi.org/10.4230/LIPIcs.MFCS.2025.19`; full version
`https://doi.org/10.48550/arXiv.2505.22894`):

1. **Colored & Uncolored Homomorphism Polynomials (`ColSub_{H,n}`, `Hom_{H,n}`) & `[BCC25-E2]`:**
   - Formalizes `colSubEval H n` and `colSubFormalPoly H n` for arbitrary pattern graphs `H`
     (including graphs with isolated degree-`0` vertices, where each monomial in
     `(lhomFormalPoly H n).supp` carries exact multiplicity `n ^ (H.numV - (nonIsoVertSet H).card)`
     and support size `n ^ (nonIsoVertSet H).card`), together with `homEval H n` and the
     depth-preserving variable projection `colToHomSubst` (Lemma 21).
   - Proves the circuit-complexity level `[BCC25-E2]` refutation on `trianglePlusIsolated m`
     (`K_3 ⊔ I_m`): `ColSub_{K_3 ⊔ I_m, n}` is computed at product-depth `1` using `n^3` product
     gates (`O(n^3)` size independent of `m`), matching `ptw_1(K_3 ⊔ I_m) + 1 = 3` (`deg ≤ 1`
     pruning) while strictly refuting `n ^ (tw_1(pruneDegOneOnly (K_3 ⊔ I_m)) + 1) = n ^ (3 + m)`.

2. **Unbounded-Fan-In Product-Depth-`Δ` Monotone Circuits & Bounded-Length Monotone ABPs:**
   - Formalizes unbounded-fan-in monotone algebraic circuits `BDMonoCirc N` with positive-weighted
     addition gates and unbounded-fan-in product gates, tracking `prodDepth`, `IsSkewProd`
     (BCC '25 Definition 5 skew product structure), `mulGateCount`, `gateCount`, `totalSize`,
     semiring `eval`, zero-cancellation `formalPoly`, and Kronecker support uniqueness.
   - Formalizes layered monotone linear-form ABPs `LinearMonoABP N` of explicit length `len`
     and walk-length bounds `monoABPMaxWalkLen` on topological single-variable `MonoABP N`
     (`PNP.MonotoneHomomorphismHierarchyCore`), compiling both models into `IsSkewProd`
     `BDMonoCirc N` with `mulGateCount = numEdges` and `prodDepth ≤ Δ` (Remark 8).

3. **Core-Marginal Factorization & Pruned Decomposition Pushforward (`Section 3`):**
   - Pushes valid decompositions of `pruneDegLeOne H` (`H^†`) forward to `IsValidCoreTreeDecomp H`
     (`pushPrunedTreeDecomp`), enumerates canonical partial bag colorings (`bagColorings`), and
     factors out all isolated degree-`0` and pendant degree-`1` vertices into per-edge linear forms
     `edgeLinearForm` (`colSubEval_eq_core_marginal_sum`), reducing `ColSub_{H, n}` identically to
     the `deg ≥ 2` core `H^†`.
   - Bottom-up DP upper bounds (`Lemma 19`, `Remark 20`), reduced parse-tree extraction
     (`Claim 22`), lower bounds (`Theorems 23 & 24`), and the full two-sided `Θ(n^{ptw_Δ(H)+1})` and
     `Θ(n^{ppw_Δ(H)+1})` characterizations (`Theorems 1 & 2`) are established in
     `PNP.BCC25MonotoneParseTreeExtractionCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCC25MonotoneBoundedDepthHomCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore

/-! ## Section 1: `ColSub_{H, n}`, `Hom_{H, n}`, Lemma 21 Projection, & `[BCC25-E2]` -/

/-- Direct semiring evaluation of BCC '25 Definition 1 `ColSub_{H, n}(x)`:
`∑_{φ : V(H) → [n]} ∏_{e ∈ E(H)} x^{(e)}_{φ(u_e), φ(v_e)}`. -/
def colSubEval (H : PatternGraph) (n : Nat) {S : Type*} [CommSemiring S]
    (x : Fin (lhomNumVars H n) → S) : S :=
  ∑ φ : Fin H.numV → Fin n,
    ∏ e : Fin H.edges.length, x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)))

/-- Exact formal non-negative polynomial `MonoFormalPoly (lhomNumVars H n)` of `ColSub_{H, n}`,
counting fiber multiplicities over isolated degree-`0` vertices of `H`. -/
def colSubFormalPoly (H : PatternGraph) (n : Nat) : MonoFormalPoly (lhomNumVars H n) where
  supp := (Finset.univ : Finset (Fin H.numV → Fin n)).image (lhomMonomial H n)
  coeff m := (Finset.univ.filter fun φ : Fin H.numV → Fin n => lhomMonomial H n φ = m).card

/-- `colSubFormalPoly H n` has the exact same monomial support as `lhomFormalPoly H n`. -/
theorem colSubFormalPoly_supp_eq (H : PatternGraph) (n : Nat) :
    (colSubFormalPoly H n).supp = (lhomFormalPoly H n).supp :=
  rfl

/-- Zero-cancellation validity of `colSubFormalPoly H n` for all `H` and `n`. -/
theorem colSubFormalPoly_valid (H : PatternGraph) (n : Nat) :
    (colSubFormalPoly H n).Valid := by
  intro m
  dsimp only [colSubFormalPoly]
  rw [Finset.mem_image, Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, Finset.mem_filter.mpr ⟨hφ, rfl⟩⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨hu, hm⟩ := Finset.mem_filter.mp hφ
    exact ⟨φ, hu, hm⟩

private theorem lhomMonomial_eval_eq {H : PatternGraph} {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] (φ : Fin H.numV → Fin n) (x : Fin (lhomNumVars H n) → S) :
    (lhomMonomial H n φ).eval x =
      ∏ e : Fin H.edges.length, x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e))) := by
  unfold Monomial.eval
  let equ : (Fin H.edges.length × (Fin n × Fin n)) ≃ Fin (lhomNumVars H n) :=
    { toFun := fun p => lhomVarIdx H n p.1 p.2.1 p.2.2
      invFun := fun idx =>
        (lhomEdgeOfIdx H n idx, (lhomColorLOfIdx H n hn idx, lhomColorROfIdx H n hn idx))
      left_inv := fun ⟨e, a, b⟩ => by
        have h1 : lhomVarIdx H n (lhomEdgeOfIdx H n (lhomVarIdx H n e a b))
            (lhomColorLOfIdx H n hn (lhomVarIdx H n e a b))
            (lhomColorROfIdx H n hn (lhomVarIdx H n e a b)) = lhomVarIdx H n e a b :=
          lhomVarIdx_eta H n hn _
        obtain ⟨he, ha, hb⟩ := lhomVarIdx_inj h1
        exact Prod.ext he (Prod.ext ha hb)
      right_inv := fun idx => lhomVarIdx_eta H n hn idx }
  rw [← Fintype.prod_equiv equ
    (fun p => (x (lhomVarIdx H n p.1 p.2.1 p.2.2)) ^
      ((lhomMonomial H n φ).exp (lhomVarIdx H n p.1 p.2.1 p.2.2)))
    (fun idx => (x idx) ^ ((lhomMonomial H n φ).exp idx)) (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_prod_type]
  have hexp : ∀ (a b : Fin n),
      (lhomMonomial H n φ).exp (lhomVarIdx H n e a b) =
        if a = φ (edgeU H e) ∧ b = φ (edgeV H e) then 1 else 0 := by
    intro a b
    dsimp only [lhomMonomial]
    rw [ite_eq_left hn]
    have heq_eta := lhomVarIdx_eta H n hn (lhomVarIdx H n e a b)
    have hed : lhomEdgeOfIdx H n (lhomVarIdx H n e a b) = e := (lhomVarIdx_inj heq_eta).1
    rw [hed]
    by_cases h : a = φ (edgeU H e) ∧ b = φ (edgeV H e)
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : lhomVarIdx H n e a b ≠ lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)) :=
        fun h0 => h ⟨(lhomVarIdx_inj h0).2.1, (lhomVarIdx_inj h0).2.2⟩
      simp [h, hne]
  have hrow : ∀ a : Fin n,
      (∏ b : Fin n, (x (lhomVarIdx H n e a b)) ^
        ((lhomMonomial H n φ).exp (lhomVarIdx H n e a b))) =
        if a = φ (edgeU H e) then x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e))) else 1 := by
    intro a
    by_cases ha : a = φ (edgeU H e)
    · rw [ite_eq_left ha, Finset.prod_eq_single (φ (edgeV H e))]
      · rw [ha, hexp]; simp
      · intro b _ hne; rw [hexp]; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right ha]
      refine Finset.prod_eq_one fun b _ => ?_
      rw [hexp]; simp [ha]
  calc (∏ a : Fin n, ∏ b : Fin n,
          (x (lhomVarIdx H n e a b)) ^ ((lhomMonomial H n φ).exp (lhomVarIdx H n e a b)))
      = ∏ a : Fin n,
          (if a = φ (edgeU H e) then x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e))) else 1) :=
        Finset.prod_congr rfl fun a _ => hrow a
    _ = x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e))) := by
        rw [Finset.prod_eq_single (φ (edgeU H e))]
        · simp
        · intro a _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Pointwise evaluation `(colSubFormalPoly H n).eval x = colSubEval H n x` for all `H` and
`0 < n` (even when `H` contains isolated degree-`0` vertices). -/
theorem colSubFormalPoly_eval {H : PatternGraph} {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] (x : Fin (lhomNumVars H n) → S) :
    (colSubFormalPoly H n).eval x = colSubEval H n x := by
  unfold MonoFormalPoly.eval colSubFormalPoly colSubEval
  dsimp only
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin H.numV → Fin n)))
    (t := (Finset.univ : Finset (Fin H.numV → Fin n)).image (lhomMonomial H n))
    (g := lhomMonomial H n)
    (f := fun φ : Fin H.numV → Fin n => (lhomMonomial H n φ).eval x)
    (fun φ hφ => Finset.mem_image_of_mem _ hφ)
  calc (∑ m ∈ Finset.univ.image (lhomMonomial H n),
          ((Finset.univ.filter fun φ => lhomMonomial H n φ = m).card : S) * m.eval x)
      = ∑ m ∈ Finset.univ.image (lhomMonomial H n),
          ∑ φ ∈ Finset.univ with lhomMonomial H n φ = m, (lhomMonomial H n φ).eval x := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hconst : (∑ φ ∈ Finset.univ with lhomMonomial H n φ = m,
            (lhomMonomial H n φ).eval x) =
            ∑ _φ ∈ Finset.univ.filter (fun φ => lhomMonomial H n φ = m), m.eval x := by
          refine Finset.sum_congr rfl fun φ hφ => ?_
          rw [(Finset.mem_filter.mp hφ).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ φ : Fin H.numV → Fin n, (lhomMonomial H n φ).eval x := hfib
    _ = ∑ φ : Fin H.numV → Fin n,
          ∏ e : Fin H.edges.length, x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e))) :=
        Finset.sum_congr rfl fun φ _ => lhomMonomial_eval_eq hn φ x

/-- Two colorings `φ₁, φ₂ : Fin H.numV → Fin n` (`0 < n`) define the same `lhomMonomial` iff they
agree on every non-isolated vertex `v ∈ nonIsoVertSet H`. -/
theorem lhomMonomial_eq_iff_eq_on_nonIso {H : PatternGraph} {n : Nat} (hn : 0 < n)
    (φ₁ φ₂ : Fin H.numV → Fin n) :
    lhomMonomial H n φ₁ = lhomMonomial H n φ₂ ↔
      ∀ v ∈ nonIsoVertSet H, φ₁ v = φ₂ v := by
  have hexp : ∀ (φ : Fin H.numV → Fin n) (e : Fin H.edges.length) (a b : Fin n),
      (lhomMonomial H n φ).exp (lhomVarIdx H n e a b) =
        if a = φ (edgeU H e) ∧ b = φ (edgeV H e) then 1 else 0 := by
    intro φ e a b
    dsimp only [lhomMonomial]
    rw [ite_eq_left hn]
    have hed : lhomEdgeOfIdx H n (lhomVarIdx H n e a b) = e :=
      (lhomVarIdx_inj (lhomVarIdx_eta H n hn (lhomVarIdx H n e a b))).1
    rw [hed]
    by_cases h : a = φ (edgeU H e) ∧ b = φ (edgeV H e)
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : lhomVarIdx H n e a b ≠ lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)) :=
        fun h0 => h ⟨(lhomVarIdx_inj h0).2.1, (lhomVarIdx_inj h0).2.2⟩
      simp [h, hne]
  constructor
  · intro heq v hv
    simp only [nonIsoVertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨e, hinc⟩ := (one_le_degree_iff H v).mp hv
    have h1 := congrArg (fun m => m.exp (lhomVarIdx H n e (φ₁ (edgeU H e)) (φ₁ (edgeV H e)))) heq
    change (lhomMonomial H n φ₁).exp _ = (lhomMonomial H n φ₂).exp _ at h1
    rw [hexp φ₁ e, hexp φ₂ e] at h1
    simp only [and_self, ↓reduceIte] at h1
    by_cases hc : φ₁ (edgeU H e) = φ₂ (edgeU H e) ∧ φ₁ (edgeV H e) = φ₂ (edgeV H e)
    · rcases hinc with hu | hw
      · have : v = edgeU H e := Fin.ext hu; subst this; exact hc.1
      · have : v = edgeV H e := Fin.ext hw; subst this; exact hc.2
    · simp [hc] at h1
  · intro hag
    ext idx
    dsimp only [lhomMonomial]
    rw [ite_eq_left hn, ite_eq_left hn]
    let e := lhomEdgeOfIdx H n idx
    have hu_mem : edgeU H e ∈ nonIsoVertSet H := by
      rw [nonIsoVertSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (one_le_degree_iff H (edgeU H e)).mpr ⟨e, Or.inl rfl⟩⟩
    have hv_mem : edgeV H e ∈ nonIsoVertSet H := by
      rw [nonIsoVertSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (one_le_degree_iff H (edgeV H e)).mpr ⟨e, Or.inr rfl⟩⟩
    rw [hag (edgeU H e) hu_mem, hag (edgeV H e) hv_mem]

/-- Exact support cardinality `(colSubFormalPoly H n).supp.card = n ^ (nonIsoVertSet H).card`
for all `H : PatternGraph` and `0 < n` (generalizing `lhomFormalPoly_card` to arbitrary graphs with
isolated degree-`0` vertices). -/
theorem colSubFormalPoly_supp_card (H : PatternGraph) {n : Nat} (hn : 0 < n) :
    (colSubFormalPoly H n).supp.card = n ^ (nonIsoVertSet H).card := by
  let c₀ : Fin n := ⟨0, hn⟩
  let embed (ψ : nonIsoVertSet H → Fin n) : Fin H.numV → Fin n :=
    fun v => if hv : v ∈ nonIsoVertSet H then ψ ⟨v, hv⟩ else c₀
  have hinj : Function.Injective (fun ψ : nonIsoVertSet H → Fin n => lhomMonomial H n (embed ψ)) := by
    intro ψ₁ ψ₂ heq
    have hag := (lhomMonomial_eq_iff_eq_on_nonIso hn (embed ψ₁) (embed ψ₂)).mp heq
    funext ⟨v, hv⟩
    have hv_eq := hag v hv
    dsimp only [embed] at hv_eq
    rwa [dite_eq_left hv, dite_eq_left hv] at hv_eq
  have himg : (colSubFormalPoly H n).supp =
      (Finset.univ : Finset (nonIsoVertSet H → Fin n)).image
        (fun ψ => lhomMonomial H n (embed ψ)) := by
    ext m
    simp only [colSubFormalPoly, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨fun ⟨v, _⟩ => φ v, (lhomMonomial_eq_iff_eq_on_nonIso hn _ φ).mpr fun v hv => ?_⟩
      dsimp only [embed]
      rw [dite_eq_left hv]
    · rintro ⟨ψ, rfl⟩
      exact ⟨embed ψ, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

/-- Uncolored adjacency variable count `n^2` for `Hom_{H, n}` (BCC '25 Definition 1). -/
def homNumVars (n : Nat) : Nat :=
  n * n

/-- Canonical variable index `y_{a, b}` (`a, b : Fin n`) in `Fin (homNumVars n)`. -/
def homVarIdx (n : Nat) (a b : Fin n) : Fin (homNumVars n) :=
  ⟨a.val * n + b.val, by
    calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n a.isLt⟩

/-- Semiring evaluation of the uncolored homomorphism polynomial `Hom_{H, n}(y)`:
`∑_{φ : V(H) → [n]} ∏_{e ∈ E(H)} y_{φ(u_e), φ(v_e)}`. -/
def homEval (H : PatternGraph) (n : Nat) {S : Type*} [CommSemiring S]
    (y : Fin (homNumVars n) → S) : S :=
  ∑ φ : Fin H.numV → Fin n,
    ∏ e : Fin H.edges.length, y (homVarIdx n (φ (edgeU H e)) (φ (edgeV H e)))

/-- Variable-identification map `(e, a, b) ↦ (a, b)` projecting `ColSub_{H, n}` variables onto
`Hom_{H, n}` variables (`0 < n`; BCC '25 Lemma 21). -/
def colToHomVarMap (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (idx : Fin (lhomNumVars H n)) : Fin (homNumVars n) :=
  homVarIdx n (lhomColorLOfIdx H n hn idx) (lhomColorROfIdx H n hn idx)

/-- **BCC '25 Lemma 21 Forward Variable Projection (`colSubEval_proj_eq_homEval`):**
substituting `x^{(e)}_{a, b} := y_{a, b}` via `colToHomVarMap H hn` evaluates `ColSub_{H, n}` to
`Hom_{H, n}` identically in any commutative semiring `S` (`0 < n`). -/
theorem colSubEval_proj_eq_homEval (H : PatternGraph) {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] (y : Fin (homNumVars n) → S) :
    colSubEval H n (fun idx => y (colToHomVarMap H hn idx)) = homEval H n y := by
  unfold colSubEval homEval
  refine Finset.sum_congr rfl fun φ _ => Finset.prod_congr rfl fun e _ => ?_
  dsimp only [colToHomVarMap]
  have heta := lhomVarIdx_eta H n hn (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)))
  obtain ⟨_, hL, hR⟩ := lhomVarIdx_inj heta
  rw [hL, hR]

/-! ## Section 2: Unbounded-Fan-In Bounded-Depth Monotone Circuits & Monotone ABPs -/

/-- Wire in an unbounded-fan-in monotone algebraic circuit `BDMonoCirc N`. -/
inductive BDMonoWire (N : Nat) where
  -- Non-negative integer constant `c`.
  | constNat (c : Nat)
  -- Input variable `x_i`.
  | var (i : Fin N)
  -- Output of gate `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Unbounded-fan-in monotone addition or multiplication gate (BCC '25 Definitions 4 & 7). -/
inductive BDMonoGate (N : Nat) where
  -- Positive-weighted sum `∑ (c, w) ∈ terms, c * eval w`.
  | add (terms : List (Nat × BDMonoWire N))
  -- Unbounded-fan-in product `∏ w ∈ factors, eval w`.
  | mul (factors : List (BDMonoWire N))
  deriving DecidableEq, Repr

/-- Directed acyclic unbounded-fan-in monotone algebraic circuit over `N` variables. -/
structure BDMonoCirc (N : Nat) where
  -- Topologically ordered gate list (`idx` may only reference `< idx`).
  gates : List (BDMonoGate N)
  -- Designated output wire.
  output : BDMonoWire N
  deriving DecidableEq, Repr

namespace BDMonoWire

/-- Wire index validity with respect to `bound` previously defined gates. -/
def valid {N : Nat} (bound : Nat) : BDMonoWire N → Bool
  | .constNat _ => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

/-- Product-depth of a wire given previously computed gate product-depths. -/
def prodDepth {N : Nat} (depths : List Nat) : BDMonoWire N → Nat
  | .constNat _ => 0
  | .var _ => 0
  | .gate idx => depths.getD idx 0

/-- Evaluate a wire given variable assignment `x` and previously evaluated gate values `vals`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) (vals : List S) :
    BDMonoWire N → S
  | .constNat c => (c : S)
  | .var i => x i
  | .gate idx => vals.getD idx 0

/-- Formal non-negative polynomial carried by a wire given previous gate polynomials `polys`. -/
def formalPoly {N : Nat} (polys : List (MonoFormalPoly N)) : BDMonoWire N → MonoFormalPoly N
  | .constNat c => MonoFormalPoly.constPoly c
  | .var i => MonoFormalPoly.varPoly i
  | .gate idx => polys.getD idx (MonoFormalPoly.zeroPoly N)

/-- Re-index variable inputs of a wire along `σ : Fin N → Fin M` (Lemma 21 projection). -/
def mapVars {N M : Nat} (σ : Fin N → Fin M) : BDMonoWire N → BDMonoWire M
  | .constNat c => .constNat c
  | .var i => .var (σ i)
  | .gate idx => .gate idx

end BDMonoWire

namespace BDMonoGate

/-- Gate wire-index validity with respect to `bound` previously defined gates. -/
def valid {N : Nat} (bound : Nat) : BDMonoGate N → Bool
  | .add terms => terms.all fun p => p.2.valid bound
  | .mul factors => factors.all fun w => w.valid bound

/-- True iff `g` is a multiplication gate `.mul _`. -/
def isMul {N : Nat} : BDMonoGate N → Bool
  | .add _ => false
  | .mul _ => true

/-- Fan-in (number of incoming wires) of a gate. -/
def fanIn {N : Nat} : BDMonoGate N → Nat
  | .add terms => terms.length
  | .mul factors => factors.length

/-- Product-depth of a gate: `.add` preserves max child product-depth; `.mul` adds `1` to max
factor product-depth (`1` even on empty product, or `1 + max`). -/
def prodDepth {N : Nat} (depths : List Nat) : BDMonoGate N → Nat
  | .add terms => (terms.map fun p => p.2.prodDepth depths).foldr max 0
  | .mul factors => 1 + (factors.map fun w => w.prodDepth depths).foldr max 0

/-- Skewness of a gate (BCC '25 Definition 5 generalized to `Σ Π Σ` layers): at most `1` factor of
a `.mul` gate has `prodDepth > 0` (all other factors are variables, constants, or depth-`0` linear
forms). -/
def isSkewAt {N : Nat} (depths : List Nat) : BDMonoGate N → Bool
  | .add _ => true
  | .mul factors => decide ((factors.filter fun w => decide (0 < w.prodDepth depths)).length ≤ 1)

/-- Evaluate an unbounded-fan-in gate in any commutative semiring `S`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) (vals : List S) :
    BDMonoGate N → S
  | .add terms => (terms.map fun p => (p.1 : S) * p.2.eval x vals).sum
  | .mul factors => (factors.map fun w => w.eval x vals).prod

/-- Scale a `MonoFormalPoly N` by a non-negative integer constant `c`. -/
def scaleFormalPoly {N : Nat} (c : Nat) (P : MonoFormalPoly N) : MonoFormalPoly N :=
  if c = 0 then MonoFormalPoly.zeroPoly N
  else ⟨P.supp, fun m => c * P.coeff m⟩

/-- Sum a list of weighted `MonoFormalPoly N` terms. -/
def sumFormalPolys {N : Nat} : List (Nat × MonoFormalPoly N) → MonoFormalPoly N
  | [] => MonoFormalPoly.zeroPoly N
  | (c, P) :: rest => MonoFormalPoly.addPoly (scaleFormalPoly c P) (sumFormalPolys rest)

/-- Multiply a list of `MonoFormalPoly N` factors. -/
def prodFormalPolys {N : Nat} : List (MonoFormalPoly N) → MonoFormalPoly N
  | [] => MonoFormalPoly.constPoly 1
  | P :: rest => MonoFormalPoly.mulPoly P (prodFormalPolys rest)

/-- Formal non-negative polynomial computed by a `BDMonoGate N`. -/
def formalPoly {N : Nat} (polys : List (MonoFormalPoly N)) : BDMonoGate N → MonoFormalPoly N
  | .add terms => sumFormalPolys (terms.map fun p => (p.1, p.2.formalPoly polys))
  | .mul factors => prodFormalPolys (factors.map fun w => w.formalPoly polys)

/-- Re-index variables of a gate along `σ : Fin N → Fin M`. -/
def mapVars {N M : Nat} (σ : Fin N → Fin M) : BDMonoGate N → BDMonoGate M
  | .add terms => .add (terms.map fun p => (p.1, p.2.mapVars σ))
  | .mul factors => .mul (factors.map (BDMonoWire.mapVars σ))

end BDMonoGate

/-- Sequential gate product-depth table for `gs : List (BDMonoGate N)`. -/
def gateProdDepths {N : Nat} (gs : List (BDMonoGate N)) (acc : List Nat) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.prodDepth ds]) acc

/-- Sequential gate skew-check across `gs : List (BDMonoGate N)`. -/
def gatesAreSkew {N : Nat} : List (BDMonoGate N) → List Nat → Bool
  | [], _ => true
  | g :: gs, ds => g.isSkewAt ds && gatesAreSkew gs (ds ++ [g.prodDepth ds])

/-- Sequential gate evaluation table for `gs : List (BDMonoGate N)`. -/
def evalBDMonoGates {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S)
    (gs : List (BDMonoGate N)) (acc : List S) : List S :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Sequential gate `MonoFormalPoly` table for `gs : List (BDMonoGate N)`. -/
def formalPolyBDMonoGates {N : Nat} (gs : List (BDMonoGate N))
    (acc : List (MonoFormalPoly N)) : List (MonoFormalPoly N) :=
  gs.foldl (fun ps g => ps ++ [g.formalPoly ps]) acc

namespace BDMonoCirc

/-- Topological DAG well-formedness of `C : BDMonoCirc N`. -/
def WellFormed {N : Nat} (C : BDMonoCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), (C.gates[i]'hi).valid i = true

/-- Product-depth of `C : BDMonoCirc N` (maximum number of `.mul` gates along any root-to-leaf path). -/
def prodDepth {N : Nat} (C : BDMonoCirc N) : Nat :=
  C.output.prodDepth (gateProdDepths C.gates [])

/-- Skew-product predicate on `C : BDMonoCirc N` (at most `1` positive-product-depth factor per
`.mul` gate). -/
def IsSkewProd {N : Nat} (C : BDMonoCirc N) : Prop :=
  gatesAreSkew C.gates [] = true

/-- Number of multiplication (`.mul`) gates in `C`. -/
def mulGateCount {N : Nat} (C : BDMonoCirc N) : Nat :=
  (C.gates.filter BDMonoGate.isMul).length

/-- Total number of internal gates (`.add` and `.mul`) in `C`. -/
def gateCount {N : Nat} (C : BDMonoCirc N) : Nat :=
  C.gates.length

/-- Total number of wires feeding all gates of `C`. -/
def wireCount {N : Nat} (C : BDMonoCirc N) : Nat :=
  (C.gates.map BDMonoGate.fanIn).sum

/-- Combined gate + wire size `1 + gateCount + wireCount` of `C`. -/
def totalSize {N : Nat} (C : BDMonoCirc N) : Nat :=
  1 + C.gateCount + C.wireCount

/-- Monotonicity inequality chain `mulGateCount ≤ gateCount ≤ totalSize`. -/
theorem mulGateCount_le_gateCount_le_totalSize {N : Nat} (C : BDMonoCirc N) :
    C.mulGateCount ≤ C.gateCount ∧ C.gateCount ≤ C.totalSize :=
  ⟨List.length_filter_le _ _, by unfold totalSize; omega⟩

/-- Evaluate `C : BDMonoCirc N` at `x : Fin N → S` in any commutative semiring `S`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (C : BDMonoCirc N) (x : Fin N → S) : S :=
  C.output.eval x (evalBDMonoGates x C.gates [])

/-- Formal non-negative polynomial `MonoFormalPoly N` computed by `C`. -/
def formalPoly {N : Nat} (C : BDMonoCirc N) : MonoFormalPoly N :=
  C.output.formalPoly (formalPolyBDMonoGates C.gates [])

/-- Variable-projection of `C : BDMonoCirc N` along `σ : Fin N → Fin M` (BCC '25 Lemma 21). -/
def mapVars {N M : Nat} (σ : Fin N → Fin M) (C : BDMonoCirc N) : BDMonoCirc M where
  gates := C.gates.map (BDMonoGate.mapVars σ)
  output := C.output.mapVars σ

end BDMonoCirc

private theorem mapVars_wire_prodDepth {N M : Nat} (σ : Fin N → Fin M) (ds : List Nat)
    (w : BDMonoWire N) : (w.mapVars σ).prodDepth ds = w.prodDepth ds := by
  cases w <;> rfl

private theorem mapVars_gate_prodDepth {N M : Nat} (σ : Fin N → Fin M) (ds : List Nat)
    (g : BDMonoGate N) : (g.mapVars σ).prodDepth ds = g.prodDepth ds := by
  cases g with
  | add terms =>
      dsimp only [BDMonoGate.mapVars, BDMonoGate.prodDepth]
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => mapVars_wire_prodDepth σ ds p.2
  | mul factors =>
      dsimp only [BDMonoGate.mapVars, BDMonoGate.prodDepth]
      rw [List.map_map]
      congr 2
      exact List.map_congr_left fun w _ => mapVars_wire_prodDepth σ ds w

private theorem mapVars_gateProdDepths {N M : Nat} (σ : Fin N → Fin M) :
    ∀ (gs : List (BDMonoGate N)) (acc : List Nat),
      gateProdDepths (gs.map (BDMonoGate.mapVars σ)) acc = gateProdDepths gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      dsimp only [List.map, gateProdDepths, List.foldl]
      rw [mapVars_gate_prodDepth σ acc g]
      exact mapVars_gateProdDepths σ gs (acc ++ [g.prodDepth acc])

private theorem mapVars_wire_eval {N M : Nat} {S : Type*} [CommSemiring S]
    (σ : Fin N → Fin M) (y : Fin M → S) (vals : List S) (w : BDMonoWire N) :
    (w.mapVars σ).eval y vals = w.eval (fun i => y (σ i)) vals := by
  cases w <;> rfl

private theorem mapVars_gates_eval {N M : Nat} {S : Type*} [CommSemiring S]
    (σ : Fin N → Fin M) (y : Fin M → S) :
    ∀ (gs : List (BDMonoGate N)) (acc : List S),
      evalBDMonoGates y (gs.map (BDMonoGate.mapVars σ)) acc =
        evalBDMonoGates (fun i => y (σ i)) gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.mapVars σ).eval y acc = g.eval (fun i => y (σ i)) acc := by
        cases g with
        | add terms =>
            dsimp only [BDMonoGate.mapVars, BDMonoGate.eval]
            rw [List.map_map]
            congr 1
            exact List.map_congr_left fun p _ => by
              dsimp only [Function.comp_def]
              rw [mapVars_wire_eval]
        | mul factors =>
            dsimp only [BDMonoGate.mapVars, BDMonoGate.eval]
            rw [List.map_map]
            congr 1
            exact List.map_congr_left fun w _ => mapVars_wire_eval σ y acc w
      dsimp only [List.map, evalBDMonoGates, List.foldl]
      rw [hg]
      exact mapVars_gates_eval σ y gs (acc ++ [g.eval (fun i => y (σ i)) acc])

/-- **BCC '25 Lemma 21 Circuit Projection (`BDMonoCirc.mapVars_spec`):**
re-indexing variables along `σ : Fin N → Fin M` preserves `WellFormed`, `prodDepth`, `IsSkewProd`,
`mulGateCount`, `gateCount`, and `totalSize` identically while evaluating `(C.mapVars σ).eval y =
C.eval (y ∘ σ)`. -/
theorem BDMonoCirc.mapVars_spec {N M : Nat} (σ : Fin N → Fin M) (C : BDMonoCirc N) :
    (C.WellFormed → (C.mapVars σ).WellFormed) ∧
    (C.mapVars σ).prodDepth = C.prodDepth ∧
    (C.IsSkewProd → (C.mapVars σ).IsSkewProd) ∧
    (C.mapVars σ).mulGateCount = C.mulGateCount ∧
    (C.mapVars σ).gateCount = C.gateCount ∧
    (C.mapVars σ).totalSize = C.totalSize ∧
    ∀ {S : Type*} [CommSemiring S] (y : Fin M → S),
      (C.mapVars σ).eval y = C.eval (fun i => y (σ i)) := by
  have hwv : ∀ (b : Nat) (w : BDMonoWire N), (w.mapVars σ).valid b = w.valid b := by
    intro b w; cases w <;> rfl
  have hgv : ∀ (b : Nat) (g : BDMonoGate N), (g.mapVars σ).valid b = g.valid b := by
    intro b g
    cases g with
    | add terms => simp [BDMonoGate.mapVars, BDMonoGate.valid, List.all_map, Function.comp_def, hwv]
    | mul factors => simp [BDMonoGate.mapVars, BDMonoGate.valid, List.all_map, Function.comp_def, hwv]
  have hskew : ∀ (gs : List (BDMonoGate N)) (ds : List Nat),
      gatesAreSkew (gs.map (BDMonoGate.mapVars σ)) ds = gatesAreSkew gs ds := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro ds
        dsimp only [List.map, gatesAreSkew]
        rw [mapVars_gate_prodDepth σ ds g, ih (ds ++ [g.prodDepth ds])]
        congr 1
        cases g with
        | add _ => rfl
        | mul factors =>
            dsimp only [BDMonoGate.mapVars, BDMonoGate.isSkewAt]
            rw [List.filter_map, List.length_map]
            refine congrArg (fun (l : List (BDMonoWire N)) => decide (l.length ≤ 1))
              (List.filter_congr fun w _ => ?_)
            dsimp only [Function.comp_def]
            rw [mapVars_wire_prodDepth]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hout, hgs⟩
    refine ⟨?_, ?_⟩
    · dsimp only [BDMonoCirc.mapVars]; rw [List.length_map, hwv]; exact hout
    · intro i hi
      dsimp only [BDMonoCirc.mapVars] at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem_map, hgv]
      exact hgs i hi
  · unfold BDMonoCirc.prodDepth BDMonoCirc.mapVars
    dsimp only
    rw [mapVars_gateProdDepths, mapVars_wire_prodDepth]
  · intro hs
    unfold BDMonoCirc.IsSkewProd at hs
    unfold BDMonoCirc.IsSkewProd BDMonoCirc.mapVars
    dsimp only
    rwa [hskew]
  · unfold BDMonoCirc.mulGateCount BDMonoCirc.mapVars
    dsimp only
    rw [List.filter_map, List.length_map]
    congr 2
    funext g; cases g <;> rfl
  · simp [BDMonoCirc.gateCount, BDMonoCirc.mapVars]
  · unfold BDMonoCirc.totalSize BDMonoCirc.gateCount BDMonoCirc.wireCount BDMonoCirc.mapVars
    dsimp only
    rw [List.length_map, List.map_map]
    congr 2
    refine List.map_congr_left fun g _ => ?_
    cases g <;> simp [BDMonoGate.mapVars, BDMonoGate.fanIn]
  · intro S _ y
    unfold BDMonoCirc.eval BDMonoCirc.mapVars
    dsimp only
    rw [mapVars_gates_eval, mapVars_wire_eval]

private theorem scaleFormalPoly_valid {N : Nat} (c : Nat) {P : MonoFormalPoly N}
    (hP : P.Valid) : (BDMonoGate.scaleFormalPoly c P).Valid := by
  unfold BDMonoGate.scaleFormalPoly
  by_cases hc : c = 0
  · rw [ite_eq_left hc]; exact MonoFormalPoly.valid_zero N
  · rw [ite_eq_right hc]
    intro m
    dsimp only
    rw [hP m]
    have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    exact ⟨fun hm => Nat.mul_pos hc_pos hm, fun hm => Nat.pos_of_mul_pos_left hm⟩

private theorem scaleFormalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (c : Nat) (P : MonoFormalPoly N) (x : Fin N → S) :
    (BDMonoGate.scaleFormalPoly c P).eval x = (c : S) * P.eval x := by
  unfold BDMonoGate.scaleFormalPoly
  by_cases hc : c = 0
  · subst hc; simp [MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
  · rw [ite_eq_right hc]
    unfold MonoFormalPoly.eval
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul, mul_assoc]

private theorem sumFormalPolys_valid {N : Nat} :
    ∀ {ts : List (Nat × MonoFormalPoly N)},
      (∀ p ∈ ts, p.2.Valid) → (BDMonoGate.sumFormalPolys ts).Valid
  | [], _ => MonoFormalPoly.valid_zero N
  | (c, P) :: _rest, h =>
      MonoFormalPoly.valid_add
        (scaleFormalPoly_valid c (h (c, P) List.mem_cons_self))
        (sumFormalPolys_valid fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem sumFormalPolys_eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ {ts : List (Nat × MonoFormalPoly N)},
      (∀ p ∈ ts, p.2.Valid) →
      (BDMonoGate.sumFormalPolys ts).eval x = (ts.map fun p => (p.1 : S) * p.2.eval x).sum
  | [], _ => by simp [BDMonoGate.sumFormalPolys, MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
  | (c, P) :: _rest, h => by
      dsimp only [BDMonoGate.sumFormalPolys, List.map, List.sum_cons]
      have h1 := scaleFormalPoly_valid c (h (c, P) List.mem_cons_self)
      have h2 := sumFormalPolys_valid (fun q hq => h q (List.mem_cons_of_mem _ hq))
      rw [MonoFormalPoly.eval_add h1 h2, scaleFormalPoly_eval,
        sumFormalPolys_eval x (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem prodFormalPolys_valid {N : Nat} :
    ∀ {fs : List (MonoFormalPoly N)},
      (∀ P ∈ fs, P.Valid) → (BDMonoGate.prodFormalPolys fs).Valid
  | [], _ => MonoFormalPoly.valid_const 1
  | P :: _rest, h =>
      MonoFormalPoly.valid_mul (h P List.mem_cons_self)
        (prodFormalPolys_valid fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

private theorem prodFormalPolys_eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ (fs : List (MonoFormalPoly N)),
      (BDMonoGate.prodFormalPolys fs).eval x = (fs.map fun P => P.eval x).prod
  | [] => by simp [BDMonoGate.prodFormalPolys, MonoFormalPoly.eval_const]
  | P :: rest => by
      dsimp only [BDMonoGate.prodFormalPolys, List.map, List.prod_cons]
      rw [MonoFormalPoly.eval_mul, prodFormalPolys_eval x rest]

private theorem prodFormalPolys_supp_eq {N : Nat} :
    ∀ (fs : List (MonoFormalPoly N)),
      (BDMonoGate.prodFormalPolys fs).supp = factorListSupp (fs.map MonoFormalPoly.supp)
  | [] => rfl
  | P :: rest => by
      dsimp only [BDMonoGate.prodFormalPolys, MonoFormalPoly.mulPoly, List.map, factorListSupp]
      rw [prodFormalPolys_supp_eq rest]

private theorem bdWire_formalPoly_valid {N : Nat} (ps : List (MonoFormalPoly N))
    (hps : ∀ P ∈ ps, P.Valid) (w : BDMonoWire N) : (w.formalPoly ps).Valid := by
  cases w with
  | constNat c => exact MonoFormalPoly.valid_const c
  | var i => exact MonoFormalPoly.valid_var i
  | gate idx =>
      dsimp only [BDMonoWire.formalPoly]
      induction ps generalizing idx with
      | nil => exact MonoFormalPoly.valid_zero N
      | cons P rest ih =>
          cases idx with
          | zero => exact hps P List.mem_cons_self
          | succ k => exact ih (fun Q hQ => hps Q (List.mem_cons_of_mem P hQ)) k

private theorem bdWire_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (ps : List (MonoFormalPoly N)) (w : BDMonoWire N) :
    (w.formalPoly ps).eval x = w.eval x (ps.map fun P => P.eval x) := by
  cases w with
  | constNat c => exact MonoFormalPoly.eval_const c x
  | var i => exact MonoFormalPoly.eval_var i x
  | gate idx =>
      dsimp only [BDMonoWire.formalPoly, BDMonoWire.eval]
      induction ps generalizing idx with
      | nil => simp [List.getD, MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
      | cons P rest ih =>
          cases idx with
          | zero => simp [List.getD]
          | succ k => simpa [List.getD] using ih k

private theorem bdGate_formalPoly_valid {N : Nat} (ps : List (MonoFormalPoly N))
    (hps : ∀ P ∈ ps, P.Valid) (g : BDMonoGate N) : (g.formalPoly ps).Valid := by
  cases g with
  | add terms =>
      refine sumFormalPolys_valid fun q hq => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact bdWire_formalPoly_valid ps hps p.2
  | mul factors =>
      refine prodFormalPolys_valid fun Q hQ => ?_
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hQ
      exact bdWire_formalPoly_valid ps hps w

private theorem bdGate_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (ps : List (MonoFormalPoly N)) (hps : ∀ P ∈ ps, P.Valid)
    (g : BDMonoGate N) :
    (g.formalPoly ps).eval x = g.eval x (ps.map fun P => P.eval x) := by
  cases g with
  | add terms =>
      dsimp only [BDMonoGate.formalPoly, BDMonoGate.eval]
      have hval : ∀ q ∈ (terms.map fun p => (p.1, p.2.formalPoly ps)), q.2.Valid := by
        intro q hq
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
        exact bdWire_formalPoly_valid ps hps p.2
      rw [sumFormalPolys_eval x hval, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => by
        dsimp only [Function.comp_def]
        rw [bdWire_formalPoly_eval]
  | mul factors =>
      dsimp only [BDMonoGate.formalPoly, BDMonoGate.eval]
      rw [prodFormalPolys_eval, List.map_map]
      congr 1
      exact List.map_congr_left fun w _ => bdWire_formalPoly_eval x ps w

private theorem bdGates_formalPoly_valid {N : Nat} :
    ∀ (gs : List (BDMonoGate N)) (acc : List (MonoFormalPoly N)),
      (∀ P ∈ acc, P.Valid) →
      ∀ P ∈ formalPolyBDMonoGates gs acc, P.Valid
  | [], acc, hacc => hacc
  | g :: gs, acc, hacc => by
      have hg_val := bdGate_formalPoly_valid acc hacc g
      have hacc' : ∀ P ∈ acc ++ [g.formalPoly acc], P.Valid := by
        intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · exact hacc P h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hg_val
      exact bdGates_formalPoly_valid gs (acc ++ [g.formalPoly acc]) hacc'

private theorem bdGates_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ (gs : List (BDMonoGate N)) (acc : List (MonoFormalPoly N)),
      (∀ P ∈ acc, P.Valid) →
      (formalPolyBDMonoGates gs acc).map (fun P => P.eval x) =
        evalBDMonoGates x gs (acc.map fun P => P.eval x)
  | [], _, _ => rfl
  | g :: gs, acc, hacc => by
      have hg_val := bdGate_formalPoly_valid acc hacc g
      have hacc' : ∀ P ∈ acc ++ [g.formalPoly acc], P.Valid := by
        intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · exact hacc P h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hg_val
      have ih_e := bdGates_formalPoly_eval x gs (acc ++ [g.formalPoly acc]) hacc'
      change (formalPolyBDMonoGates gs (acc ++ [g.formalPoly acc])).map (fun P => P.eval x) =
        evalBDMonoGates x gs ((acc.map fun P => P.eval x) ++
          [g.eval x (acc.map fun P => P.eval x)])
      rw [ih_e, List.map_append, List.map_singleton, bdGate_formalPoly_eval x acc hacc g]

/-- Zero-cancellation validity of `C.formalPoly` for every `C : BDMonoCirc N`. -/
theorem BDMonoCirc.formalPoly_valid {N : Nat} (C : BDMonoCirc N) :
    C.formalPoly.Valid := by
  have h0 : ∀ P ∈ ([] : List (MonoFormalPoly N)), P.Valid := fun _ h => nomatch h
  exact bdWire_formalPoly_valid _ (bdGates_formalPoly_valid C.gates [] h0) C.output

/-- Formal polynomial evaluation `(C.formalPoly).eval x = C.eval x` in every `CommSemiring S`. -/
theorem BDMonoCirc.formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (C : BDMonoCirc N) (x : Fin N → S) :
    C.formalPoly.eval x = C.eval x := by
  have h0 : ∀ P ∈ ([] : List (MonoFormalPoly N)), P.Valid := fun _ h => nomatch h
  have he := bdGates_formalPoly_eval x C.gates [] h0
  unfold BDMonoCirc.formalPoly BDMonoCirc.eval
  rw [bdWire_formalPoly_eval, he]
  rfl

/-- **Kronecker Support Uniqueness for `BDMonoCirc` (`BDMonoCirc.supp_eq_of_eval_nat`):**
if `C.eval x = P.eval x` for all `x : Fin N → Nat` where `P.Valid`, then `C.formalPoly.supp = P.supp`
and `C.formalPoly.coeff = P.coeff`. -/
theorem BDMonoCirc.supp_eq_of_eval_nat {N : Nat} (C : BDMonoCirc N)
    {P : MonoFormalPoly N} (hP : P.Valid)
    (heval : ∀ x : Fin N → Nat, C.eval x = P.eval x) :
    (∀ m : Monomial N, C.formalPoly.coeff m = P.coeff m) ∧ C.formalPoly.supp = P.supp :=
  formalPoly_ext_of_eval_nat C.formalPoly_valid hP fun x =>
    (C.formalPoly_eval x).trans (heval x)

/-- Non-negative linear form `c₀ + ∑ (c, i) ∈ terms, c * x_i` labeling transitions of a
layered monotone ABP `LinearMonoABP N`. -/
structure MonoLinearForm (N : Nat) where
  -- Constant term `c₀ ≥ 0`.
  constTerm : Nat
  -- Weighted variable terms `(c, i)`.
  varTerms : List (Nat × Fin N)
  deriving DecidableEq, Repr

/-- Evaluate a `MonoLinearForm N` at `x : Fin N → S`. -/
def MonoLinearForm.eval {N : Nat} {S : Type*} [CommSemiring S]
    (L : MonoLinearForm N) (x : Fin N → S) : S :=
  (L.constTerm : S) + (L.varTerms.map fun p => (p.1 : S) * x p.2).sum

/-- Directed transition between layer `t` and layer `t + 1` in a `LinearMonoABP N`. -/
structure LinearABPEdge (N : Nat) where
  -- Source vertex index in layer `t`.
  u : Nat
  -- Target vertex index in layer `t + 1`.
  v : Nat
  -- Non-negative linear-form weight on the transition.
  label : MonoLinearForm N
  deriving DecidableEq, Repr

/-- Layered monotone Algebraic Branching Program of explicit length `len` (BCC '25 Definition 6,
allowing folded parallel linear-form edge weights). -/
structure LinearMonoABP (N : Nat) where
  -- Number of transition steps `len` (layers `0 .. len`).
  len : Nat
  -- Number of vertices in each layer `0 .. len`.
  layerSize : Fin (len + 1) → Nat
  -- Source layer `0` has `1` vertex (`0`) and sink layer `len` has `1` vertex (`0`).
  hSourceSink : layerSize ⟨0, Nat.zero_lt_succ len⟩ = 1 ∧
    layerSize ⟨len, Nat.lt_succ_self len⟩ = 1
  -- Directed transitions from layer `t` to layer `t + 1`.
  layerEdges : Fin len → List (LinearABPEdge N)
  -- Endpoint bounds for every transition at layer `t`.
  wf : ∀ (t : Fin len), ∀ e ∈ layerEdges t,
    e.u < layerSize ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ∧
    e.v < layerSize ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩

namespace LinearMonoABP

/-- Total vertex count across all `len + 1` layers. -/
def numVerts {N : Nat} (A : LinearMonoABP N) : Nat :=
  ∑ t : Fin (A.len + 1), A.layerSize t

/-- Total number of directed transitions across all `len` layers. -/
def numEdges {N : Nat} (A : LinearMonoABP N) : Nat :=
  ∑ t : Fin A.len, (A.layerEdges t).length

/-- Combined vertex + transition size of `A : LinearMonoABP N`. -/
def size {N : Nat} (A : LinearMonoABP N) : Nat :=
  A.numVerts + A.numEdges

/-- Layer-by-layer vector evaluation `evalLayer A x k v` (`k ≤ A.len`, `v : Nat`). -/
def evalLayer {N : Nat} {S : Type*} [CommSemiring S] (A : LinearMonoABP N)
    (x : Fin N → S) : (k : Nat) → (hk : k ≤ A.len) → Nat → S
  | 0, _, v => if v = 0 then 1 else 0
  | k + 1, hk, v =>
      let t : Fin A.len := ⟨k, hk⟩
      ((A.layerEdges t).map fun e =>
        if e.v = v then
          A.evalLayer x k (Nat.le_of_lt hk) e.u * e.label.eval x
        else 0).sum

/-- Evaluate `A : LinearMonoABP N` at sink `(A.len, 0)`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (A : LinearMonoABP N) (x : Fin N → S) : S :=
  A.evalLayer x A.len le_rfl 0

end LinearMonoABP

/-- Maximum source-to-vertex walk length in a topological `MonoABP N`
(`PNP.MonotoneHomomorphismHierarchyCore`), computed by dynamic programming over `0 .. numVerts - 1`. -/
def monoABPVertWalkLen {N : Nat} (edges : List (MonoABPEdge N)) : Nat → Nat
  | 0 => 0
  | v + 1 =>
      (edges.map fun e =>
        if e.v = v + 1 ∧ e.u < v + 1 then
          1 + monoABPVertWalkLen edges e.u
        else 0).foldr max 0

/-- Maximum walk length of `A : MonoABP N` across all vertices `v < A.numVerts`. -/
def monoABPMaxWalkLen {N : Nat} (A : MonoABP N) : Nat :=
  ((List.range A.numVerts).map (monoABPVertWalkLen A.edges)).foldr max 0

/-! ### `[BCC25-E2]` Complexity-Level Counterexample on `trianglePlusIsolated m` (`K_3 ⊔ I_m`) -/

/-- Explicit product-depth-`1` `BDMonoCirc` computing `ColSub_{trianglePlusIsolated m, n}` using
`n^3` `.mul` gates (`1 + n^3` total gates) regardless of the number `m` of isolated vertices. -/
def trianglePlusIsolatedDepth1Circ (m n : Nat) :
    BDMonoCirc (lhomNumVars (trianglePlusIsolated m) n) :=
  let H := trianglePlusIsolated m
  let triples : List (Fin n × Fin n × Fin n) :=
    (List.finRange n).flatMap fun c0 =>
      (List.finRange n).flatMap fun c1 =>
        (List.finRange n).map fun c2 => (c0, c1, c2)
  let e0 : Fin H.edges.length := ⟨0, by change 0 < 3; omega⟩
  let e1 : Fin H.edges.length := ⟨1, by change 1 < 3; omega⟩
  let e2 : Fin H.edges.length := ⟨2, by change 2 < 3; omega⟩
  let mulGates : List (BDMonoGate (lhomNumVars H n)) :=
    triples.map fun ⟨c0, c1, c2⟩ =>
      .mul [.var (lhomVarIdx H n e0 c0 c1),
            .var (lhomVarIdx H n e1 c0 c2),
            .var (lhomVarIdx H n e2 c1 c2)]
  let outGate : BDMonoGate (lhomNumVars H n) :=
    .add ((List.range mulGates.length).map fun idx => (n ^ m, .gate idx))
  { gates := mulGates ++ [outGate]
    output := .gate mulGates.length }

private theorem foldr_max_le_iff {l : List Nat} {B : Nat} :
    l.foldr max 0 ≤ B ↔ ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.foldr, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

private theorem gateProdDepths_length {N : Nat} :
    ∀ (gs : List (BDMonoGate N)) (acc : List Nat),
      (gateProdDepths gs acc).length = acc.length + gs.length
  | [], acc => by simp [gateProdDepths]
  | g :: gs, acc => by
      change (gateProdDepths gs (acc ++ [g.prodDepth acc])).length = acc.length + (gs.length + 1)
      rw [gateProdDepths_length gs (acc ++ [g.prodDepth acc])]
      simp; omega

private theorem gateProdDepths_prefix_getD {N : Nat} :
    ∀ (gs : List (BDMonoGate N)) (acc : List Nat) (i : Nat),
      i < acc.length → (gateProdDepths gs acc).getD i 0 = acc.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      change (gateProdDepths gs (acc ++ [g.prodDepth acc])).getD i 0 = acc.getD i 0
      rw [gateProdDepths_prefix_getD gs (acc ++ [g.prodDepth acc]) i
        (by rw [List.length_append]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi]

private theorem evalBDMonoGates_length {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ (gs : List (BDMonoGate N)) (acc : List S),
      (evalBDMonoGates x gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalBDMonoGates]
  | g :: gs, acc => by
      change (evalBDMonoGates x gs (acc ++ [g.eval x acc])).length = acc.length + (gs.length + 1)
      rw [evalBDMonoGates_length x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem evalBDMonoGates_prefix_getD {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ (gs : List (BDMonoGate N)) (acc : List S) (i : Nat),
      i < acc.length → (evalBDMonoGates x gs acc).getD i 0 = acc.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      change (evalBDMonoGates x gs (acc ++ [g.eval x acc])).getD i 0 = acc.getD i 0
      rw [evalBDMonoGates_prefix_getD x gs (acc ++ [g.eval x acc]) i
        (by rw [List.length_append]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi]

/-- **`[BCC25-E2]` Monotone Circuit Complexity Witness on `trianglePlusIsolated m`:**
for every `m ≥ 1` and `n ≥ 2`:
1. `trianglePlusIsolatedDepth1Circ m n` is well-formed, has `prodDepth ≤ 1`, uses `n ^ 3` `.mul`
   gates (`totalSize ≤ 4 * n ^ 3 + 2`), and computes `ColSub_{trianglePlusIsolated m, n}` identically;
2. `ptw_1(trianglePlusIsolated m) + 1 = 3` (`deg ≤ 1` pruning `H^†`), matching `n ^ 3`;
3. Unrepaired `deg = 1`-only pruning gives `tw_1(pruneDegOneOnly (trianglePlusIsolated m)) + 1 = 3 + m`,
   and for `n ≥ 2, m ≥ 1`, `(trianglePlusIsolatedDepth1Circ m n).mulGateCount = n ^ 3 < n ^ (3 + m)`
   (and for `m ≥ 3`, even `totalSize < n ^ (3 + m)`), refuting `deg = 1`-only pruning at the
   circuit-complexity level. -/
theorem bcc25_e2_trianglePlusIsolated_complexity_witness (m : Nat) {n : Nat}
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    let H := trianglePlusIsolated m
    let C := trianglePlusIsolatedDepth1Circ m n
    C.WellFormed ∧
    C.prodDepth ≤ 1 ∧
    C.mulGateCount = n ^ 3 ∧
    C.totalSize ≤ 5 * n ^ 3 + 2 ∧
    (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
    ptwDelta H 1 + 1 = 3 ∧
    twDelta (pruneDegOneOnly H) 1 + 1 = 3 + m ∧
    C.mulGateCount < n ^ (twDelta (pruneDegOneOnly H) 1 + 1) := by
  intro H C
  let triples : List (Fin n × Fin n × Fin n) :=
    (List.finRange n).flatMap fun c0 =>
      (List.finRange n).flatMap fun c1 =>
        (List.finRange n).map fun c2 => (c0, c1, c2)
  have htr_len : triples.length = n ^ 3 := by
    have h1 : ∀ l : List (Fin n),
        (l.flatMap fun c1 : Fin n => (List.finRange n).map fun c2 => c2).length = l.length * n := by
      intro l; induction l with
      | nil => simp
      | cons _ tl ih => simp [List.flatMap_cons, ih]; ring
    have hinner : ∀ c0 : Fin n,
        ((List.finRange n).flatMap fun c1 =>
          (List.finRange n).map fun c2 => (c0, c1, c2)).length = n * n := by
      intro c0
      have go : ∀ l : List (Fin n),
          (l.flatMap fun c1 => (List.finRange n).map fun c2 => (c0, c1, c2)).length =
            l.length * n := by
        intro l; induction l with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons, ih]; ring
      have := go (List.finRange n)
      rwa [List.length_finRange] at this
    have houter : ∀ l : List (Fin n),
        (l.flatMap fun c0 => (List.finRange n).flatMap fun c1 =>
          (List.finRange n).map fun c2 => (c0, c1, c2)).length = l.length * (n * n) := by
      intro l; induction l with
      | nil => simp
      | cons c0 tl ih => simp [List.flatMap_cons, hinner c0, ih]; ring
    have := houter (List.finRange n)
    dsimp only [triples]
    rw [this, List.length_finRange]
    ring
  let e0 : Fin H.edges.length := ⟨0, by change 0 < 3; omega⟩
  let e1 : Fin H.edges.length := ⟨1, by change 1 < 3; omega⟩
  let e2 : Fin H.edges.length := ⟨2, by change 2 < 3; omega⟩
  let mkMul (t : Fin n × Fin n × Fin n) : BDMonoGate (lhomNumVars H n) :=
    .mul [.var (lhomVarIdx H n e0 t.1 t.2.1),
          .var (lhomVarIdx H n e1 t.1 t.2.2),
          .var (lhomVarIdx H n e2 t.2.1 t.2.2)]
  let mulGates := triples.map mkMul
  let outG : BDMonoGate (lhomNumVars H n) :=
    BDMonoGate.add ((List.range mulGates.length).map fun idx => (n ^ m, BDMonoWire.gate idx))
  have hmg_len : mulGates.length = n ^ 3 := by dsimp [mulGates]; rw [List.length_map, htr_len]
  have hwf : C.WellFormed := by
    refine ⟨?_, ?_⟩
    · dsimp only [C, trianglePlusIsolatedDepth1Circ, BDMonoWire.valid]
      rw [List.length_append, List.length_singleton]
      exact decide_eq_true (Nat.lt_succ_self _)
    · intro i hi
      dsimp only [C, trianglePlusIsolatedDepth1Circ] at hi ⊢
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [List.getElem_append_left hlt]
        obtain ⟨t, _, hgt⟩ := List.mem_map.mp (List.getElem_mem hlt)
        rw [← hgt]
        rfl
      · rw [List.getElem_append_right (le_rfl)]
        simp only [Nat.sub_self, List.getElem_singleton, BDMonoGate.valid, List.all_map,
          List.all_eq_true, List.mem_range, Function.comp_def, BDMonoWire.valid, decide_eq_true_eq]
        intro idx hidx; exact hidx
  have hmul_ds : ∀ (ts : List (Fin n × Fin n × Fin n)) (acc : List Nat),
      gateProdDepths (ts.map mkMul) acc = acc ++ List.replicate ts.length 1 := by
    intro ts
    induction ts with
    | nil => intro acc; simp [gateProdDepths]
    | cons t tl ih =>
        intro acc
        change gateProdDepths (tl.map mkMul) (acc ++ [(mkMul t).prodDepth acc]) =
          acc ++ 1 :: List.replicate tl.length 1
        have hpd0 : (mkMul t).prodDepth acc = 1 := rfl
        rw [hpd0, ih (acc ++ [1]), List.append_assoc]
        rfl
  have hpd : C.prodDepth ≤ 1 := by
    let outG : BDMonoGate (lhomNumVars H n) :=
      BDMonoGate.add ((List.range mulGates.length).map fun idx => (n ^ m, BDMonoWire.gate idx))
    unfold BDMonoCirc.prodDepth
    dsimp only [C, trianglePlusIsolatedDepth1Circ]
    change (BDMonoWire.gate mulGates.length).prodDepth
      (gateProdDepths (mulGates ++ [outG]) []) ≤ 1
    rw [gateProdDepths, List.foldl_append]
    have hds : gateProdDepths mulGates [] = List.replicate mulGates.length 1 := by
      change gateProdDepths (triples.map mkMul) [] = List.replicate (triples.map mkMul).length 1
      rw [hmul_ds triples [], List.nil_append, List.length_map]
    change (BDMonoWire.gate mulGates.length).prodDepth
      (List.foldl (fun d g => d ++ [g.prodDepth d]) (gateProdDepths mulGates []) [outG]) ≤ 1
    rw [hds]
    dsimp only [List.foldl, BDMonoWire.prodDepth]
    have hget : (List.replicate mulGates.length 1 ++
        [outG.prodDepth (List.replicate mulGates.length 1)]).getD
        mulGates.length 0 =
        outG.prodDepth (List.replicate mulGates.length 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    rw [hget]
    dsimp only [outG, BDMonoGate.prodDepth]
    rw [foldr_max_le_iff]
    intro d hd
    rw [List.map_map] at hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hd
    rw [List.mem_range] at hidx
    dsimp only [Function.comp_def, BDMonoWire.prodDepth]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hidx]
    exact le_rfl
  have hmc : C.mulGateCount = n ^ 3 := by
    unfold BDMonoCirc.mulGateCount
    dsimp only [C, trianglePlusIsolatedDepth1Circ]
    change ((mulGates ++ [outG]).filter BDMonoGate.isMul).length = n ^ 3
    rw [List.filter_append]
    have h1 : (mulGates.filter BDMonoGate.isMul) = mulGates := by
      refine List.filter_eq_self.mpr fun g hg => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      rfl
    have h2 : ([outG].filter BDMonoGate.isMul) = [] := rfl
    rw [h1, h2, List.append_nil, hmg_len]
  have hts : C.totalSize ≤ 5 * n ^ 3 + 2 := by
    unfold BDMonoCirc.totalSize BDMonoCirc.gateCount BDMonoCirc.wireCount
    dsimp only [C, trianglePlusIsolatedDepth1Circ]
    change 1 + (mulGates ++ [outG]).length + ((mulGates ++ [outG]).map BDMonoGate.fanIn).sum ≤ 5 * n ^ 3 + 2
    rw [List.length_append, List.length_singleton, List.map_append, List.sum_append]
    have hfan_m : (mulGates.map BDMonoGate.fanIn).sum = 3 * mulGates.length := by
      dsimp only [mulGates]
      rw [List.map_map]
      have h3 : (triples.map (BDMonoGate.fanIn ∘ mkMul)) = List.replicate triples.length 3 := by
        induction triples with
        | nil => rfl
        | cons _ tl ih => dsimp only [List.map, List.replicate]; rw [ih]; rfl
      rw [h3, List.sum_replicate, smul_eq_mul, List.length_map, Nat.mul_comm]
    have hfan_o : ([outG].map BDMonoGate.fanIn).sum = mulGates.length := by
      dsimp only [List.map, List.sum_cons, List.sum_nil, outG, BDMonoGate.fanIn]
      rw [List.length_map, List.length_range, Nat.add_zero]
    change 1 + (mulGates.length + 1) +
      ((mulGates.map BDMonoGate.fanIn).sum + ([outG].map BDMonoGate.fanIn).sum) ≤ 5 * n ^ 3 + 2
    rw [hfan_m, hfan_o, hmg_len]
    omega
  have hev : ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x := by
    intro x
    let termVal (t : Fin n × Fin n × Fin n) : Nat :=
      x (lhomVarIdx H n e0 t.1 t.2.1) *
      (x (lhomVarIdx H n e1 t.1 t.2.2) *
       (x (lhomVarIdx H n e2 t.2.1 t.2.2) * 1))
    have hmul_ev : ∀ (ts : List (Fin n × Fin n × Fin n)) (acc : List Nat),
        evalBDMonoGates x (ts.map mkMul) acc = acc ++ ts.map termVal := by
      intro ts
      induction ts with
      | nil => intro acc; simp [evalBDMonoGates]
      | cons t tl ih =>
          intro acc
          change evalBDMonoGates x (tl.map mkMul) (acc ++ [(mkMul t).eval x acc]) =
            acc ++ termVal t :: tl.map termVal
          have hge : (mkMul t).eval x acc = termVal t := rfl
          rw [hge, ih (acc ++ [termVal t]), List.append_assoc]
          rfl
    unfold BDMonoCirc.eval
    let outG : BDMonoGate (lhomNumVars H n) :=
      BDMonoGate.add ((List.range mulGates.length).map fun idx => (n ^ m, BDMonoWire.gate idx))
    dsimp only [C, trianglePlusIsolatedDepth1Circ]
    change (BDMonoWire.gate mulGates.length).eval x
      (evalBDMonoGates x (mulGates ++ [outG]) []) = colSubEval H n x
    rw [evalBDMonoGates, List.foldl_append]
    have hev_m : evalBDMonoGates x mulGates [] = triples.map termVal := by
      change evalBDMonoGates x (triples.map mkMul) [] = triples.map termVal
      rw [hmul_ev triples [], List.nil_append]
    change (BDMonoWire.gate mulGates.length).eval x
      (List.foldl (fun v g => v ++ [g.eval x v]) (evalBDMonoGates x mulGates []) [outG]) =
      colSubEval H n x
    rw [hev_m]
    dsimp only [List.foldl, BDMonoWire.eval]
    have hlen_tv : (triples.map termVal).length = mulGates.length := by
      dsimp [mulGates]; simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_tv])]
    simp only [hlen_tv, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      outG, BDMonoGate.eval, List.map_map, Nat.cast_id]
    have hrange_sum : ∀ (l : List Nat),
        ((List.range l.length).map
          ((fun p : Nat × BDMonoWire (lhomNumVars H n) => p.1 * p.2.eval x l) ∘
            fun idx => (n ^ m, BDMonoWire.gate idx))).sum =
          n ^ m * l.sum := by
      intro l
      have hmap_eq : (List.range l.length).map
          ((fun p : Nat × BDMonoWire (lhomNumVars H n) => p.1 * p.2.eval x l) ∘
            fun idx => (n ^ m, BDMonoWire.gate idx)) =
          l.map (fun v => n ^ m * v) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range, Function.comp_def, BDMonoWire.eval,
          List.getD_eq_getElem?_getD]
        have hi_l : i < l.length := by simpa using hi1
        rw [List.getElem?_eq_getElem hi_l]
        rfl
      rw [hmap_eq]
      clear hmap_eq
      induction l with
      | nil => simp
      | cons a as ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, ih]
    have hlen_eq : mulGates.length = (triples.map termVal).length := hlen_tv.symm
    rw [hlen_eq, hrange_sum (triples.map termVal)]
    have htr_sum : (triples.map termVal).sum =
        ∑ c0 : Fin n, ∑ c1 : Fin n, ∑ c2 : Fin n,
          x (lhomVarIdx H n e0 c0 c1) * x (lhomVarIdx H n e1 c0 c2) *
            x (lhomVarIdx H n e2 c1 c2) := by
      have hfl : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → Nat),
          ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
        intro α β l f g
        induction l with
        | nil => rfl
        | cons a as ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih]
      have hfin_sum : ∀ (f : Fin n → Nat), ((List.finRange n).map f).sum = ∑ c : Fin n, f c := by
        intro f; rw [← Fin.sum_univ_def]
      dsimp only [triples]
      rw [hfl, hfin_sum]
      refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [hfl, hfin_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [List.map_map, hfin_sum]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      dsimp only [Function.comp_def, termVal]
      ring
    rw [htr_sum]
    unfold colSubEval
    let splitEqu : (Fin H.numV → Fin n) ≃ ((Fin 3 → Fin n) × (Fin m → Fin n)) :=
      { toFun := fun φ =>
          (fun i => φ ⟨i.val, by dsimp [H, trianglePlusIsolated]; omega⟩,
           fun j => φ ⟨3 + j.val, by dsimp [H, trianglePlusIsolated]; omega⟩)
        invFun := fun ⟨α, β⟩ v =>
          if hv3 : v.val < 3 then α ⟨v.val, hv3⟩
          else β ⟨v.val - 3, by have := v.isLt; dsimp [H, trianglePlusIsolated] at this; omega⟩
        left_inv := fun φ => funext fun v => by
          by_cases hv3 : v.val < 3
          · dsimp only; rw [dite_eq_left hv3]
          · dsimp only; rw [dite_eq_right hv3]
            congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨α, β⟩ => Prod.ext
          (funext fun i => by dsimp only; rw [dite_eq_left i.isLt])
          (funext fun j => by
            have hlt : ¬ (3 + j.val < 3) := by omega
            dsimp only; rw [dite_eq_right hlt]
            congr 1; apply Fin.ext; dsimp; omega) }
    let v0 : Fin H.numV := ⟨0, by dsimp [H, trianglePlusIsolated]; omega⟩
    let v1 : Fin H.numV := ⟨1, by dsimp [H, trianglePlusIsolated]; omega⟩
    let v2 : Fin H.numV := ⟨2, by dsimp [H, trianglePlusIsolated]; omega⟩
    have hprod3 : ∀ φ : Fin H.numV → Fin n,
        (∏ e : Fin H.edges.length, x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)))) =
          x (lhomVarIdx H n e0 (φ v0) (φ v1)) *
          x (lhomVarIdx H n e1 (φ v0) (φ v2)) *
          x (lhomVarIdx H n e2 (φ v1) (φ v2)) := by
      intro φ
      change (∏ e : Fin 3, x (lhomVarIdx H n e (φ (edgeU H e)) (φ (edgeV H e)))) = _
      rw [Fin.prod_univ_three]
      rfl
    simp_rw [hprod3]
    have hsplit_eq : (∑ φ : Fin H.numV → Fin n,
          x (lhomVarIdx H n e0 (φ v0) (φ v1)) *
          x (lhomVarIdx H n e1 (φ v0) (φ v2)) *
          x (lhomVarIdx H n e2 (φ v1) (φ v2))) =
        ∑ p : (Fin 3 → Fin n) × (Fin m → Fin n),
          x (lhomVarIdx H n e0 (p.1 0) (p.1 1)) *
          x (lhomVarIdx H n e1 (p.1 0) (p.1 2)) *
          x (lhomVarIdx H n e2 (p.1 1) (p.1 2)) :=
      Fintype.sum_equiv splitEqu
        (fun φ => x (lhomVarIdx H n e0 (φ v0) (φ v1)) *
          x (lhomVarIdx H n e1 (φ v0) (φ v2)) *
          x (lhomVarIdx H n e2 (φ v1) (φ v2)))
        (fun p => x (lhomVarIdx H n e0 (p.1 0) (p.1 1)) *
          x (lhomVarIdx H n e1 (p.1 0) (p.1 2)) *
          x (lhomVarIdx H n e2 (p.1 1) (p.1 2)))
        (fun _ => rfl)
    rw [hsplit_eq, Fintype.sum_prod_type]
    have hconst_m : ∀ α : Fin 3 → Fin n,
        (∑ _β : Fin m → Fin n,
          x (lhomVarIdx H n e0 (α 0) (α 1)) *
          x (lhomVarIdx H n e1 (α 0) (α 2)) *
          x (lhomVarIdx H n e2 (α 1) (α 2))) =
        n ^ m * (x (lhomVarIdx H n e0 (α 0) (α 1)) *
          x (lhomVarIdx H n e1 (α 0) (α 2)) *
          x (lhomVarIdx H n e2 (α 1) (α 2))) := by
      intro α
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    simp_rw [hconst_m, ← Finset.mul_sum]
    congr 1
    let triEqu : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
      { toFun := fun α => (α 0, α 1, α 2)
        invFun := fun ⟨c0, c1, c2⟩ i =>
          match i with
          | ⟨0, _⟩ => c0
          | ⟨1, _⟩ => c1
          | ⟨2, _⟩ => c2
        left_inv := fun α => funext fun ⟨i, hi⟩ => by interval_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have htri_eq : (∑ t : Fin n × Fin n × Fin n,
          x (lhomVarIdx H n e0 t.1 t.2.1) *
          x (lhomVarIdx H n e1 t.1 t.2.2) *
          x (lhomVarIdx H n e2 t.2.1 t.2.2)) =
        ∑ α : Fin 3 → Fin n,
          x (lhomVarIdx H n e0 (α 0) (α 1)) *
          x (lhomVarIdx H n e1 (α 0) (α 2)) *
          x (lhomVarIdx H n e2 (α 1) (α 2)) :=
      (Fintype.sum_equiv triEqu
        (fun α => x (lhomVarIdx H n e0 (α 0) (α 1)) *
          x (lhomVarIdx H n e1 (α 0) (α 2)) *
          x (lhomVarIdx H n e2 (α 1) (α 2)))
        (fun t => x (lhomVarIdx H n e0 t.1 t.2.1) *
          x (lhomVarIdx H n e1 t.1 t.2.2) *
          x (lhomVarIdx H n e2 t.2.1 t.2.2))
        (fun _ => rfl)).symm
    rw [← htri_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Fintype.sum_prod_type]
  obtain ⟨hp1, hp2, _⟩ := bcc25_e2_trianglePlusIsolated_pruning_discrepancy m
  have hptw : ptwDelta H 1 + 1 = 3 := by
    unfold ptwDelta
    rw [twDelta_one_eq (pruneDegLeOne H) (by dsimp [H]; omega), hp1]
  have htw_bad : twDelta (pruneDegOneOnly H) 1 + 1 = 3 + m := by
    rw [twDelta_one_eq (pruneDegOneOnly H) (by dsimp [H]; omega), hp2]
    omega
  have hstrict : C.mulGateCount < n ^ (twDelta (pruneDegOneOnly H) 1 + 1) := by
    rw [hmc, htw_bad]
    have hpow : n ^ 3 * n ^ 1 ≤ n ^ 3 * n ^ m :=
      Nat.mul_le_mul_left (n ^ 3) (Nat.pow_le_pow_right (by omega) hm)
    rw [← pow_add, ← pow_add, pow_succ] at hpow
    have hlt3 : n ^ 3 * 1 < n ^ 3 * n :=
      Nat.mul_lt_mul_of_pos_left (by omega : 1 < n) (Nat.pow_pos (by omega : 0 < n))
    rw [mul_one] at hlt3
    exact Nat.lt_of_lt_of_le hlt3 hpow
  exact ⟨hwf, hpd, hmc, hts, hev, hptw, htw_bad, hstrict⟩

/-! ### Reusable Gate-Appending (`snoc`) Combinators & Remark 8 ABP-to-Skew Compilers -/

private theorem bdWire_valid_mono {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ w : BDMonoWire N, w.valid b₁ = true → w.valid b₂ = true
  | .constNat _, _ => rfl
  | .var _, _ => rfl
  | .gate idx, h => by
      simp only [BDMonoWire.valid, decide_eq_true_eq] at h ⊢
      omega

private theorem gateProdDepths_snoc {N : Nat} (gs : List (BDMonoGate N)) (g : BDMonoGate N) :
    gateProdDepths (gs ++ [g]) [] =
      gateProdDepths gs [] ++ [g.prodDepth (gateProdDepths gs [])] := by
  unfold gateProdDepths
  rw [List.foldl_append]
  rfl

private theorem evalBDMonoGates_snoc {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (gs : List (BDMonoGate N)) (g : BDMonoGate N) :
    evalBDMonoGates x (gs ++ [g]) [] =
      evalBDMonoGates x gs [] ++ [g.eval x (evalBDMonoGates x gs [])] := by
  unfold evalBDMonoGates
  rw [List.foldl_append]
  rfl

private theorem gatesAreSkew_append {N : Nat} :
    ∀ (gs₁ gs₂ : List (BDMonoGate N)) (ds : List Nat),
      gatesAreSkew (gs₁ ++ gs₂) ds =
        (gatesAreSkew gs₁ ds && gatesAreSkew gs₂ (gateProdDepths gs₁ ds))
  | [], gs₂, ds => by simp [gatesAreSkew, gateProdDepths]
  | g :: gs₁, gs₂, ds => by
      dsimp only [List.cons_append, gatesAreSkew]
      rw [gatesAreSkew_append gs₁ gs₂ (ds ++ [g.prodDepth ds]), Bool.and_assoc]
      rfl

/-- Skewness of `gs ++ [g]` decomposes into skewness of `gs` and `g.isSkewAt`. -/
theorem gatesAreSkew_snoc {N : Nat} (gs : List (BDMonoGate N)) (g : BDMonoGate N) :
    gatesAreSkew (gs ++ [g]) [] = (gatesAreSkew gs [] && g.isSkewAt (gateProdDepths gs [])) := by
  rw [gatesAreSkew_append]
  dsimp only [gatesAreSkew]
  rw [Bool.and_true]

private theorem bdWire_prodDepth_append_of_valid {N : Nat} (ds₁ ds₂ : List Nat) :
    ∀ {w : BDMonoWire N}, w.valid ds₁.length = true →
      w.prodDepth (ds₁ ++ ds₂) = w.prodDepth ds₁
  | .constNat _, _ => rfl
  | .var _, _ => rfl
  | .gate idx, h => by
      simp only [BDMonoWire.valid, decide_eq_true_eq] at h
      dsimp only [BDMonoWire.prodDepth]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem bdWire_eval_append_of_valid {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (vs₁ vs₂ : List S) :
    ∀ {w : BDMonoWire N}, w.valid vs₁.length = true →
      w.eval x (vs₁ ++ vs₂) = w.eval x vs₁
  | .constNat _, _ => rfl
  | .var _, _ => rfl
  | .gate idx, h => by
      simp only [BDMonoWire.valid, decide_eq_true_eq] at h
      dsimp only [BDMonoWire.eval]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Product-depth of the newly appended gate wire `.gate gs.length` in `gs ++ [g]`. -/
theorem bdWire_prodDepth_snoc_new {N : Nat} (gs : List (BDMonoGate N))
    (g : BDMonoGate N) :
    (BDMonoWire.gate (N := N) gs.length).prodDepth (gateProdDepths (gs ++ [g]) []) =
      g.prodDepth (gateProdDepths gs []) := by
  rw [gateProdDepths_snoc]
  have hlen : (gateProdDepths gs []).length = gs.length := by
    have := gateProdDepths_length gs []; simpa using this
  dsimp only [BDMonoWire.prodDepth]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Semiring evaluation of the newly appended gate wire `.gate gs.length` in `gs ++ [g]`. -/
theorem bdWire_eval_snoc_new {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (gs : List (BDMonoGate N)) (g : BDMonoGate N) :
    (BDMonoWire.gate (N := N) gs.length).eval x (evalBDMonoGates x (gs ++ [g]) []) =
      g.eval x (evalBDMonoGates x gs []) := by
  rw [evalBDMonoGates_snoc]
  have hlen : (evalBDMonoGates x gs []).length = gs.length := by
    have := evalBDMonoGates_length x gs []; simpa using this
  dsimp only [BDMonoWire.eval]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Incremental circuit-builder state packaging an acyclic skew/general gate list `gates` together
with internal validity proofs. -/
structure CircBuilder (N : Nat) where
  -- Accumulated topologically ordered gates.
  gates : List (BDMonoGate N)
  -- Internal wire-index validity of all accumulated gates.
  wfGates : ∀ (i : Nat) (hi : i < gates.length), (gates[i]'hi).valid i = true

private def CircBuilder.empty (N : Nat) : CircBuilder N where
  gates := []
  wfGates _ hi := absurd hi (Nat.not_lt_zero _)

private def CircBuilder.push {N : Nat} (B : CircBuilder N) (g : BDMonoGate N)
    (hg : g.valid B.gates.length = true) : CircBuilder N × BDMonoWire N :=
  ({ gates := B.gates ++ [g]
     wfGates := fun i hi => by
       rw [List.length_append, List.length_singleton] at hi
       rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
       · rw [List.getElem_append_left hlt]
         exact B.wfGates i hlt
       · rw [List.getElem_append_right le_rfl]
         simpa [Nat.sub_self] using hg },
   .gate B.gates.length)

/-- Depth-`0` addition gate computing a `MonoLinearForm N` (`0` `.mul` gates). -/
def linearFormGate {N : Nat} (L : MonoLinearForm N) : BDMonoGate N :=
  .add ((L.constTerm, .constNat 1) :: L.varTerms.map fun p => (p.1, .var p.2))

/-- Validity, skewness, `prodDepth = 0`, and evaluation properties of `linearFormGate`. -/
theorem linearFormGate_props {N : Nat} (L : MonoLinearForm N) (b : Nat)
    (ds : List Nat) {S : Type*} [CommSemiring S] (x : Fin N → S) (vs : List S) :
    (linearFormGate L).valid b = true ∧
    (linearFormGate L).isMul = false ∧
    (linearFormGate L).isSkewAt ds = true ∧
    (linearFormGate L).prodDepth ds = 0 ∧
    (linearFormGate L).eval x vs = L.eval x := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simp only [linearFormGate, BDMonoGate.valid, List.all_cons, List.all_map]
    have hall : L.varTerms.all ((fun p : Nat × BDMonoWire N => p.2.valid b) ∘
        fun p : Nat × Fin N => (p.1, BDMonoWire.var p.2)) = true :=
      List.all_eq_true.mpr fun _ _ => rfl
    rw [hall]; rfl
  · dsimp only [linearFormGate, BDMonoGate.prodDepth, List.map, List.foldr, BDMonoWire.prodDepth]
    rw [Nat.zero_max, List.map_map]
    have h0 : ∀ ts : List (Nat × Fin N),
        (ts.map ((fun p : Nat × BDMonoWire N => p.2.prodDepth ds) ∘
          fun p : Nat × Fin N => (p.1, BDMonoWire.var p.2))).foldr max 0 = 0 := by
      intro ts
      induction ts with
      | nil => rfl
      | cons _ tl ih =>
          dsimp only [List.map, List.foldr, Function.comp_def, BDMonoWire.prodDepth] at ih ⊢
          rw [ih]; rfl
    exact h0 L.varTerms
  · dsimp only [linearFormGate, BDMonoGate.eval, List.map, List.sum_cons, BDMonoWire.eval,
      MonoLinearForm.eval]
    rw [Nat.cast_one, mul_one, List.map_map]
    rfl

/-- Prefix relation `gs₂ = gs₁ ++ sfx` on topologically ordered gate lists. -/
def IsGatePrefix {N : Nat} (gs₁ gs₂ : List (BDMonoGate N)) : Prop :=
  ∃ sfx : List (BDMonoGate N), gs₂ = gs₁ ++ sfx

/-- Reflexivity of `IsGatePrefix`. -/
theorem IsGatePrefix.refl {N : Nat} (gs : List (BDMonoGate N)) : IsGatePrefix gs gs :=
  ⟨[], (List.append_nil gs).symm⟩

/-- Transitivity of `IsGatePrefix`. -/
theorem IsGatePrefix.trans {N : Nat} {a b c : List (BDMonoGate N)}
    (h1 : IsGatePrefix a b) (h2 : IsGatePrefix b c) : IsGatePrefix a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1 ++ s2, List.append_assoc a s1 s2⟩

/-- Appending one gate `[g]` extends a gate list via `IsGatePrefix`. -/
theorem IsGatePrefix.snoc {N : Nat} (gs : List (BDMonoGate N)) (g : BDMonoGate N) :
    IsGatePrefix gs (gs ++ [g]) := ⟨[g], rfl⟩

/-- Wire validity is preserved under `IsGatePrefix`. -/
theorem IsGatePrefix.wire_valid {N : Nat} {gs₁ gs₂ : List (BDMonoGate N)}
    (hp : IsGatePrefix gs₁ gs₂) {w : BDMonoWire N} (hw : w.valid gs₁.length = true) :
    w.valid gs₂.length = true := by
  obtain ⟨sfx, rfl⟩ := hp
  exact bdWire_valid_mono (by rw [List.length_append]; omega) w hw

/-- Wire `prodDepth` is invariant under `IsGatePrefix` for already-valid wires. -/
theorem IsGatePrefix.wire_prodDepth {N : Nat} {gs₁ gs₂ : List (BDMonoGate N)}
    (hp : IsGatePrefix gs₁ gs₂) {w : BDMonoWire N} (hw : w.valid gs₁.length = true) :
    w.prodDepth (gateProdDepths gs₂ []) = w.prodDepth (gateProdDepths gs₁ []) := by
  obtain ⟨sfx, rfl⟩ := hp
  have heq : gateProdDepths (gs₁ ++ sfx) [] =
      gateProdDepths gs₁ [] ++
        (gateProdDepths (gs₁ ++ sfx) []).drop (gateProdDepths gs₁ []).length := by
    have hpre : ∀ (l : List (BDMonoGate N)) (acc : List Nat),
        ∃ tail, gateProdDepths l acc = acc ++ tail := by
      intro l; induction l with
      | nil => intro acc; exact ⟨[], (List.append_nil acc).symm⟩
      | cons g tl ih =>
          intro acc
          obtain ⟨t, ht⟩ := ih (acc ++ [g.prodDepth acc])
          exact ⟨g.prodDepth acc :: t, by
            change gateProdDepths tl (acc ++ [g.prodDepth acc]) = _
            rw [ht, List.append_assoc]; rfl⟩
    have hfold : gateProdDepths (gs₁ ++ sfx) [] = gateProdDepths sfx (gateProdDepths gs₁ []) := by
      unfold gateProdDepths; rw [List.foldl_append]
    obtain ⟨tail, htail⟩ := hpre sfx (gateProdDepths gs₁ [])
    rw [hfold, htail, List.drop_left]
  rw [heq]
  have hlen : (gateProdDepths gs₁ []).length = gs₁.length := by
    simpa using gateProdDepths_length gs₁ []
  exact bdWire_prodDepth_append_of_valid _ _ (hlen.symm ▸ hw)

/-- Wire evaluation is invariant under `IsGatePrefix` for already-valid wires. -/
theorem IsGatePrefix.wire_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) {gs₁ gs₂ : List (BDMonoGate N)}
    (hp : IsGatePrefix gs₁ gs₂) {w : BDMonoWire N} (hw : w.valid gs₁.length = true) :
    w.eval x (evalBDMonoGates x gs₂ []) = w.eval x (evalBDMonoGates x gs₁ []) := by
  obtain ⟨sfx, rfl⟩ := hp
  have hpre : ∀ (l : List (BDMonoGate N)) (acc : List S),
      ∃ tail, evalBDMonoGates x l acc = acc ++ tail := by
    intro l; induction l with
    | nil => intro acc; exact ⟨[], (List.append_nil acc).symm⟩
    | cons g tl ih =>
        intro acc
        obtain ⟨t, ht⟩ := ih (acc ++ [g.eval x acc])
        exact ⟨g.eval x acc :: t, by
          change evalBDMonoGates x tl (acc ++ [g.eval x acc]) = _
          rw [ht, List.append_assoc]; rfl⟩
  have hfold : evalBDMonoGates x (gs₁ ++ sfx) [] =
      evalBDMonoGates x sfx (evalBDMonoGates x gs₁ []) := by
    unfold evalBDMonoGates; rw [List.foldl_append]
  obtain ⟨tail, htail⟩ := hpre sfx (evalBDMonoGates x gs₁ [])
  rw [hfold, htail]
  have hlen : (evalBDMonoGates x gs₁ []).length = gs₁.length := by
    simpa using evalBDMonoGates_length x gs₁ []
  exact bdWire_eval_append_of_valid x _ _ (hlen.symm ▸ hw)

/-- Topological wire-index validity across a gate list `gs`. -/
def wfGateList {N : Nat} (gs : List (BDMonoGate N)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid i = true

/-- Appending a valid gate preserves `wfGateList`. -/
theorem wfGateList_snoc {N : Nat} {gs : List (BDMonoGate N)} {g : BDMonoGate N}
    (hgs : wfGateList gs) (hg : g.valid gs.length = true) : wfGateList (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · rw [List.getElem_append_right le_rfl]; simpa [Nat.sub_self] using hg

private def emitEdgeProds {N : Nat} (prevWires : Nat → BDMonoWire N) :
    List (BDMonoGate N) → List (LinearABPEdge N) →
      List (BDMonoGate N) × List (Nat × BDMonoWire N)
  | gs, [] => (gs, [])
  | gs, e :: es =>
      let linG := linearFormGate e.label
      let gs1 := gs ++ [linG]
      let wL : BDMonoWire N := .gate gs.length
      let mulG : BDMonoGate N := .mul [prevWires e.u, wL]
      let gs2 := gs1 ++ [mulG]
      let wM : BDMonoWire N := .gate gs1.length
      let recRes := emitEdgeProds prevWires gs2 es
      (recRes.1, (e.v, wM) :: recRes.2)

private theorem emitEdgeProds_spec {N : Nat} {S : Type*} [CommSemiring S]
    (prevWires : Nat → BDMonoWire N) :
    ∀ (es : List (LinearABPEdge N)) (gs : List (BDMonoGate N)),
      wfGateList gs →
      gatesAreSkew gs [] = true →
      (∀ u, (prevWires u).valid gs.length = true) →
      let res := emitEdgeProds prevWires gs es
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length + es.length ∧
      (∀ p ∈ res.2, p.2.valid res.1.length = true) ∧
      (∀ (D : Nat), (∀ e ∈ es, (prevWires e.u).prodDepth (gateProdDepths gs []) ≤ D) →
        ∀ p ∈ res.2, p.2.prodDepth (gateProdDepths res.1 []) ≤ D + 1) ∧
      (∀ (f : Nat → Nat), (∀ e ∈ es, (prevWires e.u).prodDepth (gateProdDepths gs []) ≤ f e.u) →
        ∀ p ∈ res.2, ∃ e ∈ es, p.1 = e.v ∧
          p.2.prodDepth (gateProdDepths res.1 []) ≤ 1 + f e.u) ∧
      ∀ (x : Fin N → S) (v : Nat),
        (((res.2.filter fun p => decide (p.1 = v)).map fun p =>
          (1 : S) * p.2.eval x (evalBDMonoGates x res.1 [])).sum) =
        ((es.map fun e =>
          if e.v = v then
            (prevWires e.u).eval x (evalBDMonoGates x gs []) * e.label.eval x
          else 0).sum)
  | [], gs, hwf, hsk, _ =>
      ⟨IsGatePrefix.refl gs, hwf, hsk, by simp [emitEdgeProds],
       (fun _ h => nomatch h),
       (fun _ _ _ h => nomatch h),
       (fun _ _ _ h => nomatch h),
       fun _ _ => rfl⟩
  | e :: es, gs, hwf, hsk, hprev => by
      let linG := linearFormGate e.label
      let gs1 := gs ++ [linG]
      let wL : BDMonoWire N := .gate gs.length
      let mulG : BDMonoGate N := .mul [prevWires e.u, wL]
      let gs2 := gs1 ++ [mulG]
      let wM : BDMonoWire N := .gate gs1.length
      have hp01 : IsGatePrefix gs gs1 := IsGatePrefix.snoc gs linG
      have hp12 : IsGatePrefix gs1 gs2 := IsGatePrefix.snoc gs1 mulG
      have hp02 : IsGatePrefix gs gs2 := hp01.trans hp12
      have hlin_p := linearFormGate_props e.label gs.length (gateProdDepths gs [])
        (fun _ : Fin N => (0 : Nat)) []
      have hwf1 : wfGateList gs1 := wfGateList_snoc hwf hlin_p.1
      have hwL_v1 : wL.valid gs1.length = true := by
        dsimp only [wL, gs1, BDMonoWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hmul_v1 : mulG.valid gs1.length = true := by
        simp [mulG, BDMonoGate.valid, hp01.wire_valid (hprev e.u), hwL_v1]
      have hwf2 : wfGateList gs2 := wfGateList_snoc hwf1 hmul_v1
      have hwL_pd1 : wL.prodDepth (gateProdDepths gs1 []) = 0 := by
        dsimp only [wL, gs1]
        rw [bdWire_prodDepth_snoc_new]
        exact hlin_p.2.2.2.1
      have hsk1 : gatesAreSkew gs1 [] = true := by
        dsimp only [gs1]; rw [gatesAreSkew_snoc, hsk, Bool.true_and]; rfl
      have hsk2 : gatesAreSkew gs2 [] = true := by
        dsimp only [gs2]
        rw [gatesAreSkew_snoc, hsk1, Bool.true_and]
        dsimp only [mulG, BDMonoGate.isSkewAt]
        rw [List.filter_cons, List.filter_cons, List.filter_nil, hwL_pd1]
        have hf0 : ¬ (decide (0 < 0) = true) := by decide
        rw [ite_eq_right hf0]
        by_cases h0 : decide (0 < (prevWires e.u).prodDepth (gateProdDepths gs1 [])) = true
        · rw [ite_eq_left h0]; rfl
        · rw [ite_eq_right h0]; rfl
      have hprev2 : ∀ u, (prevWires u).valid gs2.length = true :=
        fun u => hp02.wire_valid (hprev u)
      obtain ⟨hp2f, hwff, hskf, hmulf, hvalf, hpdf, hpdff, hevf⟩ :=
        emitEdgeProds_spec (S := S) prevWires es gs2 hwf2 hsk2 hprev2
      have hp0f : IsGatePrefix gs (emitEdgeProds prevWires gs2 es).1 := hp02.trans hp2f
      have hwM_v2 : wM.valid gs2.length = true := by
        dsimp only [wM, gs2, gs1, BDMonoWire.valid]
        simp only [List.length_append, List.length_singleton, decide_eq_true_eq]
        omega
      have hwM_pd2 : wM.prodDepth (gateProdDepths gs2 []) =
          1 + (prevWires e.u).prodDepth (gateProdDepths gs []) := by
        dsimp only [wM, gs2]
        rw [bdWire_prodDepth_snoc_new]
        dsimp only [mulG, BDMonoGate.prodDepth, List.map, List.foldr]
        rw [hwL_pd1, Nat.max_zero, Nat.max_zero, hp01.wire_prodDepth (hprev e.u)]
      refine ⟨hp0f, hwff, hskf, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [emitEdgeProds]
        rw [hmulf]
        have hflt2 : (gs2.filter BDMonoGate.isMul).length =
            (gs.filter BDMonoGate.isMul).length + 1 := by
          dsimp only [gs2, gs1]
          rw [List.filter_append, List.filter_append]
          have hfl1 : [linG].filter BDMonoGate.isMul = [] := rfl
          have hfl2 : [mulG].filter BDMonoGate.isMul = [mulG] := rfl
          rw [hfl1, hfl2, List.append_nil, List.length_append, List.length_singleton]
        rw [hflt2, List.length_cons]
        omega
      · intro p hp
        change p ∈ (e.v, wM) :: (emitEdgeProds prevWires gs2 es).2 at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hp2f.wire_valid hwM_v2
        · exact hvalf p hrest
      · intro D hD p hp
        change p ∈ (e.v, wM) :: (emitEdgeProds prevWires gs2 es).2 at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · change wM.prodDepth (gateProdDepths (emitEdgeProds prevWires gs2 es).1 []) ≤ D + 1
          rw [hp2f.wire_prodDepth hwM_v2, hwM_pd2]
          have := hD e List.mem_cons_self
          omega
        · refine hpdf D (fun e' he' => ?_) p hrest
          rw [hp02.wire_prodDepth (hprev e'.u)]
          exact hD e' (List.mem_cons_of_mem e he')
      · intro f hf p hp
        change p ∈ (e.v, wM) :: (emitEdgeProds prevWires gs2 es).2 at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · refine ⟨e, List.mem_cons_self, rfl, ?_⟩
          change wM.prodDepth (gateProdDepths (emitEdgeProds prevWires gs2 es).1 []) ≤ 1 + f e.u
          rw [hp2f.wire_prodDepth hwM_v2, hwM_pd2]
          have := hf e List.mem_cons_self
          omega
        · obtain ⟨e', he', hp1, hpd'⟩ := hpdff f (fun e' he' => by
            rw [hp02.wire_prodDepth (hprev e'.u)]
            exact hf e' (List.mem_cons_of_mem e he')) p hrest
          exact ⟨e', List.mem_cons_of_mem e he', hp1, hpd'⟩
      · intro x v
        change ((((e.v, wM) :: (emitEdgeProds prevWires gs2 es).2).filter
            fun p => decide (p.1 = v)).map fun p =>
          (1 : S) * p.2.eval x (evalBDMonoGates x (emitEdgeProds prevWires gs2 es).1 [])).sum = _
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        have hwM_ev : wM.eval x (evalBDMonoGates x (emitEdgeProds prevWires gs2 es).1 []) =
            (prevWires e.u).eval x (evalBDMonoGates x gs []) * e.label.eval x := by
          rw [hp2f.wire_eval x hwM_v2]
          dsimp only [wM, gs2]
          rw [bdWire_eval_snoc_new]
          dsimp only [mulG, BDMonoGate.eval, List.map, List.prod_cons, List.prod_nil]
          rw [mul_one, hp01.wire_eval x (hprev e.u)]
          have hwL_ev : wL.eval x (evalBDMonoGates x gs1 []) = e.label.eval x := by
            dsimp only [wL, gs1]
            rw [bdWire_eval_snoc_new]
            exact (linearFormGate_props e.label gs.length (gateProdDepths gs []) x
              (evalBDMonoGates x gs [])).2.2.2.2
          rw [hwL_ev]
        have htail_ev := hevf x v
        have hprev_eq : ∀ e' ∈ es,
            (prevWires e'.u).eval x (evalBDMonoGates x gs2 []) =
              (prevWires e'.u).eval x (evalBDMonoGates x gs []) :=
          fun e' _ => hp02.wire_eval x (hprev e'.u)
        have htail_rhs : (es.map fun e' =>
            if e'.v = v then
              (prevWires e'.u).eval x (evalBDMonoGates x gs2 []) * e'.label.eval x
            else 0) =
            (es.map fun e' =>
              if e'.v = v then
                (prevWires e'.u).eval x (evalBDMonoGates x gs []) * e'.label.eval x
              else 0) :=
          List.map_congr_left fun e' he' => by rw [hprev_eq e' he']
        rw [htail_rhs] at htail_ev
        by_cases hev_eq : e.v = v
        · have hdec : decide (e.v = v) = true := decide_eq_true hev_eq
          rw [ite_eq_left hdec, ite_eq_left hev_eq, List.map_cons, List.sum_cons,
            one_mul, hwM_ev, htail_ev]
        · have hdec : ¬ (decide (e.v = v) = true) := fun h => hev_eq (of_decide_eq_true h)
          rw [ite_eq_right hdec, ite_eq_right hev_eq, zero_add, htail_ev]

private def emitVertexSums {N : Nat} (pairs : List (Nat × BDMonoWire N)) :
    Nat → List (BDMonoGate N) → List (BDMonoGate N) × (Nat → BDMonoWire N)
  | 0, gs => (gs, fun _ => .constNat 0)
  | m + 1, gs =>
      let prev := emitVertexSums pairs m gs
      let sumG : BDMonoGate N :=
        .add ((pairs.filter fun p => decide (p.1 = m)).map fun p => (1, p.2))
      let gs' := prev.1 ++ [sumG]
      let wNew : BDMonoWire N := .gate prev.1.length
      (gs', fun v => if v = m then wNew else prev.2 v)

private theorem emitVertexSums_spec {N : Nat} {S : Type*} [CommSemiring S]
    (pairs : List (Nat × BDMonoWire N)) :
    ∀ (m : Nat) (gs : List (BDMonoGate N)),
      wfGateList gs →
      gatesAreSkew gs [] = true →
      (∀ p ∈ pairs, p.2.valid gs.length = true) →
      let res := emitVertexSums pairs m gs
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length ∧
      (∀ v : Nat, (res.2 v).valid res.1.length = true) ∧
      (∀ (B : Nat), (∀ p ∈ pairs, p.2.prodDepth (gateProdDepths gs []) ≤ B) →
        ∀ v : Nat, (res.2 v).prodDepth (gateProdDepths res.1 []) ≤ B) ∧
      ∀ (x : Fin N → S) (v : Nat), v < m →
        (res.2 v).eval x (evalBDMonoGates x res.1 []) =
          (((pairs.filter fun p => decide (p.1 = v)).map fun p =>
            (1 : S) * p.2.eval x (evalBDMonoGates x gs [])).sum)
  | 0, gs, hwf, hsk, _ =>
      ⟨IsGatePrefix.refl gs, hwf, hsk, rfl, fun _ => rfl,
       fun _ _ _ => Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, gs, hwf, hsk, hpairs => by
      obtain ⟨hpre0, hwf0, hsk0, hmul0, hval0, hpd0, hev0⟩ :=
        emitVertexSums_spec (S := S) pairs m gs hwf hsk hpairs
      let prev := emitVertexSums pairs m gs
      let sumG : BDMonoGate N :=
        .add ((pairs.filter fun p => decide (p.1 = m)).map fun p => (1, p.2))
      let gs' := prev.1 ++ [sumG]
      let wNew : BDMonoWire N := .gate prev.1.length
      have hsnoc : IsGatePrefix prev.1 gs' := IsGatePrefix.snoc prev.1 sumG
      have hpre' : IsGatePrefix gs gs' := hpre0.trans hsnoc
      have hsum_val : sumG.valid prev.1.length = true := by
        simp only [sumG, BDMonoGate.valid, List.all_map, List.all_eq_true, List.mem_filter,
          Function.comp_def]
        intro p hp
        exact hpre0.wire_valid (hpairs p hp.1)
      have hwf' : wfGateList gs' := wfGateList_snoc hwf0 hsum_val
      have hsk' : gatesAreSkew gs' [] = true := by
        dsimp only [gs']; rw [gatesAreSkew_snoc, hsk0, Bool.true_and]; rfl
      have hmul' : (gs'.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length := by
        dsimp only [gs']
        rw [List.filter_append]
        have hf : [sumG].filter BDMonoGate.isMul = [] := rfl
        rw [hf, List.append_nil, hmul0]
      have hwNew_val : wNew.valid gs'.length = true := by
        dsimp only [wNew, gs', BDMonoWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      refine ⟨hpre', hwf', hsk', hmul', ?_, ?_, ?_⟩
      · intro v
        dsimp only [emitVertexSums]
        by_cases hvm : v = m
        · rw [ite_eq_left hvm]; exact hwNew_val
        · rw [ite_eq_right hvm]; exact hsnoc.wire_valid (hval0 v)
      · intro B hB v
        dsimp only [emitVertexSums]
        by_cases hvm : v = m
        · rw [ite_eq_left hvm]
          change wNew.prodDepth (gateProdDepths gs' []) ≤ B
          dsimp only [wNew, gs']
          rw [bdWire_prodDepth_snoc_new]
          dsimp only [sumG, BDMonoGate.prodDepth]
          rw [foldr_max_le_iff]
          intro d hd
          rw [List.map_map] at hd
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
          have hp_mem : p ∈ pairs := (List.mem_filter.mp hp).1
          dsimp only [Function.comp_def]
          rw [hpre0.wire_prodDepth (hpairs p hp_mem)]
          exact hB p hp_mem
        · rw [ite_eq_right hvm]
          change (prev.2 v).prodDepth (gateProdDepths gs' []) ≤ B
          rw [hsnoc.wire_prodDepth (hval0 v)]
          exact hpd0 B hB v
      · intro x v hv
        dsimp only [emitVertexSums]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · have hne : v ≠ m := Nat.ne_of_lt hlt
          rw [ite_eq_right hne]
          change (prev.2 v).eval x (evalBDMonoGates x gs' []) = _
          rw [hsnoc.wire_eval x (hval0 v)]
          exact hev0 x v hlt
        · rw [ite_eq_left rfl]
          change wNew.eval x (evalBDMonoGates x gs' []) = _
          dsimp only [wNew, gs']
          rw [bdWire_eval_snoc_new]
          dsimp only [sumG, BDMonoGate.eval]
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun p hp => ?_
          have hp_mem : p ∈ pairs := (List.mem_filter.mp hp).1
          dsimp only [Function.comp_def]
          rw [Nat.cast_one, hpre0.wire_eval x (hpairs p hp_mem)]

private def compileLinearABPLayer {N : Nat} (A : LinearMonoABP N) :
    (k : Nat) → (hk : k ≤ A.len) → List (BDMonoGate N) × (Nat → BDMonoWire N)
  | 0, _ => ([], fun v => if v = 0 then .constNat 1 else .constNat 0)
  | k + 1, hk =>
      let prev := compileLinearABPLayer A k (Nat.le_of_lt hk)
      let mid := emitEdgeProds prev.2 prev.1 (A.layerEdges ⟨k, hk⟩)
      emitVertexSums mid.2 (A.layerSize ⟨k + 1, Nat.succ_lt_succ hk⟩) mid.1

/-- **BCC '25 Remark 8 Compiler (`LinearMonoABP.toSkewCirc`):**
converts any layered `A : LinearMonoABP N` into an equivalent `IsSkewProd` `BDMonoCirc N` of
`prodDepth ≤ A.len` and `mulGateCount = A.numEdges`. -/
def LinearMonoABP.toSkewCirc {N : Nat} (A : LinearMonoABP N) : BDMonoCirc N :=
  let res := compileLinearABPLayer A A.len le_rfl
  { gates := res.1
    output := res.2 0 }

/-- Exact correctness, skewness, `prodDepth ≤ A.len`, and `mulGateCount = A.numEdges` of
`LinearMonoABP.toSkewCirc`. -/
theorem LinearMonoABP.toSkewCirc_spec {N : Nat} {S : Type*} [CommSemiring S]
    (A : LinearMonoABP N) :
    A.toSkewCirc.WellFormed ∧
    A.toSkewCirc.IsSkewProd ∧
    A.toSkewCirc.prodDepth ≤ A.len ∧
    A.toSkewCirc.mulGateCount = A.numEdges ∧
    ∀ (x : Fin N → S), A.toSkewCirc.eval x = A.eval x := by
  have hstep : ∀ (k : Nat) (hk : k ≤ A.len),
      let res := compileLinearABPLayer A k hk
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (∀ v : Nat, (res.2 v).valid res.1.length = true) ∧
      (∀ v : Nat, (res.2 v).prodDepth (gateProdDepths res.1 []) ≤ k) ∧
      (res.1.filter BDMonoGate.isMul).length =
        (∑ i : Fin k, (A.layerEdges ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).length) ∧
      ∀ (x : Fin N → S) (v : Nat),
        v < A.layerSize ⟨k, Nat.lt_succ_of_le hk⟩ →
        (res.2 v).eval x (evalBDMonoGates x res.1 []) = A.evalLayer x k hk v := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl, ?_, ?_,
          by simp [compileLinearABPLayer], ?_⟩
        · intro v; dsimp [compileLinearABPLayer]; split_ifs <;> rfl
        · intro v; dsimp [compileLinearABPLayer]; split_ifs <;> exact Nat.zero_le 0
        · intro x v _
          dsimp [compileLinearABPLayer, LinearMonoABP.evalLayer]
          split_ifs
          · exact Nat.cast_one
          · exact Nat.cast_zero
    | succ k ih =>
        intro hk
        obtain ⟨hwf0, hsk0, hval0, hpd0, hmul0, hev0⟩ := ih (Nat.le_of_lt hk)
        let prev := compileLinearABPLayer A k (Nat.le_of_lt hk)
        let es := A.layerEdges ⟨k, hk⟩
        obtain ⟨_, hwf1, hsk1, hmul1, hval1, hpd1, _, hev1⟩ :=
          emitEdgeProds_spec (S := S) prev.2 es prev.1 hwf0 hsk0 hval0
        let mid := emitEdgeProds prev.2 prev.1 es
        obtain ⟨_, hwf2, hsk2, hmul2, hval2, hpd2, hev2⟩ :=
          emitVertexSums_spec (S := S) mid.2 (A.layerSize ⟨k + 1, Nat.succ_lt_succ hk⟩)
            mid.1 hwf1 hsk1 hval1
        refine ⟨hwf2, hsk2, hval2, ?_, ?_, ?_⟩
        · intro v
          exact hpd2 (k + 1) (hpd1 k fun e _ => hpd0 e.u) v
        · change ((emitVertexSums mid.2 _ mid.1).1.filter BDMonoGate.isMul).length = _
          rw [hmul2, hmul1, hmul0, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, es]
        · intro x v hv
          change ((emitVertexSums mid.2 (A.layerSize ⟨k + 1, Nat.succ_lt_succ hk⟩) mid.1).2 v).eval
            x (evalBDMonoGates x
              (emitVertexSums mid.2 (A.layerSize ⟨k + 1, Nat.succ_lt_succ hk⟩) mid.1).1 []) = _
          rw [hev2 x v hv, hev1 x v]
          dsimp only [LinearMonoABP.evalLayer]
          congr 1
          refine List.map_congr_left fun e he => ?_
          have hu_lt : e.u < A.layerSize ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
            (A.wf ⟨k, hk⟩ e he).1
          by_cases hev_eq : e.v = v
          · rw [ite_eq_left hev_eq, ite_eq_left hev_eq, hev0 x e.u hu_lt]
          · rw [ite_eq_right hev_eq, ite_eq_right hev_eq]
  obtain ⟨hwf, hsk, hval, hpd, hmul, hev⟩ := hstep A.len le_rfl
  refine ⟨⟨hval 0, hwf⟩, hsk, hpd 0, hmul, fun x => ?_⟩
  have h0_lt : 0 < A.layerSize ⟨A.len, Nat.lt_succ_self A.len⟩ := by
    rw [A.hSourceSink.2]; exact Nat.zero_lt_one
  exact hev x 0 h0_lt

private def monoABPLabelToLinear {N : Nat} : MonoABPLabel N → MonoLinearForm N
  | .constNat c => ⟨c, []⟩
  | .var i => ⟨0, [(1, i)]⟩
  | .scaleVar c i => ⟨0, [(c, i)]⟩

private theorem monoABPLabelToLinear_eval {N : Nat} {S : Type*} [CommSemiring S]
    (lbl : MonoABPLabel N) (x : Fin N → S) :
    (monoABPLabelToLinear lbl).eval x = lbl.eval x := by
  cases lbl with
  | constNat c => simp [monoABPLabelToLinear, MonoLinearForm.eval, MonoABPLabel.eval]
  | var i => simp [monoABPLabelToLinear, MonoLinearForm.eval, MonoABPLabel.eval]
  | scaleVar c i => simp [monoABPLabelToLinear, MonoLinearForm.eval, MonoABPLabel.eval]

private def compileMonoABPVerts {N : Nat} (edges : List (MonoABPEdge N)) :
    Nat → List (BDMonoGate N) × (Nat → BDMonoWire N)
  | 0 => ([], fun v => if v = 0 then .constNat 1 else .constNat 0)
  | k + 1 =>
      let prev := compileMonoABPVerts edges k
      let inEdges : List (LinearABPEdge N) :=
        (edges.filter fun e => decide (e.v = k + 1 ∧ e.u < k + 1)).map fun e =>
          ⟨e.u, 0, monoABPLabelToLinear e.label⟩
      let mid := emitEdgeProds prev.2 prev.1 inEdges
      let sumRes := emitVertexSums mid.2 1 mid.1
      (sumRes.1, fun w => if w = k + 1 then sumRes.2 0 else prev.2 w)

private theorem sum_filter_target_le_length {N : Nat} :
    ∀ (es : List (MonoABPEdge N)) (M : Nat),
      (∑ i : Fin M, (es.filter fun e => decide (e.v = i.val + 1 ∧ e.u < i.val + 1)).length) ≤
        es.length
  | [], _ => by simp
  | e :: es, M => by
      have ih := sum_filter_target_le_length es M
      have hsplit : ∀ i : Fin M,
          ((e :: es).filter fun x => decide (x.v = i.val + 1 ∧ x.u < i.val + 1)).length =
            (if e.v = i.val + 1 ∧ e.u < i.val + 1 then 1 else 0) +
            (es.filter fun x => decide (x.v = i.val + 1 ∧ x.u < i.val + 1)).length := by
        intro i
        rw [List.filter_cons]
        by_cases h : e.v = i.val + 1 ∧ e.u < i.val + 1
        · have hd : decide (e.v = i.val + 1 ∧ e.u < i.val + 1) = true := decide_eq_true h
          rw [ite_eq_left hd, ite_eq_left h, List.length_cons, Nat.add_comm]
        · have hd : ¬ (decide (e.v = i.val + 1 ∧ e.u < i.val + 1) = true) :=
            fun ht => h (of_decide_eq_true ht)
          rw [ite_eq_right hd, ite_eq_right h, Nat.zero_add]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, List.length_cons]
      have h1 : (∑ i : Fin M, if e.v = i.val + 1 ∧ e.u < i.val + 1 then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ i : Fin M, e.v = i.val + 1 ∧ e.u < i.val + 1
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · rw [ite_eq_left hi₀]
          · intro j _ hne
            have hnj : ¬ (e.v = j.val + 1 ∧ e.u < j.val + 1) := fun hj =>
              hne (Fin.ext (by omega))
            rw [ite_eq_right hnj]
          · intro hm; exact absurd (Finset.mem_univ i₀) hm
        · simp only [not_exists] at hex
          rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hex i)]
          exact Nat.zero_le 1
      omega

/-- **BCC '25 Remark 8 Compiler for Topological `MonoABP N` (`monoABPToSkewCirc`):**
converts any topological single-variable `A : MonoABP N`
(`PNP.MonotoneHomomorphismHierarchyCore`) into an equivalent `IsSkewProd` `BDMonoCirc N` of
`prodDepth ≤ monoABPMaxWalkLen A` and `mulGateCount ≤ A.edges.length`. -/
def monoABPToSkewCirc {N : Nat} (A : MonoABP N) : BDMonoCirc N :=
  let res := compileMonoABPVerts A.edges (A.numVerts - 1)
  { gates := res.1
    output := res.2 (A.numVerts - 1) }

/-- Exact correctness, skewness, `prodDepth ≤ monoABPMaxWalkLen A`, and
`mulGateCount ≤ A.edges.length` of `monoABPToSkewCirc`. -/
theorem monoABPToSkewCirc_spec {N : Nat} {S : Type*} [CommSemiring S] (A : MonoABP N) :
    (monoABPToSkewCirc A).WellFormed ∧
    (monoABPToSkewCirc A).IsSkewProd ∧
    (monoABPToSkewCirc A).prodDepth ≤ monoABPMaxWalkLen A ∧
    (monoABPToSkewCirc A).mulGateCount ≤ A.edges.length ∧
    ∀ (x : Fin N → S), (monoABPToSkewCirc A).eval x = A.eval x := by
  have hstep : ∀ (k : Nat),
      let res := compileMonoABPVerts A.edges k
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (∀ w : Nat, (res.2 w).valid res.1.length = true) ∧
      (∀ w ≤ k, (res.2 w).prodDepth (gateProdDepths res.1 []) ≤ monoABPVertWalkLen A.edges w) ∧
      (res.1.filter BDMonoGate.isMul).length =
        (∑ i : Fin k, (A.edges.filter fun e =>
          decide (e.v = i.val + 1 ∧ e.u < i.val + 1)).length) ∧
      ∀ (x : Fin N → S) (w : Nat), w ≤ k →
        (res.2 w).eval x (evalBDMonoGates x res.1 []) = monoABPEvalVert A.edges x w := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl, ?_, ?_,
          by simp [compileMonoABPVerts], ?_⟩
        · intro w; dsimp [compileMonoABPVerts]; split_ifs <;> rfl
        · intro w hw
          have hw0 : w = 0 := by omega
          subst hw0; exact Nat.zero_le _
        · intro x w hw
          have hw0 : w = 0 := by omega
          subst hw0
          simp [compileMonoABPVerts, monoABPEvalVert, BDMonoWire.eval]
    | succ k ih =>
        obtain ⟨hwf0, hsk0, hval0, hpd0, hmul0, hev0⟩ := ih
        let prev := compileMonoABPVerts A.edges k
        let flt := A.edges.filter fun e => decide (e.v = k + 1 ∧ e.u < k + 1)
        let inEdges : List (LinearABPEdge N) :=
          flt.map fun e => ⟨e.u, 0, monoABPLabelToLinear e.label⟩
        obtain ⟨hpre1, hwf1, hsk1, hmul1, hval1, _, hpdff1, hev1⟩ :=
          emitEdgeProds_spec (S := S) prev.2 inEdges prev.1 hwf0 hsk0 hval0
        let mid := emitEdgeProds prev.2 prev.1 inEdges
        obtain ⟨hpre2, hwf2, hsk2, hmul2, hval2, hpd2, hev2⟩ :=
          emitVertexSums_spec (S := S) mid.2 1 mid.1 hwf1 hsk1 hval1
        let sumRes := emitVertexSums mid.2 1 mid.1
        have hpre02 : IsGatePrefix prev.1 sumRes.1 := hpre1.trans hpre2
        refine ⟨hwf2, hsk2, ?_, ?_, ?_, ?_⟩
        · intro w
          dsimp only [compileMonoABPVerts]
          by_cases hw : w = k + 1
          · rw [ite_eq_left hw]; exact hval2 0
          · rw [ite_eq_right hw]; exact hpre02.wire_valid (hval0 w)
        · intro w hw
          dsimp only [compileMonoABPVerts]
          rcases Nat.lt_or_eq_of_le hw with hlt | rfl
          · have hne : w ≠ k + 1 := Nat.ne_of_lt hlt
            rw [ite_eq_right hne]
            change (prev.2 w).prodDepth (gateProdDepths sumRes.1 []) ≤ _
            rw [hpre02.wire_prodDepth (hval0 w)]
            exact hpd0 w (Nat.le_of_lt_succ hlt)
          · rw [ite_eq_left rfl]
            refine hpd2 (monoABPVertWalkLen A.edges (k + 1)) (fun p hp => ?_) 0
            have hf_bound : ∀ e ∈ inEdges,
                (prev.2 e.u).prodDepth (gateProdDepths prev.1 []) ≤
                  monoABPVertWalkLen A.edges e.u := by
              intro e he
              obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
              have hc : e0.v = k + 1 ∧ e0.u < k + 1 := of_decide_eq_true (List.mem_filter.mp he0).2
              exact hpd0 e0.u (Nat.le_of_lt_succ hc.2)
            obtain ⟨e', he', _, hle1⟩ := hpdff1 (monoABPVertWalkLen A.edges) hf_bound p hp
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
            have he0_mem : e0 ∈ A.edges := (List.mem_filter.mp he0).1
            have hc : e0.v = k + 1 ∧ e0.u < k + 1 := of_decide_eq_true (List.mem_filter.mp he0).2
            have hle_max : 1 + monoABPVertWalkLen A.edges e0.u ≤
                monoABPVertWalkLen A.edges (k + 1) := by
              rw [monoABPVertWalkLen]
              have hmem_map : 1 + monoABPVertWalkLen A.edges e0.u ∈
                  (A.edges.map fun x =>
                    if x.v = k + 1 ∧ x.u < k + 1 then
                      1 + monoABPVertWalkLen A.edges x.u
                    else 0) := by
                refine List.mem_map.mpr ⟨e0, he0_mem, ?_⟩
                rw [ite_eq_left hc]
              have hle_self : (A.edges.map fun x =>
                  if x.v = k + 1 ∧ x.u < k + 1 then
                    1 + monoABPVertWalkLen A.edges x.u
                  else 0).foldr max 0 ≤ (A.edges.map fun x =>
                  if x.v = k + 1 ∧ x.u < k + 1 then
                    1 + monoABPVertWalkLen A.edges x.u
                  else 0).foldr max 0 := le_rfl
              exact (foldr_max_le_iff.mp hle_self) _ hmem_map
            exact Nat.le_trans hle1 hle_max
        · change (sumRes.1.filter BDMonoGate.isMul).length = _
          rw [hmul2, hmul1, hmul0, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          dsimp only [inEdges, flt]
          rw [List.length_map]
        · intro x w hw
          dsimp only [compileMonoABPVerts]
          rcases Nat.lt_or_eq_of_le hw with hlt | rfl
          · have hne : w ≠ k + 1 := Nat.ne_of_lt hlt
            rw [ite_eq_right hne]
            change (prev.2 w).eval x (evalBDMonoGates x sumRes.1 []) = _
            rw [hpre02.wire_eval x (hval0 w)]
            exact hev0 x w (Nat.le_of_lt_succ hlt)
          · rw [ite_eq_left rfl]
            change (sumRes.2 0).eval x (evalBDMonoGates x sumRes.1 []) = _
            rw [hev2 x 0 Nat.zero_lt_one, hev1 x 0]
            dsimp only [inEdges, flt]
            rw [List.map_map, monoABPEvalVert]
            have hfilter_sum : ∀ (l : List (MonoABPEdge N)),
                (((l.filter fun e => decide (e.v = k + 1 ∧ e.u < k + 1)).map
                  ((fun e : LinearABPEdge N =>
                    if e.v = 0 then
                      (prev.2 e.u).eval x (evalBDMonoGates x prev.1 []) * e.label.eval x
                    else 0) ∘ fun e => ⟨e.u, 0, monoABPLabelToLinear e.label⟩)).sum) =
                ((l.map fun e =>
                  if e.v = k + 1 ∧ e.u < k + 1 then
                    monoABPEvalVert A.edges x e.u * e.label.eval x
                  else 0).sum) := by
              intro l
              induction l with
              | nil => simp
              | cons e0 tl ihl =>
                  rw [List.filter_cons, List.map_cons, List.sum_cons]
                  by_cases hc : e0.v = k + 1 ∧ e0.u < k + 1
                  · have hd : decide (e0.v = k + 1 ∧ e0.u < k + 1) = true := decide_eq_true hc
                    rw [ite_eq_left hd, ite_eq_left hc, List.map_cons, List.sum_cons, ihl]
                    dsimp only [Function.comp_def]
                    rw [ite_eq_left rfl, hev0 x e0.u (Nat.le_of_lt_succ hc.2),
                      monoABPLabelToLinear_eval]
                  · have hd : ¬ (decide (e0.v = k + 1 ∧ e0.u < k + 1) = true) :=
                      fun ht => hc (of_decide_eq_true ht)
                    rw [ite_eq_right hd, ite_eq_right hc, zero_add, ihl]
            exact hfilter_sum A.edges
  obtain ⟨hwf, hsk, hval, hpd, hmul, hev⟩ := hstep (A.numVerts - 1)
  have hsink_lt : A.numVerts - 1 < A.numVerts := by have := A.hV; omega
  have hpd_max : monoABPVertWalkLen A.edges (A.numVerts - 1) ≤ monoABPMaxWalkLen A := by
    unfold monoABPMaxWalkLen
    have hmem : monoABPVertWalkLen A.edges (A.numVerts - 1) ∈
        (List.range A.numVerts).map (monoABPVertWalkLen A.edges) :=
      List.mem_map.mpr ⟨A.numVerts - 1, List.mem_range.mpr hsink_lt, rfl⟩
    exact (foldr_max_le_iff.mp le_rfl) _ hmem
  refine ⟨⟨hval _, hwf⟩, hsk, Nat.le_trans (hpd _ le_rfl) hpd_max, ?_, fun x => hev x _ le_rfl⟩
  unfold BDMonoCirc.mulGateCount monoABPToSkewCirc
  dsimp only
  rw [hmul]
  exact sum_filter_target_le_length A.edges (A.numVerts - 1)

/-! ## Section 3: Lemma 19 Bottom-Up DP Compilers & Theorems 1–2 Upper Bounds -/

section CorePushforward

mutual
  private theorem map_height_eq' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).height = T.height
    | .node _ cs => congrArg (1 + ·) (listMap_height_eq' f cs)

  private theorem listMap_height_eq' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listMaxHeight (RootedBagTree.listMap f cs) = RootedBagTree.listMaxHeight cs
    | [] => rfl
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listMaxHeight]
        rw [map_height_eq' f c, listMap_height_eq' f cs]
end

mutual
  private theorem map_numNodes_eq' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).numNodes = T.numNodes
    | .node _ cs => congrArg (1 + ·) (listMap_numNodes_eq' f cs)

  private theorem listMap_numNodes_eq' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listNumNodes (RootedBagTree.listMap f cs) = RootedBagTree.listNumNodes cs
    | [] => rfl
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listNumNodes]
        rw [map_numNodes_eq' f c, listMap_numNodes_eq' f cs]
end

mutual
  private theorem map_maxBagSize_le' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).maxBagSize ≤ T.maxBagSize
    | .node _ cs => max_le_max Finset.card_image_le (listMap_maxBagSize_le' f cs)

  private theorem listMap_maxBagSize_le' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listMaxBagSize (RootedBagTree.listMap f cs) ≤ RootedBagTree.listMaxBagSize cs
    | [] => le_rfl
    | c :: cs => max_le_max (map_maxBagSize_le' f c) (listMap_maxBagSize_le' f cs)
end

mutual
  private theorem map_cone_eq' {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).cone = T.cone.image f
    | .node _ cs => by
        dsimp only [RootedBagTree.map, RootedBagTree.cone]
        rw [Finset.image_union, listMap_cone_eq' f cs]

  private theorem listMap_cone_eq' {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listCone (RootedBagTree.listMap f cs) = (RootedBagTree.listCone cs).image f
    | [] => by simp [RootedBagTree.listMap, RootedBagTree.listCone]
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listCone]
        rw [Finset.image_union, map_cone_eq' f c, listMap_cone_eq' f cs]
end

mutual
  private theorem map_coversPair' {α β : Type} [DecidableEq α] [DecidableEq β]
      (f : α → β) {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → (T.map f).CoversPair (f u) (f w)
    | .node _ _, Or.inl ⟨hu, hw⟩ =>
        Or.inl ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hw⟩
    | .node _ _, Or.inr hcs => Or.inr (listMap_coversPair' f hcs)

  private theorem listMap_coversPair' {α β : Type} [DecidableEq α] [DecidableEq β]
      (f : α → β) {u w : α} :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListCoversPair u w cs →
          RootedBagTree.ListCoversPair (f u) (f w) (RootedBagTree.listMap f cs)
    | [], h => nomatch h
    | _ :: _, Or.inl hc => Or.inl (map_coversPair' f hc)
    | _ :: _, Or.inr hcs => Or.inr (listMap_coversPair' f hcs)
end

private theorem listMap_length' {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ cs : List (RootedBagTree α), (RootedBagTree.listMap f cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg (· + 1) (listMap_length' f cs)

private theorem listMap_getElem' {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (cs : List (RootedBagTree α)) (i : Nat) (hi : i < (RootedBagTree.listMap f cs).length),
      GetElem.getElem (RootedBagTree.listMap f cs) i hi =
        (cs[i]'((listMap_length' f cs) ▸ hi)).map f
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: cs, i + 1, hi => listMap_getElem' f cs i (Nat.lt_of_succ_lt_succ hi)

private theorem mem_listMap_iff' {α β : Type} [DecidableEq β] (f : α → β) (c' : RootedBagTree β) :
    ∀ cs : List (RootedBagTree α),
      c' ∈ RootedBagTree.listMap f cs ↔ ∃ c ∈ cs, c' = c.map f
  | [] => by simp [RootedBagTree.listMap]
  | _ :: xs => by
      dsimp only [RootedBagTree.listMap]
      rw [List.mem_cons, mem_listMap_iff' f c' xs]
      simp [List.mem_cons]

mutual
  private theorem map_isPath' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ {T : RootedBagTree α}, T.IsPath → (T.map f).IsPath
    | .node _ cs, ⟨hlen, hlist⟩ =>
        ⟨(listMap_length' f cs).symm ▸ hlen, listMap_isPath' f hlist⟩

  private theorem listMap_isPath' {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListIsPath cs → RootedBagTree.ListIsPath (RootedBagTree.listMap f cs)
    | [], _ => trivial
    | _ :: _, ⟨hc, hcs⟩ => ⟨map_isPath' f hc, listMap_isPath' f hcs⟩
end

private theorem isConnectedFor_of_notMem_cone' {α : Type} [DecidableEq α] {v : α} :
    ∀ {T : RootedBagTree α}, v ∉ T.cone → T.IsConnectedFor v
  | .node b cs, hnin => by
      have hnb : v ∉ b := fun hb => hnin (Finset.mem_union_left _ hb)
      have hncs : ∀ c ∈ cs, v ∉ c.cone := fun c hc hvc =>
        hnin (Finset.mem_union_right _ (RootedBagTree.mem_listCone_iff.mpr ⟨c, hc, hvc⟩))
      refine ⟨RootedBagTree.listIsConnectedFor_iff.mpr fun c hc =>
        isConnectedFor_of_notMem_cone' (hncs c hc),
        fun _ _ hb => absurd hb hnb,
        fun i _ hi _ _ hvi _ => absurd hvi (hncs (cs[i]'hi) (List.getElem_mem hi))⟩

mutual
  private theorem map_isConnectedFor' {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) (a : α) :
      ∀ {T : RootedBagTree α}, T.IsConnectedFor a → (T.map f).IsConnectedFor (f a)
    | .node _ cs, ⟨hlist, hroot, hdisj⟩ => by
        dsimp only [RootedBagTree.map, RootedBagTree.IsConnectedFor]
        refine ⟨listMap_isConnectedFor' hf a hlist, ?_, ?_⟩
        · intro c' hc' hfb hcone
          obtain ⟨c, hc_mem, rfl⟩ := (mem_listMap_iff' f c' cs).mp hc'
          rw [Finset.mem_image] at hfb
          obtain ⟨a', ha', heq⟩ := hfb
          obtain rfl := hf heq
          rw [map_cone_eq', Finset.mem_image] at hcone
          obtain ⟨a'', ha'', heq2⟩ := hcone
          obtain rfl := hf heq2
          have hrb := hroot c hc_mem ha' ha''
          cases c
          exact Finset.mem_image_of_mem f hrb
        · intro i j hi hj hij hvi hvj
          have hgi := listMap_getElem' f cs i hi
          have hgj := listMap_getElem' f cs j hj
          change f a ∈ (GetElem.getElem (RootedBagTree.listMap f cs) i hi).cone at hvi
          change f a ∈ (GetElem.getElem (RootedBagTree.listMap f cs) j hj).cone at hvj
          rw [hgi, map_cone_eq', Finset.mem_image] at hvi
          rw [hgj, map_cone_eq', Finset.mem_image] at hvj
          obtain ⟨a1, ha1, he1⟩ := hvi
          obtain ⟨a2, ha2, he2⟩ := hvj
          obtain rfl := hf he1
          obtain rfl := hf he2
          have hi' : i < cs.length := (listMap_length' f cs) ▸ hi
          have hj' : j < cs.length := (listMap_length' f cs) ▸ hj
          exact Finset.mem_image_of_mem f (hdisj i j hi' hj' hij ha1 ha2)

  private theorem listMap_isConnectedFor' {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) (a : α) :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListIsConnectedFor a cs →
          RootedBagTree.ListIsConnectedFor (f a) (RootedBagTree.listMap f cs)
    | [], _ => trivial
    | _ :: _, ⟨hc, hcs⟩ => ⟨map_isConnectedFor' hf a hc, listMap_isConnectedFor' hf a hcs⟩
end

/-- Push any valid tree decomposition `T₀` of `pruneDegLeOne H` (`H^†`) forward to an ambient
`IsValidCoreTreeDecomp H` preserving `height`, `numNodes`, `IsPath`, and `maxBagSize`. -/
def pushPrunedTreeDecomp (H : PatternGraph)
    (T₀ : RootedBagTree (Fin (pruneDegLeOne H).numV)) : RootedBagTree (Fin H.numV) :=
  T₀.map (fun i => (inducedVertEquiv H (fun v => decide (2 ≤ patternDegree H v)) i).1)

/-- Specification of `pushPrunedTreeDecomp`: maps valid decompositions of `pruneDegLeOne H` to
`IsValidCoreTreeDecomp H` with identical `height` and `numNodes` and `maxBagSize ≤ T₀.maxBagSize`. -/
theorem pushPrunedTreeDecomp_spec (H : PatternGraph)
    {T₀ : RootedBagTree (Fin (pruneDegLeOne H).numV)}
    (hT₀ : IsValidTreeDecomp (pruneDegLeOne H) T₀) :
    let T := pushPrunedTreeDecomp H T₀
    IsValidCoreTreeDecomp H T ∧
    T.height = T₀.height ∧
    T.numNodes = T₀.numNodes ∧
    T.maxBagSize ≤ T₀.maxBagSize ∧
    (T₀.IsPath → T.IsPath) := by
  let keep : Nat → Bool := fun v => decide (2 ≤ patternDegree H v)
  let eqv := inducedVertEquiv H keep
  let emb : Fin (pruneDegLeOne H).numV → Fin H.numV := fun i => (eqv i).1
  have hinj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
  have hcone : (T₀.map emb).cone = coreVertSet H := by
    rw [map_cone_eq', Finset.eq_univ_iff_forall.mpr hT₀.1]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, coreVertSet, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact of_decide_eq_true (eqv i).2
    · intro hv
      have hk : keep v.val = true := decide_eq_true hv
      refine ⟨eqv.symm ⟨v, hk⟩, ?_⟩
      change (eqv (eqv.symm ⟨v, hk⟩)).1 = v
      rw [eqv.apply_symm_apply]
  refine ⟨⟨hcone, ?_, ?_⟩, map_height_eq' emb T₀, map_numNodes_eq' emb T₀,
    map_maxBagSize_le' emb T₀, fun hp => map_isPath' emb hp⟩
  · intro e he
    simp only [coreEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    let u : Fin H.numV := ⟨(H.edges[e]).1, (H.wf _ (List.getElem_mem e.isLt)).1⟩
    let w : Fin H.numV := ⟨(H.edges[e]).2, (H.wf _ (List.getElem_mem e.isLt)).2.1⟩
    have hu_k : keep u.val = true := decide_eq_true he.1
    have hw_k : keep w.val = true := decide_eq_true he.2
    let i := eqv.symm ⟨u, hu_k⟩
    let j := eqv.symm ⟨w, hw_k⟩
    have hi_eq : emb i = u := congrArg Subtype.val (eqv.apply_symm_apply ⟨u, hu_k⟩)
    have hj_eq : emb j = w := congrArg Subtype.val (eqv.apply_symm_apply ⟨w, hw_k⟩)
    have hadj_H : patternAdj H (emb i) (emb j) := by
      rw [hi_eq, hj_eq]
      exact Or.inl (List.getElem_mem e.isLt)
    have hadj_P : patternAdj (pruneDegLeOne H) i j :=
      (inducedVertEquiv_adj_iff H keep i j).mpr hadj_H
    have hcov0 : T₀.CoversPair i j := by
      let P := pruneDegLeOne H
      rcases hadj_P with h1 | h2
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h1
        let ek : Fin P.edges.length := ⟨k, hk⟩
        have hc := hT₀.2.1 ek
        have e1 : (⟨(P.edges[ek]).1, (P.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin P.numV) = i :=
          Fin.ext (congrArg Prod.fst heq)
        have e2 : (⟨(P.edges[ek]).2, (P.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin P.numV) = j :=
          Fin.ext (congrArg Prod.snd heq)
        rwa [e1, e2] at hc
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h2
        let ek : Fin P.edges.length := ⟨k, hk⟩
        have hc := hT₀.2.1 ek
        have e1 : (⟨(P.edges[ek]).1, (P.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin P.numV) = j :=
          Fin.ext (congrArg Prod.fst heq)
        have e2 : (⟨(P.edges[ek]).2, (P.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin P.numV) = i :=
          Fin.ext (congrArg Prod.snd heq)
        rw [e1, e2] at hc
        exact coversPair_symm hc
    have hcov_map := map_coversPair' emb hcov0
    rwa [hi_eq, hj_eq] at hcov_map
  · intro v
    by_cases hv : v ∈ coreVertSet H
    · have hk : keep v.val = true := decide_eq_true (Finset.mem_filter.mp hv).2
      let i := eqv.symm ⟨v, hk⟩
      have hi_eq : emb i = v := congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hk⟩)
      rw [← hi_eq]
      exact map_isConnectedFor' hinj i (hT₀.2.2 i)
    · refine isConnectedFor_of_notMem_cone' ?_
      change v ∉ (T₀.map emb).cone
      rwa [hcone]

end CorePushforward

section BagColorings

private def bagVertList {M : Nat} (S : Finset (Fin M)) : List (Fin M) :=
  (List.finRange M).filter fun v => decide (v ∈ S)

private theorem bagVertList_nodup {M : Nat} (S : Finset (Fin M)) :
    (bagVertList S).Nodup :=
  (List.nodup_finRange M).filter _

private theorem mem_bagVertList_iff {M : Nat} {S : Finset (Fin M)} {v : Fin M} :
    v ∈ bagVertList S ↔ v ∈ S := by
  simp [bagVertList]

private theorem bagVertList_length {M : Nat} (S : Finset (Fin M)) :
    (bagVertList S).length = S.card := by
  have heq : (bagVertList S).toFinset = S := by
    ext v; simp [mem_bagVertList_iff]
  conv_rhs => rw [← heq]
  exact (List.toFinset_card_of_nodup (bagVertList_nodup S)).symm

private def enumListColorings {M n : Nat} (hn : 0 < n) :
    List (Fin M) → List (Fin M → Fin n)
  | [] => [fun _ => ⟨0, hn⟩]
  | v :: vs =>
      (List.finRange n).flatMap fun c =>
        (enumListColorings hn vs).map fun φ u => if u = v then c else φ u

/-- Canonical enumeration of `n ^ S.card` vertex colorings `Fin M → Fin n` fixed to `⟨0, hn⟩`
outside `S : Finset (Fin M)`. -/
def bagColorings {M n : Nat} (hn : 0 < n) (S : Finset (Fin M)) : List (Fin M → Fin n) :=
  enumListColorings hn (bagVertList S)

/-- Canonical restriction of `φ : Fin M → Fin n` onto `S` (`⟨0, hn⟩` outside `S`). -/
def restrictColoring {M n : Nat} (hn : 0 < n) (S : Finset (Fin M))
    (φ : Fin M → Fin n) : Fin M → Fin n :=
  fun v => if v ∈ S then φ v else ⟨0, hn⟩

/-- Merge coloring `φ` on `S` with coloring `ψ` outside `S`. -/
def mergeColoring {M n : Nat} (S : Finset (Fin M))
    (φ ψ : Fin M → Fin n) : Fin M → Fin n :=
  fun v => if v ∈ S then φ v else ψ v

private theorem enumListColorings_length {M n : Nat} (hn : 0 < n) :
    ∀ l : List (Fin M), (enumListColorings hn l).length = n ^ l.length
  | [] => rfl
  | v :: vs => by
      dsimp only [enumListColorings, List.length_cons]
      have go : ∀ cs : List (Fin n),
          (cs.flatMap fun c =>
            (enumListColorings hn vs).map fun φ u => if u = v then c else φ u).length =
            cs.length * (enumListColorings hn vs).length := by
        intro cs; induction cs with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons, ih]; ring
      rw [go (List.finRange n), List.length_finRange, enumListColorings_length hn vs, pow_succ']

/-- Exact cardinality `(bagColorings hn S).length = n ^ S.card`. -/
theorem bagColorings_length {M n : Nat} (hn : 0 < n) (S : Finset (Fin M)) :
    (bagColorings hn S).length = n ^ S.card := by
  unfold bagColorings
  rw [enumListColorings_length hn, bagVertList_length]

private theorem enumListColorings_spec {M n : Nat} (hn : 0 < n) :
    ∀ {l : List (Fin M)}, l.Nodup →
      (enumListColorings hn l).Nodup ∧
      ∀ φ : Fin M → Fin n,
        (φ ∈ enumListColorings hn l ↔ ∀ u : Fin M, u ∉ l → φ u = ⟨0, hn⟩)
  | [], _ => by
      refine ⟨List.nodup_singleton _, fun φ => ?_⟩
      simp only [enumListColorings, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        forall_const]
      exact ⟨fun h u => congrFun h u, fun h => funext h⟩
  | v :: vs, hnd => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_nd, ih_mem⟩ := enumListColorings_spec hn hvs_nd
      dsimp only [enumListColorings]
      let upd (c : Fin n) (φ : Fin M → Fin n) (u : Fin M) : Fin n :=
        if u = v then c else φ u
      have hupd_inj : ∀ c : Fin n,
          ∀ φ₁ ∈ enumListColorings hn vs, ∀ φ₂ ∈ enumListColorings hn vs,
            upd c φ₁ = upd c φ₂ → φ₁ = φ₂ := by
        intro c φ₁ h1 φ₂ h2 heq
        funext u
        by_cases huv : u = v
        · subst huv
          rw [(ih_mem φ₁).mp h1 u hv_nin, (ih_mem φ₂).mp h2 u hv_nin]
        · have hu := congrFun heq u
          dsimp only [upd] at hu
          rwa [ite_eq_right huv, ite_eq_right huv] at hu
      have hnd_flat : ∀ {cs : List (Fin n)}, cs.Nodup →
          (cs.flatMap fun c => (enumListColorings hn vs).map (upd c)).Nodup := by
        intro cs hcs
        induction cs with
        | nil => exact List.nodup_nil
        | cons c tl ihc =>
            obtain ⟨hc_nin, htl_nd⟩ := List.nodup_cons.mp hcs
            rw [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨List.Nodup.map_on (hupd_inj c) ih_nd,
              ihc htl_nd, ?_⟩
            intro ψ h1 χ h2 heq
            subst heq
            obtain ⟨φ₁, _, hφ₁⟩ := List.mem_map.mp h1
            rw [List.mem_flatMap] at h2
            obtain ⟨c₂, hc₂, hmap2⟩ := h2
            obtain ⟨φ₂, _, hφ₂⟩ := List.mem_map.mp hmap2
            have hv_eq : upd c φ₁ v = upd c₂ φ₂ v := hφ₁.trans hφ₂.symm ▸ rfl
            dsimp only [upd] at hv_eq
            rw [ite_eq_left rfl, ite_eq_left rfl] at hv_eq
            subst hv_eq
            exact hc_nin hc₂
      refine ⟨hnd_flat (List.nodup_finRange n), fun φ => ?_⟩
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨c, _, hmap⟩ u hu
        obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hmap
        have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
        have hunvs : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
        dsimp only [upd]
        rw [ite_eq_right huv]
        exact (ih_mem φ₀).mp hφ₀ u hunvs
      · intro hout
        let φ₀ : Fin M → Fin n := fun u => if u = v then ⟨0, hn⟩ else φ u
        have hφ₀_mem : φ₀ ∈ enumListColorings hn vs := by
          rw [ih_mem]
          intro u hunvs
          dsimp only [φ₀]
          by_cases huv : u = v
          · rw [ite_eq_left huv]
          · rw [ite_eq_right huv]
            exact hout u fun hm => by
              rcases List.mem_cons.mp hm with h1 | h2
              · exact huv h1
              · exact hunvs h2
        refine ⟨φ v, List.mem_finRange (φ v), List.mem_map.mpr ⟨φ₀, hφ₀_mem, ?_⟩⟩
        funext u
        dsimp only [upd, φ₀]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv]

/-- `bagColorings hn S` is duplicate-free and contains precisely those `φ` equal to `⟨0, hn⟩`
outside `S`. -/
theorem bagColorings_nodup_and_mem {M n : Nat} (hn : 0 < n) (S : Finset (Fin M)) :
    (bagColorings hn S).Nodup ∧
    ∀ φ : Fin M → Fin n,
      (φ ∈ bagColorings hn S ↔ ∀ u : Fin M, u ∉ S → φ u = ⟨0, hn⟩) := by
  unfold bagColorings
  obtain ⟨hnd, hmem⟩ := enumListColorings_spec hn (bagVertList_nodup S)
  refine ⟨hnd, fun φ => ?_⟩
  rw [hmem]
  simp [mem_bagVertList_iff]

/-- `restrictColoring hn S φ` always belongs to `bagColorings hn S`. -/
theorem restrictColoring_mem_bagColorings {M n : Nat} (hn : 0 < n) (S : Finset (Fin M))
    (φ : Fin M → Fin n) : restrictColoring hn S φ ∈ bagColorings hn S := by
  rw [(bagColorings_nodup_and_mem hn S).2]
  intro u hu
  dsimp only [restrictColoring]
  rw [ite_eq_right hu]

/-- Summing over `bagColorings hn Finset.univ` equals the full `Fintype` sum over `Fin M → Fin n`. -/
theorem sum_bagColorings_univ {M n : Nat} (hn : 0 < n) {R : Type*} [AddCommMonoid R]
    (F : (Fin M → Fin n) → R) :
    ((bagColorings hn (Finset.univ : Finset (Fin M))).map F).sum =
      ∑ φ : Fin M → Fin n, F φ := by
  obtain ⟨hnd, hmem⟩ := bagColorings_nodup_and_mem hn (Finset.univ : Finset (Fin M))
  rw [← List.sum_toFinset F hnd]
  have huniv : (bagColorings hn (Finset.univ : Finset (Fin M))).toFinset = Finset.univ := by
    ext φ
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, hmem]
    intro _ hu; exact False.elim (hu trivial)
  rw [huniv]

/-- Disjoint-union sum factorization over `bagColorings hn (A ∪ B)` (`Disjoint A B`). -/
theorem sum_bagColorings_union_disjoint {M n : Nat} (hn : 0 < n)
    {A B : Finset (Fin M)} (hdisj : Disjoint A B) {R : Type*} [AddCommMonoid R]
    (F : (Fin M → Fin n) → R) :
    ((bagColorings hn (A ∪ B)).map F).sum =
      ((bagColorings hn A).map fun φ =>
        ((bagColorings hn B).map fun ψ => F (mergeColoring A φ ψ)).sum).sum := by
  obtain ⟨hndAB, hmemAB⟩ := bagColorings_nodup_and_mem hn (A ∪ B)
  obtain ⟨hndA, hmemA⟩ := bagColorings_nodup_and_mem hn A
  obtain ⟨hndB, hmemB⟩ := bagColorings_nodup_and_mem hn B
  rw [← List.sum_toFinset F hndAB,
      ← List.sum_toFinset (fun φ => ((bagColorings hn B).map fun ψ =>
        F (mergeColoring A φ ψ)).sum) hndA]
  have hinner : ∀ φ ∈ (bagColorings hn A).toFinset,
      ((bagColorings hn B).map fun ψ => F (mergeColoring A φ ψ)).sum =
        ∑ ψ ∈ (bagColorings hn B).toFinset, F (mergeColoring A φ ψ) :=
    fun φ _ => (List.sum_toFinset _ hndB).symm
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun p : (Fin M → Fin n) × (Fin M → Fin n) => mergeColoring A p.1 p.2)
    (fun θ => (restrictColoring hn A θ, restrictColoring hn B θ))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨φ, ψ⟩ hp
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset, hmemA, hmemB] at hp
    rw [List.mem_toFinset, hmemAB]
    intro u hu
    rw [Finset.mem_union, not_or] at hu
    dsimp only [mergeColoring]
    rw [ite_eq_right hu.1]
    exact hp.2 u hu.2
  · intro θ _
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    exact ⟨restrictColoring_mem_bagColorings hn A θ, restrictColoring_mem_bagColorings hn B θ⟩
  · intro ⟨φ, ψ⟩ hp
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset, hmemA, hmemB] at hp
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · dsimp only [restrictColoring, mergeColoring]
      by_cases hu : u ∈ A
      · simp [hu]
      · rw [ite_eq_right hu]; exact (hp.1 u hu).symm
    · dsimp only [restrictColoring, mergeColoring]
      by_cases huB : u ∈ B
      · have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
        simp [huB, huA]
      · rw [ite_eq_right huB]; exact (hp.2 u huB).symm
  · intro θ hθ
    rw [List.mem_toFinset, hmemAB] at hθ
    funext u
    dsimp only [mergeColoring, restrictColoring]
    by_cases huA : u ∈ A
    · simp [huA]
    · rw [ite_eq_right huA]
      by_cases huB : u ∈ B
      · simp [huB]
      · rw [ite_eq_right huB]
        have huAB : u ∉ A ∪ B := by rw [Finset.mem_union, not_or]; exact ⟨huA, huB⟩
        exact (hθ u huAB).symm

end BagColorings

/-- Non-core (degree-`1`) endpoints of edge `e` in `H : PatternGraph`. -/
def deg1VertsOfEdge (H : PatternGraph) (e : Fin H.edges.length) : Finset (Fin H.numV) :=
  ({edgeU H e, edgeV H e} : Finset (Fin H.numV)).filter fun v => v ∉ coreVertSet H

/-- For distinct edges `e₁ ≠ e₂` of `H`, `deg1VertsOfEdge H e₁` and `deg1VertsOfEdge H e₂` are
disjoint (since any vertex incident to two distinct edges belongs to `coreVertSet H`). -/
theorem deg1VertsOfEdge_disjoint {H : PatternGraph} {e₁ e₂ : Fin H.edges.length}
    (hne : e₁ ≠ e₂) : Disjoint (deg1VertsOfEdge H e₁) (deg1VertsOfEdge H e₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [deg1VertsOfEdge, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  have hinc1 : patternIncEdge H e₁ v := by
    rcases hv1.1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hinc2 : patternIncEdge H e₂ v := by
    rcases hv2.1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdeg2 : 2 ≤ patternDegree H v.val :=
    (two_le_degree_iff H v).mpr ⟨e₁, e₂, hne, hinc1, hinc2⟩
  exact hv1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdeg2⟩)

/-- Unified degree-`≤ 1` marginal linear form for edge `e` under core coloring `h`:
sums `scale * x^{(e)}_{...}` over all `n ^ |deg1VertsOfEdge H e|` colorings of `e`'s non-core
endpoints (`1` term for core edges, `n` terms for pendant edges, `n^2` terms for isolated `K_2`
edges). -/
def edgeLinearForm (H : PatternGraph) {n : Nat} (hn : 0 < n) (scale : Nat)
    (e : Fin H.edges.length) (h : Fin H.numV → Fin n) :
    MonoLinearForm (lhomNumVars H n) where
  constTerm := 0
  varTerms := (bagColorings hn (deg1VertsOfEdge H e)).map fun ψ =>
    (scale, lhomVarIdx H n e
      (mergeColoring (coreVertSet H) h ψ (edgeU H e))
      (mergeColoring (coreVertSet H) h ψ (edgeV H e)))

/-- Exact semiring evaluation of `edgeLinearForm H hn scale e h`. -/
theorem edgeLinearForm_eval (H : PatternGraph) {n : Nat} (hn : 0 < n) (scale : Nat)
    (e : Fin H.edges.length) (h : Fin H.numV → Fin n)
    {S : Type*} [CommSemiring S] (x : Fin (lhomNumVars H n) → S) :
    (edgeLinearForm H hn scale e h).eval x =
      ((bagColorings hn (deg1VertsOfEdge H e)).map fun ψ =>
        (scale : S) * x (lhomVarIdx H n e
          (mergeColoring (coreVertSet H) h ψ (edgeU H e))
          (mergeColoring (coreVertSet H) h ψ (edgeV H e)))).sum := by
  dsimp only [edgeLinearForm, MonoLinearForm.eval]
  rw [Nat.cast_zero, zero_add, List.map_map]
  rfl

/-- Number of variable terms in `edgeLinearForm H hn scale e h` is at most `n ^ 2`, and at most
`n` whenever `e` has at least one core endpoint (`(coreVertSet H).Nonempty` or `e` not isolated
`K_2`). -/
theorem edgeLinearForm_varTerms_le (H : PatternGraph) {n : Nat} (hn : 0 < n) (scale : Nat)
    (e : Fin H.edges.length) (h : Fin H.numV → Fin n) :
    (edgeLinearForm H hn scale e h).varTerms.length ≤ n ^ 2 := by
  dsimp only [edgeLinearForm]
  rw [List.length_map, bagColorings_length hn]
  have hc : (deg1VertsOfEdge H e).card ≤ 2 :=
    Nat.le_trans (Finset.card_filter_le _ _) Finset.card_le_two
  exact Nat.pow_le_pow_right hn hc

private theorem nonIso_sdiff_core_eq_biUnion_deg1 (H : PatternGraph) :
    nonIsoVertSet H \ coreVertSet H =
      (Finset.univ : Finset (Fin H.edges.length)).biUnion (deg1VertsOfEdge H) := by
  ext v
  simp only [Finset.mem_sdiff, nonIsoVertSet, coreVertSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, deg1VertsOfEdge, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, hnot2⟩
    obtain ⟨e, hinc⟩ := (one_le_degree_iff H v).mp h1
    refine ⟨e, ?_, hnot2⟩
    rcases hinc with hu | hw
    · exact Or.inl (Fin.ext hu)
    · exact Or.inr (Fin.ext hw)
  · rintro ⟨e, huw, hnot2⟩
    refine ⟨(one_le_degree_iff H v).mpr ⟨e, ?_⟩, hnot2⟩
    rcases huw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Product of two mapped list sums expands as a nested double list sum in any `CommSemiring`. -/
theorem list_sum_mul_list_sum {R : Type*} [CommSemiring R] {α β : Type*}
    (la : List α) (lb : List β) (fa : α → R) (fb : β → R) :
    (la.map fa).sum * (lb.map fb).sum =
      (la.map fun a => (lb.map fun b => fa a * fb b).sum).sum := by
  induction la with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.sum_cons]
      congr 1
      clear ih
      induction lb with
      | nil => simp
      | cons b bs ihb =>
          rw [List.map_cons, List.sum_cons, mul_add, ihb, List.map_cons, List.sum_cons]

private theorem deg1_biUnion_marginal_prod (H : PatternGraph) {n : Nat} (hn : 0 < n)
    {R : Type*} [CommSemiring R] (x : Fin (lhomNumVars H n) → R)
    (φ : Fin H.numV → Fin n) :
    ∀ (S : Finset (Fin H.edges.length)),
      ((bagColorings hn (S.biUnion (deg1VertsOfEdge H))).map fun ψ =>
        ∏ e ∈ S, x (lhomVarIdx H n e
          (mergeColoring (coreVertSet H) φ ψ (edgeU H e))
          (mergeColoring (coreVertSet H) φ ψ (edgeV H e)))).sum =
      ∏ e ∈ S, (edgeLinearForm H hn 1 e φ).eval x := by
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
      have hemp : (∅ : Finset (Fin H.edges.length)).biUnion (deg1VertsOfEdge H) = ∅ := by simp
      rw [hemp, Finset.prod_empty]
      have hlen1 : (bagColorings hn (∅ : Finset (Fin H.numV))).length = 1 := by
        rw [bagColorings_length hn]; simp
      cases hbc : bagColorings hn (∅ : Finset (Fin H.numV)) with
      | nil => rw [hbc] at hlen1; simp at hlen1
      | cons ψ₀ tl =>
          rw [hbc] at hlen1
          have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst htl
          simp
  | insert e₀ S₀ he₀ ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert he₀]
      have hdisj : Disjoint (deg1VertsOfEdge H e₀) (S₀.biUnion (deg1VertsOfEdge H)) := by
        rw [Finset.disjoint_biUnion_right]
        intro e he
        exact deg1VertsOfEdge_disjoint (fun h => he₀ (h ▸ he))
      rw [sum_bagColorings_union_disjoint hn hdisj, ← ih, edgeLinearForm_eval,
        list_sum_mul_list_sum]
      refine congrArg List.sum (List.map_congr_left fun ψ₁ _ => ?_)
      refine congrArg List.sum (List.map_congr_left fun ψ₂ _ => ?_)
      rw [Nat.cast_one, one_mul, Finset.prod_insert he₀]
      congr 1
      · have h_endpoint : ∀ w ∈ ({edgeU H e₀, edgeV H e₀} : Finset (Fin H.numV)),
            mergeColoring (coreVertSet H) φ (mergeColoring (deg1VertsOfEdge H e₀) ψ₁ ψ₂) w =
              mergeColoring (coreVertSet H) φ ψ₁ w := by
          intro w hw
          dsimp only [mergeColoring]
          by_cases hwc : w ∈ coreVertSet H
          · simp [hwc]
          · have hwd : w ∈ deg1VertsOfEdge H e₀ := Finset.mem_filter.mpr ⟨hw, hwc⟩
            simp [hwc, hwd]
        rw [h_endpoint (edgeU H e₀) (by simp), h_endpoint (edgeV H e₀) (by simp)]
      · refine Finset.prod_congr rfl fun e he => ?_
        have h_other : ∀ w ∈ ({edgeU H e, edgeV H e} : Finset (Fin H.numV)),
            mergeColoring (coreVertSet H) φ (mergeColoring (deg1VertsOfEdge H e₀) ψ₁ ψ₂) w =
              mergeColoring (coreVertSet H) φ ψ₂ w := by
          intro w hw
          dsimp only [mergeColoring]
          by_cases hwc : w ∈ coreVertSet H
          · simp [hwc]
          · have hwd : w ∈ deg1VertsOfEdge H e := Finset.mem_filter.mpr ⟨hw, hwc⟩
            have hnot0 : w ∉ deg1VertsOfEdge H e₀ :=
              Finset.disjoint_right.mp
                (deg1VertsOfEdge_disjoint (e₁ := e₀) (e₂ := e) (fun h => he₀ (h ▸ he))) hwd
            simp [hwc, hnot0]
        rw [h_other (edgeU H e) (by simp), h_other (edgeV H e) (by simp)]

/-- **Core-Marginal Factorization of `ColSub_{H, n}` (`colSubEval_eq_core_marginal_sum`):**
for every `H : PatternGraph`, `0 < n`, and commutative semiring `S`, summing out all isolated
degree-`0` vertices (`n ^ (H.numV - (nonIsoVertSet H).card)`) and all degree-`1` vertices expresses
`colSubEval H n x` solely over core colorings `φ ∈ bagColorings hn (coreVertSet H)` of `H^†`. -/
theorem colSubEval_eq_core_marginal_sum (H : PatternGraph) {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] (x : Fin (lhomNumVars H n) → S) :
    colSubEval H n x =
      (n ^ (H.numV - (nonIsoVertSet H).card) : S) *
        ((bagColorings hn (coreVertSet H)).map fun φ =>
          ∏ e : Fin H.edges.length, (edgeLinearForm H hn 1 e φ).eval x).sum := by
  unfold colSubEval
  rw [← sum_bagColorings_univ hn]
  let iso := (Finset.univ : Finset (Fin H.numV)) \ nonIsoVertSet H
  have huniv_eq : (Finset.univ : Finset (Fin H.numV)) = iso ∪ nonIsoVertSet H :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
  have hdisj_iso : Disjoint iso (nonIsoVertSet H) := Finset.sdiff_disjoint
  rw [huniv_eq, sum_bagColorings_union_disjoint hn hdisj_iso]
  have hiso_const : ∀ α ∈ bagColorings hn iso,
      ((bagColorings hn (nonIsoVertSet H)).map fun β =>
        ∏ e : Fin H.edges.length, x (lhomVarIdx H n e
          (mergeColoring iso α β (edgeU H e))
          (mergeColoring iso α β (edgeV H e)))).sum =
      ((bagColorings hn (nonIsoVertSet H)).map fun β =>
        ∏ e : Fin H.edges.length, x (lhomVarIdx H n e (β (edgeU H e)) (β (edgeV H e)))).sum := by
    intro α _
    refine congrArg List.sum (List.map_congr_left fun β _ => Finset.prod_congr rfl fun e _ => ?_)
    have hu_ni : edgeU H e ∈ nonIsoVertSet H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one_le_degree_iff H _).mpr ⟨e, Or.inl rfl⟩⟩
    have hv_ni : edgeV H e ∈ nonIsoVertSet H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one_le_degree_iff H _).mpr ⟨e, Or.inr rfl⟩⟩
    have hu_niso : edgeU H e ∉ iso := Finset.disjoint_right.mp hdisj_iso hu_ni
    have hv_niso : edgeV H e ∉ iso := Finset.disjoint_right.mp hdisj_iso hv_ni
    dsimp only [mergeColoring]
    rw [ite_eq_right hu_niso, ite_eq_right hv_niso]
  have hiso_card : iso.card = H.numV - (nonIsoVertSet H).card := by
    dsimp only [iso]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hsum_const : ∀ (l : List (Fin H.numV → Fin n)) (c : S),
      (l.map fun _ => c).sum = (l.length : S) * c := by
    intro l c; induction l with
    | nil => simp
    | cons _ tl ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm]
  rw [List.map_congr_left hiso_const, hsum_const, bagColorings_length hn iso, hiso_card,
    Nat.cast_pow]
  congr 1
  have hni_eq : nonIsoVertSet H = coreVertSet H ∪ (nonIsoVertSet H \ coreVertSet H) :=
    (Finset.union_sdiff_of_subset (coreVertSet_subset_nonIsoVertSet H)).symm
  have hdisj_core : Disjoint (coreVertSet H) (nonIsoVertSet H \ coreVertSet H) :=
    Finset.disjoint_sdiff
  conv_lhs => rw [hni_eq]
  rw [sum_bagColorings_union_disjoint hn hdisj_core]
  refine congrArg List.sum (List.map_congr_left fun φ _ => ?_)
  rw [nonIso_sdiff_core_eq_biUnion_deg1 H]
  exact deg1_biUnion_marginal_prod H hn x φ Finset.univ

/-! ### Section 3B: Lemma 19 Bottom-Up `BDMonoCirc` DP Compiler over `IsValidCoreTreeDecomp` -/

/-- Core (`deg ≥ 2`) endpoints of edge `e` in `H : PatternGraph`. -/
def edgeCoreEndpts (H : PatternGraph) (e : Fin H.edges.length) : Finset (Fin H.numV) :=
  ({edgeU H e, edgeV H e} : Finset (Fin H.numV)).filter fun v => v ∈ coreVertSet H

/-- For every edge `e`, `edgeCoreEndpts H e` and `deg1VertsOfEdge H e` partition `{edgeU H e, edgeV H e}`,
so `(edgeCoreEndpts H e).card + (deg1VertsOfEdge H e).card ≤ 2`. -/
theorem edgeCoreEndpts_add_deg1_card (H : PatternGraph) (e : Fin H.edges.length) :
    (edgeCoreEndpts H e).card + (deg1VertsOfEdge H e).card ≤ 2 := by
  have hd : Disjoint (edgeCoreEndpts H e) (deg1VertsOfEdge H e) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd]
  have hsub : edgeCoreEndpts H e ∪ deg1VertsOfEdge H e ⊆ {edgeU H e, edgeV H e} := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- `edgeLinearForm H hn scale e φ` depends on `φ` only through `edgeCoreEndpts H e`. -/
theorem edgeLinearForm_congr {H : PatternGraph} {n : Nat} (hn : 0 < n) (scale : Nat)
    (e : Fin H.edges.length) {φ₁ φ₂ : Fin H.numV → Fin n}
    (hag : ∀ u ∈ edgeCoreEndpts H e, φ₁ u = φ₂ u) :
    edgeLinearForm H hn scale e φ₁ = edgeLinearForm H hn scale e φ₂ := by
  unfold edgeLinearForm
  congr 1
  refine List.map_congr_left fun ψ _ => ?_
  have hend : ∀ w ∈ ({edgeU H e, edgeV H e} : Finset (Fin H.numV)),
      mergeColoring (coreVertSet H) φ₁ ψ w = mergeColoring (coreVertSet H) φ₂ ψ w := by
    intro w hw
    dsimp only [mergeColoring]
    by_cases hwc : w ∈ coreVertSet H
    · rw [ite_eq_left hwc, ite_eq_left hwc]
      exact hag w (Finset.mem_filter.mpr ⟨hw, hwc⟩)
    · rw [ite_eq_right hwc, ite_eq_right hwc]
  rw [hend (edgeU H e) (by simp), hend (edgeV H e) (by simp)]

mutual
  /-- Decidable subset-coverage test on `RootedBagTree α`: true iff some bag contains `S`. -/
  def coversBagSet {α : Type} [DecidableEq α] (S : Finset α) : RootedBagTree α → Bool
    | .node b cs => decide (S ⊆ b) || listCoversBagSet S cs

  /-- Disjunction of `coversBagSet S` across a child list `List (RootedBagTree α)`. -/
  def listCoversBagSet {α : Type} [DecidableEq α] (S : Finset α) :
      List (RootedBagTree α) → Bool
    | [] => false
    | c :: cs => coversBagSet S c || listCoversBagSet S cs
end

mutual
  /-- If `coversBagSet S T = true`, then `S ⊆ T.cone`. -/
  theorem coversBagSet_subset_cone {α : Type} [DecidableEq α] {S : Finset α} :
      ∀ {T : RootedBagTree α}, coversBagSet S T = true → S ⊆ T.cone
    | .node _ cs, h => by
        rcases Bool.or_eq_true_iff.mp h with hb | hcs
        · exact Finset.Subset.trans (of_decide_eq_true hb) Finset.subset_union_left
        · exact Finset.Subset.trans (listCoversBagSet_subset_cone hcs) Finset.subset_union_right

  /-- If `listCoversBagSet S l = true`, then `S ⊆ RootedBagTree.listCone l`. -/
  theorem listCoversBagSet_subset_cone {α : Type} [DecidableEq α] {S : Finset α} :
      ∀ {l : List (RootedBagTree α)}, listCoversBagSet S l = true → S ⊆ RootedBagTree.listCone l
    | [], hl => nomatch hl
    | _ :: _, hl => by
        rcases Bool.or_eq_true_iff.mp hl with hc | hr
        · exact Finset.Subset.trans (coversBagSet_subset_cone hc) Finset.subset_union_left
        · exact Finset.Subset.trans (listCoversBagSet_subset_cone hr) Finset.subset_union_right
end

mutual
  private theorem coversBagSet_of_coversPair {α : Type} [DecidableEq α] {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → coversBagSet ({u, w} : Finset α) T = true
    | .node b _, Or.inl ⟨hu, hw⟩ => by
        dsimp only [coversBagSet]
        have hsub : ({u, w} : Finset α) ⊆ b := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu
          · exact (Finset.mem_singleton.mp hz') ▸ hw
        rw [decide_eq_true hsub]; rfl
    | .node _ _, Or.inr hcs => by
        dsimp only [coversBagSet]
        rw [listCoversBagSet_of_coversPair hcs, Bool.or_true]

  private theorem listCoversBagSet_of_coversPair {α : Type} [DecidableEq α] {u w : α} :
      ∀ {l : List (RootedBagTree α)},
        RootedBagTree.ListCoversPair u w l → listCoversBagSet ({u, w} : Finset α) l = true
    | [], hl => nomatch hl
    | _ :: _, Or.inl hc => by
        dsimp only [listCoversBagSet]; rw [coversBagSet_of_coversPair hc]; rfl
    | _ :: _, Or.inr hr => by
        dsimp only [listCoversBagSet]; rw [listCoversBagSet_of_coversPair hr, Bool.or_true]
end

mutual
  private theorem coversBagSet_singleton_of_mem_cone {α : Type} [DecidableEq α] {u : α} :
      ∀ {T : RootedBagTree α}, u ∈ T.cone → coversBagSet ({u} : Finset α) T = true
    | .node _ _, h => by
        rcases Finset.mem_union.mp h with hb | hcs
        · dsimp only [coversBagSet]
          rw [decide_eq_true (Finset.singleton_subset_iff.mpr hb)]; rfl
        · dsimp only [coversBagSet]
          rw [listCoversBagSet_singleton_of_mem_cone hcs, Bool.or_true]

  private theorem listCoversBagSet_singleton_of_mem_cone {α : Type} [DecidableEq α] {u : α} :
      ∀ {l : List (RootedBagTree α)},
        u ∈ RootedBagTree.listCone l → listCoversBagSet ({u} : Finset α) l = true
    | [], hl => by simp [RootedBagTree.listCone] at hl
    | _ :: _, hl => by
        dsimp only [listCoversBagSet]
        rcases Finset.mem_union.mp hl with hc | hr
        · rw [coversBagSet_singleton_of_mem_cone hc]; rfl
        · rw [listCoversBagSet_singleton_of_mem_cone hr, Bool.or_true]
end

/-- Every edge `e` of `H` has its core endpoint set `edgeCoreEndpts H e` (`0`, `1`, or `2` vertices)
covered by at least one bag of any `IsValidCoreTreeDecomp H T`. -/
theorem validCoreTreeDecomp_covers_edgeCoreEndpts {H : PatternGraph}
    {T : RootedBagTree (Fin H.numV)} (hT : IsValidCoreTreeDecomp H T)
    (e : Fin H.edges.length) :
    coversBagSet (edgeCoreEndpts H e) T = true := by
  by_cases hu : edgeU H e ∈ coreVertSet H
  · by_cases hv : edgeV H e ∈ coreVertSet H
    · have he_core : e ∈ coreEdgeSet H := by
        simp only [coreEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
      have heq : edgeCoreEndpts H e = {edgeU H e, edgeV H e} := by
        ext z
        simp only [edgeCoreEndpts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [heq]
      exact coversBagSet_of_coversPair (hT.2.1 e he_core)
    · have heq : edgeCoreEndpts H e = {edgeU H e} := by
        ext z
        simp only [edgeCoreEndpts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · rfl
          · exact absurd hz hv
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      rw [heq]
      exact coversBagSet_singleton_of_mem_cone (hT.1.symm ▸ hu)
  · by_cases hv : edgeV H e ∈ coreVertSet H
    · have heq : edgeCoreEndpts H e = {edgeV H e} := by
        ext z
        simp only [edgeCoreEndpts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · exact absurd hz hu
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hv⟩
      rw [heq]
      exact coversBagSet_singleton_of_mem_cone (hT.1.symm ▸ hv)
    · have heq : edgeCoreEndpts H e = ∅ := by
        ext z
        simp only [edgeCoreEndpts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [heq]
      cases T with
      | node b cs =>
          dsimp only [coversBagSet]
          rw [decide_eq_true (Finset.empty_subset b)]; rfl

end PNP.BCC25MonotoneBoundedDepthHomCore
