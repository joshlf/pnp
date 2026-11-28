import PNP.PudlakRealMonotoneCore
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Pudlák (1997) Real Monotone Circuit Lower Bound & Exponential Cutting Planes Lower Bound

This module completes the unconditional exponential lower bound for the Cutting Planes
(`CP`) propositional proof system by formalizing Pudlák's (1997) monotone real circuit
approximation method on `Clique–Coloring` and composing it with `cp_extracts_monotone_real_interpolant`
from `PNP.PudlakRealMonotoneCore`:

1. **Weighted Real Approximators & Sunflower Plucking over `ℚ`:**
   - Represents an approximator to a real-valued monotone wire as a triple
     `RealApprox n` (`base : ℚ`, `supp : Finset (Finset (Fin n))`, `weight : Finset (Fin n) → ℚ`),
     evaluated via `Finset.fold max` (`evalPos` on `k`-cliques and `evalNeg` on
     `(k - 1)`-colorings).
   - Extends Erdős–Rado sunflower plucking (`PNP.MonotoneKWAndRazborovBarrier.erdos_rado_sunflower`)
     to weighted real approximators (`RealPluckChain`, `exists_realPluckChain`): given a
     `(p + 1)`-sunflower, dropping the core yields a `p`-sunflower `T` with `core ∉ T`;
     replacing a minimum-weight petal `Xmin ∈ T` by `(core, max (w core) (w Xmin))`
     strictly decreases the integer potential `∑ X ∈ F, (X.card + 1)`, introduces **zero**
     positive error on cliques (`RealPluckChain.pos_mono`), and charges every negative error
     to `badColoringsForPluck T core` (`≤ (1 / 2 ^ p)` fraction of all `(k - 1) ^ n` colorings
     via `card_badColoringsForPluck_le`).

2. **Pudlák (1997) Theorem 5 — `2 ^ Ω(n ^ (1/8))` Lower Bound for Monotone Real Circuits:**
   - Approximates unary monotone gates with zero error and binary monotone gates with at
     most `(m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` clique errors and
     `(ℓ + 1) * (m' + 1) ^ 2 * (k - 1) ^ n / 2 ^ p` coloring errors per gate.
   - Derives the exact `Nat` master dichotomy (`monotone_real_circuit_master_bound`),
     the explicit `2 ^ Ω(n ^ (1/8))` exponential lower bound
     (`monotone_real_circuit_clique_coloring_exp_lb`), and the superpolynomial lower bound
     (`monotone_real_circuit_clique_coloring_superpoly`) for every `MonotoneRealCircuit (n * n)`
     strictly separating `k`-cliques from `(k - 1)`-colorings.

3. **Unconditional Cutting Planes Lower Bound, `PHP` Separation, & Synthesis:**
   - Proves `cliqueColoringSplitCNF_maxZLiterals_le_one`, giving a `≤ π.size + 1`-gate
     monotone real interpolant for every Cutting Planes refutation of
     `cliqueColoringSplitCNF n k`.
   - Composes feasible interpolation with `monotone_real_circuit_clique_coloring_exp_lb` to
     prove unconditionally that every Cutting Planes refutation of `cliqueColoringSplitCNF`
     requires size `≥ 2 ^ Ω(n ^ (1/8))` (`cutting_planes_clique_coloring_exp_lower_bound`)
     and superpolynomial size (`cutting_planes_clique_coloring_superpoly_lower_bound`).
   - Re-exports the `O(n ^ 3)` Cutting Planes `PHP` refutation (`cutting_planes_proves_php_poly_size`),
     exponential separation from Tree Resolution (`cutting_planes_exponentially_separates_from_treeRes`),
     and `cp_p_simulates_dagRes`, bundling all results in `pudlak_cutting_planes_synthesis`.

## References

- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and
  monotone computations*, Journal of Symbolic Logic 62(3), 981–998.
- Alexander A. Razborov (1985), *Lower bounds on the monotone complexity of some
  Boolean functions*, Doklady Akademii Nauk SSSR 281, 798–801.
- Noga Alon and Ravi B. Boppana (1987), *The monotone circuit complexity of Boolean
  functions*, Combinatorica 7(1), 1–22.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakCuttingPlanesLowerBound

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore

/-! ## Section 1: Finite Maximum Combinators & Weighted Real Approximators -/

/-- Maximum of `base` and `w a` across all `a ∈ F` in `ℚ`. -/
def evalMax {α : Type*} (base : ℚ) (w : α → ℚ) (F : Finset α) : ℚ :=
  F.fold max base w

/-- `evalMax` on the empty finset equals `base`. -/
@[simp] theorem evalMax_empty {α : Type*} (base : ℚ) (w : α → ℚ) :
    evalMax base w ∅ = base := by
  simp [evalMax]

/-- Inserting a fresh element `a ∉ F` updates `evalMax` by `max (w a)`. -/
theorem evalMax_insert {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ)
    {a : α} {F : Finset α} (ha : a ∉ F) :
    evalMax base w (insert a F) = max (w a) (evalMax base w F) := by
  simp [evalMax, Finset.fold_insert ha]

/-- `base` is always a lower bound on `evalMax base w F`. -/
theorem le_evalMax_base {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ) (F : Finset α) :
    base ≤ evalMax base w F := by
  induction F using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [evalMax_insert base w ha]
      exact le_trans ih (le_max_right _ _)

/-- Every `a ∈ F` satisfies `w a ≤ evalMax base w F`. -/
theorem le_evalMax_of_mem {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ)
    {F : Finset α} {a : α} (ha : a ∈ F) :
    w a ≤ evalMax base w F := by
  induction F using Finset.induction with
  | empty => exact False.elim (Finset.notMem_empty a ha)
  | insert b s hb ih =>
      rw [evalMax_insert base w hb]
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_max_left _ _
      · exact le_trans (ih has) (le_max_right _ _)

/-- Universal upper-bound characterization of `evalMax`. -/
theorem evalMax_le_iff {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ) (F : Finset α) (r : ℚ) :
    evalMax base w F ≤ r ↔ base ≤ r ∧ ∀ a ∈ F, w a ≤ r := by
  induction F using Finset.induction with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [evalMax_insert base w ha, max_le_iff, ih]
      constructor
      · rintro ⟨hwa, hb, hs⟩
        refine ⟨hb, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hwa
        · exact hs x hxs
      · rintro ⟨hb, hall⟩
        exact ⟨hall a (Finset.mem_insert_self a s), hb,
          fun x hx => hall x (Finset.mem_insert_of_mem hx)⟩

/-- Attainment property: `evalMax base w F` equals either `base` or `w a` for some `a ∈ F`. -/
theorem evalMax_attained {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ) (F : Finset α) :
    evalMax base w F = base ∨ ∃ a ∈ F, evalMax base w F = w a := by
  induction F using Finset.induction with
  | empty => exact Or.inl (evalMax_empty base w)
  | insert a s ha ih =>
      rw [evalMax_insert base w ha]
      rcases le_total (w a) (evalMax base w s) with hle | hge
      · rw [max_eq_right hle]
        rcases ih with hb | ⟨b, hbs, heq⟩
        · exact Or.inl hb
        · exact Or.inr ⟨b, Finset.mem_insert_of_mem hbs, heq⟩
      · rw [max_eq_left hge]
        exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

/-- Applying a non-decreasing function `f : ℚ → ℚ` commutes with `evalMax`. -/
theorem evalMax_map_mono {α : Type*} [DecidableEq α] (f : ℚ → ℚ)
    (hf : ∀ a b : ℚ, a ≤ b → f a ≤ f b) (base : ℚ) (w : α → ℚ) (F : Finset α) :
    evalMax (f base) (fun a => f (w a)) F = f (evalMax base w F) := by
  induction F using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [evalMax_insert (f base) (fun a => f (w a)) ha, evalMax_insert base w ha, ih]
      rcases le_total (w a) (evalMax base w s) with hle | hge
      · rw [max_eq_right hle, max_eq_right (hf _ _ hle)]
      · rw [max_eq_left hge, max_eq_left (hf _ _ hge)]

/-- Every nonempty `Finset` admits an element minimizing `w : α → ℚ`. -/
theorem finset_exists_min_weight {α : Type*} [DecidableEq α]
    (T : Finset α) (hT : T.Nonempty) (w : α → ℚ) :
    ∃ a ∈ T, ∀ b ∈ T, w a ≤ w b := by
  induction T using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hT)
  | insert a s ha ih =>
      by_cases hse : s.Nonempty
      · obtain ⟨m, hms, hmin⟩ := ih hse
        rcases le_total (w a) (w m) with hle | hge
        · refine ⟨a, Finset.mem_insert_self a s, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact le_refl _
          · exact le_trans hle (hmin b hbs)
        · refine ⟨m, Finset.mem_insert_of_mem hms, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hge
          · exact hmin b hbs
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        refine ⟨a, Finset.mem_singleton_self a, fun b hb => ?_⟩
        rw [Finset.mem_singleton.mp hb]

/-- Weighted real approximator over `n` vertices: a base floor value `base : ℚ`, a finite
support family `supp` of small vertex subsets, and a weight function `weight`. -/
structure RealApprox (n : Nat) where
  base : ℚ
  supp : Finset (Finset (Fin n))
  weight : Finset (Fin n) → ℚ

/-- Evaluate a `RealApprox n` on a clique `K`: maximum of `base` and `weight X` over `X ∈ supp`
with `X ⊆ K`. -/
def RealApprox.evalPos {n : Nat} (Φ : RealApprox n) (K : Finset (Fin n)) : ℚ :=
  evalMax Φ.base Φ.weight (Φ.supp.filter (fun X => X ⊆ K))

/-- Evaluate a `RealApprox n` on a `c`-coloring `col`: maximum of `base` and `weight X` over
`X ∈ supp` that are rainbow under `col`. -/
def RealApprox.evalNeg {n c : Nat} (Φ : RealApprox n) (col : Fin n → Fin c) : ℚ :=
  evalMax Φ.base Φ.weight (Φ.supp.filter (fun X => isRainbow col X))

/-- Validity of a `RealApprox n`: support size `≤ sunflowerThreshold ℓ (p + 1)` and every
supported vertex subset has cardinality `≤ ℓ`. -/
def ValidRealApprox {n : Nat} (ℓ p : Nat) (Φ : RealApprox n) : Prop :=
  Φ.supp.card ≤ sunflowerThreshold ℓ (p + 1) ∧ ∀ X ∈ Φ.supp, X.card ≤ ℓ

/-- Integer termination potential `∑ X ∈ F, (X.card + 1)` for weighted sunflower plucking. -/
def approxPotential {n : Nat} (F : Finset (Finset (Fin n))) : Nat :=
  ∑ X ∈ F, (X.card + 1)

/-- Potential is bounded by `F.card * (ℓ + 1)` when every `X ∈ F` has `X.card ≤ ℓ`. -/
theorem approxPotential_le {n ℓ : Nat} {F : Finset (Finset (Fin n))}
    (hsize : ∀ X ∈ F, X.card ≤ ℓ) :
    approxPotential F ≤ F.card * (ℓ + 1) := by
  dsimp only [approxPotential]
  calc
    ∑ X ∈ F, (X.card + 1) ≤ ∑ _X ∈ F, (ℓ + 1) :=
      Finset.sum_le_sum fun X hX => Nat.succ_le_succ (hsize X hX)
    _ = F.card * (ℓ + 1) := by simp

/-- Single weighted plucking update: replace minimum-weight petal `Xmin` by `core` with
weight `max (old weight core) (weight Xmin)` (or `weight Xmin` if `core ∉ Φ.supp`). -/
def pluckUpdate {n : Nat} (Φ : RealApprox n) (core Xmin : Finset (Fin n)) : RealApprox n :=
  { base := Φ.base
    supp := insert core (Φ.supp.erase Xmin)
    weight := fun Z =>
      if Z = core then
        if core ∈ Φ.supp then max (Φ.weight core) (Φ.weight Xmin) else Φ.weight Xmin
      else Φ.weight Z }

/-- Witness trace of weighted sunflower plucking from `Φ` to `Φ'` in `steps` steps,
accumulating the union `bads` of per-step false-positive coloring sets. -/
inductive RealPluckChain {n : Nat} (c ℓ p : Nat) :
    RealApprox n → RealApprox n → Nat → Finset (Fin n → Fin c) → Prop where
  | refl (Φ : RealApprox n) : RealPluckChain c ℓ p Φ Φ 0 ∅
  | step {Φ Φ' : RealApprox n} {T : Finset (Finset (Fin n))}
      {core Xmin : Finset (Fin n)} {steps : Nat} {bads : Finset (Fin n → Fin c)}
      (hTF : T ⊆ Φ.supp) (hTcard : T.card = p) (hsun : IsSunflower T core)
      (hcoreNotT : core ∉ T) (hXminT : Xmin ∈ T)
      (hmin : ∀ X ∈ T, Φ.weight Xmin ≤ Φ.weight X)
      (hrest : RealPluckChain c ℓ p (pluckUpdate Φ core Xmin) Φ' steps bads) :
      RealPluckChain c ℓ p Φ Φ' (steps + 1) (badColoringsForPluck T core ∪ bads)

/-- Single weighted pluck step never decreases `evalPos` on any clique `K` (zero positive error). -/
theorem pluckUpdate_pos_mono {n : Nat} {Φ : RealApprox n} {core Xmin : Finset (Fin n)}
    (hcoreSub : core ⊆ Xmin) (K : Finset (Fin n)) :
    Φ.evalPos K ≤ (pluckUpdate Φ core Xmin).evalPos K := by
  dsimp only [RealApprox.evalPos]
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base _ _ _, fun X hX => ?_⟩
  have ⟨hXsupp, hXK⟩ := Finset.mem_filter.mp hX
  by_cases hXeq : X = Xmin
  · subst hXeq
    have hcore_mem : core ∈ (pluckUpdate Φ core X).supp.filter (fun Z => Z ⊆ K) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self core _, Finset.Subset.trans hcoreSub hXK⟩
    have hw_le : Φ.weight X ≤ (pluckUpdate Φ core X).weight core := by
      dsimp only [pluckUpdate]
      simp only [↓reduceIte]
      split_ifs
      · exact le_max_right _ _
      · exact le_refl _
    exact le_trans hw_le (le_evalMax_of_mem _ _ hcore_mem)
  · have hX_in : X ∈ (pluckUpdate Φ core Xmin).supp.filter (fun Z => Z ⊆ K) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXeq, hXsupp⟩), hXK⟩
    have hw_le : Φ.weight X ≤ (pluckUpdate Φ core Xmin).weight X := by
      dsimp only [pluckUpdate]
      by_cases hXc : X = core
      · subst hXc
        simp only [hXsupp, ↓reduceIte]
        exact le_max_left _ _
      · simp only [hXc, ↓reduceIte, le_refl]
    exact le_trans hw_le (le_evalMax_of_mem _ _ hX_in)

/-- Any coloring where a single weighted pluck step strictly increases `evalNeg` belongs
to `badColoringsForPluck T core`. -/
theorem pluckUpdate_neg_err_mem {n c : Nat} {Φ : RealApprox n}
    {T : Finset (Finset (Fin n))} {core Xmin : Finset (Fin n)}
    (hTF : T ⊆ Φ.supp) (hmin : ∀ X ∈ T, Φ.weight Xmin ≤ Φ.weight X)
    (col : Fin n → Fin c)
    (hlt : Φ.evalNeg col < (pluckUpdate Φ core Xmin).evalNeg col) :
    col ∈ badColoringsForPluck T core := by
  have hatt := evalMax_attained (pluckUpdate Φ core Xmin).base (pluckUpdate Φ core Xmin).weight
    ((pluckUpdate Φ core Xmin).supp.filter (fun Z => isRainbow col Z))
  rcases hatt with hbase | ⟨Z, hZfilt, hZeq⟩
  · exfalso
    have hle : (pluckUpdate Φ core Xmin).base ≤ Φ.evalNeg col := le_evalMax_base _ _ _
    have heq : (pluckUpdate Φ core Xmin).evalNeg col = (pluckUpdate Φ core Xmin).base := hbase
    rw [heq] at hlt
    exact not_lt_of_ge hle hlt
  · have ⟨hZsupp, hZrain⟩ := Finset.mem_filter.mp hZfilt
    have hZlt : Φ.evalNeg col < (pluckUpdate Φ core Xmin).weight Z := hZeq ▸ hlt
    have hZcore : Z = core := by
      by_contra hne
      have hZold : Z ∈ Φ.supp := (Finset.mem_erase.mp
        ((Finset.mem_insert.mp hZsupp).resolve_left hne)).2
      have hw_eq : (pluckUpdate Φ core Xmin).weight Z = Φ.weight Z := by
        dsimp only [pluckUpdate]; simp only [hne, ↓reduceIte]
      rw [hw_eq] at hZlt
      have hle : Φ.weight Z ≤ Φ.evalNeg col :=
        le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hZold, hZrain⟩)
      exact not_lt_of_ge hle hZlt
    subst hZcore
    have hXmin_gt : Φ.evalNeg col < Φ.weight Xmin := by
      dsimp only [pluckUpdate] at hZlt
      simp only [↓reduceIte] at hZlt
      split_ifs at hZlt with hcoreIn
      · rcases lt_max_iff.mp hZlt with h1 | h2
        · exfalso
          have hle : Φ.weight Z ≤ Φ.evalNeg col :=
            le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hcoreIn, hZrain⟩)
          exact not_lt_of_ge hle h1
        · exact h2
      · exact hZlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ col, hZrain, fun X hXT hXrain => ?_⟩
    have hle : Φ.weight X ≤ Φ.evalNeg col :=
      le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hTF hXT, hXrain⟩)
    exact not_lt_of_ge (le_trans (hmin X hXT) hle) hXmin_gt

/-- Weighted pluck chains introduce zero positive error on cliques. -/
theorem RealPluckChain.pos_mono {n c ℓ p : Nat} (hp : 2 ≤ p)
    {Φ Φ' : RealApprox n} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : RealPluckChain c ℓ p Φ Φ' steps bads) (K : Finset (Fin n)) :
    Φ.evalPos K ≤ Φ'.evalPos K := by
  induction hch with
  | refl _ => exact le_refl _
  | @step Φ Φ' T core Xmin steps bads _ hTcard hsun _ hXminT _ _ ih =>
      have hsub := core_subset_of_isSunflower (by omega) hsun hXminT
      exact le_trans (pluckUpdate_pos_mono hsub K) ih

/-- Any coloring where a weighted pluck chain strictly increases `evalNeg` belongs to `bads`. -/
theorem RealPluckChain.neg_err_mem {n c ℓ p : Nat}
    {Φ Φ' : RealApprox n} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : RealPluckChain c ℓ p Φ Φ' steps bads) (col : Fin n → Fin c)
    (hlt : Φ.evalNeg col < Φ'.evalNeg col) : col ∈ bads := by
  induction hch with
  | refl _ => exact False.elim (lt_irrefl _ hlt)
  | @step Φ Φ' T core Xmin steps bads hTF _ _ _ _ hmin _ ih =>
      by_cases hmid : Φ.evalNeg col < (pluckUpdate Φ core Xmin).evalNeg col
      · exact Finset.mem_union_left _ (pluckUpdate_neg_err_mem hTF hmin col hmid)
      · have hle : (pluckUpdate Φ core Xmin).evalNeg col ≤ Φ.evalNeg col := le_of_not_gt hmid
        exact Finset.mem_union_right _ (ih (lt_of_le_of_lt hle hlt))

/-- Cumulative coloring error bound for a `RealPluckChain`: when `2 * ℓ.choose 2 ≤ c`,
`bads.card * 2 ^ p ≤ steps * c ^ n`. -/
theorem RealPluckChain.bads_card_le_two_pow {n c ℓ p : Nat} (hp : 2 ≤ p)
    (h2l : 2 * ℓ.choose 2 ≤ c)
    {Φ Φ' : RealApprox n} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : RealPluckChain c ℓ p Φ Φ' steps bads) :
    (∀ X ∈ Φ.supp, X.card ≤ ℓ) →
    bads.card * 2 ^ p ≤ steps * c ^ n := by
  induction hch with
  | refl _ =>
      intro _; simp
  | @step Φ Φ' T core Xmin steps bads hTF hTcard hsun _ hXminT _ hrest ih =>
      intro hFsize
      have hTsize : ∀ X ∈ T, X.card ≤ ℓ := fun X hX => hFsize X (hTF hX)
      have hNextSize : ∀ X ∈ (pluckUpdate Φ core Xmin).supp, X.card ≤ ℓ := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXe
        · exact Nat.le_trans
            (Finset.card_le_card (core_subset_of_isSunflower (by omega) hsun hXminT))
            (hTsize Xmin hXminT)
        · exact hFsize X (Finset.mem_erase.mp hXe).2
      have h1 : (badColoringsForPluck (c := c) T core).card * 2 ^ p ≤ c ^ n := by
        have hstep1 : PluckChain c ℓ p T (insert core (T \ T)) 1
            (badColoringsForPluck T core ∪ ∅) :=
          PluckChain.step (Finset.Subset.refl T) hTcard hsun (PluckChain.refl _)
        have hb := hstep1.bads_card_le_two_pow hp h2l hTsize
        simpa only [Finset.union_empty, Nat.one_mul] using hb
      have h2 := ih hNextSize
      calc
        (badColoringsForPluck T core ∪ bads).card * 2 ^ p
            ≤ ((badColoringsForPluck T core).card + bads.card) * 2 ^ p :=
              Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        _ = (badColoringsForPluck T core).card * 2 ^ p + bads.card * 2 ^ p := Nat.add_mul _ _ _
        _ ≤ c ^ n + steps * c ^ n := Nat.add_le_add h1 h2
        _ = (steps + 1) * c ^ n := by rw [Nat.succ_mul, Nat.add_comm]

/-- Constructive weighted plucking reduction: any `RealApprox n` whose support sets have
cardinality `≤ ℓ` reduces via a `RealPluckChain` in `≤ approxPotential Φ.supp` steps to
a `ValidRealApprox ℓ p` approximator. -/
theorem exists_realPluckChain {n : Nat} (c ℓ p : Nat) (hp : 2 ≤ p) :
    ∀ (k : Nat) (Φ : RealApprox n),
      approxPotential Φ.supp ≤ k →
      (∀ X ∈ Φ.supp, X.card ≤ ℓ) →
      ∃ (Φ' : RealApprox n) (steps : Nat) (bads : Finset (Fin n → Fin c)),
        RealPluckChain c ℓ p Φ Φ' steps bads ∧
        ValidRealApprox ℓ p Φ' ∧
        steps ≤ approxPotential Φ.supp := by
  intro k
  induction k with
  | zero =>
      intro Φ hpot hFsize
      have hempty : Φ.supp = ∅ := by
        by_contra hne
        obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 : X.card + 1 ≤ approxPotential Φ.supp := by
          dsimp only [approxPotential]
          exact Finset.single_le_sum (f := fun Z : Finset (Fin n) => Z.card + 1)
            (fun _ _ => Nat.zero_le _) hX
        omega
      refine ⟨Φ, 0, ∅, RealPluckChain.refl Φ, ⟨by rw [hempty]; exact Nat.zero_le _, hFsize⟩,
        Nat.zero_le _⟩
  | succ k ih =>
      intro Φ hpot hFsize
      by_cases hle : Φ.supp.card ≤ sunflowerThreshold ℓ (p + 1)
      · refine ⟨Φ, 0, ∅, RealPluckChain.refl Φ, ⟨hle, hFsize⟩, Nat.zero_le _⟩
      · have hgt : sunflowerThreshold ℓ (p + 1) < Φ.supp.card := Nat.lt_of_not_ge hle
        obtain ⟨S, hSF, core, hScard, hsun⟩ :=
          erdos_rado_sunflower ℓ (p + 1) (by omega) Φ.supp hFsize hgt
        let S' := S.erase core
        have hS'card : p ≤ S'.card := by
          dsimp only [S']
          by_cases hcS : core ∈ S
          · rw [Finset.card_erase_of_mem hcS, hScard]; omega
          · rw [Finset.erase_eq_of_notMem hcS, hScard]; omega
        obtain ⟨T, hTS', hTcard⟩ := finset_exists_subset_card_eq S' hS'card
        have hTS : T ⊆ S := Finset.Subset.trans hTS' (Finset.erase_subset _ _)
        have hTF : T ⊆ Φ.supp := Finset.Subset.trans hTS hSF
        have hTsun : IsSunflower T core := fun A hA B hB hAB => hsun A (hTS hA) B (hTS hB) hAB
        have hcoreNotT : core ∉ T := fun h => (Finset.mem_erase.mp (hTS' h)).1 rfl
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨Xmin, hXminT, hmin⟩ := finset_exists_min_weight T hTne Φ.weight
        have hcoreSub : core ⊆ Xmin := core_subset_of_isSunflower (by omega) hTsun hXminT
        have hcoreNe : core ≠ Xmin := fun h => hcoreNotT (h ▸ hXminT)
        have hcoreLt : core.card < Xmin.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcoreSub, hcoreNe⟩)
        let Φ₁ := pluckUpdate Φ core Xmin
        have hXminF : Xmin ∈ Φ.supp := hTF hXminT
        have hpot_split : approxPotential Φ.supp =
            (Xmin.card + 1) + approxPotential (Φ.supp.erase Xmin) := by
          dsimp only [approxPotential]
          rw [← Finset.add_sum_erase Φ.supp (fun X => X.card + 1) hXminF]
        have hpot_lt : approxPotential Φ₁.supp + 1 ≤ approxPotential Φ.supp := by
          dsimp only [Φ₁, pluckUpdate, approxPotential]
          by_cases hcIn : core ∈ Φ.supp.erase Xmin
          · rw [Finset.insert_eq_of_mem hcIn]
            dsimp only [approxPotential] at hpot_split
            omega
          · rw [Finset.sum_insert hcIn]
            dsimp only [approxPotential] at hpot_split
            omega
        have hΦ₁size : ∀ X ∈ Φ₁.supp, X.card ≤ ℓ := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hXe
          · exact Nat.le_trans (Nat.le_of_lt hcoreLt) (hFsize Xmin hXminF)
          · exact hFsize X (Finset.mem_erase.mp hXe).2
        obtain ⟨Φ', steps, bads, hch, hval, hsteps⟩ := ih Φ₁ (by omega) hΦ₁size
        refine ⟨Φ', steps + 1, badColoringsForPluck T core ∪ bads,
          RealPluckChain.step hTF hTcard hTsun hcoreNotT hXminT hmin hch, hval, by omega⟩

/-! ## Section 2: Gate-by-Gate Real Approximation & Pudlák (1997) Theorem 5 -/

/-- Approximator associated with an `MRCWire (n * n)` given previously approximated gate list. -/
def realApproxOfWire {n : Nat} (approxes : List (RealApprox n)) :
    MRCWire (n * n) → RealApprox n
  | .const c => { base := c, supp := ∅, weight := fun _ => c }
  | .var e =>
      if edgeSrc e = edgeDst e then
        { base := 0, supp := ∅, weight := fun _ => 0 }
      else
        { base := 0, supp := {{edgeSrc e, edgeDst e}}, weight := fun _ => 1 }
  | .gate idx => approxes.getD idx { base := 0, supp := ∅, weight := fun _ => 0 }

/-- Wire approximators are valid when `2 ≤ ℓ` and `2 ≤ p`. -/
theorem realApproxOfWire_valid {n ℓ p : Nat} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (approxes : List (RealApprox n)) (happrox : ∀ Φ ∈ approxes, ValidRealApprox ℓ p Φ)
    (w : MRCWire (n * n)) : ValidRealApprox ℓ p (realApproxOfWire approxes w) := by
  have hm1 : 1 ≤ sunflowerThreshold ℓ (p + 1) :=
    Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  cases w with
  | const c =>
      exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
  | var e =>
      dsimp only [realApproxOfWire]
      split_ifs with heq
      · exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
      · refine ⟨by simpa using hm1, fun X hX => ?_⟩
        rw [Finset.mem_singleton.mp hX]
        exact Nat.le_trans Finset.card_le_two hℓ
  | gate idx =>
      dsimp only [realApproxOfWire]
      by_cases hlt : idx < approxes.length
      · have hget : approxes.getD idx { base := 0, supp := ∅, weight := fun _ => 0 } = approxes[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hget]
        exact happrox approxes[idx] (List.getElem_mem hlt)
      · have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩

/-- Wire approximator upper-bounds true wire evaluation on cliques. -/
theorem realApproxOfWire_clique_le {n : Nat} (approxes : List (RealApprox n))
    (vals : List ℚ) (K : Finset (Fin n)) (hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      vals.getD i 0 ≤ (approxes.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalPos K)
    (w : MRCWire (n * n)) :
    w.eval (cliqueAssign K) vals ≤ (realApproxOfWire approxes w).evalPos K := by
  cases w with
  | const c =>
      dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalPos]
      simp
  | var e =>
      dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalPos, cliqueAssign, boolToRat]
      by_cases heq : edgeSrc e = edgeDst e
      · simp only [heq, ↓reduceIte, ne_eq, not_true_eq_false, and_false, decide_false,
          Bool.false_eq_true, Finset.filter_empty, evalMax_empty, le_refl]
      · simp only [heq, ↓reduceIte]
        by_cases hcond : edgeSrc e ∈ K ∧ edgeDst e ∈ K ∧ edgeSrc e ≠ edgeDst e
        · have hd : decide (edgeSrc e ∈ K ∧ edgeDst e ∈ K ∧ edgeSrc e ≠ edgeDst e) = true :=
            decide_eq_true hcond
          simp only [hd, ↓reduceIte]
          have hsub : ({edgeSrc e, edgeDst e} : Finset (Fin n)) ⊆ K := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hcond.1
            · rw [Finset.mem_singleton.mp hx']; exact hcond.2.1
          have hmem : ({edgeSrc e, edgeDst e} : Finset (Fin n)) ∈
              ({{edgeSrc e, edgeDst e}} : Finset (Finset (Fin n))).filter (fun X => X ⊆ K) :=
            Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hsub⟩
          exact le_evalMax_of_mem _ _ hmem
        · have hd : decide (edgeSrc e ∈ K ∧ edgeDst e ∈ K ∧ edgeSrc e ≠ edgeDst e) = false :=
            decide_eq_false hcond
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact le_evalMax_base _ _ _
  | gate idx =>
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt
      · have hlt' : ¬ idx < approxes.length := by omega
        have hnone1 : vals[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnone2 : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt')
        dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalPos]
        simp only [List.getD_eq_getElem?_getD, hnone1, hnone2, Option.getD_none, Finset.filter_empty,
          evalMax_empty, le_refl]

/-- Wire approximator lower-bounds true wire evaluation on colorings. -/
theorem realApproxOfWire_color_le {n c : Nat} (approxes : List (RealApprox n))
    (vals : List ℚ) (col : Fin n → Fin c) (hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      (approxes.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalNeg col ≤ vals.getD i 0)
    (w : MRCWire (n * n)) :
    (realApproxOfWire approxes w).evalNeg col ≤ w.eval (coloringAssign col) vals := by
  cases w with
  | const q =>
      dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalNeg]; simp
  | var e =>
      dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalNeg, coloringAssign, boolToRat]
      by_cases heq : edgeSrc e = edgeDst e
      · have hd : decide (col (edgeSrc e) ≠ col (edgeDst e)) = false :=
          decide_eq_false (by rw [heq]; exact not_not.mpr rfl)
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        simp only [heq, ↓reduceIte, Finset.filter_empty, evalMax_empty, le_refl]
      · simp only [heq, ↓reduceIte]
        by_cases hne : col (edgeSrc e) ≠ col (edgeDst e)
        · have hd : decide (col (edgeSrc e) ≠ col (edgeDst e)) = true := decide_eq_true hne
          simp only [hd, ↓reduceIte]
          rw [evalMax_le_iff]
          exact ⟨zero_le_one, fun _ _ => le_refl 1⟩
        · have hd : decide (col (edgeSrc e) ≠ col (edgeDst e)) = false := decide_eq_false hne
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          rw [evalMax_le_iff]
          refine ⟨le_refl 0, fun X hX => ?_⟩
          have ⟨hXmem, hXrain⟩ := Finset.mem_filter.mp hX
          rw [Finset.mem_singleton.mp hXmem] at hXrain
          exact False.elim (hne (hXrain (edgeSrc e) (Finset.mem_insert_self _ _)
            (edgeDst e) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) heq))
  | gate idx =>
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt
      · have hlt' : ¬ idx < approxes.length := by omega
        have hnone1 : vals[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnone2 : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt')
        dsimp only [MRCWire.eval, realApproxOfWire, RealApprox.evalNeg]
        simp only [List.getD_eq_getElem?_getD, hnone1, hnone2, Option.getD_none, Finset.filter_empty,
          evalMax_empty, le_refl]

/-- Single monotone real gate approximation (unary or binary) with exact `Nat` error bounds:
produces a valid `RealApprox n`, clique error set `posErr`, and coloring error set `negErr`
with `posErr.card ≤ (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` and
`negErr.card * 2 ^ p ≤ (ℓ + 1) * (m' + 1) ^ 2 * c ^ n`. -/
theorem approx_mrc_gate_exists {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ c)
    {Φ₁ Φ₂ : RealApprox n} (h₁ : ValidRealApprox ℓ p Φ₁) (h₂ : ValidRealApprox ℓ p Φ₂)
    (g : ℚ → ℚ → ℚ) (hg : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b') :
    let m' := sunflowerThreshold ℓ (p + 1)
    ∃ (Φ' : RealApprox n) (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
      ValidRealApprox ℓ p Φ' ∧
      posErr.card ≤ (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
      negErr.card * 2 ^ p ≤ (ℓ + 1) * (m' + 1) ^ 2 * c ^ n ∧
      (∀ K ∈ allKCliques n k, K ∉ posErr → g (Φ₁.evalPos K) (Φ₂.evalPos K) ≤ Φ'.evalPos K) ∧
      (∀ col : Fin n → Fin c, col ∉ negErr → Φ'.evalNeg col ≤ g (Φ₁.evalNeg col) (Φ₂.evalNeg col)) := by
  intro m'
  let F₁' : Finset (Finset (Fin n)) := insert ∅ Φ₁.supp
  let F₂' : Finset (Finset (Fin n)) := insert ∅ Φ₂.supp
  let w₁' : Finset (Fin n) → ℚ := fun X => if X ∈ Φ₁.supp then max Φ₁.base (Φ₁.weight X) else Φ₁.base
  let w₂' : Finset (Fin n) → ℚ := fun Y => if Y ∈ Φ₂.supp then max Φ₂.base (Φ₂.weight Y) else Φ₂.base
  have hF₁'_card : F₁'.card ≤ m' + 1 := Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h₁.1)
  have hF₂'_card : F₂'.card ≤ m' + 1 := Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h₂.1)
  let W : Finset (Finset (Fin n)) := (F₁' ×ˢ F₂').image (fun pq => pq.1 ∪ pq.2)
  have hWcard : W.card ≤ (m' + 1) ^ 2 := by
    calc
      W.card ≤ (F₁' ×ˢ F₂').card := Finset.card_image_le
      _ = F₁'.card * F₂'.card := Finset.card_product _ _
      _ ≤ (m' + 1) * (m' + 1) := Nat.mul_le_mul hF₁'_card hF₂'_card
      _ = (m' + 1) ^ 2 := (Nat.pow_two _).symm
  let Wsmall := W.filter (fun Z => Z.card ≤ ℓ)
  let Wbig := W.filter (fun Z => ℓ < Z.card)
  have hWsmall_size : ∀ Z ∈ Wsmall, Z.card ≤ ℓ := fun Z hZ => (Finset.mem_filter.mp hZ).2
  have hWsmall_card : Wsmall.card ≤ (m' + 1) ^ 2 := Nat.le_trans (Finset.card_filter_le _ _) hWcard
  have hWbig_card : Wbig.card ≤ (m' + 1) ^ 2 := Nat.le_trans (Finset.card_filter_le _ _) hWcard
  let Ψ : RealApprox n :=
    { base := g Φ₁.base Φ₂.base
      supp := Wsmall
      weight := fun Z =>
        evalMax (g Φ₁.base Φ₂.base) (fun pq => g (w₁' pq.1) (w₂' pq.2))
          ((F₁' ×ˢ F₂').filter (fun pq => pq.1 ∪ pq.2 = Z)) }
  have hpot_le : approxPotential Ψ.supp ≤ (ℓ + 1) * (m' + 1) ^ 2 := by
    calc
      approxPotential Wsmall ≤ Wsmall.card * (ℓ + 1) := approxPotential_le hWsmall_size
      _ ≤ (m' + 1) ^ 2 * (ℓ + 1) := Nat.mul_le_mul_right _ hWsmall_card
      _ = (ℓ + 1) * (m' + 1) ^ 2 := Nat.mul_comm _ _
  obtain ⟨Φ', steps, bads, hch, hval, hsteps⟩ :=
    exists_realPluckChain c ℓ p hp (approxPotential Ψ.supp) Ψ (Nat.le_refl _) hWsmall_size
  let posErr : Finset (Finset (Fin n)) :=
    Wbig.biUnion (fun Z => (allKCliques n k).filter (fun K => Z ⊆ K))
  have hpos_card : posErr.card ≤ (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
    calc
      posErr.card ≤ Wbig.card * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
        refine card_biUnion_le_mul Wbig _ _ fun Z hZ => ?_
        have hZgt : ℓ + 1 ≤ Z.card := (Finset.mem_filter.mp hZ).2
        exact card_kCliques_containing_le hkn Z hZgt
      _ ≤ (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := Nat.mul_le_mul_right _ hWbig_card
  have hbads_card : bads.card * 2 ^ p ≤ (ℓ + 1) * (m' + 1) ^ 2 * c ^ n :=
    Nat.le_trans (hch.bads_card_le_two_pow hp h2l hWsmall_size)
      (Nat.mul_le_mul_right _ (Nat.le_trans hsteps hpot_le))
  refine ⟨Φ', posErr, bads, hval, hpos_card, hbads_card, ?_, ?_⟩
  · intro K hKk hKnot
    have hw₁_att : ∃ X ∈ F₁', X ⊆ K ∧ Φ₁.evalPos K ≤ w₁' X := by
      rcases evalMax_attained Φ₁.base Φ₁.weight (Φ₁.supp.filter (fun X => X ⊆ K)) with hb | ⟨X, hX, heq⟩
      · refine ⟨∅, Finset.mem_insert_self _ _, Finset.empty_subset K, ?_⟩
        dsimp only [RealApprox.evalPos]; rw [hb]; dsimp only [w₁']
        split_ifs
        · exact le_max_left _ _
        · exact le_refl _
      · have ⟨hXsupp, hXK⟩ := Finset.mem_filter.mp hX
        refine ⟨X, Finset.mem_insert_of_mem hXsupp, hXK, ?_⟩
        dsimp only [RealApprox.evalPos]; rw [heq]; dsimp only [w₁']
        simp only [hXsupp, ↓reduceIte]
        exact le_max_right _ _
    have hw₂_att : ∃ Y ∈ F₂', Y ⊆ K ∧ Φ₂.evalPos K ≤ w₂' Y := by
      rcases evalMax_attained Φ₂.base Φ₂.weight (Φ₂.supp.filter (fun Y => Y ⊆ K)) with hb | ⟨Y, hY, heq⟩
      · refine ⟨∅, Finset.mem_insert_self _ _, Finset.empty_subset K, ?_⟩
        dsimp only [RealApprox.evalPos]; rw [hb]; dsimp only [w₂']
        split_ifs
        · exact le_max_left _ _
        · exact le_refl _
      · have ⟨hYsupp, hYK⟩ := Finset.mem_filter.mp hY
        refine ⟨Y, Finset.mem_insert_of_mem hYsupp, hYK, ?_⟩
        dsimp only [RealApprox.evalPos]; rw [heq]; dsimp only [w₂']
        simp only [hYsupp, ↓reduceIte]
        exact le_max_right _ _
    obtain ⟨X, hXF₁, hXK, hXle⟩ := hw₁_att
    obtain ⟨Y, hYF₂, hYK, hYle⟩ := hw₂_att
    let Z := X ∪ Y
    have hZW : Z ∈ W := Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXF₁, hYF₂⟩, rfl⟩
    have hZK : Z ⊆ K := Finset.union_subset hXK hYK
    have hZle : Z.card ≤ ℓ := by
      by_contra hgt
      apply hKnot
      exact Finset.mem_biUnion.mpr
        ⟨Z, Finset.mem_filter.mpr ⟨hZW, Nat.lt_of_not_ge hgt⟩, Finset.mem_filter.mpr ⟨hKk, hZK⟩⟩
    have hZsm : Z ∈ Wsmall := Finset.mem_filter.mpr ⟨hZW, hZle⟩
    have hpair : (X, Y) ∈ (F₁' ×ˢ F₂').filter (fun pq => pq.1 ∪ pq.2 = Z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hXF₁, hYF₂⟩, rfl⟩
    have hg_le_w : g (w₁' X) (w₂' Y) ≤ Ψ.weight Z := le_evalMax_of_mem _ _ hpair
    have hw_le_Ψ : Ψ.weight Z ≤ Ψ.evalPos K :=
      le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hZsm, hZK⟩)
    exact le_trans (hg _ _ _ _ hXle hYle) (le_trans hg_le_w (le_trans hw_le_Ψ (hch.pos_mono hp K)))
  · intro col hcolNot
    have hΨ_le : Ψ.evalNeg col ≤ g (Φ₁.evalNeg col) (Φ₂.evalNeg col) := by
      dsimp only [RealApprox.evalNeg, Ψ]
      rw [evalMax_le_iff]
      refine ⟨hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _), fun Z hZ => ?_⟩
      have ⟨_, hZrain⟩ := Finset.mem_filter.mp hZ
      rw [evalMax_le_iff]
      refine ⟨hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _), fun pq hpq => ?_⟩
      have ⟨hprod, hunion⟩ := Finset.mem_filter.mp hpq
      have hXrain : isRainbow col pq.1 := fun u hu v hv huv =>
        hZrain u (hunion ▸ Finset.mem_union_left pq.2 hu) v (hunion ▸ Finset.mem_union_left pq.2 hv) huv
      have hYrain : isRainbow col pq.2 := fun u hu v hv huv =>
        hZrain u (hunion ▸ Finset.mem_union_right pq.1 hu) v (hunion ▸ Finset.mem_union_right pq.1 hv) huv
      have h1le : w₁' pq.1 ≤ Φ₁.evalNeg col := by
        dsimp only [w₁']
        split_ifs with hIn
        · exact max_le (le_evalMax_base _ _ _)
            (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hIn, hXrain⟩))
        · exact le_evalMax_base _ _ _
      have h2le : w₂' pq.2 ≤ Φ₂.evalNeg col := by
        dsimp only [w₂']
        split_ifs with hIn
        · exact max_le (le_evalMax_base _ _ _)
            (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hIn, hYrain⟩))
        · exact le_evalMax_base _ _ _
      exact hg _ _ _ _ h1le h2le
    have hΦ'_le : Φ'.evalNeg col ≤ Ψ.evalNeg col := by
      by_contra hgt
      exact hcolNot (hch.neg_err_mem col (lt_of_not_ge hgt))
    exact le_trans hΦ'_le hΨ_le

private theorem evalMRCGates_approx_inv {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ c) :
    ∀ (gs : List (MRCGate (n * n))) (prev : List (RealApprox n))
      (posAcc : Finset (Finset (Fin n))) (negAcc : Finset (Fin n → Fin c)),
      (∀ Φ ∈ prev, ValidRealApprox ℓ p Φ) →
      let m' := sunflowerThreshold ℓ (p + 1)
      ∃ (res : List (RealApprox n))
        (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
        res.length = prev.length + gs.length ∧
        posAcc ⊆ posErr ∧
        negAcc ⊆ negErr ∧
        (∀ Φ ∈ res, ValidRealApprox ℓ p Φ) ∧
        posErr.card ≤ posAcc.card +
          gs.length * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p +
          gs.length * ((ℓ + 1) * (m' + 1) ^ 2) * c ^ n ∧
        (∀ K ∈ allKCliques n k, K ∉ posErr →
          ∀ vals : List ℚ, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i 0 ≤
                (prev.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalPos K) →
            ∀ i < (evalMRCGates (cliqueAssign K) gs vals).length,
              (evalMRCGates (cliqueAssign K) gs vals).getD i 0 ≤
                (res.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalPos K) ∧
        (∀ col : Fin n → Fin c, col ∉ negErr →
          ∀ vals : List ℚ, vals.length = prev.length →
            (∀ i < vals.length,
              (prev.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalNeg col ≤
                vals.getD i 0) →
            ∀ i < (evalMRCGates (coloringAssign col) gs vals).length,
              (res.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalNeg col ≤
                (evalMRCGates (coloringAssign col) gs vals).getD i 0) := by
  intro gs
  induction gs with
  | nil =>
      intro prev posAcc negAcc hprev
      refine ⟨prev, posAcc, negAcc, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, ?_, ?_⟩
      · intro K _ _ vals _ hinv i hi; exact hinv i hi
      · intro col _ vals _ hinv i hi; exact hinv i hi
  | cons g gs ih =>
      intro prev posAcc negAcc hprev
      let m' := sunflowerThreshold ℓ (p + 1)
      have hstep_exists :
          ∃ (Φ' : RealApprox n) (pStep : Finset (Finset (Fin n))) (nStep : Finset (Fin n → Fin c)),
            ValidRealApprox ℓ p Φ' ∧
            pStep.card ≤ (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
            nStep.card * 2 ^ p ≤ (ℓ + 1) * (m' + 1) ^ 2 * c ^ n ∧
            (∀ K ∈ allKCliques n k, K ∉ pStep →
              ∀ vals : List ℚ, vals.length = prev.length →
                (∀ i < vals.length,
                  vals.getD i 0 ≤
                    (prev.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalPos K) →
                g.eval (cliqueAssign K) vals ≤ Φ'.evalPos K) ∧
            (∀ col : Fin n → Fin c, col ∉ nStep →
              ∀ vals : List ℚ, vals.length = prev.length →
                (∀ i < vals.length,
                  (prev.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalNeg col ≤
                    vals.getD i 0) →
                Φ'.evalNeg col ≤ g.eval (coloringAssign col) vals) := by
        cases g with
        | unary f hf w =>
            let Φ₁ := realApproxOfWire prev w
            have hΦ₁ := realApproxOfWire_valid hℓ hp prev hprev w
            let Φ' : RealApprox n :=
              { base := f Φ₁.base, supp := Φ₁.supp, weight := fun X => f (Φ₁.weight X) }
            refine ⟨Φ', ∅, ∅, hΦ₁, Nat.zero_le _, by simp, ?_, ?_⟩
            · intro K _ _ vals hlen hinv
              dsimp only [MRCGate.eval, RealApprox.evalPos, Φ']
              rw [evalMax_map_mono f hf]
              exact hf _ _ (realApproxOfWire_clique_le prev vals K hlen hinv w)
            · intro col _ vals hlen hinv
              dsimp only [MRCGate.eval, RealApprox.evalNeg, Φ']
              rw [evalMax_map_mono f hf]
              exact hf _ _ (realApproxOfWire_color_le prev vals col hlen hinv w)
        | binary fn hfn wL wR =>
            have hL := realApproxOfWire_valid hℓ hp prev hprev wL
            have hR := realApproxOfWire_valid hℓ hp prev hprev wR
            obtain ⟨Φ', pStep, nStep, hval, hpCard, hnCard, hpos, hneg⟩ :=
              approx_mrc_gate_exists hp hkn h2l hL hR fn hfn
            refine ⟨Φ', pStep, nStep, hval, hpCard, hnCard, ?_, ?_⟩
            · intro K hKk hKnot vals hlen hinv
              dsimp only [MRCGate.eval]
              exact le_trans
                (hfn _ _ _ _ (realApproxOfWire_clique_le prev vals K hlen hinv wL)
                  (realApproxOfWire_clique_le prev vals K hlen hinv wR))
                (hpos K hKk hKnot)
            · intro col hcolNot vals hlen hinv
              dsimp only [MRCGate.eval]
              exact le_trans (hneg col hcolNot)
                (hfn _ _ _ _ (realApproxOfWire_color_le prev vals col hlen hinv wL)
                  (realApproxOfWire_color_le prev vals col hlen hinv wR))
      obtain ⟨Φ', pStep, nStep, hΦ'val, hpStep, hnStep, hposStep, hnegStep⟩ := hstep_exists
      let prev1 := prev ++ [Φ']
      have hprev1 : ∀ Φ ∈ prev1, ValidRealApprox ℓ p Φ := by
        intro Φ hΦ
        rcases List.mem_append.mp hΦ with h | h
        · exact hprev Φ h
        · rw [List.mem_singleton.mp h]; exact hΦ'val
      obtain ⟨res, posErr, negErr, hlen, hposSub, hnegSub, hresVal, hposCard, hnegCard,
          hposInv, hnegInv⟩ :=
        ih prev1 (posAcc ∪ pStep) (negAcc ∪ nStep) hprev1
      refine ⟨res, posErr, negErr, ?_,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub,
        hresVal, ?_, ?_, ?_, ?_⟩
      · simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · have hu : (posAcc ∪ pStep).card ≤ posAcc.card + pStep.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) +
              gs.length * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change posErr.card ≤ posAcc.card +
          (gs.length + 1) * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
        rw [hstep_eq]
        change posErr.card ≤ (posAcc ∪ pStep).card +
          gs.length * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hposCard
        omega
      · have hu : (negAcc ∪ nStep).card * 2 ^ p ≤
            negAcc.card * 2 ^ p + nStep.card * 2 ^ p := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * ((ℓ + 1) * (m' + 1) ^ 2) * c ^ n =
            (ℓ + 1) * (m' + 1) ^ 2 * c ^ n +
              gs.length * ((ℓ + 1) * (m' + 1) ^ 2) * c ^ n := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change negErr.card * 2 ^ p ≤
          negAcc.card * 2 ^ p + (gs.length + 1) * ((ℓ + 1) * (m' + 1) ^ 2) * c ^ n
        rw [hstep_eq]
        change negErr.card * 2 ^ p ≤
          (negAcc ∪ nStep).card * 2 ^ p +
            gs.length * ((ℓ + 1) * (m' + 1) ^ 2) * c ^ n at hnegCard
        omega
      · intro K hKk hKnot vals hvalsLen hinv
        have hKnotStep : K ∉ pStep := fun h => hKnot (hposSub (Finset.mem_union_right posAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (cliqueAssign K) vals]).length,
            (vals ++ [g.eval (cliqueAssign K) vals]).getD i 0 ≤
              (prev1.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalPos K := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt']
            exact hinv i hlt
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hposStep K hKk hKnotStep vals hvalsLen hinv
        exact hposInv K hKk hKnot (vals ++ [g.eval (cliqueAssign K) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotStep : col ∉ nStep :=
          fun h => hcolNot (hnegSub (Finset.mem_union_right negAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (coloringAssign col) vals]).length,
            (prev1.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalNeg col ≤
              (vals ++ [g.eval (coloringAssign col) vals]).getD i 0 := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt']
            exact hinv i hlt
          · have heq : i = vals.length := by omega
            subst heq
            have hL : prev1.getD vals.length { base := 0, supp := ∅, weight := fun _ => 0 } = Φ' := by
              rw [hvalsLen]
              simp only [prev1, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hR : (vals ++ [g.eval (coloringAssign col) vals]).getD vals.length 0 =
                g.eval (coloringAssign col) vals := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hL, hR]
            exact hnegStep col hcolNotStep vals hvalsLen hinv
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- Strict separation of `k`-cliques from `(k - 1)`-colorings by a `MonotoneRealCircuit (n * n)`. -/
def StrictlySeparatesMRCCliqueColoring (n k : Nat) (C : MonotoneRealCircuit (n * n)) : Prop :=
  ∀ (K : Finset (Fin n)), K.card = k → ∀ (col : Fin n → Fin (k - 1)),
    C.eval (coloringAssign col) < C.eval (cliqueAssign K)

/-- Threshold (`≥ 1` vs `≤ 0`) separation of `k`-cliques from `(k - 1)`-colorings by a
`MonotoneRealCircuit (n * n)`. -/
def SeparatesMRCCliqueColoring (n k : Nat) (C : MonotoneRealCircuit (n * n)) : Prop :=
  (∀ K : Finset (Fin n), K.card = k → (1 : ℚ) ≤ C.eval (cliqueAssign K)) ∧
  (∀ col : Fin n → Fin (k - 1), C.eval (coloringAssign col) ≤ 0)

/-- Threshold separation implies strict separation on `Clique–Coloring`. -/
theorem strictlySeparatesMRCCliqueColoring_of_separates {n k : Nat}
    {C : MonotoneRealCircuit (n * n)} (h : SeparatesMRCCliqueColoring n k C) :
    StrictlySeparatesMRCCliqueColoring n k C := fun K hK col =>
  lt_of_le_of_lt (h.2 col) (lt_of_lt_of_le zero_lt_one (h.1 K hK))

/-- **Pudlák (1997) Master Lower Bound for Monotone Real Circuits (Exact `Nat` Dichotomy):**
For any `n, k, ℓ, p` with `2 ≤ p`, `2 ≤ ℓ`, `ℓ + 1 ≤ k ≤ n`, and `2 * ℓ.choose 2 ≤ k - 1`,
let `m' = sunflowerThreshold ℓ (p + 1)`. Any `MonotoneRealCircuit (n * n)` strictly separating
`k`-cliques from `(k - 1)`-colorings satisfies either
`n ^ (ℓ + 1) ≤ C.size * (m' + 1) ^ 2 * k ^ (ℓ + 1)` or
`2 ^ (p - 1) ≤ C.size * ((ℓ + 1) * (m' + 1) ^ 2)`. -/
theorem monotone_real_circuit_master_bound {n k ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ k - 1)
    {C : MonotoneRealCircuit (n * n)}
    (hsep : StrictlySeparatesMRCCliqueColoring n k C) :
    let m' := sunflowerThreshold ℓ (p + 1)
    n ^ (ℓ + 1) ≤ C.size * (m' + 1) ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.size * ((ℓ + 1) * (m' + 1) ^ 2) := by
  intro m'
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMRCGates_approx_inv (c := k - 1) hp hℓ hkn h2l C.gates [] ∅ ∅ (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hresLen hposCard hnegCard
  let Φout := realApproxOfWire res C.output
  have hΦout_val : ValidRealApprox ℓ p Φout := realApproxOfWire_valid hℓ hp res hresVal C.output
  by_cases hposAll : (allKCliques n k).card ≤ posErr.card
  · left
    have hchoose_le : n.choose k ≤ C.size * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc
        n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
        _ ≤ posErr.card := hposAll
        _ ≤ C.size * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := hposCard
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hmul : n ^ (ℓ + 1) * n.choose k ≤ (C.size * (m' + 1) ^ 2 * k ^ (ℓ + 1)) * n.choose k := by
      calc
        n ^ (ℓ + 1) * n.choose k
            ≤ n ^ (ℓ + 1) * (C.size * (m' + 1) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
              Nat.mul_le_mul_left _ hchoose_le
        _ = (C.size * (m' + 1) ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := by ac_rfl
        _ ≤ (C.size * (m' + 1) ^ 2) * (k ^ (ℓ + 1) * n.choose k) :=
              Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓk hkn)
        _ = (C.size * (m' + 1) ^ 2 * k ^ (ℓ + 1)) * n.choose k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  · right
    have hposLt : posErr.card < (allKCliques n k).card := Nat.lt_of_not_ge hposAll
    have hexK : ∃ K ∈ allKCliques n k, K ∉ posErr := by
      by_contra hno
      have hsub : allKCliques n k ⊆ posErr := fun K hK => by
        by_contra hnot; exact hno ⟨K, hK, hnot⟩
      exact Nat.not_le_of_lt hposLt (Finset.card_le_card hsub)
    obtain ⟨K₀, hK₀mem, hK₀not⟩ := hexK
    have hK₀card : K₀.card = k := (Finset.mem_powersetCard.mp hK₀mem).2
    have hvalsK_len : (evalMRCGates (cliqueAssign K₀) C.gates []).length = res.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hresLen]
    have hK₀_le : C.eval (cliqueAssign K₀) ≤ Φout.evalPos K₀ :=
      realApproxOfWire_clique_le res (evalMRCGates (cliqueAssign K₀) C.gates []) K₀ hvalsK_len
        (hposInv K₀ hK₀mem hK₀not [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))) C.output
    have hhalf : (k - 1) ^ n ≤ 2 * negErr.card := by
      by_contra hlt_half
      have h2neg_lt : 2 * negErr.card < (k - 1) ^ n := Nat.lt_of_not_ge hlt_half
      have hatt := evalMax_attained Φout.base Φout.weight (Φout.supp.filter (fun X => X ⊆ K₀))
      rcases hatt with hbase | ⟨X, hXfilt, hXeq⟩
      · have hcard_univ : (Finset.univ : Finset (Fin n → Fin (k - 1))).card = (k - 1) ^ n := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have hlt_univ : negErr.card < (Finset.univ : Finset (Fin n → Fin (k - 1))).card := by omega
        have hexCol : ∃ col : Fin n → Fin (k - 1), col ∉ negErr := by
          by_contra hno
          have hsub : (Finset.univ : Finset (Fin n → Fin (k - 1))) ⊆ negErr := fun col _ => by
            by_contra hnot; exact hno ⟨col, hnot⟩
          exact Nat.not_le_of_lt hlt_univ (Finset.card_le_card hsub)
        obtain ⟨col₀, hcol₀not⟩ := hexCol
        have hvalsC_len : (evalMRCGates (coloringAssign col₀) C.gates []).length = res.length := by
          rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hresLen]
        have hcol₀_le : Φout.evalNeg col₀ ≤ C.eval (coloringAssign col₀) :=
          realApproxOfWire_color_le res (evalMRCGates (coloringAssign col₀) C.gates []) col₀ hvalsC_len
            (hnegInv col₀ hcol₀not [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))) C.output
        have hbase_le : Φout.base ≤ Φout.evalNeg col₀ := le_evalMax_base _ _ _
        have hK_le_col : C.eval (cliqueAssign K₀) ≤ C.eval (coloringAssign col₀) :=
          le_trans hK₀_le (le_trans (le_of_eq hbase) (le_trans hbase_le hcol₀_le))
        exact not_lt_of_ge hK_le_col (hsep K₀ hK₀card col₀)
      · have ⟨hXsupp, _⟩ := Finset.mem_filter.mp hXfilt
        have hXsize : X.card ≤ ℓ := hΦout_val.2 X hXsupp
        have hrain_ge := card_rainbow_ge_half (c := k - 1) h2l X hXsize
        have hlt_rain : negErr.card <
            (Finset.univ.filter (fun col : Fin n → Fin (k - 1) => isRainbow col X)).card := by omega
        have hexCol : ∃ col ∈ Finset.univ.filter
            (fun col : Fin n → Fin (k - 1) => isRainbow col X), col ∉ negErr := by
          by_contra hno
          have hsub : Finset.univ.filter (fun col : Fin n → Fin (k - 1) => isRainbow col X) ⊆
              negErr := fun col hc => by
            by_contra hnot; exact hno ⟨col, hc, hnot⟩
          exact Nat.not_le_of_lt hlt_rain (Finset.card_le_card hsub)
        obtain ⟨col₀, hcol₀mem, hcol₀not⟩ := hexCol
        have hcol₀rain : isRainbow col₀ X := (Finset.mem_filter.mp hcol₀mem).2
        have hvalsC_len : (evalMRCGates (coloringAssign col₀) C.gates []).length = res.length := by
          rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hresLen]
        have hcol₀_le : Φout.evalNeg col₀ ≤ C.eval (coloringAssign col₀) :=
          realApproxOfWire_color_le res (evalMRCGates (coloringAssign col₀) C.gates []) col₀ hvalsC_len
            (hnegInv col₀ hcol₀not [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))) C.output
        have hwX_le : Φout.weight X ≤ Φout.evalNeg col₀ :=
          le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hXsupp, hcol₀rain⟩)
        have hK_le_col : C.eval (cliqueAssign K₀) ≤ C.eval (coloringAssign col₀) :=
          le_trans hK₀_le (le_trans (le_of_eq hXeq) (le_trans hwX_le hcol₀_le))
        exact not_lt_of_ge hK_le_col (hsep K₀ hK₀card col₀)
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hc_pos : 0 < (k - 1) ^ n := Nat.pow_pos (by omega)
    have hmul : 2 ^ (p - 1) * (k - 1) ^ n ≤
        (C.size * ((ℓ + 1) * (m' + 1) ^ 2)) * (k - 1) ^ n := by
      calc
        2 ^ (p - 1) * (k - 1) ^ n ≤ 2 ^ (p - 1) * (2 * negErr.card) :=
          Nat.mul_le_mul_left _ hhalf
        _ = negErr.card * (2 ^ (p - 1) * 2) := by ac_rfl
        _ = negErr.card * 2 ^ p := by rw [← hpow_split]
        _ ≤ C.size * ((ℓ + 1) * (m' + 1) ^ 2) * (k - 1) ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul hc_pos

private theorem factorial_le_pow_self (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t))

private theorem le_two_pow_sub_one {t : Nat} (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => simp
      | succ t =>
          have h := ih (by omega)
          simp only [Nat.add_sub_cancel] at h ⊢
          rw [Nat.pow_succ']
          omega

private theorem succ_le_two_pow {t : Nat} (ht : 1 ≤ t) : t + 1 ≤ 2 ^ t := by
  have h := le_two_pow_sub_one ht
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht1, Nat.pow_succ']
  omega

/-- **Pudlák (1997) Theorem 5 — Exponential `2 ^ Ω(n ^ (1/8))` Lower Bound for Monotone Real
Circuits Separating `k`-Cliques from `(k - 1)`-Colorings:**
For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, with `k = t ^ 2 + 1`, every
`MonotoneRealCircuit (n * n)` strictly separating `k`-cliques from `(k - 1)`-colorings
has size at least `2 ^ t`. -/
theorem monotone_real_circuit_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    {C : MonotoneRealCircuit (n * n)}
    (hsep : StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size := by
  let k := t ^ 2 + 1
  let ℓ := t
  let p := 10 * t ^ 2
  have ht2_ge4 : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
  have hp : 2 ≤ p := by omega
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  have hkt2 : k ≤ 2 * t ^ 2 := by omega
  have ht2_le_t8 : 2 * t ^ 2 ≤ 2048 * t ^ 8 := by
    have hpow : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hkn : k ≤ n := Nat.le_trans hkt2 (Nat.le_trans ht2_le_t8 hn)
  have h2l : 2 * ℓ.choose 2 ≤ k - 1 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul
    exact Nat.le_trans hdiv (by omega)
  let m' := sunflowerThreshold ℓ (p + 1)
  have hm'_pos : 0 < m' := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm'_le : m' ≤ (10 * t ^ 3) ^ t := by
    calc
      m' = t.factorial * p ^ t := by simp [m', ℓ, sunflowerThreshold]
      _ ≤ t ^ t * (10 * t ^ 2) ^ t := Nat.mul_le_mul_right _ (factorial_le_pow_self t)
      _ = (t * (10 * t ^ 2)) ^ t := (Nat.mul_pow _ _ _).symm
      _ = (10 * t ^ 3) ^ t := by
        have htp : t * (10 * t ^ 2) = 10 * t ^ 3 := by
          rw [show t ^ 3 = t * t ^ 2 by rw [Nat.pow_succ']]; ac_rfl
        rw [htp]
  have hm'1_le : m' + 1 ≤ (20 * t ^ 3) ^ t := by
    have h2pow : 2 ≤ 2 ^ t := by
      calc (2 : Nat) = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      m' + 1 ≤ 2 * m' := by omega
      _ ≤ 2 ^ t * (10 * t ^ 3) ^ t := Nat.mul_le_mul h2pow hm'_le
      _ = (2 * (10 * t ^ 3)) ^ t := (Nat.mul_pow _ _ _).symm
      _ = (20 * t ^ 3) ^ t := by rw [← Nat.mul_assoc]
  have hm'1_sq : (m' + 1) ^ 2 ≤ (400 * t ^ 6) ^ t := by
    calc
      (m' + 1) ^ 2 ≤ ((20 * t ^ 3) ^ t) ^ 2 := Nat.pow_le_pow_left hm'1_le 2
      _ = ((20 * t ^ 3) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (400 * t ^ 6) ^ t := by rw [Nat.mul_pow, ← Nat.pow_mul]
  rcases monotone_real_circuit_master_bound hp ht hℓk hkn h2l hsep with hA | hB
  · have hstep : 2 ^ t * ((m' + 1) ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      have hmul_base : 2 * (400 * t ^ 6) * (2 * t ^ 2) ≤ 2048 * t ^ 8 := by
        have hpow8 : t ^ 6 * t ^ 2 = t ^ 8 := (Nat.pow_add t 6 2).symm
        calc
          2 * (400 * t ^ 6) * (2 * t ^ 2) = (2 * 400 * 2) * (t ^ 6 * t ^ 2) := by ac_rfl
          _ = 1600 * t ^ 8 := by rw [hpow8]
          _ ≤ 2048 * t ^ 8 := Nat.mul_le_mul_right _ (by omega)
      calc
        2 ^ t * ((m' + 1) ^ 2 * k ^ (t + 1))
            ≤ 2 ^ t * ((400 * t ^ 6) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hm'1_sq (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 ^ t * (400 * t ^ 6) ^ t * (2 * t ^ 2) ^ t) := by
              rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
              ac_rfl
        _ = (2 * t ^ 2) * (2 * (400 * t ^ 6) * (2 * t ^ 2)) ^ t := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ (2048 * t ^ 8) * (2048 * t ^ 8) ^ t :=
              Nat.mul_le_mul ht2_le_t8 (Nat.pow_le_pow_left hmul_base t)
        _ = (2048 * t ^ 8) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have hpos_rhs : 0 < (m' + 1) ^ 2 * k ^ (t + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hA' : n ^ (t + 1) ≤ C.size * ((m' + 1) ^ 2 * k ^ (t + 1)) := by
      simpa only [Nat.mul_assoc] using hA
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep hA') hpos_rhs
  · have h20t3 : 20 * t ^ 3 ≤ 2 ^ (3 * t + 2) := by
      have ht1 : t ≤ 2 ^ (t - 1) := le_two_pow_sub_one (by omega)
      have hpow3 : t ^ 3 ≤ 2 ^ (3 * (t - 1)) := by
        calc
          t ^ 3 ≤ (2 ^ (t - 1)) ^ 3 := Nat.pow_le_pow_left ht1 3
          _ = 2 ^ ((t - 1) * 3) := (Nat.pow_mul 2 (t - 1) 3).symm
          _ = 2 ^ (3 * (t - 1)) := by rw [Nat.mul_comm]
      have hexp : 5 + 3 * (t - 1) = 3 * t + 2 := by omega
      calc
        20 * t ^ 3 ≤ 32 * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 5 * t ^ 3 := rfl
        _ ≤ 2 ^ 5 * 2 ^ (3 * (t - 1)) := Nat.mul_le_mul_left _ hpow3
        _ = 2 ^ (5 + 3 * (t - 1)) := (Nat.pow_add 2 5 _).symm
        _ = 2 ^ (3 * t + 2) := by rw [hexp]
    have hm'1_pow2 : m' + 1 ≤ 2 ^ (3 * t ^ 2 + 2 * t) := by
      calc
        m' + 1 ≤ (20 * t ^ 3) ^ t := hm'1_le
        _ ≤ (2 ^ (3 * t + 2)) ^ t := Nat.pow_le_pow_left h20t3 t
        _ = 2 ^ ((3 * t + 2) * t) := (Nat.pow_mul 2 (3 * t + 2) t).symm
        _ = 2 ^ (3 * t ^ 2 + 2 * t) := by
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_two]
    have hm'1_sq_pow2 : (m' + 1) ^ 2 ≤ 2 ^ (6 * t ^ 2 + 4 * t) := by
      calc
        (m' + 1) ^ 2 ≤ (2 ^ (3 * t ^ 2 + 2 * t)) ^ 2 := Nat.pow_le_pow_left hm'1_pow2 2
        _ = 2 ^ ((3 * t ^ 2 + 2 * t) * 2) := (Nat.pow_mul 2 _ 2).symm
        _ = 2 ^ (6 * t ^ 2 + 4 * t) := by
          have : (3 * t ^ 2 + 2 * t) * 2 = 6 * t ^ 2 + 4 * t := by omega
          rw [this]
    have ht1_le : t + 1 ≤ 2 ^ t := succ_le_two_pow (by omega)
    have h2t_le_t2 : 2 * t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right t ht
    have hexp_le : t + (t + (6 * t ^ 2 + 4 * t)) ≤ p - 1 := by omega
    have hmul : 2 ^ t * ((t + 1) * (m' + 1) ^ 2) ≤ C.size * ((t + 1) * (m' + 1) ^ 2) := by
      calc
        2 ^ t * ((t + 1) * (m' + 1) ^ 2)
            ≤ 2 ^ t * (2 ^ t * 2 ^ (6 * t ^ 2 + 4 * t)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul ht1_le hm'1_sq_pow2)
        _ = 2 ^ (t + (t + (6 * t ^ 2 + 4 * t))) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.size * ((t + 1) * (m' + 1) ^ 2) := hB
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by omega)))

private theorem mul_pow_lt_two_pow_nat :
    ∀ (k c : Nat), ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ k < 2 ^ t := by
  intro k
  induction k with
  | zero =>
      intro c
      refine ⟨c + 1, fun t ht => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
  | succ k ih =>
      intro c
      obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (k + 1))
      refine ⟨2 * max T₁ 1, fun t ht => ?_⟩
      let s := t / 2
      have hsT : T₁ ≤ s := by omega
      have ht_le : t ≤ 3 * s := by omega
      have h2s_le : 2 * s ≤ t := by omega
      have h1 : c * 3 ^ (k + 1) * s ^ k < 2 ^ s := hT₁ s hsT
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      calc
        c * t ^ (k + 1) ≤ c * (3 * s) ^ (k + 1) :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left ht_le _)
        _ = (c * 3 ^ (k + 1) * s ^ k) * s := by
          rw [Nat.mul_pow, Nat.pow_succ s k]; ac_rfl
        _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * s) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h2s_le

private theorem le_sqrt_of_sq {a b : Nat} (h : a ^ 2 ≤ b) : a ≤ Nat.sqrt b :=
  Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using h)

private theorem sqrt_sq_le_self (b : Nat) : (Nat.sqrt b) ^ 2 ≤ b := by
  simpa [Nat.pow_two] using Nat.sqrt_le b

private theorem lt_succ_sqrt_sq_self (b : Nat) : b < (Nat.sqrt b + 1) ^ 2 := by
  simpa [Nat.pow_two] using Nat.lt_succ_sqrt b

/-- **Superpolynomial Monotone Real Circuit Lower Bound for `Clique–Coloring`:**
For every polynomial degree `d` and constant `A`, for all sufficiently large `n`, there
exists `k ≤ n` such that every `MonotoneRealCircuit (n * n)` strictly separating
`k`-cliques from `(k - 1)`-colorings has size strictly exceeding `A * n ^ d`. -/
theorem monotone_real_circuit_clique_coloring_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ C : MonotoneRealCircuit (n * n),
          StrictlySeparatesMRCCliqueColoring n k C → A * n ^ d < C.size := by
  obtain ⟨T₀, hT₀⟩ := mul_pow_lt_two_pow_nat (8 * d) (A * (2048 * 256) ^ d)
  let T := max T₀ 2
  refine ⟨2048 * T ^ 8, fun n hn => ?_⟩
  let a := n / 2048
  let b := Nat.sqrt a
  let c := Nat.sqrt b
  let t := Nat.sqrt c
  have hT8 : T ^ 8 ≤ a := by omega
  have hT4 : T ^ 4 ≤ b := le_sqrt_of_sq (by rw [← Nat.pow_mul]; exact hT8)
  have hT2 : T ^ 2 ≤ c := le_sqrt_of_sq (by rw [← Nat.pow_mul]; exact hT4)
  have hTt : T ≤ t := le_sqrt_of_sq hT2
  have ht2 : 2 ≤ t := Nat.le_trans (Nat.le_max_right _ _) hTt
  have htT0 : T₀ ≤ t := Nat.le_trans (Nat.le_max_left _ _) hTt
  have ht8_le : t ^ 8 ≤ a := by
    have h1 : t ^ 2 ≤ c := sqrt_sq_le_self c
    have h2 : t ^ 4 ≤ b := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by rw [← Nat.pow_mul]
        _ ≤ c ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ b := sqrt_sq_le_self b
    calc t ^ 8 = (t ^ 4) ^ 2 := by rw [← Nat.pow_mul]
      _ ≤ b ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ a := sqrt_sq_le_self a
  have hn_ge : 2048 * t ^ 8 ≤ n := by omega
  have ht1_le_2t : t + 1 ≤ 2 * t := by omega
  have ha_lt : a < (2 * t) ^ 8 := by
    have h1 : c < (t + 1) ^ 2 := lt_succ_sqrt_sq_self c
    have h2 : b < (c + 1) ^ 2 := lt_succ_sqrt_sq_self b
    have h3 : a < (b + 1) ^ 2 := lt_succ_sqrt_sq_self a
    have hlt_c : c + 1 ≤ (2 * t) ^ 2 := by
      have hsq1 : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left ht1_le_2t 2
      exact Nat.le_trans h1 hsq1
    have hlt_b : b + 1 ≤ (2 * t) ^ 4 := by
      have hsq2 : (c + 1) ^ 2 ≤ (2 * t) ^ 4 := by
        calc (c + 1) ^ 2 ≤ ((2 * t) ^ 2) ^ 2 := Nat.pow_le_pow_left hlt_c 2
          _ = (2 * t) ^ 4 := by rw [← Nat.pow_mul]
      exact Nat.le_trans h2 hsq2
    have hsq3 : (b + 1) ^ 2 ≤ (2 * t) ^ 8 := by
      calc (b + 1) ^ 2 ≤ ((2 * t) ^ 4) ^ 2 := Nat.pow_le_pow_left hlt_b 2
        _ = (2 * t) ^ 8 := by rw [← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le h3 hsq3
  have hn_le : n ≤ (2048 * 256) * t ^ 8 := by
    have h28 : (2 * t) ^ 8 = 256 * t ^ 8 := by rw [Nat.mul_pow]
    have ha_le : a + 1 ≤ 256 * t ^ 8 := h28 ▸ ha_lt
    have hn_bound : n ≤ 2048 * (a + 1) := by omega
    calc
      n ≤ 2048 * (a + 1) := hn_bound
      _ ≤ 2048 * (256 * t ^ 8) := Nat.mul_le_mul_left 2048 ha_le
      _ = (2048 * 256) * t ^ 8 := (Nat.mul_assoc _ _ _).symm
  have hkn : t ^ 2 + 1 ≤ n := by
    have ht2_le : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht2_pos : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
    omega
  refine ⟨t ^ 2 + 1, hkn, fun C hsep => ?_⟩
  have hlow : 2 ^ t ≤ C.size := monotone_real_circuit_clique_coloring_exp_lb ht2 hn_ge hsep
  have hpoly : A * n ^ d < 2 ^ t := by
    calc
      A * n ^ d ≤ A * ((2048 * 256) * t ^ 8) ^ d :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn_le d)
      _ = A * ((2048 * 256) ^ d * (t ^ 8) ^ d) := by rw [Nat.mul_pow]
      _ = (A * (2048 * 256) ^ d) * t ^ (8 * d) := by rw [← Nat.pow_mul, Nat.mul_assoc]
      _ < 2 ^ t := hT₀ t htT0
  exact Nat.lt_of_lt_of_le hpoly hlow

/-! ## Section 3: Unconditional Cutting Planes Lower Bound, `PHP` Separation, & Synthesis -/

/-- Every clause in the clique half `(cliqueColoringSplitCNF n k).clausesA` contains at most
one shared edge variable `z`. -/
theorem cliqueColoringSplitCNF_maxZLiterals_le_one (n k : Nat) :
    maxZLiterals (nA := k * n) (nB := n * (k - 1)) (nZ := n * n)
      (cliqueColoringSplitCNF n k).clausesA ≤ 1 := by
  refine maxZLiterals_le_of_all fun c hc => ?_
  dsimp only [cliqueColoringSplitCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      suffices hz : ∀ (us : List (Fin n)),
          zVarsOfClause (nA := k * n) (nB := n * (k - 1)) (nZ := n * n)
            (us.map fun u => ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), true⟩) = [] by
        rw [hz]; exact Nat.zero_le 1
      intro us
      induction us with
      | nil => rfl
      | cons u us ih =>
          rw [List.map_cons]
          dsimp only [zVarsOfClause]
          have hlt : ¬ (k * n + n * (k - 1) ≤
              (splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u)).val) := by
            dsimp only [splitVarX]; have := (cliqueSlotVar n k a u).isLt; omega
          simp only [hlt, ↓reduceDIte, ih]
    · simp only [ccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        dsimp only [zVarsOfClause, splitVarX]
        have h1 : ¬ (k * n + n * (k - 1) ≤ (cliqueSlotVar n k a u).val) := by
          have := (cliqueSlotVar n k a u).isLt; omega
        have h2 : ¬ (k * n + n * (k - 1) ≤ (cliqueSlotVar n k b u).val) := by
          have := (cliqueSlotVar n k b u).isLt; omega
        simp only [h1, h2, ↓reduceDIte, List.length_nil, Nat.zero_le]
      · cases hmem
  · simp only [ccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · obtain rfl := List.mem_singleton.mp hmem2
        dsimp only [zVarsOfClause, splitVarX, splitVarZ]
        have h1 : ¬ (k * n + n * (k - 1) ≤ (cliqueSlotVar n k a u).val) := by
          have := (cliqueSlotVar n k a u).isLt; omega
        have h2 : ¬ (k * n + n * (k - 1) ≤ (cliqueSlotVar n k b v).val) := by
          have := (cliqueSlotVar n k b v).isLt; omega
        have h3 : k * n + n * (k - 1) ≤ k * n + n * (k - 1) + (edgeVar n u v).val := by omega
        simp only [h1, h2, h3, ↓reduceDIte, List.length_cons, List.length_nil, le_refl]
      · cases hmem2
    · cases hmem1

/-- **Unconditional `2 ^ Ω(n ^ (1/8))` Cutting Planes Lower Bound for `Clique–Coloring`
(Pudlák 1997):**
For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every Cutting Planes refutation
`π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` satisfies
`2 ^ t ≤ π.size + 1` (and `2 ^ t - 1 ≤ π.size`). -/
theorem cutting_planes_clique_coloring_exp_lower_bound {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  have hinterp :=
    cp_extracts_monotone_real_interpolant S (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  obtain ⟨_, hsz, hA, hB⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1))
  rw [hmax1, Nat.one_mul] at hsz
  let I := extractCPRealInterpolant S π
  have hsep : SeparatesMRCCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow : 2 ^ t ≤ I.size :=
    monotone_real_circuit_clique_coloring_exp_lb ht hn
      (strictlySeparatesMRCCliqueColoring_of_separates hsep)
  change I.size ≤ π.size + 1 at hsz
  exact ⟨Nat.le_trans hlow hsz, by omega⟩

/-- **Unconditional Superpolynomial Cutting Planes Lower Bound for `Clique–Coloring`:**
For every degree `d` and constant `A`, for all sufficiently large `n`, there exists `k ≤ n`
such that every Cutting Planes refutation of `cliqueColoringSplitCNF n k` has size
strictly exceeding `A * n ^ d`. -/
theorem cutting_planes_clique_coloring_superpoly_lower_bound (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : CPProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size := by
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly (A + 1) d
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨k, hkn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨k, hkn, fun π => ?_⟩
  let S := cliqueColoringSplitCNF n k
  have hinterp :=
    cp_extracts_monotone_real_interpolant S (cliqueColoringSplitCNF_zPosOnlyInA n k) π
  obtain ⟨_, hsz, hA, hB⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (cliqueColoringSplitCNF_maxZLiterals_le_one n k)
  rw [hmax1, Nat.one_mul] at hsz
  let I := extractCPRealInterpolant S π
  have hsep : SeparatesMRCCliqueColoring n k I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlt := hbound I (strictlySeparatesMRCCliqueColoring_of_separates hsep)
  have hnd : 1 ≤ n ^ d := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_trans (Nat.le_max_right _ _) hn))
  have h1 : A * n ^ d + 1 ≤ (A + 1) * n ^ d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  change I.size ≤ π.size + 1 at hsz
  omega

/-- **Cook–Coullard–Turán (1987) Polynomial `O(n ^ 3)` Cutting Planes Refutation of `PHP_n`:**
Every pigeonhole CNF `phpCNF n` admits an explicit Cutting Planes refutation of length
`≤ 3 * (n + 1) ^ 3`. -/
theorem cutting_planes_proves_php_poly_size (n : Nat) :
    ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3 :=
  php_cuttingPlanes_poly_refutation n

/-- **Exponential Separation of Cutting Planes from Tree Resolution on `PHP_n`:**
Cutting Planes refutes `phpCNF n` in `≤ 3 * (n + 1) ^ 3` lines whereas every
Tree Resolution refutation requires size `≥ 2 ^ n`. -/
theorem cutting_planes_exponentially_separates_from_treeRes (n : Nat) :
    (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) ∧
    unSatWord (encodeFormula (phpFormula n)) = true :=
  cuttingPlanes_exponentially_separates_from_treeRes_on_php n

/-- **Master Synthesis — Pudlák (1997) Cutting Planes Feasible Interpolation, Exponential
Lower Bound, `PHP` Separation, & `DAGRes` Simulation:**
Bundles all five headline results:
1. Monotone real feasible interpolation for Cutting Planes (`cp_extracts_monotone_real_interpolant`);
2. `2 ^ Ω(n ^ (1/8))` monotone real circuit lower bound on `Clique–Coloring`
   (`monotone_real_circuit_clique_coloring_exp_lb`);
3. Unconditional `2 ^ Ω(n ^ (1/8))` and superpolynomial Cutting Planes lower bounds on
   `cliqueColoringSplitCNF` (`cutting_planes_clique_coloring_exp_lower_bound`,
   `cutting_planes_clique_coloring_superpoly_lower_bound`);
4. Polynomial `O(n ^ 3)` Cutting Planes refutations of `phpCNF n` and exponential separation
   from Tree Resolution (`cutting_planes_proves_php_poly_size`,
   `cutting_planes_exponentially_separates_from_treeRes`);
5. Polynomial simulation of general DAG Resolution by Cutting Planes (`cp_p_simulates_dagRes`). -/
theorem pudlak_cutting_planes_synthesis :
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
      ∀ π : CPProof S.toCNF,
        let I := extractCPRealInterpolant S π
        I.WellFormed ∧
        I.size ≤ max 1 (maxZLiterals S.clausesA) * π.size + 1 ∧
        SeparatesMRC I
          (fun z => ∃ x : Assignment nA, S.evalA x z = true)
          (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ C : MonotoneRealCircuit (n * n),
        StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : CPProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size) ∧
    (∀ n : Nat,
      (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) ∧
      unSatWord (encodeFormula (phpFormula n)) = true) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      ∃ ρ : CPProof cnf, ρ.size ≤ (6 * n + 2) * π.size + 3) :=
  ⟨fun S hpos π => cp_extracts_monotone_real_interpolant S hpos π,
   fun ht hn _ hsep => monotone_real_circuit_clique_coloring_exp_lb ht hn hsep,
   fun ht hn π => cutting_planes_clique_coloring_exp_lower_bound ht hn π,
   fun A d => cutting_planes_clique_coloring_superpoly_lower_bound A d,
   fun n => cutting_planes_exponentially_separates_from_treeRes n,
   fun π => cp_p_simulates_dagRes π⟩

end PNP.PudlakCuttingPlanesLowerBound
