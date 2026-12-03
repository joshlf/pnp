/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Spectral expanders for the INW generator

This module develops the expander theory used by Impagliazzo, Nisan, and Wigderson,
*Pseudorandomness for network algorithms* (STOC 1994, `doi:10.1145/195058.195190`).

Graphs are given by a neighbour function `nbr : V → L → V` on a finite vertex type `V` with a finite
label type `L`. The random-walk operator averages over labels:
`walk G g u = 𝔼_e g (nbr u e)`. All expectations are real-valued uniform averages (`avg`).

## Main results

* `IsSpectral G lam`: the walk operator preserves averages and contracts every mean-zero function
  by the factor `lam` in the normalized `L₂` norm. This is the statement
  `‖W v‖₂ ≤ lam ‖v‖₂` for all `v ⊥ 1`.
* `expander_mixing_lemma`: for all real `f, g`,
  `|𝔼_{u,e} f u * g (nbr u e) - 𝔼 f * 𝔼 g| ≤ lam * √(𝔼 f²) * √(𝔼 g²)`.
  The set version `expander_mixing_sets` gives `|μ(E(A,B)) - μ(A) μ(B)| ≤ lam * √(μ(A) μ(B))`.
* `IsSpectral.comp` and `IsSpectral.pow`: composing walks multiplies the spectral bounds, so the
  `t`-step walk has bound `lam ^ t` with `t` copies of the label.
* Fourier analysis on the Boolean cube `Cube m = Fin m → ZMod 2`: orthogonality of characters,
  inversion, and Parseval. A Cayley graph `cayley s` is a spectral expander whenever every
  nontrivial character has bias at most `lam` on the generator family `s` (`cayley_isSpectral`).
* An explicit small-bias family: for a finite field `F` of characteristic two and a nonzero
  `𝔽₂`-linear functional `φ`, the vectors `(φ (x ^ i * y))_{i < m}` indexed by `(x, y) ∈ F × F`
  have bias at most `(m - 1) / |F|` (`aghpVec_bias_le`). Hence `aghpGraph` is a spectral
  expander on `2 ^ m` vertices of degree `|F| ^ 2` with `lam = (m - 1) / |F|`
  (`aghpGraph_isSpectral`). With `F = GaloisField 2 ℓ` this gives, for every target
  `2 ^ (-t)`, an expander with `2 * (Nat.log 2 m + 1 + t)` label bits
  (`exists_cube_expander_small_lambda`). The label length is logarithmic in the number of
  vertex bits `m`, so the family is far from the trivial complete graph.
-/

namespace PNP.INW94SpectralExpanderCore

open Finset

universe u v w

section Averages

variable {α : Type u} [Fintype α]

/-- The uniform average `𝔼_{x ∈ α} f x` of a real function on a finite type. It equals `0` on an
empty type. -/
noncomputable def avg (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

/-- Averages are additive. -/
theorem avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

/-- Averages commute with subtraction. -/
theorem avg_sub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

/-- Averages commute with left multiplication by a constant. -/
theorem avg_const_mul (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

/-- Averages commute with right multiplication by a constant. -/
theorem avg_mul_const (c : ℝ) (f : α → ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]
  ring

/-- The average of a constant over a nonempty type is that constant. -/
theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Averages of nonnegative functions are nonnegative. -/
theorem avg_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

/-- Averages are monotone. -/
theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  gcongr with x
  exact h x

/-- The absolute value of an average is at most the average of absolute values. -/
theorem abs_avg_le (f : α → ℝ) : |avg f| ≤ avg (fun x => |f x|) := by
  unfold avg
  rw [abs_div, Nat.abs_cast]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

/-- Averages are invariant under relabelling by an equivalence. -/
theorem avg_equiv {β : Type v} [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The average over a product type is the iterated average. -/
theorem avg_prod {β : Type v} [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

/-- Iterated averages commute. -/
theorem avg_comm {β : Type v} [Fintype β] (f : α → β → ℝ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

/-- Averages commute with finite sums. -/
theorem avg_sum {ι : Type v} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz for averages, squared form. -/
theorem avg_mul_sq_le (f g : α → ℝ) :
    avg (fun x => f x * g x) ^ 2 ≤ avg (fun x => f x ^ 2) * avg (fun x => g x ^ 2) := by
  unfold avg
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [div_pow, div_mul_div_comm, ← sq]
  gcongr

/-- Cauchy–Schwarz for averages: `|𝔼 f g| ≤ √(𝔼 f²) √(𝔼 g²)`. -/
theorem abs_avg_mul_le (f g : α → ℝ) :
    |avg (fun x => f x * g x)| ≤ √(avg (fun x => f x ^ 2)) * √(avg (fun x => g x ^ 2)) := by
  rw [← Real.sqrt_mul (avg_nonneg fun x => sq_nonneg (f x))]
  exact Real.abs_le_sqrt (avg_mul_sq_le f g)

/-- The second moment about the mean is at most the second moment:
`𝔼 (f - 𝔼 f)² ≤ 𝔼 f²`. -/
theorem avg_sq_sub_avg_le [Nonempty α] (f : α → ℝ) :
    avg (fun x => (f x - avg f) ^ 2) ≤ avg (fun x => f x ^ 2) := by
  have h : avg (fun x => (f x - avg f) ^ 2) = avg (fun x => f x ^ 2) - avg f ^ 2 := by
    have e : (fun x => (f x - avg f) ^ 2)
        = fun x => (f x ^ 2 + (-2 * avg f) * f x) + avg f ^ 2 := by
      funext x
      ring
    rw [e, avg_add, avg_add, avg_const_mul, avg_const]
    ring
  rw [h]
  nlinarith [sq_nonneg (avg f)]

end Averages

section Graphs

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L]

/-- A labelled graph on `V` with label type `L`: every vertex `u` and label `e` determine the
neighbour `nbr u e`. Every vertex has exactly `|L|` outgoing (labelled) edges. -/
structure LabelledGraph (V : Type u) (L : Type v) where
  -- The neighbour of a vertex along a given label.
  nbr : V → L → V

/-- The normalized random-walk operator `(W g)(u) = 𝔼_e g (nbr u e)`. -/
noncomputable def walk (G : LabelledGraph V L) (g : V → ℝ) (u : V) : ℝ :=
  avg (fun e => g (G.nbr u e))

/-- In-regularity: the walk operator preserves averages. Equivalently every vertex has in-degree
`|L|`, so the uniform distribution is stationary. -/
def InRegular (G : LabelledGraph V L) : Prop :=
  ∀ g : V → ℝ, avg (walk G g) = avg g

/-- `G` is a `lam`-spectral expander: `lam ≥ 0`, the walk preserves averages, and every
mean-zero function `g` satisfies `𝔼 (W g)² ≤ lam² 𝔼 g²`, i.e. `‖W g‖₂ ≤ lam ‖g‖₂` on `1^⊥`. -/
def IsSpectral (G : LabelledGraph V L) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ InRegular G ∧
    ∀ g : V → ℝ, avg g = 0 → avg (fun u => walk G g u ^ 2) ≤ lam ^ 2 * avg (fun u => g u ^ 2)

/-- The expander-mixing property with parameter `lam`: a uniformly random edge `(u, nbr u e)`
is `lam`-close to a pair of independent uniform vertices against every pair of test functions. -/
def HasMixing (G : LabelledGraph V L) (lam : ℝ) : Prop :=
  ∀ f g : V → ℝ,
    |avg (fun u => avg (fun e => f u * g (G.nbr u e))) - avg f * avg g|
      ≤ lam * √(avg (fun u => f u ^ 2)) * √(avg (fun u => g u ^ 2))

omit [Fintype V] in
/-- The walk operator is additive. -/
theorem walk_add (G : LabelledGraph V L) (f g : V → ℝ) :
    walk G (fun x => f x + g x) = fun u => walk G f u + walk G g u := by
  funext u
  exact avg_add _ _

omit [Fintype V] in
/-- The walk operator commutes with subtraction. -/
theorem walk_sub (G : LabelledGraph V L) (f g : V → ℝ) :
    walk G (fun x => f x - g x) = fun u => walk G f u - walk G g u := by
  funext u
  exact avg_sub _ _

omit [Fintype V] in
/-- The walk operator fixes constants. -/
theorem walk_const [Nonempty L] (G : LabelledGraph V L) (c : ℝ) :
    walk G (fun _ => c) = fun _ => c := by
  funext u
  exact avg_const c

/-- The edge average `𝔼_{u,e} f u g (nbr u e)` equals `𝔼_u f u (W g)(u)`. -/
theorem edge_avg_eq (G : LabelledGraph V L) (f g : V → ℝ) :
    avg (fun u => avg (fun e => f u * g (G.nbr u e))) = avg (fun u => f u * walk G g u) := by
  congr 1
  funext u
  exact avg_const_mul _ _

/-- **Expander Mixing Lemma.** A `lam`-spectral expander has the `lam`-mixing property:
`|𝔼_{u,e} f u g (nbr u e) - 𝔼 f 𝔼 g| ≤ lam √(𝔼 f²) √(𝔼 g²)`. -/
theorem expander_mixing_lemma [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) : HasMixing G lam := by
  obtain ⟨hlam, hreg, hspec⟩ := hG
  intro f g
  set g' : V → ℝ := fun x => g x - avg g with hg'
  set f' : V → ℝ := fun x => f x - avg f with hf'
  have hg'0 : avg g' = 0 := by
    rw [hg', avg_sub, avg_const]
    ring
  have hwalk : walk G g = fun u => walk G g' u + avg g := by
    have : g = fun x => g' x + avg g := by
      funext x
      simp [hg']
    conv_lhs => rw [this]
    rw [walk_add, walk_const]
  have hWg'0 : avg (walk G g') = 0 := by rw [hreg, hg'0]
  have key : avg (fun u => avg (fun e => f u * g (G.nbr u e))) - avg f * avg g
      = avg (fun u => f' u * walk G g' u) := by
    rw [edge_avg_eq, hwalk]
    have e1 : (fun u => f u * (walk G g' u + avg g))
        = fun u => f u * walk G g' u + f u * avg g := by
      funext u
      ring
    have e2 : (fun u => f' u * walk G g' u)
        = fun u => f u * walk G g' u - avg f * walk G g' u := by
      funext u
      simp only [hf']
      ring
    rw [e1, avg_add, avg_mul_const, e2, avg_sub, avg_const_mul, hWg'0]
    ring
  rw [key]
  calc |avg (fun u => f' u * walk G g' u)|
      ≤ √(avg (fun u => f' u ^ 2)) * √(avg (fun u => walk G g' u ^ 2)) := abs_avg_mul_le _ _
    _ ≤ √(avg (fun u => f u ^ 2)) * (lam * √(avg (fun u => g u ^ 2))) := by
        gcongr
        · exact avg_sq_sub_avg_le f
        · calc √(avg (fun u => walk G g' u ^ 2))
              ≤ √(lam ^ 2 * avg (fun u => g' u ^ 2)) := Real.sqrt_le_sqrt (hspec g' hg'0)
            _ = lam * √(avg (fun u => g' u ^ 2)) := by
                rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
            _ ≤ lam * √(avg (fun u => g u ^ 2)) := by
                gcongr
                exact avg_sq_sub_avg_le g
    _ = lam * √(avg (fun u => f u ^ 2)) * √(avg (fun u => g u ^ 2)) := by ring

end Graphs

section Composition

variable {V : Type u} [Fintype V]

/-- Composition of walks: a `G`-step followed by an `H`-step, with pairs of labels. -/
def LabelledGraph.comp {L₁ : Type v} {L₂ : Type w} (G : LabelledGraph V L₁)
    (H : LabelledGraph V L₂) : LabelledGraph V (L₁ × L₂) :=
  ⟨fun u e => H.nbr (G.nbr u e.1) e.2⟩

omit [Fintype V] in
/-- The walk operator of a composition is the composition of the walk operators. -/
theorem walk_comp {L₁ : Type v} {L₂ : Type w} [Fintype L₁] [Fintype L₂]
    (G : LabelledGraph V L₁) (H : LabelledGraph V L₂) (g : V → ℝ) :
    walk (G.comp H) g = walk G (walk H g) := by
  funext u
  exact avg_prod _

/-- Spectral bounds multiply under composition: if `G` is a `l₁`-expander and `H` is a
`l₂`-expander on the same vertex set, then `G.comp H` is a `l₁ * l₂`-expander. -/
theorem IsSpectral.comp {L₁ : Type v} {L₂ : Type w} [Fintype L₁] [Fintype L₂]
    {G : LabelledGraph V L₁} {H : LabelledGraph V L₂} {l₁ l₂ : ℝ}
    (hG : IsSpectral G l₁) (hH : IsSpectral H l₂) : IsSpectral (G.comp H) (l₁ * l₂) := by
  obtain ⟨h1, r1, s1⟩ := hG
  obtain ⟨h2, r2, s2⟩ := hH
  refine ⟨mul_nonneg h1 h2, fun g => by rw [walk_comp, r1, r2], fun g hg => ?_⟩
  rw [walk_comp]
  have hHg : avg (walk H g) = 0 := by rw [r2, hg]
  calc avg (fun u => walk G (walk H g) u ^ 2)
      ≤ l₁ ^ 2 * avg (fun u => walk H g u ^ 2) := s1 _ hHg
    _ ≤ l₁ ^ 2 * (l₂ ^ 2 * avg (fun u => g u ^ 2)) := by
        gcongr
        exact s2 g hg
    _ = (l₁ * l₂) ^ 2 * avg (fun u => g u ^ 2) := by ring

variable {L : Type v} [Fintype L]

/-- The neighbour function of the `t`-step walk: follow the labels `es 0, es 1, …` in order. -/
def powNbr (G : LabelledGraph V L) : (t : ℕ) → V → (Fin t → L) → V
  | 0, u, _ => u
  | t + 1, u, es => powNbr G t (G.nbr u (es 0)) (Fin.tail es)

/-- The `t`-th walk power `G ^ t`, whose labels are `t`-tuples of labels of `G`. -/
def LabelledGraph.pow (G : LabelledGraph V L) (t : ℕ) : LabelledGraph V (Fin t → L) :=
  ⟨powNbr G t⟩

omit [Fintype V] in
/-- The zeroth walk power has the identity walk operator. -/
theorem walk_pow_zero (G : LabelledGraph V L) (g : V → ℝ) : walk (G.pow 0) g = g := by
  funext u
  exact avg_const (g u)

omit [Fintype V] in
/-- One more step of the walk power applies one more `G`-walk operator. -/
theorem walk_pow_succ (G : LabelledGraph V L) (t : ℕ) (g : V → ℝ) :
    walk (G.pow (t + 1)) g = walk G (walk (G.pow t) g) := by
  funext u
  unfold walk
  rw [← avg_equiv (Fin.consEquiv fun _ => L), avg_prod]
  rfl

/-- **Walk powering.** If `G` is a `lam`-spectral expander then `G ^ t` is a `lam ^ t`-spectral
expander using `t` labels of `G`; the second eigenvalue decays geometrically. -/
theorem IsSpectral.pow [Nonempty L] {G : LabelledGraph V L} {lam : ℝ} (hG : IsSpectral G lam) :
    ∀ t : ℕ, IsSpectral (G.pow t) (lam ^ t)
  | 0 => by
      refine ⟨by norm_num, fun g => by rw [walk_pow_zero], fun g _ => ?_⟩
      rw [walk_pow_zero]
      simp
  | t + 1 => by
      obtain ⟨h1, r1, s1⟩ := hG
      obtain ⟨h2, r2, s2⟩ := IsSpectral.pow ⟨h1, r1, s1⟩ t
      refine ⟨pow_nonneg h1 _, fun g => by rw [walk_pow_succ, r1, r2], fun g hg => ?_⟩
      rw [walk_pow_succ]
      have hHg : avg (walk (G.pow t) g) = 0 := by rw [r2, hg]
      calc avg (fun u => walk G (walk (G.pow t) g) u ^ 2)
          ≤ lam ^ 2 * avg (fun u => walk (G.pow t) g u ^ 2) := s1 _ hHg
        _ ≤ lam ^ 2 * ((lam ^ t) ^ 2 * avg (fun u => g u ^ 2)) := by
            gcongr
            exact s2 g hg
        _ = (lam ^ (t + 1)) ^ 2 * avg (fun u => g u ^ 2) := by ring

end Composition

section SetsAndTransport

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L] [DecidableEq V]

/-- The `0/1` indicator of a finite set of vertices. -/
def ind (A : Finset V) (u : V) : ℝ := if u ∈ A then 1 else 0

omit [Fintype V] in
/-- Indicators are idempotent. -/
theorem ind_sq (A : Finset V) (u : V) : ind A u ^ 2 = ind A u := by
  unfold ind
  split_ifs <;> norm_num

/-- The density `μ(A) = |A| / |V|` of a set of vertices. -/
noncomputable def density (A : Finset V) : ℝ := avg (ind A)

/-- The edge density `μ(E(A, B)) = Pr_{u, e}[u ∈ A ∧ nbr u e ∈ B]`. -/
noncomputable def edgeDensity (G : LabelledGraph V L) (A B : Finset V) : ℝ :=
  avg (fun u => avg (fun e => ind A u * ind B (G.nbr u e)))

/-- Densities are nonnegative. -/
theorem density_nonneg (A : Finset V) : 0 ≤ density A :=
  avg_nonneg fun u => by unfold ind; split_ifs <;> norm_num

/-- **Expander Mixing Lemma, set form.** For a graph with the `lam`-mixing property,
`|μ(E(A, B)) - μ(A) μ(B)| ≤ lam √(μ(A) μ(B))`. -/
theorem expander_mixing_sets {G : LabelledGraph V L} {lam : ℝ} (hG : HasMixing G lam)
    (A B : Finset V) :
    |edgeDensity G A B - density A * density B| ≤ lam * √(density A * density B) := by
  have h := hG (ind A) (ind B)
  simp only [ind_sq] at h
  rw [Real.sqrt_mul (density_nonneg A), ← mul_assoc]
  exact h

end SetsAndTransport

section Transport

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L]

/-- Relabel the vertices of a graph along an equivalence `e : V ≃ V'`. -/
def LabelledGraph.transport {V' : Type w} (G : LabelledGraph V L) (e : V ≃ V') :
    LabelledGraph V' L :=
  ⟨fun u l => e (G.nbr (e.symm u) l)⟩

/-- The mixing property is invariant under relabelling the vertices. -/
theorem HasMixing.transport {V' : Type w} [Fintype V'] {G : LabelledGraph V L} {lam : ℝ}
    (hG : HasMixing G lam) (e : V ≃ V') : HasMixing (G.transport e) lam := by
  intro f g
  have h := hG (fun x => f (e x)) (fun x => g (e x))
  have h1 : avg (fun u => avg (fun l => f u * g ((G.transport e).nbr u l)))
      = avg (fun x => avg (fun l => f (e x) * g (e (G.nbr x l)))) := by
    rw [← avg_equiv e (fun u => avg (fun l => f u * g ((G.transport e).nbr u l)))]
    simp [LabelledGraph.transport]
  have h2 : avg f = avg (fun x => f (e x)) := (avg_equiv e f).symm
  have h3 : avg g = avg (fun x => g (e x)) := (avg_equiv e g).symm
  have h4 : avg (fun u => f u ^ 2) = avg (fun x => f (e x) ^ 2) :=
    (avg_equiv e (fun u => f u ^ 2)).symm
  have h5 : avg (fun u => g u ^ 2) = avg (fun x => g (e x) ^ 2) :=
    (avg_equiv e (fun u => g u ^ 2)).symm
  rw [h1, h2, h3, h4, h5]
  exact h

/-- The mixing property is monotone in the parameter. -/
theorem HasMixing.mono {G : LabelledGraph V L} {lam lam' : ℝ} (hG : HasMixing G lam)
    (hle : lam ≤ lam') : HasMixing G lam' := by
  intro f g
  refine (hG f g).trans ?_
  gcongr

end Transport

section Cube

/-- The Boolean cube `𝔽₂^m`, an elementary abelian `2`-group with `2 ^ m` elements. -/
abbrev Cube (m : ℕ) : Type := Fin m → ZMod 2

variable {m : ℕ}

/-- The standard bilinear form `a · u = ∑ᵢ aᵢ uᵢ` on `𝔽₂^m`. -/
def dot (a u : Cube m) : ZMod 2 := ∑ i, a i * u i

/-- The sign character `(-1)^x` of `𝔽₂`, as a real number. -/
def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

/-- The character `χ_a(u) = (-1)^{a · u}` of `𝔽₂^m`. -/
def chi (a u : Cube m) : ℝ := sgn (dot a u)

/-- Every element of `𝔽₂` is `0` or `1`. -/
theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- The sign character is multiplicative. -/
theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [sgn, h11, h10]

/-- `(-1)^0 = 1`. -/
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- `(-1)^1 = -1`. -/
theorem sgn_one : sgn 1 = -1 := by
  simp [sgn]

/-- The sign character squares to one. -/
theorem sgn_mul_self (x : ZMod 2) : sgn x * sgn x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- Every element of the cube is its own negative: `u + u = 0`. -/
theorem cube_add_self (u : Cube m) : u + u = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (u i) with h | h <;> rw [h] <;> decide

/-- `u + v = 0` in the cube iff `u = v`. -/
theorem cube_add_eq_zero_iff (u v : Cube m) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [add_assoc, cube_add_self] using this
  · rintro rfl
    exact cube_add_self u

/-- The bilinear form is additive in its second argument. -/
theorem dot_add_right (a u v : Cube m) : dot a (u + v) = dot a u + dot a v := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The bilinear form is symmetric. -/
theorem dot_comm (a u : Cube m) : dot a u = dot u a := by
  simp only [dot, mul_comm]

/-- Characters are multiplicative: `χ_a(u + v) = χ_a(u) χ_a(v)`. -/
theorem chi_add_right (a u v : Cube m) : chi a (u + v) = chi a u * chi a v := by
  simp only [chi, dot_add_right, sgn_add]

/-- Characters are symmetric: `χ_a(u) = χ_u(a)`. -/
theorem chi_comm (a u : Cube m) : chi a u = chi u a := by
  simp only [chi, dot_comm]

/-- The trivial character is constantly `1`. -/
theorem chi_zero_left (u : Cube m) : chi 0 u = 1 := by
  simp [chi, dot, sgn]

/-- Characters square to one. -/
theorem chi_mul_self (a u : Cube m) : chi a u * chi a u = 1 := sgn_mul_self _

/-- The cube has `2 ^ m` elements. -/
theorem card_cube : Fintype.card (Cube m) = 2 ^ m := by
  simp [Cube]

/-- **Orthogonality of characters.** `∑_u χ_a(u) = 2^m` if `a = 0`, and `0` otherwise. -/
theorem sum_chi (a : Cube m) : ∑ u, chi a u = if a = 0 then (2 : ℝ) ^ m else 0 := by
  split_ifs with ha
  · subst ha
    simp [chi_zero_left]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hai : a i = 1 := by
      rcases zmod2_cases (a i) with h | h
      · exact absurd h hi
      · exact h
    have hde : dot a ((Pi.single i 1 : Cube m)) = 1 := by
      simp [dot, Pi.single_apply, hai]
    have hshift : ∑ u, chi a (u + (Pi.single i 1 : Cube m)) = ∑ u, chi a u :=
      Fintype.sum_equiv (Equiv.addRight ((Pi.single i 1 : Cube m))) _ _ (fun _ => rfl)
    have hneg : ∑ u, chi a (u + (Pi.single i 1 : Cube m)) = - ∑ u, chi a u := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [chi_add_right, chi, chi, hde, sgn_one]
      ring
    linarith

/-- The Fourier coefficient `f̂(a) = 𝔼_u f(u) χ_a(u)`. -/
noncomputable def fhat (f : Cube m → ℝ) (a : Cube m) : ℝ := avg (fun u => f u * chi a u)

/-- The zeroth Fourier coefficient is the mean. -/
theorem fhat_zero (f : Cube m → ℝ) : fhat f 0 = avg f := by
  simp [fhat, chi_zero_left]

/-- **Fourier inversion** on `𝔽₂^m`: `f(u) = ∑_a f̂(a) χ_a(u)`. -/
theorem fourier_inversion (f : Cube m → ℝ) (u : Cube m) : ∑ a, fhat f a * chi a u = f u := by
  have h1 : ∀ a, fhat f a * chi a u = avg (fun v => f v * chi (v + u) a) := by
    intro a
    rw [fhat, ← avg_mul_const (chi a u) (fun v => f v * chi a v)]
    congr 1
    funext v
    rw [mul_assoc, ← chi_add_right, chi_comm]
  simp_rw [h1]
  rw [← avg_sum]
  have h2 : ∀ v, ∑ a, f v * chi (v + u) a = if v = u then f u * 2 ^ m else 0 := by
    intro v
    rw [← Finset.mul_sum, sum_chi]
    by_cases hv : v = u
    · subst hv
      simp [cube_add_self]
    · have : v + u ≠ 0 := fun h => hv ((cube_add_eq_zero_iff v u).mp h)
      simp [hv, this]
  simp_rw [h2]
  unfold avg
  rw [Finset.sum_ite_eq' Finset.univ u, card_cube]
  simp

/-- **Parseval's identity** on `𝔽₂^m`: `𝔼_u f(u) g(u) = ∑_a f̂(a) ĝ(a)`. -/
theorem parseval (f g : Cube m → ℝ) : avg (fun u => f u * g u) = ∑ a, fhat f a * fhat g a := by
  have h : (fun u => f u * g u) = fun u => ∑ a, fhat g a * (f u * chi a u) := by
    funext u
    conv_lhs => rw [← fourier_inversion g u]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h, avg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avg_const_mul]
  simp only [fhat]
  ring

/-- The Cayley graph of `𝔽₂^m` with respect to a generator family `s : S → 𝔽₂^m`:
`nbr u e = u + s e`. -/
def cayley {S : Type v} (s : S → Cube m) : LabelledGraph (Cube m) S :=
  ⟨fun u e => u + s e⟩

/-- The bias `𝔼_e χ_a(s e)` of a generator family against the character `χ_a`. -/
noncomputable def bias {S : Type v} [Fintype S] (s : S → Cube m) (a : Cube m) : ℝ :=
  avg (fun e => chi a (s e))

/-- The walk operator of a Cayley graph is diagonal in the Fourier basis, with eigenvalue
`bias s a` on `χ_a`. -/
theorem fhat_walk_cayley {S : Type v} [Fintype S] (s : S → Cube m) (g : Cube m → ℝ)
    (a : Cube m) : fhat (walk (cayley s) g) a = bias s a * fhat g a := by
  have shift : ∀ x : Cube m, avg (fun u => g (u + x) * chi a u) = chi a x * fhat g a := by
    intro x
    have hfun : (fun u => g (u + x) * chi a u)
        = fun u => (fun v => chi a x * (g v * chi a v)) (Equiv.addRight x u) := by
      funext u
      simp only [Equiv.coe_addRight]
      rw [chi_add_right]
      linear_combination (-(g (u + x) * chi a u)) * chi_mul_self a x
    rw [hfun, avg_equiv (Equiv.addRight x) (fun v => chi a x * (g v * chi a v)), avg_const_mul]
    rfl
  unfold fhat walk bias
  have e1 : (fun u => avg (fun e => g ((cayley s).nbr u e)) * chi a u)
      = fun u => avg (fun e => g (u + s e) * chi a u) := by
    funext u
    rw [← avg_mul_const]
    rfl
  rw [e1, avg_comm]
  simp_rw [shift]
  rw [avg_mul_const]
  rfl

/-- Cayley graphs of `𝔽₂^m` are in-regular. -/
theorem cayley_inRegular {S : Type v} [Fintype S] [Nonempty S] (s : S → Cube m) :
    InRegular (cayley s) := by
  intro g
  unfold walk
  rw [avg_comm]
  have : ∀ e, avg (fun u => g ((cayley s).nbr u e)) = avg g := fun e =>
    avg_equiv (Equiv.addRight (s e)) g
  simp_rw [this]
  exact avg_const _

/-- **Cayley graphs from small-bias families are spectral expanders.** If every nontrivial
character has bias at most `lam` in absolute value, then `cayley s` is a `lam`-spectral
expander. -/
theorem cayley_isSpectral {S : Type v} [Fintype S] [Nonempty S] (s : S → Cube m) {lam : ℝ}
    (hlam : 0 ≤ lam) (hb : ∀ a, a ≠ 0 → |bias s a| ≤ lam) : IsSpectral (cayley s) lam := by
  refine ⟨hlam, cayley_inRegular s, fun g hg => ?_⟩
  have hg0 : fhat g 0 = 0 := by rw [fhat_zero, hg]
  have hl : avg (fun u => walk (cayley s) g u ^ 2)
      = ∑ a, (bias s a) ^ 2 * fhat g a ^ 2 := by
    have := parseval (walk (cayley s) g) (walk (cayley s) g)
    simp only [← sq] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fhat_walk_cayley]
    ring
  have hr : avg (fun u => g u ^ 2) = ∑ a, fhat g a ^ 2 := by
    have := parseval g g
    simpa only [← sq] using this
  rw [hl, hr, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hg0]
  · have hsq : bias s a ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb a ha) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end Cube

section SmallBias

variable {F : Type v} [Field F] [Algebra (ZMod 2) F] {m : ℕ}

/-- Small-bias vectors in the style of Alon, Goldreich, Håstad, and Peralta: the pair
`(x, y) ∈ F × F` is sent to `(φ (x ^ i * y))_{i < m} ∈ 𝔽₂^m`. -/
def aghpVec (φ : F →ₗ[ZMod 2] ZMod 2) (m : ℕ) (p : F × F) : Cube m :=
  fun i => φ (p.1 ^ (i : ℕ) * p.2)

/-- The Cayley graph of `𝔽₂^m` generated by the small-bias family `aghpVec φ m`. It has
`2 ^ m` vertices and degree `|F| ^ 2`. -/
def aghpGraph (φ : F →ₗ[ZMod 2] ZMod 2) (m : ℕ) : LabelledGraph (Cube m) (F × F) :=
  cayley (aghpVec φ m)

/-- The polynomial `p_a(x) = ∑_{i < m} a_i x^i` attached to `a ∈ 𝔽₂^m`, evaluated in `F`. -/
def polyVal (a : Cube m) (x : F) : F := ∑ i, a i • x ^ (i : ℕ)

/-- A character of an AGHP vector is the functional applied to `p_a(x) * y`. -/
theorem dot_aghpVec (φ : F →ₗ[ZMod 2] ZMod 2) (a : Cube m) (x y : F) :
    dot a (aghpVec φ m (x, y)) = φ (polyVal a x * y) := by
  simp only [dot, aghpVec, polyVal, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
    smul_eq_mul]

/-- A nonzero `𝔽₂`-linear functional is balanced on every nonzero dilation:
`𝔼_y (-1)^{φ(c y)}` is `1` if `c = 0` and `0` otherwise. -/
theorem avg_sgn_functional [Fintype F] [DecidableEq F] {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (c : F) :
    avg (fun y : F => sgn (φ (c * y))) = if c = 0 then 1 else 0 := by
  split_ifs with hc
  · subst hc
    simp only [zero_mul, map_zero, sgn_zero]
    exact avg_const 1
  · obtain ⟨y0, hy0⟩ : ∃ y0, φ y0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext fun y => by simpa using h y)
    have hy1 : φ y0 = 1 := (zmod2_cases _).resolve_left hy0
    have hshift : avg (fun y => sgn (φ (c * (y + c⁻¹ * y0)))) = avg (fun y => sgn (φ (c * y))) :=
      avg_equiv (Equiv.addRight (c⁻¹ * y0)) (fun y => sgn (φ (c * y)))
    have hneg : (fun y => sgn (φ (c * (y + c⁻¹ * y0)))) = fun y => -1 * sgn (φ (c * y)) := by
      funext y
      have : c * (y + c⁻¹ * y0) = c * y + y0 := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [this, map_add, hy1, sgn_add, sgn_one]
      ring
    rw [hneg, avg_const_mul] at hshift
    linarith

/-- The bias of the AGHP family against `χ_a` is the fraction of roots of `p_a` in `F`. -/
theorem bias_aghpVec [Fintype F] [DecidableEq F] {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (a : Cube m) :
    bias (aghpVec φ m) a
      = ((Finset.univ.filter fun x : F => polyVal a x = 0).card : ℝ) / Fintype.card F := by
  unfold bias
  rw [avg_prod]
  have h : ∀ x : F, avg (fun y => chi a (aghpVec φ m (x, y)))
      = if polyVal a x = 0 then 1 else 0 := by
    intro x
    simp only [chi, dot_aghpVec]
    exact avg_sgn_functional hφ _
  simp_rw [h]
  unfold avg
  rw [Finset.sum_boole]

/-- For `a ≠ 0`, the polynomial `p_a` has at most `m - 1` roots in `F`. -/
theorem card_zeros_polyVal_le [Fintype F] [DecidableEq F] {a : Cube m} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : F => polyVal a x = 0).card ≤ m - 1 := by
  set P : Polynomial F :=
    ∑ i : Fin m, Polynomial.C (algebraMap (ZMod 2) F (a i)) * Polynomial.X ^ (i : ℕ) with hP
  have heval : ∀ x, P.eval x = polyVal a x := by
    intro x
    simp [hP, polyVal, Polynomial.eval_finsetSum, Algebra.smul_def]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp ha
  have hcoeff : P.coeff i0 = algebraMap (ZMod 2) F (a i0) := by
    simp [hP, Fin.val_inj]
  have hPne : P ≠ 0 := by
    intro h
    have h0 : algebraMap (ZMod 2) F (a i0) = 0 := by rw [← hcoeff, h, Polynomial.coeff_zero]
    exact hi0 ((map_eq_zero_iff _ (algebraMap (ZMod 2) F).injective).mp h0)
  have hdeg : P.natDegree ≤ m - 1 := by
    rw [hP]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    have := i.isLt
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  calc (Finset.univ.filter fun x : F => polyVal a x = 0).card
      ≤ P.roots.toFinset.card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, heval]
        exact hx.2
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ m - 1 := hdeg

/-- **Small-bias bound.** Every nontrivial character has bias at most `(m - 1) / |F|` on the
AGHP family. -/
theorem aghpVec_bias_le [Fintype F] [DecidableEq F] {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) {a : Cube m} (ha : a ≠ 0) :
    |bias (aghpVec φ m) a| ≤ ((m - 1 : ℕ) : ℝ) / Fintype.card F := by
  rw [bias_aghpVec hφ, abs_of_nonneg (by positivity)]
  gcongr
  exact_mod_cast card_zeros_polyVal_le (F := F) ha

/-- **Explicit spectral expander.** The AGHP Cayley graph on `𝔽₂^m` is a spectral expander with
`lam = (m - 1) / |F|`. -/
theorem aghpGraph_isSpectral [Fintype F] [DecidableEq F] {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    IsSpectral (aghpGraph φ m) (((m - 1 : ℕ) : ℝ) / Fintype.card F) :=
  cayley_isSpectral _ (by positivity) fun _ ha => aghpVec_bias_le hφ ha

end SmallBias

section GaloisInstance

/-- The finite field `𝔽_{2^ℓ}`, realised as Mathlib's `GaloisField 2 ℓ`. -/
abbrev GF2 (ℓ : ℕ) : Type := GaloisField 2 ℓ

/-- A chosen `Fintype` structure on `𝔽_{2^ℓ}`. -/
noncomputable
instance instFintypeGF2 (ℓ : ℕ) : Fintype (GF2 ℓ) := Fintype.ofFinite _

/-- A chosen decidable equality on `𝔽_{2^ℓ}`. -/
noncomputable
instance instDecEqGF2 (ℓ : ℕ) : DecidableEq (GF2 ℓ) := Classical.decEq _

/-- `𝔽_{2^ℓ}` has `2 ^ ℓ` elements for `ℓ ≠ 0`. -/
theorem card_GF2 {ℓ : ℕ} (hℓ : ℓ ≠ 0) : Fintype.card (GF2 ℓ) = 2 ^ ℓ := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 ℓ hℓ

/-- `𝔽_{2^ℓ}` carries a nonzero `𝔽₂`-linear functional. -/
theorem exists_functional_ne_zero (ℓ : ℕ) : ∃ φ : GF2 ℓ →ₗ[ZMod 2] ZMod 2, φ ≠ 0 := by
  obtain ⟨f, hf⟩ :=
    Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : GF2 ℓ) ≠ 0)
  exact ⟨f, fun h => hf (by rw [h]; rfl)⟩

/-- A chosen nonzero `𝔽₂`-linear functional on `𝔽_{2^ℓ}`. -/
noncomputable def gfFunctional (ℓ : ℕ) : GF2 ℓ →ₗ[ZMod 2] ZMod 2 :=
  Classical.choose (exists_functional_ne_zero ℓ)

/-- The chosen functional is nonzero. -/
theorem gfFunctional_ne_zero (ℓ : ℕ) : gfFunctional ℓ ≠ 0 :=
  Classical.choose_spec (exists_functional_ne_zero ℓ)

/-- The concrete expander family: the AGHP Cayley graph on `𝔽₂^m` over `𝔽_{2^ℓ}`, with
`2 ^ m` vertices and `2 ^ (2 ℓ)` labels. -/
noncomputable def cubeExpander (m ℓ : ℕ) : LabelledGraph (Cube m) (GF2 ℓ × GF2 ℓ) :=
  aghpGraph (gfFunctional ℓ) m

/-- The label set of `cubeExpander m ℓ` has `2 ^ (2 ℓ)` elements, i.e. `2 ℓ` label bits. -/
theorem card_cubeExpander_labels {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Fintype.card (GF2 ℓ × GF2 ℓ) = 2 ^ (2 * ℓ) := by
  rw [Fintype.card_prod, card_GF2 hℓ, two_mul, pow_add]

/-- `cubeExpander m ℓ` is a `(m - 1) / 2 ^ ℓ`-spectral expander. -/
theorem cubeExpander_isSpectral (m : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsSpectral (cubeExpander m ℓ) (((m - 1 : ℕ) : ℝ) / 2 ^ ℓ) := by
  have h := aghpGraph_isSpectral (m := m) (gfFunctional_ne_zero ℓ)
  rwa [card_GF2 hℓ, Nat.cast_pow, Nat.cast_ofNat] at h

/-- `cubeExpander m ℓ` has the `(m - 1) / 2 ^ ℓ`-mixing property. -/
theorem cubeExpander_hasMixing (m : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    HasMixing (cubeExpander m ℓ) (((m - 1 : ℕ) : ℝ) / 2 ^ ℓ) :=
  expander_mixing_lemma (cubeExpander_isSpectral m hℓ)

/-- **Arbitrarily small spectral expansion with logarithmic degree.** For every `m` and `t`,
taking `ℓ = Nat.log 2 m + 1 + t`, the graph `cubeExpander m ℓ` on `2 ^ m` vertices is a spectral
expander with `lam ≤ 2 ^ (-t)` and `2 ^ (2 ℓ)` labels. -/
theorem exists_cube_expander_small_lambda (m t : ℕ) :
    IsSpectral (cubeExpander m (Nat.log 2 m + 1 + t))
        (((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t)) ∧
      ((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t) ≤ 1 / 2 ^ t ∧
      Fintype.card (GF2 (Nat.log 2 m + 1 + t) × GF2 (Nat.log 2 m + 1 + t))
        = 2 ^ (2 * (Nat.log 2 m + 1 + t)) := by
  have hℓ : Nat.log 2 m + 1 + t ≠ 0 := by omega
  refine ⟨cubeExpander_isSpectral m hℓ, ?_, card_cubeExpander_labels hℓ⟩
  have hm : m - 1 ≤ 2 ^ (Nat.log 2 m + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    omega
  have hm' : ((m - 1 : ℕ) : ℝ) ≤ 2 ^ (Nat.log 2 m + 1) := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add (2 : ℝ) (Nat.log 2 m + 1) t]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) t]

end GaloisInstance

end PNP.INW94SpectralExpanderCore
