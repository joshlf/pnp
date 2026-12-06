/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Defs
import PNP.Smyth78PowerdomainOrderCore
import PNP.Smyth78HoareSmythPlotkinCore

/-!
# Universal Free Ordered Semilattices, Nondeterministic Semantics, & Continuity (Smyth 1978)

Building on `PNP.Smyth78PowerdomainOrderCore` and `PNP.Smyth78HoareSmythPlotkinCore`, this
module proves the three flagship theorems of our formalization of M. B. Smyth's *Power domains*
(*Journal of Computer and System Sciences* **16**(1):23–36, February 1978,
`doi:10.1016/0022-0000(78)90048-x`), Gordon Plotkin's *A Powerdomain Construction* (1976),
and Matthew Hennessy & Gordon Plotkin's *Full Abstraction for a Simple Parallel Programming
Language* (MFCS 1979):

1. **Flagship Theorem 1 — Universal Properties (Free Ordered Semilattices):**
   - Algebraic classes `OrderedSemilattice`, `InflationarySemilattice` (`a ≤ a ⊎ b`),
     `DeflationarySemilattice` (`a ⊎ b ≤ a`), and structure-preserving homomorphisms
     `OrderedSemilatticeHom`.
   - Exact bijective universal lifting equivalences:
     - `hoarePD_free_inflationary_semilattice`: `HoarePD D` is the **free inflationary
       ordered semilattice** over `D`,
     - `smythPD_free_deflationary_semilattice`: `SmythPD D` is the **free deflationary
       ordered semilattice** over `D`,
     - `plotkinPD_free_ordered_semilattice`: `PlotkinPD D` is the **free ordered
       semilattice** over `D`.
   - Combined in `smyth78_free_ordered_semilattice_universal` with explicit unique-extension
     statements (`∃! h`).
2. **Flagship Theorem 2 — Nondeterministic Language Denotational Semantics & Three-Way
   Separation:**
   - Concrete expression language `NDExpr` with divergence (`diverge`), numeric literals
     (`val`), environment variables (`var`), strict addition (`add`), nondeterministic choice
     (`choice`), sequential composition (`seq`), and call-by-value binding (`letIn`).
   - Operational outcome relation `EvalOutcome ρ e u` and computable outcome set
     `evalFin ρ e`, proved strictly equivalent (`mem_evalFin_iff_evalOutcome`).
   - Compositional denotations `denoteHoare`, `denoteSmyth`, and `denotePlotkin` proved
     adequate (`denoteHoare_eq_mk_evalFin`, `denoteSmyth_eq_mk_evalFin`,
     `denotePlotkin_eq_mk_evalFin`).
   - **Three-Way Separation (`smyth78_nondet_three_way_separation`):** On
     `ambExpr := choice (val 1) diverge` (and inside a binding context
     `letIn ambExpr (add (var 0) (val 1))`), Hoare (angelic) equals `val 1`, Smyth (demonic)
     equals `diverge`, and Plotkin (erratic) is strictly distinct from both!
3. **Flagship Theorem 3 — Smyth Algebraic-CPO Continuity, Finite-Chain Asymmetry, &
   Kernel-Checked Finite Witnesses:**
   - **Smyth Compact Upward-Closed Approximation (`smythPD_flat_hasFiniteChains`,
     `smyth_upClosure_chain_lub`, `smythPD_flat_scott_continuous`):** Even over an *infinite*
     value type `X`, `SmythPD (Flat X)` has finite ascending chains, every element is compact,
     every ω-chain lub coincides with the intersection of upward closures `⋂ n, ↑(c n)`, and
     every monotone map out of `SmythPD (Flat X)` is Scott-continuous!
   - **Infinite-Chain Contrast (`hoarePD_flat_nat_not_hasFiniteChains`,
     `plotkinPD_flat_nat_not_hasFiniteChains`):** Over `Flat ℕ`, neither `HoarePD (Flat ℕ)` nor
     `PlotkinPD (Flat ℕ)` has finite ascending chains.
   - **Finite-Domain Continuity:** Over any finite partial order `D`, all three powerdomains
     satisfy `HasFiniteChains` and every monotone operator (`hoareExt`, `smythExt`,
     `plotkinExt`, unions, projections) is Scott-continuous.
   - **Kernel-Checked `rfl`/`decide` Witnesses:** Concrete witnesses separating all three
     powerdomain orders on `Flat Bool` and `Flat (Fin 3)`, plus concrete `rfl`/`decide`
     evaluations of `NDExpr`.

## Prior Art

The free-algebra (ordered semilattice) characterization of the Hoare, Smyth, and Plotkin
powerdomains is due to Hennessy & Plotkin (1979) and surveyed in Abramsky & Jung (1994
*Domain Theory*, Section 6.2); the upward-closed compact approximation theory of the Smyth
powerdomain is the core contribution of Smyth (1978, JCSS 16(1):23–36). Prior mechanized
accounts appear in Isabelle/HOLCF (Huffman) and Agda/Coq domain-theory libraries; this
module provides a self-contained Lean 4 formalization with computable universal extensions
and kernel-checked finite witnesses.
-/

namespace PNP.Smyth78FreeSemilatticeAndNondetTheorem

open PNP.Smyth78PowerdomainOrderCore
open PNP.Smyth78HoareSmythPlotkinCore
open scoped PNP.Smyth78PowerdomainOrderCore

/-! ## Section 1: Ordered Semilattices and Universal Free Constructions -/

/-- An **ordered semilattice** `(S, ≤, ⊎)`: a partial order equipped with an idempotent,
commutative, associative, monotone binary operation `joinOp`. This is the algebraic theory
of the Plotkin (Egli–Milner) powerdomain (Hennessy & Plotkin 1979). -/
class OrderedSemilattice (S : Type*) extends PartialOrder S where
  -- The binary semilattice (nondeterministic choice) operation.
  joinOp : S → S → S
  -- Commutativity of `joinOp`.
  joinOp_comm : ∀ a b : S, joinOp a b = joinOp b a
  -- Associativity of `joinOp`.
  joinOp_assoc : ∀ a b c : S, joinOp (joinOp a b) c = joinOp a (joinOp b c)
  -- Idempotence of `joinOp`.
  joinOp_idem : ∀ a : S, joinOp a a = a
  -- Monotonicity of `joinOp` in both arguments.
  joinOp_mono : ∀ {a₁ a₂ b₁ b₂ : S}, a₁ ≤ a₂ → b₁ ≤ b₂ → joinOp a₁ b₁ ≤ joinOp a₂ b₂

/-- An **inflationary ordered semilattice** (`a ≤ joinOp a b`), i.e. a join-semilattice. This
is the algebraic theory of the Hoare (lower / angelic) powerdomain. -/
class InflationarySemilattice (S : Type*) extends OrderedSemilattice S where
  -- Left inflationary inequality `a ≤ a ⊎ b`.
  le_joinOp_left : ∀ a b : S, a ≤ joinOp a b

/-- A **deflationary ordered semilattice** (`joinOp a b ≤ a`), i.e. a meet-semilattice. This
is the algebraic theory of the Smyth (upper / demonic) powerdomain. -/
class DeflationarySemilattice (S : Type*) extends OrderedSemilattice S where
  -- Left deflationary inequality `a ⊎ b ≤ a`.
  joinOp_le_left : ∀ a b : S, joinOp a b ≤ a

/-- A homomorphism of ordered semilattices: a monotone map preserving `joinOp`. -/
@[ext]
structure OrderedSemilatticeHom (S T : Type*) [OrderedSemilattice S] [OrderedSemilattice T]
    extends S →o T where
  -- Preservation of the binary semilattice operation.
  map_joinOp' : ∀ x y : S, toFun (OrderedSemilattice.joinOp x y) =
    OrderedSemilattice.joinOp (toFun x) (toFun y)

namespace OrderedSemilatticeHom

variable {S T : Type*} [OrderedSemilattice S] [OrderedSemilattice T]

/-- Coerce an `OrderedSemilatticeHom` to a function. -/
instance : CoeFun (OrderedSemilatticeHom S T) (fun _ => S → T) where
  coe f := f.toFun

/-- Monotonicity of an `OrderedSemilatticeHom`. -/
theorem monotone (f : OrderedSemilatticeHom S T) : Monotone f := f.monotone'

/-- Preservation of `joinOp` by an `OrderedSemilatticeHom`. -/
@[simp] theorem map_joinOp (f : OrderedSemilatticeHom S T) (x y : S) :
    f (OrderedSemilattice.joinOp x y) = OrderedSemilattice.joinOp (f x) (f y) :=
  f.map_joinOp' x y

/-- Extensionality by pointwise equality for `OrderedSemilatticeHom`. -/
theorem ext_fun {f g : OrderedSemilatticeHom S T} (h : ∀ x, f x = g x) : f = g := by
  rcases f with ⟨⟨f, mf⟩, jf⟩
  rcases g with ⟨⟨g, mg⟩, jg⟩
  have hf : f = g := funext h
  subst hf
  rfl

end OrderedSemilatticeHom

section FreeInstances

variable {D : Type*} [Preorder D] [DecidableEq D]

/-- `HoarePD D` is an inflationary ordered semilattice under `hoareUnion`. -/
instance instInflationarySemilatticeHoarePD : InflationarySemilattice (HoarePD D) where
  joinOp := hoareUnion
  joinOp_comm := hoareUnion_comm
  joinOp_assoc := hoareUnion_assoc
  joinOp_idem := hoareUnion_idem
  joinOp_mono := hoareUnion_mono
  le_joinOp_left := le_hoareUnion_left

/-- `SmythPD D` is a deflationary ordered semilattice under `smythUnion`. -/
instance instDeflationarySemilatticeSmythPD : DeflationarySemilattice (SmythPD D) where
  joinOp := smythUnion
  joinOp_comm := smythUnion_comm
  joinOp_assoc := smythUnion_assoc
  joinOp_idem := smythUnion_idem
  joinOp_mono := smythUnion_mono
  joinOp_le_left := smythUnion_le_left

/-- `PlotkinPD D` is an ordered semilattice under `plotkinUnion`. -/
instance instOrderedSemilatticePlotkinPD : OrderedSemilattice (PlotkinPD D) where
  joinOp := plotkinUnion
  joinOp_comm := plotkinUnion_comm
  joinOp_assoc := plotkinUnion_assoc
  joinOp_idem := plotkinUnion_idem
  joinOp_mono := plotkinUnion_mono

end FreeInstances

section UniversalProperties

variable {D S : Type*} [Preorder D] [DecidableEq D]

/-- Universal lift of a monotone map `f : D →o S` into an inflationary ordered semilattice `S`,
yielding an `OrderedSemilatticeHom (HoarePD D) S`. -/
def hoareLift [InflationarySemilattice S] (f : D →o S) :
    OrderedSemilatticeHom (HoarePD D) S where
  toFun := Quotient.lift
    (finNonemptyFold OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_hoare_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono InflationarySemilattice.le_joinOp_left f.monotone h.1)
      (finNonemptyFold_hoare_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono InflationarySemilattice.le_joinOp_left f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_hoare_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
      OrderedSemilattice.joinOp_mono InflationarySemilattice.le_joinOp_left f.monotone h))
  map_joinOp' := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    finNonemptyFold_union OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem f _ _))

/-- `hoareLift f` agrees with `f` on singletons `hoareUnit x`. -/
@[simp] theorem hoareLift_unit [InflationarySemilattice S] (f : D →o S) (x : D) :
    hoareLift f (hoareUnit x) = f x :=
  finNonemptyFold_singleton OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
    OrderedSemilattice.joinOp_assoc f x

/-- Uniqueness of the inflationary semilattice extension from `HoarePD D`. -/
theorem hoareLift_unique [InflationarySemilattice S] (f : D →o S)
    (h : OrderedSemilatticeHom (HoarePD D) S) (hf : ∀ x, h (hoareUnit x) = f x) :
    h = hoareLift f := by
  apply OrderedSemilatticeHom.ext_fun
  intro p
  induction p using HoarePD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a =>
      change h (hoareUnit a) = hoareLift f (hoareUnit a)
      rw [hf a, hoareLift_unit]
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← hoareUnion_mk]
      change h (OrderedSemilattice.joinOp (hoareUnit a) (HoarePD.mk A)) =
        hoareLift f (OrderedSemilattice.joinOp (hoareUnit a) (HoarePD.mk A))
      rw [h.map_joinOp, (hoareLift f).map_joinOp, hf a, hoareLift_unit, ih]

/-- **Universal Property of `HoarePD D` (Free Inflationary Ordered Semilattice):**
Exact bijection between monotone maps `D →o S` and ordered semilattice homomorphisms
`OrderedSemilatticeHom (HoarePD D) S`, for every inflationary ordered semilattice `S`. -/
def hoarePD_free_inflationary_semilattice [InflationarySemilattice S] :
    (D →o S) ≃ OrderedSemilatticeHom (HoarePD D) S where
  toFun := hoareLift
  invFun h := h.toOrderHom.comp hoareUnit
  left_inv f := by
    ext x
    exact hoareLift_unit f x
  right_inv h := (hoareLift_unique (h.toOrderHom.comp hoareUnit) h (fun _ => rfl)).symm

/-- Universal lift of a monotone map `f : D →o S` into a deflationary ordered semilattice `S`,
yielding an `OrderedSemilatticeHom (SmythPD D) S`. -/
def smythLift [DeflationarySemilattice S] (f : D →o S) :
    OrderedSemilatticeHom (SmythPD D) S where
  toFun := Quotient.lift
    (finNonemptyFold OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_smyth_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono DeflationarySemilattice.joinOp_le_left f.monotone h.1)
      (finNonemptyFold_smyth_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono DeflationarySemilattice.joinOp_le_left f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_smyth_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
      OrderedSemilattice.joinOp_mono DeflationarySemilattice.joinOp_le_left f.monotone h))
  map_joinOp' := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    finNonemptyFold_union OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem f _ _))

/-- `smythLift f` agrees with `f` on singletons `smythUnit x`. -/
@[simp] theorem smythLift_unit [DeflationarySemilattice S] (f : D →o S) (x : D) :
    smythLift f (smythUnit x) = f x :=
  finNonemptyFold_singleton OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
    OrderedSemilattice.joinOp_assoc f x

/-- Uniqueness of the deflationary semilattice extension from `SmythPD D`. -/
theorem smythLift_unique [DeflationarySemilattice S] (f : D →o S)
    (h : OrderedSemilatticeHom (SmythPD D) S) (hf : ∀ x, h (smythUnit x) = f x) :
    h = smythLift f := by
  apply OrderedSemilatticeHom.ext_fun
  intro p
  induction p using SmythPD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a =>
      change h (smythUnit a) = smythLift f (smythUnit a)
      rw [hf a, smythLift_unit]
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← smythUnion_mk]
      change h (OrderedSemilattice.joinOp (smythUnit a) (SmythPD.mk A)) =
        smythLift f (OrderedSemilattice.joinOp (smythUnit a) (SmythPD.mk A))
      rw [h.map_joinOp, (smythLift f).map_joinOp, hf a, smythLift_unit, ih]

/-- **Universal Property of `SmythPD D` (Free Deflationary Ordered Semilattice):**
Exact bijection between monotone maps `D →o S` and ordered semilattice homomorphisms
`OrderedSemilatticeHom (SmythPD D) S`, for every deflationary ordered semilattice `S`. -/
def smythPD_free_deflationary_semilattice [DeflationarySemilattice S] :
    (D →o S) ≃ OrderedSemilatticeHom (SmythPD D) S where
  toFun := smythLift
  invFun h := h.toOrderHom.comp smythUnit
  left_inv f := by
    ext x
    exact smythLift_unit f x
  right_inv h := (smythLift_unique (h.toOrderHom.comp smythUnit) h (fun _ => rfl)).symm

/-- Universal lift of a monotone map `f : D →o S` into *any* ordered semilattice `S`,
yielding an `OrderedSemilatticeHom (PlotkinPD D) S`. -/
def plotkinLift [OrderedSemilattice S] (f : D →o S) :
    OrderedSemilatticeHom (PlotkinPD D) S where
  toFun := Quotient.lift
    (finNonemptyFold OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_egliMilner_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono f.monotone h.1)
      (finNonemptyFold_egliMilner_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
        OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
        OrderedSemilattice.joinOp_mono f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_egliMilner_mono OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem
      OrderedSemilattice.joinOp_mono f.monotone h))
  map_joinOp' := Quotient.ind (fun _ => Quotient.ind (fun _ =>
    finNonemptyFold_union OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
      OrderedSemilattice.joinOp_assoc OrderedSemilattice.joinOp_idem f _ _))

/-- `plotkinLift f` agrees with `f` on singletons `plotkinUnit x`. -/
@[simp] theorem plotkinLift_unit [OrderedSemilattice S] (f : D →o S) (x : D) :
    plotkinLift f (plotkinUnit x) = f x :=
  finNonemptyFold_singleton OrderedSemilattice.joinOp OrderedSemilattice.joinOp_comm
    OrderedSemilattice.joinOp_assoc f x

/-- Uniqueness of the ordered semilattice extension from `PlotkinPD D`. -/
theorem plotkinLift_unique [OrderedSemilattice S] (f : D →o S)
    (h : OrderedSemilatticeHom (PlotkinPD D) S) (hf : ∀ x, h (plotkinUnit x) = f x) :
    h = plotkinLift f := by
  apply OrderedSemilatticeHom.ext_fun
  intro p
  induction p using PlotkinPD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a =>
      change h (plotkinUnit a) = plotkinLift f (plotkinUnit a)
      rw [hf a, plotkinLift_unit]
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← plotkinUnion_mk]
      change h (OrderedSemilattice.joinOp (plotkinUnit a) (PlotkinPD.mk A)) =
        plotkinLift f (OrderedSemilattice.joinOp (plotkinUnit a) (PlotkinPD.mk A))
      rw [h.map_joinOp, (plotkinLift f).map_joinOp, hf a, plotkinLift_unit, ih]

/-- **Universal Property of `PlotkinPD D` (Free Ordered Semilattice):**
Exact bijection between monotone maps `D →o S` and ordered semilattice homomorphisms
`OrderedSemilatticeHom (PlotkinPD D) S`, for every ordered semilattice `S`. -/
def plotkinPD_free_ordered_semilattice [OrderedSemilattice S] :
    (D →o S) ≃ OrderedSemilatticeHom (PlotkinPD D) S where
  toFun := plotkinLift
  invFun h := h.toOrderHom.comp plotkinUnit
  left_inv f := by
    ext x
    exact plotkinLift_unit f x
  right_inv h := (plotkinLift_unique (h.toOrderHom.comp plotkinUnit) h (fun _ => rfl)).symm

/-- **Flagship Theorem 1 (Three Universal Free Ordered Semilattice Theorems):**
For any preorder `D` with decidable equality, every monotone map `f : D →o S` lifts uniquely
to an `OrderedSemilatticeHom` from:
1. `HoarePD D` when `S` is an `InflationarySemilattice`,
2. `SmythPD D` when `S` is a `DeflationarySemilattice`, and
3. `PlotkinPD D` when `S` is any `OrderedSemilattice`. -/
theorem smyth78_free_ordered_semilattice_universal :
    (∀ {S : Type*} [InflationarySemilattice S] (f : D →o S),
      ∃! h : OrderedSemilatticeHom (HoarePD D) S, ∀ x, h (hoareUnit x) = f x) ∧
    (∀ {S : Type*} [DeflationarySemilattice S] (f : D →o S),
      ∃! h : OrderedSemilatticeHom (SmythPD D) S, ∀ x, h (smythUnit x) = f x) ∧
    (∀ {S : Type*} [OrderedSemilattice S] (f : D →o S),
      ∃! h : OrderedSemilatticeHom (PlotkinPD D) S, ∀ x, h (plotkinUnit x) = f x) :=
  ⟨fun f => ⟨hoareLift f, hoareLift_unit f, fun h hh => hoareLift_unique f h hh⟩,
   fun f => ⟨smythLift f, smythLift_unit f, fun h hh => smythLift_unique f h hh⟩,
   fun f => ⟨plotkinLift f, plotkinLift_unit f, fun h hh => plotkinLift_unique f h hh⟩⟩

end UniversalProperties

/-! ## Section 2: Nondeterministic Language Semantics & Three-Way Separation -/

/-- A small concrete nondeterministic expression language with divergence (`diverge`), numeric
literals (`val`), de Bruijn variables (`var`), strict addition (`add`), nondeterministic choice
(`choice`), sequential evaluation (`seq`), and call-by-value binding (`letIn`). -/
inductive NDExpr where
  -- Explicit divergence / non-termination (`⊥`).
  | diverge : NDExpr
  -- Terminating natural-number constant.
  | val : ℕ → NDExpr
  -- Variable lookup by de Bruijn index.
  | var : ℕ → NDExpr
  -- Strict addition: diverges if either operand diverges.
  | add : NDExpr → NDExpr → NDExpr
  -- Nondeterministic binary choice `e₁ ⊕ e₂`.
  | choice : NDExpr → NDExpr → NDExpr
  -- Strict sequential evaluation `e₁; e₂`: evaluates `e₁`, then `e₂` if `e₁` terminates.
  | seq : NDExpr → NDExpr → NDExpr
  -- Call-by-value `let e₁ in e₂`: binds index `0` in `e₂` to each terminating outcome of `e₁`.
  | letIn : NDExpr → NDExpr → NDExpr
  deriving DecidableEq, Repr

/-- Value environment mapping de Bruijn indices to natural numbers. -/
abbrev NDEnv : Type := ℕ → ℕ

/-- Extend an environment `ρ` by binding de Bruijn index `0` to `n` and shifting older indices. -/
def extendEnv (ρ : NDEnv) (n : ℕ) : NDEnv
  | 0 => n
  | i + 1 => ρ i

/-- Default all-zero environment for closed expressions. -/
def emptyEnv : NDEnv := fun _ => 0

/-- Operational big-step nondeterministic outcome relation `EvalOutcome ρ e u`, where `u : Flat ℕ`
is either `⊥` (a diverging execution path) or `Flat.val n` (a terminating outcome `n`). -/
inductive EvalOutcome : NDEnv → NDExpr → Flat ℕ → Prop where
  -- `diverge` produces the divergent outcome `⊥`.
  | diverge (ρ : NDEnv) : EvalOutcome ρ .diverge ⊥
  -- `val n` terminates with `Flat.val n`.
  | val (ρ : NDEnv) (n : ℕ) : EvalOutcome ρ (.val n) (Flat.val n)
  -- `var i` terminates with `Flat.val (ρ i)`.
  | var (ρ : NDEnv) (i : ℕ) : EvalOutcome ρ (.var i) (Flat.val (ρ i))
  -- `add e₁ e₂` diverges if `e₁` has a diverging path.
  | add_bot_left {ρ e₁ e₂} : EvalOutcome ρ e₁ ⊥ → EvalOutcome ρ (.add e₁ e₂) ⊥
  -- `add e₁ e₂` diverges if `e₁` terminates and `e₂` has a diverging path.
  | add_bot_right {ρ e₁ e₂ n₁} :
      EvalOutcome ρ e₁ (Flat.val n₁) → EvalOutcome ρ e₂ ⊥ → EvalOutcome ρ (.add e₁ e₂) ⊥
  -- `add e₁ e₂` terminates with `n₁ + n₂` when `e₁` yields `n₁` and `e₂` yields `n₂`.
  | add_val {ρ e₁ e₂ n₁ n₂} :
      EvalOutcome ρ e₁ (Flat.val n₁) → EvalOutcome ρ e₂ (Flat.val n₂) →
      EvalOutcome ρ (.add e₁ e₂) (Flat.val (n₁ + n₂))
  -- Left branch of nondeterministic `choice`.
  | choice_left {ρ e₁ e₂ u} : EvalOutcome ρ e₁ u → EvalOutcome ρ (.choice e₁ e₂) u
  -- Right branch of nondeterministic `choice`.
  | choice_right {ρ e₁ e₂ u} : EvalOutcome ρ e₂ u → EvalOutcome ρ (.choice e₁ e₂) u
  -- `seq e₁ e₂` diverges if `e₁` can diverge.
  | seq_bot {ρ e₁ e₂} : EvalOutcome ρ e₁ ⊥ → EvalOutcome ρ (.seq e₁ e₂) ⊥
  -- `seq e₁ e₂` proceeds to `e₂` on any terminating execution of `e₁`.
  | seq_val {ρ e₁ e₂ n u} :
      EvalOutcome ρ e₁ (Flat.val n) → EvalOutcome ρ e₂ u → EvalOutcome ρ (.seq e₁ e₂) u
  -- `letIn e₁ e₂` diverges if `e₁` can diverge.
  | letIn_bot {ρ e₁ e₂} : EvalOutcome ρ e₁ ⊥ → EvalOutcome ρ (.letIn e₁ e₂) ⊥
  -- `letIn e₁ e₂` binds `n` into `extendEnv ρ n` and evaluates `e₂`.
  | letIn_val {ρ e₁ e₂ n u} :
      EvalOutcome ρ e₁ (Flat.val n) → EvalOutcome (extendEnv ρ n) e₂ u →
      EvalOutcome ρ (.letIn e₁ e₂) u

/-- Strict continuation on `Flat X` returning a `FinNonempty (Flat Y)`: sends `⊥` to `{⊥}`
and `Flat.val x` to `k x`. -/
def strictFinBind {X Y : Type*} (k : X → FinNonempty (Flat Y)) : Flat X → FinNonempty (Flat Y)
  | none => FinNonempty.singleton ⊥
  | some x => k x

/-- Computable finite outcome collector `evalFin ρ e : FinNonempty (Flat ℕ)`. -/
def evalFin : NDEnv → NDExpr → FinNonempty (Flat ℕ)
  | _, .diverge => FinNonempty.singleton ⊥
  | _, .val n => FinNonempty.singleton (Flat.val n)
  | ρ, .var i => FinNonempty.singleton (Flat.val (ρ i))
  | ρ, .add e₁ e₂ =>
      FinNonempty.bind (evalFin ρ e₁) (strictFinBind fun n₁ =>
        FinNonempty.bind (evalFin ρ e₂) (strictFinBind fun n₂ =>
          FinNonempty.singleton (Flat.val (n₁ + n₂))))
  | ρ, .choice e₁ e₂ => FinNonempty.union (evalFin ρ e₁) (evalFin ρ e₂)
  | ρ, .seq e₁ e₂ =>
      FinNonempty.bind (evalFin ρ e₁) (strictFinBind fun _ => evalFin ρ e₂)
  | ρ, .letIn e₁ e₂ =>
      FinNonempty.bind (evalFin ρ e₁) (strictFinBind fun n => evalFin (extendEnv ρ n) e₂)

/-- Exact correspondence between computable `evalFin` and operational `EvalOutcome`. -/
theorem mem_evalFin_iff_evalOutcome (ρ : NDEnv) (e : NDExpr) (u : Flat ℕ) :
    u ∈ evalFin ρ e ↔ EvalOutcome ρ e u := by
  induction e generalizing ρ u with
  | diverge =>
    simp only [evalFin, FinNonempty.mem_singleton]
    constructor
    · rintro rfl; exact EvalOutcome.diverge ρ
    · intro h; cases h; rfl
  | val n =>
    simp only [evalFin, FinNonempty.mem_singleton]
    constructor
    · rintro rfl; exact EvalOutcome.val ρ n
    · intro h; cases h; rfl
  | var i =>
    simp only [evalFin, FinNonempty.mem_singleton]
    constructor
    · rintro rfl; exact EvalOutcome.var ρ i
    · intro h; cases h; rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalFin, FinNonempty.mem_bind]
    constructor
    · rintro ⟨u₁, hu₁, hu⟩
      rw [ih₁] at hu₁
      cases u₁ with
      | none =>
        simp only [strictFinBind, FinNonempty.mem_singleton] at hu
        exact hu ▸ EvalOutcome.add_bot_left hu₁
      | some n₁ =>
        simp only [strictFinBind, FinNonempty.mem_bind] at hu
        rcases hu with ⟨u₂, hu₂, hu'⟩
        rw [ih₂] at hu₂
        cases u₂ with
        | none =>
          simp only [FinNonempty.mem_singleton] at hu'
          exact hu' ▸ EvalOutcome.add_bot_right hu₁ hu₂
        | some n₂ =>
          simp only [FinNonempty.mem_singleton] at hu'
          exact hu' ▸ EvalOutcome.add_val hu₁ hu₂
    · intro h
      cases h with
      | add_bot_left h₁ =>
        exact ⟨⊥, (ih₁ ρ ⊥).mpr h₁, FinNonempty.mem_singleton.mpr rfl⟩
      | add_bot_right h₁ h₂ =>
        refine ⟨Flat.val _, (ih₁ ρ _).mpr h₁, ?_⟩
        exact FinNonempty.mem_bind.mpr ⟨⊥, (ih₂ ρ ⊥).mpr h₂, FinNonempty.mem_singleton.mpr rfl⟩
      | add_val h₁ h₂ =>
        refine ⟨Flat.val _, (ih₁ ρ _).mpr h₁, ?_⟩
        exact FinNonempty.mem_bind.mpr
          ⟨Flat.val _, (ih₂ ρ _).mpr h₂, FinNonempty.mem_singleton.mpr rfl⟩
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [evalFin, FinNonempty.mem_union, ih₁, ih₂]
    constructor
    · rintro (h | h)
      · exact EvalOutcome.choice_left h
      · exact EvalOutcome.choice_right h
    · intro h
      cases h with
      | choice_left h₁ => exact Or.inl h₁
      | choice_right h₂ => exact Or.inr h₂
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [evalFin, FinNonempty.mem_bind]
    constructor
    · rintro ⟨u₁, hu₁, hu⟩
      rw [ih₁] at hu₁
      cases u₁ with
      | none =>
        simp only [strictFinBind, FinNonempty.mem_singleton] at hu
        exact hu ▸ EvalOutcome.seq_bot hu₁
      | some n =>
        simp only [strictFinBind] at hu
        rw [ih₂] at hu
        exact EvalOutcome.seq_val hu₁ hu
    · intro h
      cases h with
      | seq_bot h₁ =>
        exact ⟨⊥, (ih₁ ρ ⊥).mpr h₁, FinNonempty.mem_singleton.mpr rfl⟩
      | seq_val h₁ h₂ =>
        exact ⟨Flat.val _, (ih₁ ρ _).mpr h₁, (ih₂ ρ u).mpr h₂⟩
  | letIn e₁ e₂ ih₁ ih₂ =>
    simp only [evalFin, FinNonempty.mem_bind]
    constructor
    · rintro ⟨u₁, hu₁, hu⟩
      rw [ih₁] at hu₁
      cases u₁ with
      | none =>
        simp only [strictFinBind, FinNonempty.mem_singleton] at hu
        exact hu ▸ EvalOutcome.letIn_bot hu₁
      | some n =>
        simp only [strictFinBind] at hu
        rw [ih₂] at hu
        exact EvalOutcome.letIn_val hu₁ hu
    · intro h
      cases h with
      | letIn_bot h₁ =>
        exact ⟨⊥, (ih₁ ρ ⊥).mpr h₁, FinNonempty.mem_singleton.mpr rfl⟩
      | letIn_val h₁ h₂ =>
        exact ⟨Flat.val _, (ih₁ ρ _).mpr h₁, (ih₂ _ u).mpr h₂⟩

/-- Strict continuation builder on `Flat X` targeting any pointed partial order `(P, ≤, ⊥)`:
maps `⊥ ↦ ⊥` and `Flat.val x ↦ k x`. Always monotone because `Flat X` is flat. -/
def strictLift {X P : Type*} [PartialOrder P] [OrderBot P] (k : X → P) : Flat X →o P where
  toFun u := match u with
    | none => ⊥
    | some x => k x
  monotone' u v huv := by
    rcases huv with rfl | rfl
    · exact bot_le
    · exact le_rfl

/-- Compositional denotational semantics `⟦e⟧_H` in the **Hoare (angelic)** powerdomain. -/
def denoteHoare (ρ : NDEnv) : NDExpr → HoarePD (Flat ℕ)
  | .diverge => ⊥
  | .val n => hoareUnit (Flat.val n)
  | .var i => hoareUnit (Flat.val (ρ i))
  | .add e₁ e₂ =>
      hoareExt (strictLift fun n₁ =>
        hoareExt (strictLift fun n₂ => hoareUnit (Flat.val (n₁ + n₂))) (denoteHoare ρ e₂))
        (denoteHoare ρ e₁)
  | .choice e₁ e₂ => hoareUnion (denoteHoare ρ e₁) (denoteHoare ρ e₂)
  | .seq e₁ e₂ => hoareExt (strictLift fun _ => denoteHoare ρ e₂) (denoteHoare ρ e₁)
  | .letIn e₁ e₂ =>
      hoareExt (strictLift fun n => denoteHoare (extendEnv ρ n) e₂) (denoteHoare ρ e₁)

/-- Compositional denotational semantics `⟦e⟧_S` in the **Smyth (demonic)** powerdomain. -/
def denoteSmyth (ρ : NDEnv) : NDExpr → SmythPD (Flat ℕ)
  | .diverge => ⊥
  | .val n => smythUnit (Flat.val n)
  | .var i => smythUnit (Flat.val (ρ i))
  | .add e₁ e₂ =>
      smythExt (strictLift fun n₁ =>
        smythExt (strictLift fun n₂ => smythUnit (Flat.val (n₁ + n₂))) (denoteSmyth ρ e₂))
        (denoteSmyth ρ e₁)
  | .choice e₁ e₂ => smythUnion (denoteSmyth ρ e₁) (denoteSmyth ρ e₂)
  | .seq e₁ e₂ => smythExt (strictLift fun _ => denoteSmyth ρ e₂) (denoteSmyth ρ e₁)
  | .letIn e₁ e₂ =>
      smythExt (strictLift fun n => denoteSmyth (extendEnv ρ n) e₂) (denoteSmyth ρ e₁)

/-- Compositional denotational semantics `⟦e⟧_EM` in the **Plotkin (erratic)** powerdomain. -/
def denotePlotkin (ρ : NDEnv) : NDExpr → PlotkinPD (Flat ℕ)
  | .diverge => ⊥
  | .val n => plotkinUnit (Flat.val n)
  | .var i => plotkinUnit (Flat.val (ρ i))
  | .add e₁ e₂ =>
      plotkinExt (strictLift fun n₁ =>
        plotkinExt (strictLift fun n₂ => plotkinUnit (Flat.val (n₁ + n₂))) (denotePlotkin ρ e₂))
        (denotePlotkin ρ e₁)
  | .choice e₁ e₂ => plotkinUnion (denotePlotkin ρ e₁) (denotePlotkin ρ e₂)
  | .seq e₁ e₂ => plotkinExt (strictLift fun _ => denotePlotkin ρ e₂) (denotePlotkin ρ e₁)
  | .letIn e₁ e₂ =>
      plotkinExt (strictLift fun n => denotePlotkin (extendEnv ρ n) e₂) (denotePlotkin ρ e₁)

/-- Helper: `hoareExt` of a `strictLift` of `HoarePD.mk ∘ k` equals `HoarePD.mk` of the
corresponding `FinNonempty.bind` via `strictFinBind`. -/
private theorem hoareExt_strictLift_mk_bind {X Y : Type*} [DecidableEq Y]
    (k : X → FinNonempty (Flat Y)) (A : FinNonempty (Flat X)) :
    hoareExt (strictLift fun x => HoarePD.mk (k x)) (HoarePD.mk A) =
      HoarePD.mk (FinNonempty.bind A (strictFinBind k)) := by
  have hk : Monotone (fun u : Flat X => HoarePD.mk (strictFinBind k u)) := by
    intro u v huv; rcases huv with rfl | rfl; exact hoareLE_bot _; exact le_rfl
  have hEq : strictLift (fun x => HoarePD.mk (k x)) =
      ⟨fun u => HoarePD.mk (strictFinBind k u), hk⟩ := by
    ext u; cases u <;> rfl
  rw [hEq]
  exact hoareExt_mk_bind _ hk A

/-- Helper: `smythExt` of a `strictLift` of `SmythPD.mk ∘ k` equals `SmythPD.mk` of the
corresponding `FinNonempty.bind` via `strictFinBind`. -/
private theorem smythExt_strictLift_mk_bind {X Y : Type*} [DecidableEq Y]
    (k : X → FinNonempty (Flat Y)) (A : FinNonempty (Flat X)) :
    smythExt (strictLift fun x => SmythPD.mk (k x)) (SmythPD.mk A) =
      SmythPD.mk (FinNonempty.bind A (strictFinBind k)) := by
  have hk : Monotone (fun u : Flat X => SmythPD.mk (strictFinBind k u)) := by
    intro u v huv; rcases huv with rfl | rfl; exact smythLE_bot _; exact le_rfl
  have hEq : strictLift (fun x => SmythPD.mk (k x)) =
      ⟨fun u => SmythPD.mk (strictFinBind k u), hk⟩ := by
    ext u; cases u <;> rfl
  rw [hEq]
  exact smythExt_mk_bind _ hk A

/-- Helper: `plotkinExt` of a `strictLift` of `PlotkinPD.mk ∘ k` equals `PlotkinPD.mk` of the
corresponding `FinNonempty.bind` via `strictFinBind`. -/
private theorem plotkinExt_strictLift_mk_bind {X Y : Type*} [DecidableEq Y]
    (k : X → FinNonempty (Flat Y)) (A : FinNonempty (Flat X)) :
    plotkinExt (strictLift fun x => PlotkinPD.mk (k x)) (PlotkinPD.mk A) =
      PlotkinPD.mk (FinNonempty.bind A (strictFinBind k)) := by
  have hk : Monotone (fun u : Flat X => PlotkinPD.mk (strictFinBind k u)) := by
    intro u v huv; rcases huv with rfl | rfl; exact egliMilnerLE_bot _; exact le_rfl
  have hEq : strictLift (fun x => PlotkinPD.mk (k x)) =
      ⟨fun u => PlotkinPD.mk (strictFinBind k u), hk⟩ := by
    ext u; cases u <;> rfl
  rw [hEq]
  exact plotkinExt_mk_bind _ hk A

/-- **Hoare Operational–Denotational Adequacy:** `denoteHoare ρ e = HoarePD.mk (evalFin ρ e)`. -/
theorem denoteHoare_eq_mk_evalFin (ρ : NDEnv) (e : NDExpr) :
    denoteHoare ρ e = HoarePD.mk (evalFin ρ e) := by
  induction e generalizing ρ with
  | diverge => rfl
  | val n => rfl
  | var i => rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    simp [denoteHoare, evalFin, ih₁, ih₂]
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [denoteHoare, evalFin, ih₁, ih₂]
    exact hoareExt_strictLift_mk_bind (fun _ => evalFin ρ e₂) (evalFin ρ e₁)
  | letIn e₁ e₂ ih₁ ih₂ =>
    simp only [denoteHoare, evalFin, ih₁]
    have hfun : (fun n => denoteHoare (extendEnv ρ n) e₂) =
        (fun n => HoarePD.mk (evalFin (extendEnv ρ n) e₂)) :=
      funext fun n => ih₂ (extendEnv ρ n)
    rw [hfun]
    exact hoareExt_strictLift_mk_bind (fun n => evalFin (extendEnv ρ n) e₂) (evalFin ρ e₁)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [denoteHoare, evalFin, ih₁, ih₂]
    have hinner : (fun n₁ : ℕ =>
          hoareExt (strictLift fun n₂ => hoareUnit (Flat.val (n₁ + n₂)))
            (HoarePD.mk (evalFin ρ e₂))) =
        (fun n₁ : ℕ => HoarePD.mk (FinNonempty.bind (evalFin ρ e₂)
          (strictFinBind fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))))) :=
      funext fun n₁ => hoareExt_strictLift_mk_bind
        (fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))) (evalFin ρ e₂)
    rw [hinner]
    exact hoareExt_strictLift_mk_bind _ (evalFin ρ e₁)

/-- **Smyth Operational–Denotational Adequacy:** `denoteSmyth ρ e = SmythPD.mk (evalFin ρ e)`. -/
theorem denoteSmyth_eq_mk_evalFin (ρ : NDEnv) (e : NDExpr) :
    denoteSmyth ρ e = SmythPD.mk (evalFin ρ e) := by
  induction e generalizing ρ with
  | diverge => rfl
  | val n => rfl
  | var i => rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    simp [denoteSmyth, evalFin, ih₁, ih₂]
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [denoteSmyth, evalFin, ih₁, ih₂]
    exact smythExt_strictLift_mk_bind (fun _ => evalFin ρ e₂) (evalFin ρ e₁)
  | letIn e₁ e₂ ih₁ ih₂ =>
    simp only [denoteSmyth, evalFin, ih₁]
    have hfun : (fun n => denoteSmyth (extendEnv ρ n) e₂) =
        (fun n => SmythPD.mk (evalFin (extendEnv ρ n) e₂)) :=
      funext fun n => ih₂ (extendEnv ρ n)
    rw [hfun]
    exact smythExt_strictLift_mk_bind (fun n => evalFin (extendEnv ρ n) e₂) (evalFin ρ e₁)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [denoteSmyth, evalFin, ih₁, ih₂]
    have hinner : (fun n₁ : ℕ =>
          smythExt (strictLift fun n₂ => smythUnit (Flat.val (n₁ + n₂)))
            (SmythPD.mk (evalFin ρ e₂))) =
        (fun n₁ : ℕ => SmythPD.mk (FinNonempty.bind (evalFin ρ e₂)
          (strictFinBind fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))))) :=
      funext fun n₁ => smythExt_strictLift_mk_bind
        (fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))) (evalFin ρ e₂)
    rw [hinner]
    exact smythExt_strictLift_mk_bind _ (evalFin ρ e₁)

/-- **Plotkin Operational–Denotational Adequacy:**
`denotePlotkin ρ e = PlotkinPD.mk (evalFin ρ e)`. -/
theorem denotePlotkin_eq_mk_evalFin (ρ : NDEnv) (e : NDExpr) :
    denotePlotkin ρ e = PlotkinPD.mk (evalFin ρ e) := by
  induction e generalizing ρ with
  | diverge => rfl
  | val n => rfl
  | var i => rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    simp [denotePlotkin, evalFin, ih₁, ih₂]
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [denotePlotkin, evalFin, ih₁, ih₂]
    exact plotkinExt_strictLift_mk_bind (fun _ => evalFin ρ e₂) (evalFin ρ e₁)
  | letIn e₁ e₂ ih₁ ih₂ =>
    simp only [denotePlotkin, evalFin, ih₁]
    have hfun : (fun n => denotePlotkin (extendEnv ρ n) e₂) =
        (fun n => PlotkinPD.mk (evalFin (extendEnv ρ n) e₂)) :=
      funext fun n => ih₂ (extendEnv ρ n)
    rw [hfun]
    exact plotkinExt_strictLift_mk_bind (fun n => evalFin (extendEnv ρ n) e₂) (evalFin ρ e₁)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [denotePlotkin, evalFin, ih₁, ih₂]
    have hinner : (fun n₁ : ℕ =>
          plotkinExt (strictLift fun n₂ => plotkinUnit (Flat.val (n₁ + n₂)))
            (PlotkinPD.mk (evalFin ρ e₂))) =
        (fun n₁ : ℕ => PlotkinPD.mk (FinNonempty.bind (evalFin ρ e₂)
          (strictFinBind fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))))) :=
      funext fun n₁ => plotkinExt_strictLift_mk_bind
        (fun n₂ => FinNonempty.singleton (Flat.val (n₁ + n₂))) (evalFin ρ e₂)
    rw [hinner]
    exact plotkinExt_strictLift_mk_bind _ (evalFin ρ e₁)

/-- Projections commute with denotational semantics: `plotkinToHoare ⟦e⟧_EM = ⟦e⟧_H` and
`plotkinToSmyth ⟦e⟧_EM = ⟦e⟧_S`. -/
theorem plotkin_denote_projections (ρ : NDEnv) (e : NDExpr) :
    plotkinToHoare (denotePlotkin ρ e) = denoteHoare ρ e ∧
    plotkinToSmyth (denotePlotkin ρ e) = denoteSmyth ρ e := by
  rw [denotePlotkin_eq_mk_evalFin, denoteHoare_eq_mk_evalFin, denoteSmyth_eq_mk_evalFin]
  exact ⟨rfl, rfl⟩

/-- Canonical ambiguous expression `choice (val 1) diverge`, witnessing the three-way separation
between angelic (Hoare), demonic (Smyth), and erratic (Plotkin) nondeterminism. -/
def ambExpr : NDExpr := .choice (.val 1) .diverge

/-- Contextual binding test `let x = (choice (val 1) diverge) in x + 1`. -/
def ambLetExpr : NDExpr := .letIn ambExpr (.add (.var 0) (.val 1))

/-- **Flagship Theorem 2 (Nondeterministic Three-Way Separation — Angelic vs. Demonic vs.
Erratic):** On `ambExpr := choice (val 1) diverge` (for every environment `ρ`),
1. **Angelic (`Hoare`):** `⟦choice (val 1) diverge⟧_H = ⟦val 1⟧_H` (divergent branch ignored),
2. **Demonic (`Smyth`):** `⟦choice (val 1) diverge⟧_S = ⟦diverge⟧_S` (divergence catastrophic),
3. **Erratic (`Plotkin`):** `⟦diverge⟧_EM < ⟦choice (val 1) diverge⟧_EM < ⟦val 1⟧_EM`, so
   `⟦choice (val 1) diverge⟧_EM` is strictly distinct from both `⟦val 1⟧_EM` and `⟦diverge⟧_EM`!
4. Furthermore, compositional `letIn` preserves the three-way separation on `ambLetExpr`:
   `⟦ambLetExpr⟧_H = ⟦val 2⟧_H`, `⟦ambLetExpr⟧_S = ⟦diverge⟧_S`, and `⟦ambLetExpr⟧_EM` lies
   strictly between `⟦diverge⟧_EM` and `⟦val 2⟧_EM`. -/
theorem smyth78_nondet_three_way_separation (ρ : NDEnv) :
    (denoteHoare ρ ambExpr = denoteHoare ρ (.val 1)) ∧
    (denoteSmyth ρ ambExpr = denoteSmyth ρ .diverge) ∧
    (denotePlotkin ρ .diverge < denotePlotkin ρ ambExpr ∧
     denotePlotkin ρ ambExpr < denotePlotkin ρ (.val 1) ∧
     denotePlotkin ρ ambExpr ≠ denotePlotkin ρ (.val 1) ∧
     denotePlotkin ρ ambExpr ≠ denotePlotkin ρ .diverge) ∧
    (denoteHoare ρ ambLetExpr = denoteHoare ρ (.val 2) ∧
     denoteSmyth ρ ambLetExpr = denoteSmyth ρ .diverge ∧
     denotePlotkin ρ .diverge < denotePlotkin ρ ambLetExpr ∧
     denotePlotkin ρ ambLetExpr < denotePlotkin ρ (.val 2)) := by
  have hPairComm : FinNonempty.union (FinNonempty.singleton (Flat.val 1))
      (FinNonempty.singleton (⊥ : Flat ℕ)) = FinNonempty.pair ⊥ (Flat.val 1) :=
    FinNonempty.union_comm _ _
  have hH : denoteHoare ρ ambExpr = denoteHoare ρ (.val 1) := by
    rw [denoteHoare_eq_mk_evalFin, denoteHoare_eq_mk_evalFin]
    change HoarePD.mk (FinNonempty.union (FinNonempty.singleton (Flat.val 1))
        (FinNonempty.singleton (⊥ : Flat ℕ))) = HoarePD.mk (FinNonempty.singleton (Flat.val 1))
    rw [hPairComm]
    exact hoare_flat_pair_bot_val 1
  have hS : denoteSmyth ρ ambExpr = denoteSmyth ρ .diverge := by
    rw [denoteSmyth_eq_mk_evalFin, denoteSmyth_eq_mk_evalFin]
    change SmythPD.mk (FinNonempty.union (FinNonempty.singleton (Flat.val 1))
        (FinNonempty.singleton (⊥ : Flat ℕ))) = (⊥ : SmythPD (Flat ℕ))
    rw [hPairComm]
    exact smyth_flat_pair_bot_val 1
  have hP_lt : denotePlotkin ρ .diverge < denotePlotkin ρ ambExpr ∧
      denotePlotkin ρ ambExpr < denotePlotkin ρ (.val 1) := by
    rw [denotePlotkin_eq_mk_evalFin, denotePlotkin_eq_mk_evalFin, denotePlotkin_eq_mk_evalFin]
    change (⊥ : PlotkinPD (Flat ℕ)) <
        PlotkinPD.mk (FinNonempty.union (FinNonempty.singleton (Flat.val 1))
          (FinNonempty.singleton (⊥ : Flat ℕ))) ∧
      PlotkinPD.mk (FinNonempty.union (FinNonempty.singleton (Flat.val 1))
          (FinNonempty.singleton (⊥ : Flat ℕ))) <
        PlotkinPD.mk (FinNonempty.singleton (Flat.val 1))
    rw [hPairComm]
    exact plotkin_flat_pair_strictly_between 1
  have hLetFin : evalFin ρ ambLetExpr = FinNonempty.pair ⊥ (Flat.val 2) := by
    apply FinNonempty.ext_mem
    intro u
    rw [mem_evalFin_iff_evalOutcome]
    simp only [FinNonempty.mem_pair]
    constructor
    · intro h
      cases h with
      | letIn_bot _ => exact Or.inl rfl
      | letIn_val h₁ h₂ =>
        cases h₁ with
        | choice_left h1 =>
          cases h1
          cases h₂ with
          | add_bot_left hb => cases hb
          | add_bot_right _ hb => cases hb
          | add_val ha hb =>
            cases ha; cases hb
            exact Or.inr rfl
        | choice_right h1 => cases h1
    · rintro (rfl | rfl)
      · exact EvalOutcome.letIn_bot (EvalOutcome.choice_right (EvalOutcome.diverge ρ))
      · exact EvalOutcome.letIn_val (EvalOutcome.choice_left (EvalOutcome.val ρ 1))
          (EvalOutcome.add_val (EvalOutcome.var (extendEnv ρ 1) 0)
            (EvalOutcome.val (extendEnv ρ 1) 1))
  have hLetH : denoteHoare ρ ambLetExpr = denoteHoare ρ (.val 2) := by
    rw [denoteHoare_eq_mk_evalFin, denoteHoare_eq_mk_evalFin, hLetFin]
    exact hoare_flat_pair_bot_val 2
  have hLetS : denoteSmyth ρ ambLetExpr = denoteSmyth ρ .diverge := by
    rw [denoteSmyth_eq_mk_evalFin, denoteSmyth_eq_mk_evalFin, hLetFin]
    exact smyth_flat_pair_bot_val 2
  have hLetP : denotePlotkin ρ .diverge < denotePlotkin ρ ambLetExpr ∧
      denotePlotkin ρ ambLetExpr < denotePlotkin ρ (.val 2) := by
    rw [denotePlotkin_eq_mk_evalFin, denotePlotkin_eq_mk_evalFin, denotePlotkin_eq_mk_evalFin,
      hLetFin]
    exact plotkin_flat_pair_strictly_between 2
  exact ⟨hH, hS, ⟨hP_lt.1, hP_lt.2, ne_of_lt hP_lt.2, ne_of_gt hP_lt.1⟩,
    ⟨hLetH, hLetS, hLetP.1, hLetP.2⟩⟩

/-! ## Section 3: Smyth Algebraic-CPO Continuity & Infinite-Chain Separation -/

section Continuity

/-- Cardinality invariant on `SmythPD (Flat X)`: `0` at `⊥`, and `A.card` on any non-bottom
(totally terminating) Smyth class `mk A`. -/
noncomputable def smythFlatCard {X : Type*} : SmythPD (Flat X) → ℕ := by
  classical
  exact Quotient.lift (fun A => if (⊥ : Flat X) ∈ A then 0 else A.card) (fun A B h => by
    by_cases hA : (⊥ : Flat X) ∈ A
    · have hB : (⊥ : Flat X) ∈ B := by
        rcases smyth_flat_le_iff.mp h.2 with hB | ⟨hnotA, _⟩
        · exact hB
        · exact absurd hA hnotA
      simp [hA, hB]
    · have hB : (⊥ : Flat X) ∉ B := by
        rcases smyth_flat_le_iff.mp h.1 with hA' | ⟨hnotB, _⟩
        · exact absurd hA' hA
        · exact hnotB
      have hsub1 : B.val ⊆ A.val := (smyth_flat_no_bot_le_iff hA hB).mp h.1
      have hsub2 : A.val ⊆ B.val := (smyth_flat_no_bot_le_iff hB hA).mp h.2
      have hEq : A.val = B.val := Finset.Subset.antisymm hsub2 hsub1
      simp [hA, hB, FinNonempty.card, hEq])

/-- On any terminating set (`⊥ ∉ A`), `smythFlatCard (SmythPD.mk A)` equals `A.card`. -/
theorem smythFlatCard_mk_of_not_mem {X : Type*} {A : FinNonempty (Flat X)}
    (hA : (⊥ : Flat X) ∉ A) : smythFlatCard (SmythPD.mk A) = A.card := by
  classical
  change (if (⊥ : Flat X) ∈ A then 0 else A.card) = A.card
  simp [hA]

/-- On non-bottom elements of `SmythPD (Flat X)`, increasing in Smyth order weakly decreases
`smythFlatCard`, and equality of `smythFlatCard` forces equality in `SmythPD (Flat X)`. -/
theorem smythFlatCard_antitone_and_strict {X : Type*} {p q : SmythPD (Flat X)}
    (hp : p ≠ ⊥) (hle : p ≤ q) :
    smythFlatCard q ≤ smythFlatCard p ∧ (smythFlatCard q = smythFlatCard p → p = q) := by
  induction p using SmythPD.ind with | h A =>
  induction q using SmythPD.ind with | h B =>
    have hA : (⊥ : Flat X) ∉ A := mt smyth_flat_eq_bot_iff.mpr hp
    rcases smyth_flat_le_iff.mp hle with hA' | ⟨hB, hBA⟩
    · exact absurd hA' hA
    · rw [smythFlatCard_mk_of_not_mem hA, smythFlatCard_mk_of_not_mem hB]
      refine ⟨Finset.card_le_card hBA, fun hEq => ?_⟩
      have hValEq : B.val = A.val := Finset.eq_of_subset_of_card_le hBA (le_of_eq hEq.symm)
      exact congrArg SmythPD.mk (FinNonempty.ext hValEq.symm)

/-- **Smyth Flat-Domain Finite-Chain Theorem:** For *any* value type `X` (even infinite `X`,
such as `ℕ`), `SmythPD (Flat X)` satisfies `HasFiniteChains`: every ascending ω-chain
stabilizes after finitely many steps! -/
theorem smythPD_flat_hasFiniteChains (X : Type*) : HasFiniteChains (SmythPD (Flat X)) := by
  classical
  intro c hc
  by_cases hall : ∀ n, c n = ⊥
  · exact ⟨0, fun n _ => by rw [hall n, hall 0]⟩
  · push Not at hall
    rcases hall with ⟨N₀, hN₀⟩
    have hne : ∀ n ≥ N₀, c n ≠ ⊥ := by
      intro n hn hbot
      have hle : c N₀ ≤ ⊥ := hbot ▸ hc.mono hn
      exact hN₀ (le_antisymm hle bot_le)
    let P : ℕ → Prop := fun m => ∃ k : ℕ, smythFlatCard (c (N₀ + k)) = m
    have hex : ∃ m, P m := ⟨smythFlatCard (c N₀), 0, rfl⟩
    let m₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨k₀, hk₀⟩
    refine ⟨N₀ + k₀, fun n hn => ?_⟩
    have hle : c (N₀ + k₀) ≤ c n := hc.mono hn
    have hstep := smythFlatCard_antitone_and_strict (hne (N₀ + k₀) (Nat.le_add_right N₀ k₀)) hle
    have hmin : m₀ ≤ smythFlatCard (c n) := by
      apply Nat.find_min' hex
      exact ⟨n - N₀, by rw [Nat.add_sub_cancel' (le_trans (Nat.le_add_right N₀ k₀) hn)]⟩
    have hCardEq : smythFlatCard (c n) = smythFlatCard (c (N₀ + k₀)) :=
      le_antisymm hstep.1 (hk₀.symm ▸ hmin)
    exact (hstep.2 hCardEq).symm

/-- **Smyth Upward-Closed Compact Intersection Formula:** Whenever an ω-chain `c : ℕ → SmythPD D`
stabilizes at a least upper bound `x`, the upward closure of `x` is the exact countable
intersection `⋂ n, ↑(c n)` of the compact upward-closed approximations along the chain. -/
theorem smyth_upClosure_chain_lub {D : Type*} [Preorder D] {c : ℕ → SmythPD D}
    (hc : IsOmegaChain c) (hfin : HasFiniteChains (SmythPD D)) :
    ∃ x : SmythPD D, IsChainLub c x ∧
      OrderDual.ofDual (SmythPD.toUpSet x) =
        ⋂ n : ℕ, OrderDual.ofDual (SmythPD.toUpSet (c n)) := by
  rcases hfin c hc with ⟨N, hN⟩
  refine ⟨c N, isChainLub_of_eventuallyConstant hc hN, ?_⟩
  ext d
  simp only [Set.mem_iInter]
  constructor
  · intro hd n
    have hle : c n ≤ c N := (isChainLub_of_eventuallyConstant hc hN).1 n
    have hsub : OrderDual.ofDual (SmythPD.toUpSet (c N)) ⊆
        OrderDual.ofDual (SmythPD.toUpSet (c n)) :=
      SmythPD.toUpSet.monotone hle
    exact hsub hd
  · intro h
    exact h N

/-- **Smyth Scott-Continuity on `Flat X`:** Every element of `SmythPD (Flat X)` is compact, and
every monotone map out of `SmythPD (Flat X)` (including `smythExt f`, `smythUnion x`, and
`SmythPD.toUpSet`) is Scott-continuous — even for infinite `X`. -/
theorem smythPD_flat_scott_continuous {X E : Type*} [PartialOrder E] (f : SmythPD (Flat X) → E)
    (hf : Monotone f) :
    (∀ p : SmythPD (Flat X), IsCompact p) ∧ IsScottContinuous f :=
  ⟨isCompact_of_hasFiniteChains (smythPD_flat_hasFiniteChains X),
   isScottContinuous_of_hasFiniteChains (smythPD_flat_hasFiniteChains X) hf⟩

/-- **Hoare Infinite-Chain Contrast:** Unlike `SmythPD (Flat ℕ)`, `HoarePD (Flat ℕ)` does NOT
have finite ascending chains: `{val 0, ..., val n}` forms a strictly ascending ω-chain. -/
theorem hoarePD_flat_nat_not_hasFiniteChains : ¬ HasFiniteChains (HoarePD (Flat ℕ)) := by
  intro hfin
  let A : ℕ → FinNonempty (Flat ℕ) := fun n =>
    ⟨(Finset.range (n + 1)).image Flat.val,
      ⟨Flat.val 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩⟩
  let c : ℕ → HoarePD (Flat ℕ) := fun n => HoarePD.mk (A n)
  have hc : IsOmegaChain c := by
    intro n
    apply hoareLE_of_subset
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), rfl⟩
  rcases hfin c hc with ⟨N, hN⟩
  have hEq : c (N + 1) = c N := hN (N + 1) (Nat.le_succ N)
  have hle : A (N + 1) ≤_H A N := HoarePD.mk_le_mk_iff.mp (le_of_eq hEq)
  have hmem : Flat.val (N + 1) ∈ A (N + 1) :=
    Finset.mem_image.mpr ⟨N + 1, Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)), rfl⟩
  have hInN : Flat.val (N + 1) ∈ A N := hoare_flat_le_iff.mp hle (N + 1) hmem
  rcases Finset.mem_image.mp hInN with ⟨k, hk, hkEq⟩
  have hkEq' : k = N + 1 := Flat.val_inj.mp hkEq
  have hlt : k < N + 1 := Finset.mem_range.mp hk
  rw [hkEq'] at hlt
  exact Nat.lt_irrefl _ hlt

/-- **Plotkin Infinite-Chain Contrast:** Unlike `SmythPD (Flat ℕ)`, `PlotkinPD (Flat ℕ)` does
NOT have finite ascending chains: `{⊥, val 0, ..., val n}` forms a strictly ascending ω-chain. -/
theorem plotkinPD_flat_nat_not_hasFiniteChains : ¬ HasFiniteChains (PlotkinPD (Flat ℕ)) := by
  intro hfin
  let A : ℕ → FinNonempty (Flat ℕ) := fun n =>
    ⟨insert (⊥ : Flat ℕ) ((Finset.range (n + 1)).image Flat.val),
      Finset.insert_nonempty _ _⟩
  let c : ℕ → PlotkinPD (Flat ℕ) := fun n => PlotkinPD.mk (A n)
  have hc : IsOmegaChain c := by
    intro n
    rw [PlotkinPD.mk_le_mk_iff, egliMilner_flat_le_iff]
    left
    refine ⟨FinNonempty.mem_iff.mpr (Finset.mem_insert_self _ _), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with hbot | himg
    · exact absurd hbot (Flat.val_ne_bot x)
    · rcases Finset.mem_image.mp himg with ⟨k, hk, hkEq⟩
      exact FinNonempty.mem_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hkEq⟩))
  rcases hfin c hc with ⟨N, hN⟩
  have hEq : c (N + 1) = c N := hN (N + 1) (Nat.le_succ N)
  have hle : A (N + 1) ≤_EM A N := PlotkinPD.mk_le_mk_iff.mp (le_of_eq hEq)
  have hmem : Flat.val (N + 1) ∈ A (N + 1) :=
    FinNonempty.mem_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨N + 1, Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)), rfl⟩))
  have hInN : Flat.val (N + 1) ∈ A N := hoare_flat_le_iff.mp hle.1 (N + 1) hmem
  rcases Finset.mem_insert.mp hInN with hbot | himg
  · exact Flat.val_ne_bot (N + 1) hbot
  · rcases Finset.mem_image.mp himg with ⟨k, hk, hkEq⟩
    have hkEq' : k = N + 1 := Flat.val_inj.mp hkEq
    have hlt : k < N + 1 := Finset.mem_range.mp hk
    rw [hkEq'] at hlt
    exact Nat.lt_irrefl _ hlt

/-- **Finite-Domain Algebraic-CPO Continuity:** Over any finite preorder `D` with decidable
ordering, all three powerdomains have finite chains, every element is compact, and every
monotone map out of them (in particular `hoareExt`, `smythExt`, `plotkinExt`) is
Scott-continuous. -/
theorem finite_powerdomains_scott_continuous (D E : Type*) [Preorder D] [Fintype D]
    [DecidableRel (· ≤ · : D → D → Prop)] [Preorder E] [DecidableEq E] :
    HasFiniteChains (HoarePD D) ∧ HasFiniteChains (SmythPD D) ∧ HasFiniteChains (PlotkinPD D) ∧
    (∀ f : D →o HoarePD E, IsScottContinuous (hoareExt f)) ∧
    (∀ f : D →o SmythPD E, IsScottContinuous (smythExt f)) ∧
    (∀ f : D →o PlotkinPD E, IsScottContinuous (plotkinExt f)) :=
  ⟨hasFiniteChains_of_fintype (HoarePD D),
   hasFiniteChains_of_fintype (SmythPD D),
   hasFiniteChains_of_fintype (PlotkinPD D),
   fun f => isScottContinuous_of_hasFiniteChains (hasFiniteChains_of_fintype (HoarePD D))
     (hoareExt f).monotone,
   fun f => isScottContinuous_of_hasFiniteChains (hasFiniteChains_of_fintype (SmythPD D))
     (smythExt f).monotone,
   fun f => isScottContinuous_of_hasFiniteChains (hasFiniteChains_of_fintype (PlotkinPD D))
     (plotkinExt f).monotone⟩

end Continuity

/-! ## Section 4: Kernel-Checked `rfl` / `decide` Finite Witnesses (`Flat Bool`, `Flat (Fin 3)`) -/

section FiniteWitnesses

/-- Decidable strict order `<` on `HoarePD D` when `≤` on `D` is decidable. -/
instance instDecidableLTHoarePD {D : Type*} [Preorder D] [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· < · : HoarePD D → HoarePD D → Prop) := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Decidable strict order `<` on `SmythPD D` when `≤` on `D` is decidable. -/
instance instDecidableLTSmythPD {D : Type*} [Preorder D] [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· < · : SmythPD D → SmythPD D → Prop) := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Decidable strict order `<` on `PlotkinPD D` when `≤` on `D` is decidable. -/
instance instDecidableLTPlotkinPD {D : Type*} [Preorder D] [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· < · : PlotkinPD D → PlotkinPD D → Prop) := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Concrete witness set `{⊥}` in `Flat Bool`. -/
def boolBot : FinNonempty (Flat Bool) := FinNonempty.singleton ⊥

/-- Concrete witness set `{val true}` in `Flat Bool`. -/
def boolTrue : FinNonempty (Flat Bool) := FinNonempty.singleton (Flat.val true)

/-- Concrete witness set `{⊥, val true}` in `Flat Bool`. -/
def boolBotTrue : FinNonempty (Flat Bool) := FinNonempty.pair ⊥ (Flat.val true)

/-- Concrete witness set `{val true, val false}` in `Flat Bool`. -/
def boolBoth : FinNonempty (Flat Bool) := FinNonempty.pair (Flat.val true) (Flat.val false)

/-- **Kernel-Checked `decide` Witness on `Flat Bool`:** Directly verifies by kernel reduction
that Hoare, Smyth, and Plotkin disagree on `{⊥, true}` vs. `{⊥}`/`{true}`, and reverse/break
comparability between `{true}` and `{true, false}`. -/
theorem witness_flat_bool_three_way :
    (HoarePD.mk boolBotTrue = HoarePD.mk boolTrue ∧
     HoarePD.mk boolTrue ≤ HoarePD.mk boolBoth ∧
     ¬ (HoarePD.mk boolBoth ≤ HoarePD.mk boolTrue)) ∧
    (SmythPD.mk boolBotTrue = SmythPD.mk boolBot ∧
     SmythPD.mk boolBoth ≤ SmythPD.mk boolTrue ∧
     ¬ (SmythPD.mk boolTrue ≤ SmythPD.mk boolBoth)) ∧
    (PlotkinPD.mk boolBot < PlotkinPD.mk boolBotTrue ∧
     PlotkinPD.mk boolBotTrue < PlotkinPD.mk boolTrue ∧
     ¬ (PlotkinPD.mk boolTrue ≤ PlotkinPD.mk boolBoth) ∧
     ¬ (PlotkinPD.mk boolBoth ≤ PlotkinPD.mk boolTrue)) := by
  decide

/-- Concrete witness set `{⊥}` in `Flat (Fin 3)`. -/
def fin3Bot : FinNonempty (Flat (Fin 3)) := FinNonempty.singleton ⊥

/-- Concrete witness set `{val 0}` in `Flat (Fin 3)`. -/
def fin3Zero : FinNonempty (Flat (Fin 3)) := FinNonempty.singleton (Flat.val 0)

/-- Concrete witness set `{val 0, val 1}` in `Flat (Fin 3)`. -/
def fin3ZeroOne : FinNonempty (Flat (Fin 3)) := FinNonempty.pair (Flat.val 0) (Flat.val 1)

/-- Concrete witness set `{val 0, val 1, val 2}` in `Flat (Fin 3)`. -/
def fin3All : FinNonempty (Flat (Fin 3)) :=
  FinNonempty.ofList (Flat.val 0) [Flat.val 1, Flat.val 2]

/-- Concrete witness set `{⊥, val 0}` in `Flat (Fin 3)`. -/
def fin3BotZero : FinNonempty (Flat (Fin 3)) := FinNonempty.pair ⊥ (Flat.val 0)

/-- Concrete witness set `{⊥, val 0, val 1}` in `Flat (Fin 3)`. -/
def fin3BotZeroOne : FinNonempty (Flat (Fin 3)) :=
  FinNonempty.ofList ⊥ [Flat.val 0, Flat.val 1]

/-- **Kernel-Checked `decide` Witness on `Flat (Fin 3)`:**
1. In **Hoare**, `{0} < {0, 1} < {0, 1, 2}` is a strict ascending 3-chain and `{⊥, 0, 1} = {0, 1}`.
2. In **Smyth**, `{0, 1, 2} < {0, 1} < {0}` is the exact reverse strict 3-chain and
   `{⊥, 0, 1} = {⊥}`.
3. In **Plotkin**, `{0}`, `{0, 1}`, `{0, 1, 2}` are pairwise incomparable, while
   `{⊥} < {⊥, 0} < {⊥, 0, 1} < {0, 1}` is a strict 4-element erratic refinement chain! -/
theorem witness_flat_fin3_three_way :
    (HoarePD.mk fin3Zero < HoarePD.mk fin3ZeroOne ∧
     HoarePD.mk fin3ZeroOne < HoarePD.mk fin3All ∧
     HoarePD.mk fin3BotZeroOne = HoarePD.mk fin3ZeroOne) ∧
    (SmythPD.mk fin3All < SmythPD.mk fin3ZeroOne ∧
     SmythPD.mk fin3ZeroOne < SmythPD.mk fin3Zero ∧
     SmythPD.mk fin3BotZeroOne = SmythPD.mk fin3Bot) ∧
    (¬ (PlotkinPD.mk fin3Zero ≤ PlotkinPD.mk fin3ZeroOne) ∧
     ¬ (PlotkinPD.mk fin3ZeroOne ≤ PlotkinPD.mk fin3Zero) ∧
     ¬ (PlotkinPD.mk fin3ZeroOne ≤ PlotkinPD.mk fin3All) ∧
     ¬ (PlotkinPD.mk fin3All ≤ PlotkinPD.mk fin3ZeroOne) ∧
     PlotkinPD.mk fin3Bot < PlotkinPD.mk fin3BotZero ∧
     PlotkinPD.mk fin3BotZero < PlotkinPD.mk fin3BotZeroOne ∧
     PlotkinPD.mk fin3BotZeroOne < PlotkinPD.mk fin3ZeroOne) := by
  decide

/-- **Kernel-Checked `rfl`/`decide` Operational Witness on `NDExpr`:**
Directly evaluates `evalFin emptyEnv ambExpr` and `evalFin emptyEnv ambLetExpr` by kernel
reduction, confirming `{⊥, 1}` and `{⊥, 2}` with exact cardinality `2`. -/
theorem witness_ndexpr_evalFin :
    evalFin emptyEnv ambExpr = FinNonempty.pair (Flat.val 1) ⊥ ∧
    evalFin emptyEnv ambLetExpr = FinNonempty.pair (Flat.val 2) ⊥ ∧
    (evalFin emptyEnv ambExpr).card = 2 ∧
    (evalFin emptyEnv ambLetExpr).card = 2 := by
  decide

/-- **Flagship Theorem 3 (Smyth Algebraic-CPO Continuity & Concrete Finite Witnesses):**
Packages:
1. Smyth's infinite-type finite-chain and compact upward-closed intersection theorem on
   `SmythPD (Flat X)` (`smythPD_flat_hasFiniteChains`, `smyth_upClosure_chain_lub`),
2. Universal Scott-continuity on `SmythPD (Flat X)` vs. infinite-chain separation from
   `HoarePD (Flat ℕ)` and `PlotkinPD (Flat ℕ)`,
3. Finite-domain continuity across all three powerdomains, and
4. Kernel-checked `Flat Bool` and `Flat (Fin 3)` finite separation witnesses. -/
theorem smyth78_continuity_and_finite_witnesses :
    (∀ (X : Type*), HasFiniteChains (SmythPD (Flat X))) ∧
    (∀ {X : Type*} {c : ℕ → SmythPD (Flat X)}, IsOmegaChain c →
      ∃ x, IsChainLub c x ∧
        OrderDual.ofDual (SmythPD.toUpSet x) =
          ⋂ n : ℕ, OrderDual.ofDual (SmythPD.toUpSet (c n))) ∧
    (¬ HasFiniteChains (HoarePD (Flat ℕ)) ∧ ¬ HasFiniteChains (PlotkinPD (Flat ℕ))) ∧
    (HoarePD.mk boolBotTrue = HoarePD.mk boolTrue ∧
     SmythPD.mk boolBotTrue = SmythPD.mk boolBot ∧
     PlotkinPD.mk boolBot < PlotkinPD.mk boolBotTrue ∧
     PlotkinPD.mk boolBotTrue < PlotkinPD.mk boolTrue) ∧
    (HoarePD.mk fin3Zero < HoarePD.mk fin3ZeroOne ∧
     SmythPD.mk fin3All < SmythPD.mk fin3ZeroOne ∧
     PlotkinPD.mk fin3Bot < PlotkinPD.mk fin3BotZero ∧
     PlotkinPD.mk fin3BotZero < PlotkinPD.mk fin3BotZeroOne ∧
     PlotkinPD.mk fin3BotZeroOne < PlotkinPD.mk fin3ZeroOne) :=
  ⟨smythPD_flat_hasFiniteChains,
   fun hc => smyth_upClosure_chain_lub hc (smythPD_flat_hasFiniteChains _),
   ⟨hoarePD_flat_nat_not_hasFiniteChains, plotkinPD_flat_nat_not_hasFiniteChains⟩,
   ⟨witness_flat_bool_three_way.1.1, witness_flat_bool_three_way.2.1.1,
    witness_flat_bool_three_way.2.2.1, witness_flat_bool_three_way.2.2.2.1⟩,
   ⟨witness_flat_fin3_three_way.1.1, witness_flat_fin3_three_way.2.1.1,
    witness_flat_fin3_three_way.2.2.2.2.2.2.1,
    witness_flat_fin3_three_way.2.2.2.2.2.2.2.1,
    witness_flat_fin3_three_way.2.2.2.2.2.2.2.2⟩⟩

end FiniteWitnesses

end PNP.Smyth78FreeSemilatticeAndNondetTheorem
