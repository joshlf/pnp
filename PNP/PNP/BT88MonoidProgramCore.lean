/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AllenderKouckyTC0Amplification
import PNP.SecondOrderBoundedArithWitnessing
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Finite Monoid Branching Programs, Wreath-Product Layering, & `NC¹` Tree Evaluation Core

This module provides the shared algebraic and circuit-complexity infrastructure for the
Barrington–Thérien characterization of constant-depth and logarithmic-depth circuit classes via
non-uniform finite-monoid branching programs (*J. ACM* 35(4):941–952, 1988):

1. **Finite Monoid Branching Programs (`Section 1`):**
   - Defines single-variable instructions `MonoidInstr M n`, non-uniform programs
     `MonoidProgram M n`, and polynomial-length computability `PolyMonoidComputes M L`, together
     with Boolean complementation (`compl`), direct-product composition (`prod`), and instruction
     reversal via the opposite monoid `Mᵐᵒᵖ` (`polyMonoidComputes_op`).
2. **Monoid Division & Subgroup Lifting (`Section 2`):**
   - Defines explicit monoid divisibility `MonoidDiv M N` (`DividesMonoid M N`: quotient of a
     submonoid of `N`), closure properties (`refl`, `trans`, `ofEquiv`, `ofInjectiveHom`,
     `ofSurjectiveHom`, `prod`, `op`), and zero-length-overhead program lifting
     (`polyMonoidComputes_of_divides`).
   - Defines subgroups inside an arbitrary monoid `MonoidSubgroup M` (possibly with an idempotent
     identity `e ≠ 1`) and proves the Subgroup Lifting Lemma
     (`exists_subgroup_surj_of_divides_group`): every finite group dividing `M` is a homomorphic
     image of an internal `MonoidSubgroup M`.
3. **Wreath Products & BT88 Layering Lemma (`Section 3`):**
   - Defines the finite wreath product `WreathProd Top Base`, proves divisibility monotonicity,
     constructs fixed-width element codecs and target word problems `wordProblemAt M target`, and
     proves the `appendParallelBatchACC0` zero-depth-slack parallel wiring engine preserving pure
     `AC⁰` (`ACC0Circuit.isPure`).
   - Proves the BT88 Wreath-Product Layering Lemma (`wordProblemComputable_wreath`) and closure
     under division (`wordProblemComputable_of_divides`), opposite monoids
     (`wordProblemComputable_op`), and general polynomial-length `M`-program compilation
     (`polyMonoidComputes_inACC0Cond_of_wordProblem`).
4. **Balanced Binary-Tree `NC¹` Evaluator (`Section 4`):**
   - Compiles any fixed finite monoid's program evaluation (`MonoidProgram M n`) via a balanced
     binary tree of `|M|`-bit indicator `NC1Formula`s, proving `polyMonoidComputes_inNC1` and
     `wordProblemAt_inNC1`.

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.BT88MonoidProgramCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length lookup_evalProjList
  ProjReduces inNC1_of_projReduces)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckyTC0Amplification (WireSrc evalWireSrcWord ACC0MultiCircuit
  appendACC0Subcircuit appendACC0Subcircuit_eval appendACC0Subcircuit_valid
  appendACC0Subcircuit_depths replicateLayerACC0 replicateLayerACC0_spec toMultiACC0_spec
  InACC0 acc0Depths_length)

/-! ## Section 1: Finite Monoid Branching Programs & Closure Properties -/

/-- A single instruction of an `n`-input monoid program over `M`: either emits a constant value
(`varIdx? = none`) or reads input bit `varIdx? = some i` from `x` and emits `onFalse`/`onTrue`. -/
structure MonoidInstr (M : Type*) (n : Nat) where
  /- Optional input bit index (`none` represents a constant instruction). -/
  varIdx? : Option (Fin n)
  /- Monoid element emitted when input bit is `false` (or always if `varIdx? = none`). -/
  onFalse : M
  /- Monoid element emitted when input bit is `true`. -/
  onTrue : M
  deriving DecidableEq, Repr

/-- Evaluates a single `MonoidInstr M n` on input word `x`. -/
def MonoidInstr.eval {M : Type*} {n : Nat} (instr : MonoidInstr M n) (x : Word) : M :=
  match instr.varIdx? with
  | none => instr.onFalse
  | some i => if lookup x i.val then instr.onTrue else instr.onFalse

/-- Maps both output branches of an instruction through `f : M → N`. -/
def MonoidInstr.map {M N : Type*} {n : Nat} (f : M → N) (instr : MonoidInstr M n) :
    MonoidInstr N n :=
  { varIdx? := instr.varIdx?
    onFalse := f instr.onFalse
    onTrue := f instr.onTrue }

/-- Semantic agreement for `MonoidInstr.map`. -/
@[simp]
theorem MonoidInstr.eval_map {M N : Type*} {n : Nat} (f : M → N)
    (instr : MonoidInstr M n) (x : Word) :
    (instr.map f).eval x = f (instr.eval x) := by
  rcases instr with ⟨_ | i, _, _⟩
  · rfl
  · dsimp only [MonoidInstr.eval, MonoidInstr.map]; cases lookup x i.val <;> rfl

/-- Non-uniform branching program over monoid `M` on `n`-bit inputs. -/
structure MonoidProgram (M : Type*) (n : Nat) where
  /- Ordered instruction sequence whose product in `M` is evaluated left-to-right. -/
  instrs : List (MonoidInstr M n)
  /- Accepting subset predicate on `M`. -/
  accept : M → Bool

/-- Computes the ordered monoid product emitted by `P` on input `x`. -/
def MonoidProgram.evalProd {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) (x : Word) : M :=
  (P.instrs.map (·.eval x)).prod

/-- Evaluates whether `P` accepts input word `x`. -/
def MonoidProgram.eval {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) (x : Word) : Bool :=
  P.accept (P.evalProd x)

/-- Polynomial-length `M`-program computability: `L : Word → Bool` is computed on every
length-`n` input by an `M`-program of length `≤ A * (n + 2) ^ k`. -/
def PolyMonoidComputes (M : Type*) [Monoid M] (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (P : (n : Nat) → MonoidProgram M n),
    (∀ n, (P n).instrs.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (P n).eval x = L x)

/-- Negates the accepting set of a monoid program without increasing length. -/
def MonoidProgram.compl {M : Type*} {n : Nat} (P : MonoidProgram M n) : MonoidProgram M n :=
  { instrs := P.instrs, accept := fun m => !(P.accept m) }

/-- Exact evaluation of `MonoidProgram.compl`. -/
@[simp]
theorem MonoidProgram.eval_compl {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) (x : Word) :
    P.compl.eval x = !(P.eval x) :=
  rfl

/-- Constant Boolean languages are computable by length-`0` programs over any monoid. -/
theorem polyMonoidComputes_const (M : Type*) [Monoid M] (b : Bool) :
    PolyMonoidComputes M (fun _ => b) := by
  refine ⟨0, 0, fun _ => ⟨[], fun _ => b⟩, fun _ => by simp, fun _ _ _ => rfl⟩

/-- `PolyMonoidComputes M` is closed under Boolean negation. -/
theorem polyMonoidComputes_not {M : Type*} [Monoid M] {L : Word → Bool}
    (hL : PolyMonoidComputes M L) :
    PolyMonoidComputes M (fun x => !(L x)) := by
  rcases hL with ⟨A, k, P, hlen, hev⟩
  refine ⟨A, k, fun n => (P n).compl, hlen, fun n x hx => ?_⟩
  rw [MonoidProgram.eval_compl, hev n x hx]

/-- Direct-product combination of two monoid programs with an arbitrary `Bool × Bool → Bool`
combiner on the two output decisions. -/
def MonoidProgram.combineProd {M N : Type*} [Monoid M] [Monoid N] {n : Nat}
    (P : MonoidProgram M n) (Q : MonoidProgram N n) (op : Bool → Bool → Bool) :
    MonoidProgram (M × N) n :=
  { instrs := P.instrs.map (·.map fun m => (m, (1 : N))) ++
              Q.instrs.map (·.map fun q => ((1 : M), q))
    accept := fun p => op (P.accept p.1) (Q.accept p.2) }

private theorem list_prod_map_fst {M N : Type*} [Monoid M] [Monoid N] (xs : List (M × N)) :
    (xs.map Prod.fst).prod = xs.prod.1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, Prod.fst_mul]

private theorem list_prod_map_snd {M N : Type*} [Monoid M] [Monoid N] (xs : List (M × N)) :
    (xs.map Prod.snd).prod = xs.prod.2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, Prod.snd_mul]

private theorem list_prod_inl {M N : Type*} [Monoid M] [Monoid N] (xs : List M) :
    (xs.map fun m => (m, (1 : N))).prod = (xs.prod, (1 : N)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, Prod.mk_mul_mk, mul_one]

private theorem list_prod_inr {M N : Type*} [Monoid M] [Monoid N] (xs : List N) :
    (xs.map fun q => ((1 : M), q)).prod = ((1 : M), xs.prod) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, Prod.mk_mul_mk, one_mul]

/-- Exact evaluation of `MonoidProgram.combineProd`. -/
theorem MonoidProgram.eval_combineProd {M N : Type*} [Monoid M] [Monoid N] {n : Nat}
    (P : MonoidProgram M n) (Q : MonoidProgram N n) (op : Bool → Bool → Bool) (x : Word) :
    (P.combineProd Q op).eval x = op (P.eval x) (Q.eval x) := by
  dsimp only [MonoidProgram.eval, MonoidProgram.evalProd, MonoidProgram.combineProd]
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  have hmap1 : (P.instrs.map ((fun i : MonoidInstr (M × N) n => i.eval x) ∘
      MonoidInstr.map fun m => (m, (1 : N)))) =
      (P.instrs.map (MonoidInstr.eval · x)).map (fun m => (m, (1 : N))) := by
    rw [List.map_map]
    apply List.map_congr_left; intro i _
    exact i.eval_map _ x
  have hmap2 : (Q.instrs.map ((fun i : MonoidInstr (M × N) n => i.eval x) ∘
      MonoidInstr.map fun q => ((1 : M), q))) =
      (Q.instrs.map (MonoidInstr.eval · x)).map (fun q => ((1 : M), q)) := by
    rw [List.map_map]
    apply List.map_congr_left; intro i _
    exact i.eval_map _ x
  rw [hmap1, hmap2, list_prod_inl, list_prod_inr, Prod.mk_mul_mk, mul_one, one_mul]

/-- `PolyMonoidComputes` binary Boolean combination inside the direct product `M × N`. -/
theorem polyMonoidComputes_combineProd {M N : Type*} [Monoid M] [Monoid N]
    {L₁ L₂ : Word → Bool} (op : Bool → Bool → Bool)
    (h₁ : PolyMonoidComputes M L₁) (h₂ : PolyMonoidComputes N L₂) :
    PolyMonoidComputes (M × N) (fun x => op (L₁ x) (L₂ x)) := by
  rcases h₁ with ⟨A₁, k₁, P₁, hl₁, he₁⟩
  rcases h₂ with ⟨A₂, k₂, P₂, hl₂, he₂⟩
  refine ⟨A₁ + A₂, max k₁ k₂, fun n => (P₁ n).combineProd (P₂ n) op, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [MonoidProgram.combineProd]
    rw [List.length_append, List.length_map, List.length_map]
    have hpow₁ : (n + 2) ^ k₁ ≤ (n + 2) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpow₂ : (n + 2) ^ k₂ ≤ (n + 2) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := Nat.le_trans (hl₁ n) (Nat.mul_le_mul_left A₁ hpow₁)
    have h2 := Nat.le_trans (hl₂ n) (Nat.mul_le_mul_left A₂ hpow₂)
    rw [Nat.add_mul]; omega
  · rw [MonoidProgram.eval_combineProd, he₁ n x hx, he₂ n x hx]

/-- Reverses an `M`-program to an equivalent program over the opposite monoid `Mᵐᵒᵖ`. -/
def MonoidProgram.toOpposite {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) : MonoidProgram Mᵐᵒᵖ n :=
  { instrs := P.instrs.reverse.map (·.map MulOpposite.op)
    accept := fun m => P.accept m.unop }

private theorem list_prod_reverse_op {M : Type*} [Monoid M] (xs : List M) :
    (xs.reverse.map MulOpposite.op).prod = MulOpposite.op xs.prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih,
        MulOpposite.op_mul]

private theorem list_map_instr_eval_reverse {M N : Type*} {n : Nat}
    (f : M → N) (instrs : List (MonoidInstr M n)) (x : Word) :
    (instrs.reverse.map (MonoidInstr.map f)).map (·.eval x) =
      (instrs.map (·.eval x)).reverse.map f := by
  induction instrs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        MonoidInstr.eval_map, ih]

/-- Exact semantic preservation under `MonoidProgram.toOpposite`. -/
@[simp]
theorem MonoidProgram.eval_toOpposite {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) (x : Word) :
    P.toOpposite.eval x = P.eval x := by
  dsimp only [MonoidProgram.eval, MonoidProgram.evalProd, MonoidProgram.toOpposite]
  rw [list_map_instr_eval_reverse MulOpposite.op P.instrs x, list_prod_reverse_op,
    MulOpposite.unop_op]

/-- `PolyMonoidComputes` is invariant under passing to the opposite monoid `Mᵐᵒᵖ`. -/
theorem polyMonoidComputes_op_iff {M : Type*} [Monoid M] {L : Word → Bool} :
    PolyMonoidComputes M L ↔ PolyMonoidComputes Mᵐᵒᵖ L := by
  constructor
  · rintro ⟨A, k, P, hl, he⟩
    refine ⟨A, k, fun n => (P n).toOpposite, fun n => ?_, fun n x hx => ?_⟩
    · simpa [MonoidProgram.toOpposite] using hl n
    · rw [MonoidProgram.eval_toOpposite, he n x hx]
  · rintro ⟨A, k, P, hl, he⟩
    refine ⟨A, k, fun n =>
        { instrs := (P n).instrs.reverse.map (·.map MulOpposite.unop)
          accept := fun m => (P n).accept (MulOpposite.op m) },
      fun n => by simpa using hl n, fun n x hx => ?_⟩
    dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
    rw [list_map_instr_eval_reverse MulOpposite.unop (P n).instrs x]
    have hrev : ∀ ys : List Mᵐᵒᵖ,
        MulOpposite.op (ys.reverse.map MulOpposite.unop).prod = ys.prod := by
      intro ys; induction ys with
      | nil => rfl
      | cons a ys ih =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, MulOpposite.op_mul,
            MulOpposite.op_unop, ih]
    rw [hrev]
    exact he n x hx

/-! ## Section 2: Monoid Division (`M ≺ N`), Simulation, & Subgroup Lifting -/

/-- Explicit witness that monoid `M` divides monoid `N` (`M ≺ N`): `M` is a surjective
homomorphic image of a submonoid `sub ≤ N`. -/
structure MonoidDiv (M N : Type*) [Monoid M] [Monoid N] where
  /- Submonoid of `N` supporting the quotient. -/
  sub : Submonoid N
  /- Monoid homomorphism from `sub` to `M`. -/
  hom : sub →* M
  /- Surjectivity of `hom`. -/
  surj : Function.Surjective hom

/-- Monoid divisibility relation `M ≺ N`. -/
def DividesMonoid (M N : Type*) [Monoid M] [Monoid N] : Prop :=
  Nonempty (MonoidDiv M N)

/-- Reflexivity of monoid division (`M ≺ M`). -/
def MonoidDiv.refl (M : Type*) [Monoid M] : MonoidDiv M M where
  sub := ⊤
  hom :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  surj := fun m => ⟨⟨m, trivial⟩, rfl⟩

/-- Propositional reflexivity of `DividesMonoid`. -/
theorem dividesMonoid_refl (M : Type*) [Monoid M] : DividesMonoid M M :=
  ⟨MonoidDiv.refl M⟩

/-- Transitivity of monoid division (`M ≺ N → N ≺ K → M ≺ K`). -/
noncomputable def MonoidDiv.trans {M N K : Type*} [Monoid M] [Monoid N] [Monoid K]
    (d₁ : MonoidDiv M N) (d₂ : MonoidDiv N K) : MonoidDiv M K where
  sub :=
    { carrier := { k : K | ∃ h : k ∈ d₂.sub, d₂.hom ⟨k, h⟩ ∈ d₁.sub }
      one_mem' := ⟨d₂.sub.one_mem, by
        have : (⟨1, d₂.sub.one_mem⟩ : d₂.sub) = 1 := rfl
        rw [this, d₂.hom.map_one]
        exact d₁.sub.one_mem⟩
      mul_mem' := fun {a b} ⟨ha2, ha1⟩ ⟨hb2, hb1⟩ =>
        ⟨d₂.sub.mul_mem ha2 hb2, by
          have : (⟨a * b, d₂.sub.mul_mem ha2 hb2⟩ : d₂.sub) =
              (⟨a, ha2⟩ : d₂.sub) * ⟨b, hb2⟩ := rfl
          rw [this, d₂.hom.map_mul]
          exact d₁.sub.mul_mem ha1 hb1⟩ }
  hom :=
    { toFun := fun k => d₁.hom ⟨d₂.hom ⟨k.1, k.2.1⟩, k.2.2⟩
      map_one' := by
        have h1 : (⟨(1 : K), d₂.sub.one_mem⟩ : d₂.sub) = 1 := rfl
        have h2 : d₂.hom ⟨(1 : K), d₂.sub.one_mem⟩ = (1 : N) := by rw [h1, d₂.hom.map_one]
        have h3 : (⟨d₂.hom ⟨(1 : K), d₂.sub.one_mem⟩, by rw [h2]; exact d₁.sub.one_mem⟩ :
            d₁.sub) = 1 := Subtype.ext h2
        change d₁.hom ⟨d₂.hom ⟨(1 : K), d₂.sub.one_mem⟩, _⟩ = (1 : M)
        rw [h3, d₁.hom.map_one]
      map_mul' := fun a b => by
        have h2 : (⟨d₂.hom ⟨(a * b).1, (a * b).2.1⟩, (a * b).2.2⟩ : d₁.sub) =
            ⟨d₂.hom ⟨a.1, a.2.1⟩, a.2.2⟩ * ⟨d₂.hom ⟨b.1, b.2.1⟩, b.2.2⟩ := by
          apply Subtype.ext
          change d₂.hom (⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩) =
            d₂.hom ⟨a.1, a.2.1⟩ * d₂.hom ⟨b.1, b.2.1⟩
          exact d₂.hom.map_mul _ _
        change d₁.hom ⟨d₂.hom ⟨(a * b).1, (a * b).2.1⟩, (a * b).2.2⟩ =
          d₁.hom ⟨d₂.hom ⟨a.1, a.2.1⟩, a.2.2⟩ * d₁.hom ⟨d₂.hom ⟨b.1, b.2.1⟩, b.2.2⟩
        rw [h2, d₁.hom.map_mul] }
  surj := fun m => by
    obtain ⟨⟨n, hn⟩, hnm⟩ := d₁.surj m
    obtain ⟨⟨k, hk⟩, hkn⟩ := d₂.surj n
    refine ⟨⟨k, ⟨hk, by rw [hkn]; exact hn⟩⟩, ?_⟩
    have h1 : (⟨d₂.hom ⟨k, hk⟩, (by rw [hkn]; exact hn : d₂.hom ⟨k, hk⟩ ∈ d₁.sub)⟩ : d₁.sub) =
        ⟨n, hn⟩ := Subtype.ext hkn
    change d₁.hom ⟨d₂.hom ⟨k, hk⟩, _⟩ = m
    rw [h1, hnm]

/-- Propositional transitivity of `DividesMonoid`. -/
theorem dividesMonoid_trans {M N K : Type*} [Monoid M] [Monoid N] [Monoid K]
    (h₁ : DividesMonoid M N) (h₂ : DividesMonoid N K) : DividesMonoid M K :=
  ⟨h₁.some.trans h₂.some⟩

/-- Division witness from a multiplicative equivalence `M ≃* N`. -/
def MonoidDiv.ofMulEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    MonoidDiv M N where
  sub := ⊤
  hom :=
    { toFun := fun n => e.symm n.1
      map_one' := e.symm.map_one
      map_mul' := fun a b => e.symm.map_mul a.1 b.1 }
  surj := fun m => ⟨⟨e m, trivial⟩, e.symm_apply_apply m⟩

/-- Division witness from an injective monoid homomorphism `f : M →* N`. -/
noncomputable def MonoidDiv.ofInjectiveHom {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) : MonoidDiv M N where
  sub := MonoidHom.mrange f
  hom :=
    { toFun := fun y => Classical.choose y.2
      map_one' := by
        apply hf
        rw [Classical.choose_spec (MonoidHom.mrange f).one_mem, f.map_one]
      map_mul' := fun a b => by
        apply hf
        rw [f.map_mul, Classical.choose_spec ((MonoidHom.mrange f).mul_mem a.2 b.2),
          Classical.choose_spec a.2, Classical.choose_spec b.2] }
  surj := fun m => ⟨⟨f m, ⟨m, rfl⟩⟩, hf (Classical.choose_spec (⟨m, rfl⟩ : f m ∈ MonoidHom.mrange f))⟩

/-- Division witness from a surjective monoid homomorphism `f : N →* M`. -/
def MonoidDiv.ofSurjectiveHom {M N : Type*} [Monoid M] [Monoid N]
    (f : N →* M) (hf : Function.Surjective f) : MonoidDiv M N where
  sub := ⊤
  hom :=
    { toFun := fun n => f n.1
      map_one' := f.map_one
      map_mul' := fun a b => f.map_mul a.1 b.1 }
  surj := fun m => by
    obtain ⟨n, rfl⟩ := hf m
    exact ⟨⟨n, trivial⟩, rfl⟩

/-- Product monotonicity for `MonoidDiv`: `M₁ ≺ N₁ → M₂ ≺ N₂ → M₁ × M₂ ≺ N₁ × N₂`. -/
def MonoidDiv.prod {M₁ M₂ N₁ N₂ : Type*} [Monoid M₁] [Monoid M₂] [Monoid N₁] [Monoid N₂]
    (d₁ : MonoidDiv M₁ N₁) (d₂ : MonoidDiv M₂ N₂) : MonoidDiv (M₁ × M₂) (N₁ × N₂) where
  sub :=
    { carrier := { p : N₁ × N₂ | p.1 ∈ d₁.sub ∧ p.2 ∈ d₂.sub }
      one_mem' := ⟨d₁.sub.one_mem, d₂.sub.one_mem⟩
      mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
        ⟨d₁.sub.mul_mem ha1 hb1, d₂.sub.mul_mem ha2 hb2⟩ }
  hom :=
    { toFun := fun p => (d₁.hom ⟨p.1.1, p.2.1⟩, d₂.hom ⟨p.1.2, p.2.2⟩)
      map_one' := Prod.ext d₁.hom.map_one d₂.hom.map_one
      map_mul' := fun a b => Prod.ext
        (d₁.hom.map_mul ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩)
        (d₂.hom.map_mul ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩) }
  surj := fun ⟨m₁, m₂⟩ => by
    obtain ⟨⟨n₁, hn₁⟩, h₁⟩ := d₁.surj m₁
    obtain ⟨⟨n₂, hn₂⟩, h₂⟩ := d₂.surj m₂
    exact ⟨⟨(n₁, n₂), ⟨hn₁, hn₂⟩⟩, Prod.ext h₁ h₂⟩

/-- Passing to opposite monoids preserves monoid division (`M ≺ N → Mᵐᵒᵖ ≺ Nᵐᵒᵖ`). -/
def MonoidDiv.op {M N : Type*} [Monoid M] [Monoid N] (d : MonoidDiv M N) :
    MonoidDiv Mᵐᵒᵖ Nᵐᵒᵖ where
  sub :=
    { carrier := { x : Nᵐᵒᵖ | x.unop ∈ d.sub }
      one_mem' := d.sub.one_mem
      mul_mem' := fun {a b} ha hb => d.sub.mul_mem hb ha }
  hom :=
    { toFun := fun x => MulOpposite.op (d.hom ⟨x.1.unop, x.2⟩)
      map_one' := by
        have h1 : (⟨MulOpposite.unop (1 : Nᵐᵒᵖ), d.sub.one_mem⟩ : d.sub) = 1 := rfl
        change MulOpposite.op (d.hom ⟨MulOpposite.unop (1 : Nᵐᵒᵖ), d.sub.one_mem⟩) = 1
        rw [h1, d.hom.map_one]; rfl
      map_mul' := fun a b => by
        have h1 : (⟨(a.1 * b.1).unop, d.sub.mul_mem b.2 a.2⟩ : d.sub) =
            ⟨b.1.unop, b.2⟩ * ⟨a.1.unop, a.2⟩ := rfl
        change MulOpposite.op (d.hom ⟨(a.1 * b.1).unop, d.sub.mul_mem b.2 a.2⟩) =
          MulOpposite.op (d.hom ⟨a.1.unop, a.2⟩) * MulOpposite.op (d.hom ⟨b.1.unop, b.2⟩)
        rw [h1, d.hom.map_mul, MulOpposite.op_mul] }
  surj := fun m => by
    obtain ⟨⟨n, hn⟩, hnm⟩ := d.surj m.unop
    exact ⟨⟨MulOpposite.op n, hn⟩, by simp [hnm]⟩

/-- Lifts an `M`-program across `d : MonoidDiv M N` into an equal-length `N`-program. -/
noncomputable def MonoidProgram.liftDiv {M N : Type*} [Monoid M] [Monoid N] {n : Nat}
    (d : MonoidDiv M N) (P : MonoidProgram M n) : MonoidProgram N n :=
  letI := Classical.propDecidable
  let sec : M → d.sub := fun m => Classical.choose (d.surj m)
  { instrs := P.instrs.map (·.map fun m => (sec m).1)
    accept := fun y =>
      if hy : y ∈ d.sub then P.accept (d.hom ⟨y, hy⟩) else false }

private theorem list_prod_lift_div {M N : Type*} [Monoid M] [Monoid N]
    (S : Submonoid N) (hom : S →* M) (lift : M → S) (hlift : ∀ m, hom (lift m) = m)
    (xs : List M) :
    ∃ hmem : (xs.map fun m => (lift m).1).prod ∈ S,
      hom ⟨(xs.map fun m => (lift m).1).prod, hmem⟩ = xs.prod := by
  induction xs with
  | nil =>
      refine ⟨S.one_mem, ?_⟩
      change hom 1 = 1
      exact hom.map_one
  | cons a xs ih =>
      obtain ⟨hmem, hprod⟩ := ih
      refine ⟨S.mul_mem (lift a).2 hmem, ?_⟩
      have hsub : (⟨(lift a).1 * (xs.map fun m => (lift m).1).prod,
          S.mul_mem (lift a).2 hmem⟩ : S) =
          lift a * ⟨(xs.map fun m => (lift m).1).prod, hmem⟩ := rfl
      simp only [List.map_cons, List.prod_cons]
      rw [hsub, hom.map_mul, hlift a, hprod]

/-- Exact semantic preservation for `MonoidProgram.liftDiv`. -/
theorem MonoidProgram.eval_liftDiv {M N : Type*} [Monoid M] [Monoid N] {n : Nat}
    (d : MonoidDiv M N) (P : MonoidProgram M n) (x : Word) :
    (P.liftDiv d).eval x = P.eval x := by
  classical
  have hmap : (P.instrs.map (MonoidInstr.map fun m => (Classical.choose (d.surj m)).1)).map
      (·.eval x) = (P.instrs.map (·.eval x)).map fun m => (Classical.choose (d.surj m)).1 := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro i _
    exact i.eval_map _ x
  obtain ⟨hmem, hhom⟩ := list_prod_lift_div d.sub d.hom
    (fun m => Classical.choose (d.surj m))
    (fun m => Classical.choose_spec (d.surj m))
    (P.instrs.map (·.eval x))
  have hprod : ((P.instrs.map (MonoidInstr.map fun m => (Classical.choose (d.surj m)).1)).map
      (·.eval x)).prod =
      ((P.instrs.map (·.eval x)).map fun m => (Classical.choose (d.surj m)).1).prod :=
    congrArg List.prod hmap
  have hmem' : (P.liftDiv d).evalProd x ∈ d.sub := by
    dsimp only [MonoidProgram.evalProd, MonoidProgram.liftDiv]
    exact hprod ▸ hmem
  change (if hy : (P.liftDiv d).evalProd x ∈ d.sub then P.accept (d.hom ⟨(P.liftDiv d).evalProd x, hy⟩) else false) =
    P.accept (P.evalProd x)
  rw [dite_eq_left_of_eq_true (eq_true hmem')]
  have heq : (⟨(P.liftDiv d).evalProd x, hmem'⟩ : d.sub) =
      ⟨((P.instrs.map (·.eval x)).map fun m => (Classical.choose (d.surj m)).1).prod, hmem⟩ :=
    Subtype.ext hprod
  rw [heq, hhom]; rfl

/-- Polynomial-length `M`-computability transfers upward along monoid division `M ≺ N`. -/
theorem polyMonoidComputes_of_divides {M N : Type*} [Monoid M] [Monoid N] {L : Word → Bool}
    (hd : DividesMonoid M N) (hM : PolyMonoidComputes M L) : PolyMonoidComputes N L := by
  obtain ⟨d⟩ := hd
  rcases hM with ⟨A, k, P, hl, he⟩
  refine ⟨A, k, fun n => (P n).liftDiv d, fun n => ?_, fun n x hx => ?_⟩
  · simpa [MonoidProgram.liftDiv] using hl n
  · rw [MonoidProgram.eval_liftDiv, he n x hx]

/-- Internal subgroup of an arbitrary monoid `M` with local identity `idElem` (possibly `≠ 1`). -/
structure MonoidSubgroup (M : Type*) [Monoid M] where
  /- Carrier set of the subgroup inside `M`. -/
  carrier : Set M
  /- Local identity element (an idempotent of `M`). -/
  idElem : M
  /- Multiplicative closure. -/
  mul_mem : ∀ {a b : M}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /- Containment of `idElem`. -/
  id_mem : idElem ∈ carrier
  /- Left identity law wrt `idElem`. -/
  id_mul : ∀ {a : M}, a ∈ carrier → idElem * a = a
  /- Right identity law wrt `idElem`. -/
  mul_id : ∀ {a : M}, a ∈ carrier → a * idElem = a
  /- Existence of two-sided inverse inside `carrier`. -/
  inv_exists : ∀ {a : M}, a ∈ carrier → ∃ b ∈ carrier, a * b = idElem ∧ b * a = idElem

/-- Elements of an internal `MonoidSubgroup M`. -/
def MonoidSubgroup.Elem {M : Type*} [Monoid M] (S : MonoidSubgroup M) : Type _ :=
  { x : M // x ∈ S.carrier }

/- Group instance on `S.Elem` induced by `M`'s multiplication and `S.idElem`. -/
noncomputable instance {M : Type*} [Monoid M] (S : MonoidSubgroup M) : Group S.Elem where
  mul a b := ⟨a.1 * b.1, S.mul_mem a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨S.idElem, S.id_mem⟩
  one_mul a := Subtype.ext (S.id_mul a.2)
  mul_one a := Subtype.ext (S.mul_id a.2)
  inv a := ⟨Classical.choose (S.inv_exists a.2), (Classical.choose_spec (S.inv_exists a.2)).1⟩
  inv_mul_cancel a := Subtype.ext (Classical.choose_spec (S.inv_exists a.2)).2.2

/- Fintype instance on `S.Elem` when `[Fintype M]`. -/
noncomputable instance {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (S : MonoidSubgroup M) : Fintype S.Elem :=
  letI := Classical.propDecidable
  Subtype.fintype (fun x => x ∈ S.carrier)

/- Any subsemigroup `S : Finset M` of a finite monoid satisfying `S * x = S` and `x * S = S`
for every `x ∈ S` forms a `MonoidSubgroup M` (when nonempty). -/
private noncomputable def monoidSubgroupOfTwoSidedTrans {M : Type*} [Monoid M] [DecidableEq M]
    (S : Finset M) (hne : S.Nonempty) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hright : ∀ x ∈ S, S.image (· * x) = S)
    (hleft : ∀ x ∈ S, S.image (x * ·) = S) : MonoidSubgroup M :=
  let x₀ := hne.choose
  have hx₀ : x₀ ∈ S := hne.choose_spec
  let eL_spec : ∃ e ∈ S, e * x₀ = x₀ := by
    have hmem : x₀ ∈ S.image (· * x₀) := by rw [hright x₀ hx₀]; exact hx₀
    exact Finset.mem_image.mp hmem
  let eL := eL_spec.choose
  have heL_mem : eL ∈ S := eL_spec.choose_spec.1
  have heL_x₀ : eL * x₀ = x₀ := eL_spec.choose_spec.2
  have heL_id_mul : ∀ a ∈ S, eL * a = a := fun a ha => by
    have hmem : a ∈ S.image (x₀ * ·) := by rw [hleft x₀ hx₀]; exact ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [← mul_assoc, heL_x₀]
  let eR_spec : ∃ e ∈ S, x₀ * e = x₀ := by
    have hmem : x₀ ∈ S.image (x₀ * ·) := by rw [hleft x₀ hx₀]; exact hx₀
    exact Finset.mem_image.mp hmem
  let eR := eR_spec.choose
  have heR_mem : eR ∈ S := eR_spec.choose_spec.1
  have heR_x₀ : x₀ * eR = x₀ := eR_spec.choose_spec.2
  have heR_mul_id : ∀ a ∈ S, a * eR = a := fun a ha => by
    have hmem : a ∈ S.image (· * x₀) := by rw [hright x₀ hx₀]; exact ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [mul_assoc, heR_x₀]
  have he_eq : eL = eR := by
    calc eL = eL * eR := (heR_mul_id eL heL_mem).symm
      _ = eR := heL_id_mul eR heR_mem
  { carrier := (S : Set M)
    idElem := eL
    mul_mem := fun ha hb => hmul _ ha _ hb
    id_mem := heL_mem
    id_mul := fun ha => heL_id_mul _ ha
    mul_id := fun ha => by rw [he_eq]; exact heR_mul_id _ ha
    inv_exists := fun {a} ha => by
      have hr : eL ∈ S.image (a * ·) := by rw [hleft a ha]; exact heL_mem
      have hl : eL ∈ S.image (· * a) := by rw [hright a ha]; exact heL_mem
      obtain ⟨r, hr_mem, har⟩ := Finset.mem_image.mp hr
      obtain ⟨l, hl_mem, hla⟩ := Finset.mem_image.mp hl
      have hlr : l = r := by
        calc l = l * eL := by rw [he_eq]; exact (heR_mul_id l hl_mem).symm
          _ = l * (a * r) := by rw [har]
          _ = (l * a) * r := (mul_assoc _ _ _).symm
          _ = eL * r := by rw [hla]
          _ = r := heL_id_mul r hr_mem
      refine ⟨r, hr_mem, har, ?_⟩
      rw [← hlr]; exact hla }

/-- **Subgroup Lifting Lemma (`exists_subgroup_surj_of_divides_group`):**
If a finite group `G` divides a finite monoid `M` (`MonoidDiv G M`), then `M` possesses an internal
`MonoidSubgroup M` `S` together with a surjective group homomorphism `S.Elem →* G`. -/
theorem exists_subgroup_surj_of_divides_group {G M : Type*} [Group G] [Fintype G]
    [Monoid M] [Fintype M] [DecidableEq M] (d : MonoidDiv G M) :
    ∃ (S : MonoidSubgroup M) (φ : S.Elem →* G), Function.Surjective φ := by
  classical
  let P : Finset M → Prop := fun S =>
    (∀ x ∈ S, x ∈ d.sub) ∧
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
    (∀ g : G, ∃ x ∈ S, ∃ hx : x ∈ d.sub, d.hom ⟨x, hx⟩ = g)
  let U : Finset M := Finset.univ.filter (· ∈ d.sub)
  have hU : P U := by
    refine ⟨fun x hx => (Finset.mem_filter.mp hx).2,
      fun a ha b hb => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, d.sub.mul_mem (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩,
      fun g => ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := d.surj g
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hx, rfl⟩
  let cands := Finset.univ.filter P
  have hc_ne : cands.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image cands Finset.card hc_ne
  have hS : P S := (Finset.mem_filter.mp hS_mem).2
  obtain ⟨hS_sub, hS_mul, hS_surj⟩ := hS
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, _⟩ := hS_surj 1; exact ⟨x, hx⟩
  have hright : ∀ x ∈ S, S.image (· * x) = S := fun x hx => by
    let S' := S.image (· * x)
    have hS'_sub : S' ⊆ S := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact hS_mul a ha x hx
    have hS'_P : P S' := by
      refine ⟨fun y hy => hS_sub y (hS'_sub hy), fun a ha b hb => ?_, fun g => ?_⟩
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨a' * x * b', hS_mul _ (hS_mul _ ha' _ hx) _ hb',
          by simp [mul_assoc]⟩
      · obtain ⟨y, hyS, hy_sub, hy_hom⟩ := hS_surj (g * (d.hom ⟨x, hS_sub x hx⟩)⁻¹)
        refine ⟨y * x, Finset.mem_image.mpr ⟨y, hyS, rfl⟩,
          d.sub.mul_mem hy_sub (hS_sub x hx), ?_⟩
        have hm : (⟨y * x, d.sub.mul_mem hy_sub (hS_sub x hx)⟩ : d.sub) =
            ⟨y, hy_sub⟩ * ⟨x, hS_sub x hx⟩ := rfl
        rw [hm, d.hom.map_mul, hy_hom, inv_mul_cancel_right]
    have hcard_le : S.card ≤ S'.card := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_P⟩)
    exact Finset.eq_of_subset_of_card_le hS'_sub hcard_le
  have hleft : ∀ x ∈ S, S.image (x * ·) = S := fun x hx => by
    let S' := S.image (x * ·)
    have hS'_sub : S' ⊆ S := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact hS_mul x hx a ha
    have hS'_P : P S' := by
      refine ⟨fun y hy => hS_sub y (hS'_sub hy), fun a ha b hb => ?_, fun g => ?_⟩
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨a' * x * b', hS_mul _ (hS_mul _ ha' _ hx) _ hb',
          by simp [mul_assoc]⟩
      · obtain ⟨y, hyS, hy_sub, hy_hom⟩ := hS_surj ((d.hom ⟨x, hS_sub x hx⟩)⁻¹ * g)
        refine ⟨x * y, Finset.mem_image.mpr ⟨y, hyS, rfl⟩,
          d.sub.mul_mem (hS_sub x hx) hy_sub, ?_⟩
        have hm : (⟨x * y, d.sub.mul_mem (hS_sub x hx) hy_sub⟩ : d.sub) =
            ⟨x, hS_sub x hx⟩ * ⟨y, hy_sub⟩ := rfl
        rw [hm, d.hom.map_mul, hy_hom, mul_inv_cancel_left]
    have hcard_le : S.card ≤ S'.card := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_P⟩)
    exact Finset.eq_of_subset_of_card_le hS'_sub hcard_le
  let Sg := monoidSubgroupOfTwoSidedTrans S hS_ne hS_mul hright hleft
  have hSg_sub : ∀ x ∈ Sg.carrier, x ∈ d.sub := fun x hx => hS_sub x hx
  have he_hom : d.hom ⟨Sg.idElem, hSg_sub Sg.idElem Sg.id_mem⟩ = 1 := by
    have hid : Sg.idElem * Sg.idElem = Sg.idElem := Sg.id_mul Sg.id_mem
    have h1 : (⟨Sg.idElem * Sg.idElem, d.sub.mul_mem (hSg_sub _ Sg.id_mem)
        (hSg_sub _ Sg.id_mem)⟩ : d.sub) =
        ⟨Sg.idElem, hSg_sub _ Sg.id_mem⟩ * ⟨Sg.idElem, hSg_sub _ Sg.id_mem⟩ := rfl
    have hmul_hom := d.hom.map_mul ⟨Sg.idElem, hSg_sub _ Sg.id_mem⟩
      ⟨Sg.idElem, hSg_sub _ Sg.id_mem⟩
    rw [← h1] at hmul_hom
    have hsimp : (⟨Sg.idElem * Sg.idElem, d.sub.mul_mem (hSg_sub _ Sg.id_mem)
        (hSg_sub _ Sg.id_mem)⟩ : d.sub) = ⟨Sg.idElem, hSg_sub _ Sg.id_mem⟩ :=
      Subtype.ext hid
    rw [hsimp] at hmul_hom
    exact mul_left_cancel (by rw [← hmul_hom, mul_one])
  refine ⟨Sg,
    { toFun := fun a => d.hom ⟨a.1, hSg_sub a.1 a.2⟩
      map_one' := he_hom
      map_mul' := fun a b => by
        have h1 : (⟨a.1 * b.1, hSg_sub _ (Sg.mul_mem a.2 b.2)⟩ : d.sub) =
            ⟨a.1, hSg_sub _ a.2⟩ * ⟨b.1, hSg_sub _ b.2⟩ := rfl
        change d.hom ⟨a.1 * b.1, hSg_sub _ (Sg.mul_mem a.2 b.2)⟩ =
          d.hom ⟨a.1, hSg_sub _ a.2⟩ * d.hom ⟨b.1, hSg_sub _ b.2⟩
        rw [h1, d.hom.map_mul] },
    fun g => ?_⟩
  obtain ⟨x, hxS, hx_sub, hxg⟩ := hS_surj g
  exact ⟨⟨x, hxS⟩, by simpa using hxg⟩

/-! ## Section 3: Wreath Products & BT88 Layering Lemma (`WordProblemComputable`) -/

/-- Wreath product `WreathProd Top Base` (`Top` drives prefix states for `Base`):
multiplication is `(t₁, f₁) * (t₂, f₂) = (t₁ * t₂, fun q => f₁ q * f₂ (q * t₁))`. -/
@[ext]
structure WreathProd (Top Base : Type*) where
  /- Outer/top monoid coordinate. -/
  top : Top
  /- Function from outer states `Top` to base updates `Base`. -/
  base : Top → Base

/-- Monoid instance on `WreathProd Top Base`. -/
instance {Top Base : Type*} [Monoid Top] [Monoid Base] : Monoid (WreathProd Top Base) where
  one := ⟨1, fun _ => 1⟩
  mul a b := ⟨a.top * b.top, fun q => a.base q * b.base (q * a.top)⟩
  one_mul a := WreathProd.ext (one_mul a.top)
    (funext fun q => by change 1 * a.base (q * 1) = a.base q; rw [mul_one, one_mul])
  mul_one a := WreathProd.ext (mul_one a.top)
    (funext fun q => by change a.base q * 1 = a.base q; rw [mul_one])
  mul_assoc a b c := WreathProd.ext (mul_assoc a.top b.top c.top)
    (funext fun q => by
      change (a.base q * b.base (q * a.top)) * c.base (q * (a.top * b.top)) =
        a.base q * (b.base (q * a.top) * c.base ((q * a.top) * b.top))
      rw [mul_assoc, mul_assoc])

/-- Fintype instance on `WreathProd Top Base`. -/
instance {Top Base : Type*} [Fintype Top] [DecidableEq Top] [Fintype Base] :
    Fintype (WreathProd Top Base) :=
  Fintype.ofEquiv (Top × (Top → Base))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun w => (w.top, w.base)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- DecidableEq instance on `WreathProd Top Base`. -/
instance {Top Base : Type*} [Fintype Top] [DecidableEq Top] [DecidableEq Base] :
    DecidableEq (WreathProd Top Base) := fun a b =>
  if h : a.top = b.top ∧ ∀ q : Top, a.base q = b.base q then
    isTrue (WreathProd.ext h.1 (funext h.2))
  else
    isFalse fun heq => h ⟨congrArg WreathProd.top heq, fun q => congrFun (congrArg WreathProd.base heq) q⟩

/-- Left projection `Top ≺ WreathProd Top Base` via constant-identity base functions. -/
def divides_wreath_left (Top Base : Type*) [Monoid Top] [Monoid Base] :
    MonoidDiv Top (WreathProd Top Base) :=
  MonoidDiv.ofSurjectiveHom
    { toFun := WreathProd.top
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    fun t => ⟨⟨t, fun _ => 1⟩, rfl⟩

/-- Right embedding `Base ≺ WreathProd Top Base` via constant functions with trivial top. -/
noncomputable def divides_wreath_right (Top Base : Type*) [Monoid Top] [Monoid Base] :
    MonoidDiv Base (WreathProd Top Base) :=
  MonoidDiv.ofInjectiveHom
    { toFun := fun b => ⟨1, fun _ => b⟩
      map_one' := rfl
      map_mul' := fun _ _ => WreathProd.ext (one_mul 1).symm (funext fun _ => rfl) }
    fun _ _ hab => congrFun (congrArg WreathProd.base hab) 1

/-- Direct product embeds injectively into wreath product: `Top × Base ≺ WreathProd Top Base`. -/
noncomputable def divides_prod_wreath (Top Base : Type*) [Monoid Top] [Monoid Base] :
    MonoidDiv (Top × Base) (WreathProd Top Base) :=
  MonoidDiv.ofInjectiveHom
    { toFun := fun p => ⟨p.1, fun _ => p.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => WreathProd.ext rfl (funext fun _ => rfl) }
    fun _ _ hab => Prod.ext (congrArg WreathProd.top hab) (congrFun (congrArg WreathProd.base hab) 1)

/-- Monotonicity of wreath products under monoid division (`Top₁ ≺ Top₂ → Base₁ ≺ Base₂ →
WreathProd Top₁ Base₁ ≺ WreathProd Top₂ Base₂`). -/
noncomputable def MonoidDiv.wreath {Top₁ Top₂ Base₁ Base₂ : Type*}
    [Monoid Top₁] [Monoid Top₂] [Monoid Base₁] [Monoid Base₂]
    (dT : MonoidDiv Top₁ Top₂) (dB : MonoidDiv Base₁ Base₂) :
    MonoidDiv (WreathProd Top₁ Base₁) (WreathProd Top₂ Base₂) :=
  let secT : Top₁ → dT.sub := fun t => Classical.choose (dT.surj t)
  { sub :=
      { carrier := { w : WreathProd Top₂ Base₂ |
          w.top ∈ dT.sub ∧
          (∀ q ∈ dT.sub, w.base q ∈ dB.sub) ∧
          (∀ q₁ : dT.sub, ∀ q₂ : dT.sub, dT.hom q₁ = dT.hom q₂ → w.base q₁.1 = w.base q₂.1) }
        one_mem' := ⟨dT.sub.one_mem, fun _ _ => dB.sub.one_mem, fun _ _ _ => rfl⟩
        mul_mem' := fun {a b} ⟨haT, haB, haCong⟩ ⟨hbT, hbB, hbCong⟩ =>
          ⟨dT.sub.mul_mem haT hbT,
           fun q hq => dB.sub.mul_mem (haB q hq) (hbB (q * a.top) (dT.sub.mul_mem hq haT)),
           fun q₁ q₂ hq => by
             have hc1 := haCong q₁ q₂ hq
             have hmul : (⟨q₁.1 * a.top, dT.sub.mul_mem q₁.2 haT⟩ : dT.sub) =
                 q₁ * ⟨a.top, haT⟩ := rfl
             have hmul' : (⟨q₂.1 * a.top, dT.sub.mul_mem q₂.2 haT⟩ : dT.sub) =
                 q₂ * ⟨a.top, haT⟩ := rfl
             have hq_mul : dT.hom (q₁ * ⟨a.top, haT⟩) = dT.hom (q₂ * ⟨a.top, haT⟩) := by
               simp only [dT.hom.map_mul, hq]
             have hc2 := hbCong ⟨q₁.1 * a.top, dT.sub.mul_mem q₁.2 haT⟩
               ⟨q₂.1 * a.top, dT.sub.mul_mem q₂.2 haT⟩ hq_mul
             change a.base q₁.1 * b.base (q₁.1 * a.top) = a.base q₂.1 * b.base (q₂.1 * a.top)
             rw [hc1, hc2]⟩ }
    hom :=
      { toFun := fun w =>
          ⟨dT.hom ⟨w.1.top, w.2.1⟩,
           fun u => dB.hom ⟨w.1.base (secT u).1, w.2.2.1 _ (secT u).2⟩⟩
        map_one' := by
          ext u
          · change dT.hom 1 = 1; exact dT.hom.map_one
          · change dB.hom 1 = 1; exact dB.hom.map_one
        map_mul' := fun a b => by
          ext u
          · change dT.hom (⟨a.1.top, a.2.1⟩ * ⟨b.1.top, b.2.1⟩) =
              dT.hom ⟨a.1.top, a.2.1⟩ * dT.hom ⟨b.1.top, b.2.1⟩
            exact dT.hom.map_mul _ _
          · dsimp only [HMul.hMul, Mul.mul]
            have hu_eq : dT.hom (secT (u * dT.hom ⟨a.1.top, a.2.1⟩)) =
                dT.hom (secT u * ⟨a.1.top, a.2.1⟩) := by
              rw [dT.hom.map_mul, Classical.choose_spec (dT.surj _),
                Classical.choose_spec (dT.surj u)]
            have hbase_eq : b.1.base (secT (u * dT.hom ⟨a.1.top, a.2.1⟩)).1 =
                b.1.base ((secT u).1 * a.1.top) :=
              b.2.2.2 (secT _) (secT u * ⟨a.1.top, a.2.1⟩) hu_eq
            have hmem1 : a.1.base (secT u).1 ∈ dB.sub := a.2.2.1 _ (secT u).2
            have hmem2 : b.1.base ((secT u).1 * a.1.top) ∈ dB.sub :=
              b.2.2.1 _ (dT.sub.mul_mem (secT u).2 a.2.1)
            have hsub_eq : (⟨(a.1 * b.1).base (secT u).1,
                dB.sub.mul_mem hmem1 hmem2⟩ : dB.sub) =
                ⟨a.1.base (secT u).1, hmem1⟩ * ⟨b.1.base ((secT u).1 * a.1.top), hmem2⟩ := rfl
            have hb_sub : (⟨b.1.base (secT (u * dT.hom ⟨a.1.top, a.2.1⟩)).1,
                b.2.2.1 _ (secT _).2⟩ : dB.sub) =
                ⟨b.1.base ((secT u).1 * a.1.top), hmem2⟩ := Subtype.ext hbase_eq
            change dB.hom ⟨a.1.base (secT u).1 * b.1.base ((secT u).1 * a.1.top),
                dB.sub.mul_mem hmem1 hmem2⟩ =
              dB.hom ⟨a.1.base (secT u).1, hmem1⟩ *
                dB.hom ⟨b.1.base (secT (u * dT.hom ⟨a.1.top, a.2.1⟩)).1, b.2.2.1 _ (secT _).2⟩
            have hmul_sub : (⟨a.1.base (secT u).1 * b.1.base ((secT u).1 * a.1.top),
                dB.sub.mul_mem hmem1 hmem2⟩ : dB.sub) =
                ⟨a.1.base (secT u).1, hmem1⟩ * ⟨b.1.base ((secT u).1 * a.1.top), hmem2⟩ := rfl
            rw [hmul_sub, hb_sub, dB.hom.map_mul] }
    surj := fun w => by
      classical
      let secB : Base₁ → dB.sub := fun b => Classical.choose (dB.surj b)
      let topPre := secT w.top
      let fn : Top₂ → Base₂ := fun q =>
        if hq : q ∈ dT.sub then (secB (w.base (dT.hom ⟨q, hq⟩))).1 else 1
      refine ⟨⟨⟨topPre.1, fn⟩,
          topPre.2,
          fun q hq => by dsimp only [fn]; simp only [hq, ↓reduceDIte]; exact (secB _).2,
          fun q₁ q₂ hq => by dsimp only [fn]; simp only [q₁.2, q₂.2, ↓reduceDIte, hq]⟩, ?_⟩
      ext u
      · exact Classical.choose_spec (dT.surj w.top)
      · have hq : (secT u).1 ∈ dT.sub := (secT u).2
        have hu : dT.hom ⟨(secT u).1, hq⟩ = u := Classical.choose_spec (dT.surj u)
        have hsub : ∀ hp, (⟨fn (secT u).1, hp⟩ : dB.sub) = secB (w.base u) := fun _ =>
          Subtype.ext (by dsimp only [fn]; simp only [hq, ↓reduceDIte, hu])
        change dB.hom ⟨fn (secT u).1, _⟩ = w.base u
        rw [hsub _]
        exact Classical.choose_spec (dB.surj (w.base u)) }

/-! ### Fixed-Width Codec & Word Problem for Finite Monoids -/

/-- Encodes natural number `k` as `len` LSB-first Boolean bits. -/
def natToLSB : Nat → Nat → Word
  | _, 0 => []
  | k, len + 1 => decide (k % 2 = 1) :: natToLSB (k / 2) len

/-- Exact length of `natToLSB`. -/
@[simp]
theorem natToLSB_length (k : Nat) : ∀ len, (natToLSB k len).length = len
  | 0 => rfl
  | len + 1 => by simp [natToLSB, natToLSB_length (k / 2) len]

/-- Decodes an LSB-first bit list back to a natural number. -/
def lsbToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbToNat bs

/-- Round-trip of `lsbToNat (natToLSB k len) = k` whenever `k < 2 ^ len`. -/
theorem lsbToNat_natToLSB : ∀ (len k : Nat), k < 2 ^ len → lsbToNat (natToLSB k len) = k
  | 0, k, hk => by simp at hk; simp [natToLSB, lsbToNat, hk]
  | len + 1, k, hk => by
      have hk2 : k / 2 < 2 ^ len := by
        rw [Nat.pow_succ'] at hk; omega
      rw [natToLSB, lsbToNat, lsbToNat_natToLSB len (k / 2) hk2]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have hd : decide (k % 2 = 1) = false := by rw [h0]; decide
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hd : decide (k % 2 = 1) = true := by rw [h1]; decide
        rw [hd]; simp only [↓reduceIte]; omega

/-- Inverse round-trip `natToLSB (lsbToNat bs) bs.length = bs`. -/
theorem natToLSB_lsbToNat : ∀ (bs : Word), natToLSB (lsbToNat bs) bs.length = bs
  | [] => rfl
  | b :: bs => by
      dsimp only [lsbToNat, List.length_cons, natToLSB]
      cases b with
      | false =>
          have hdiv : ((if false = true then 1 else 0) + 2 * lsbToNat bs) / 2 = lsbToNat bs := by
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          have hmod : decide (((if false = true then 1 else 0) + 2 * lsbToNat bs) % 2 = 1) = false := by
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]; rfl
          rw [hmod, hdiv, natToLSB_lsbToNat bs]
      | true =>
          have hdiv : ((if true = true then 1 else 0) + 2 * lsbToNat bs) / 2 = lsbToNat bs := by
            simp only [↓reduceIte]; omega
          have hmod : decide (((if true = true then 1 else 0) + 2 * lsbToNat bs) % 2 = 1) = true := by
            simp only [↓reduceIte]
            have h1 : (1 + 2 * lsbToNat bs) % 2 = 1 := by omega
            rw [h1]; rfl
          rw [hmod, hdiv, natToLSB_lsbToNat bs]

/-- Every decoded `Word` of length `len` maps into `< 2 ^ len`. -/
theorem lsbToNat_lt_two_pow : ∀ (bs : Word), lsbToNat bs < 2 ^ bs.length
  | [] => by simp [lsbToNat]
  | b :: bs => by
      have ih := lsbToNat_lt_two_pow bs
      dsimp only [lsbToNat, List.length_cons]
      rw [Nat.pow_succ']
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Fixed bit width `max 1 ⌈log₂ |M|⌉` for encoding elements of finite monoid `M`. -/
def encWidth (M : Type*) [Fintype M] : Nat :=
  max 1 (Nat.clog 2 (Fintype.card M))

/-- `encWidth M ≥ 1` and `|M| ≤ 2 ^ encWidth M`. -/
theorem encWidth_pos (M : Type*) [Fintype M] : 1 ≤ encWidth M :=
  le_max_left _ _

/-- `Fintype.card M ≤ 2 ^ encWidth M`. -/
theorem card_le_two_pow_encWidth (M : Type*) [Fintype M] :
    Fintype.card M ≤ 2 ^ encWidth M := by
  calc Fintype.card M ≤ 2 ^ Nat.clog 2 (Fintype.card M) := Nat.le_pow_clog (by omega) _
    _ ≤ 2 ^ encWidth M := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- Noncomputable canonical binary encoding `encElem M m` of width `encWidth M`. -/
noncomputable def encElem (M : Type*) [Fintype M] (m : M) : Word :=
  natToLSB ((Fintype.equivFin M m).val) (encWidth M)

/-- Length of `encElem M m` is `encWidth M`. -/
@[simp]
theorem encElem_length (M : Type*) [Fintype M] (m : M) :
    (encElem M m).length = encWidth M :=
  natToLSB_length _ _

private theorem flatten_encElem_length (M : Type*) [Fintype M] (xs : List M) :
    (xs.map (encElem M)).flatten.length = xs.length * encWidth M := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        encElem_length, ih, List.length_cons, Nat.succ_mul]
      omega

/-- Noncomputable decoder mapping a bit string (truncated to `encWidth M`) to `M`, defaulting
out-of-range bit patterns to `1`. -/
noncomputable def decElem (M : Type*) [Monoid M] [Fintype M] (bs : Word) : M :=
  let v := lsbToNat (bs.take (encWidth M))
  if h : v < Fintype.card M then (Fintype.equivFin M).symm ⟨v, h⟩ else 1

/-- Round-trip `decElem M (encElem M m) = m`. -/
@[simp]
theorem decElem_encElem (M : Type*) [Monoid M] [Fintype M] (m : M) :
    decElem M (encElem M m) = m := by
  dsimp only [decElem, encElem]
  rw [List.take_of_length_le (Nat.le_of_eq (natToLSB_length _ _))]
  have hlt : (Fintype.equivFin M m).val < 2 ^ encWidth M :=
    lt_of_lt_of_le (Fintype.equivFin M m).isLt (card_le_two_pow_encWidth M)
  rw [lsbToNat_natToLSB _ _ hlt]
  simp only [(Fintype.equivFin M m).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Characterization of `decElem M bs = e` for non-identity `e ≠ 1`. -/
theorem decElem_eq_iff_of_ne_one {M : Type*} [Monoid M] [Fintype M]
    {bs : Word} (hbs : bs.length = encWidth M) {e : M} (he : e ≠ 1) :
    decElem M bs = e ↔ bs = encElem M e := by
  constructor
  · intro h
    dsimp only [decElem] at h
    rw [List.take_of_length_le (Nat.le_of_eq hbs)] at h
    split_ifs at h with hlt
    · subst h
      dsimp only [encElem]
      rw [Equiv.apply_symm_apply]
      have hback := natToLSB_lsbToNat bs
      rw [hbs] at hback
      exact hback.symm
    · exact absurd h.symm he
  · rintro rfl; exact decElem_encElem M e

/-- Extracts block `s` of length `len` from input word `w`. -/
def sliceBlock (w : Word) (s len : Nat) : Word :=
  (List.range len).map fun j => lookup w (s * len + j)

/-- Exact length of `sliceBlock`. -/
@[simp]
theorem sliceBlock_length (w : Word) (s len : Nat) : (sliceBlock w s len).length = len := by
  simp [sliceBlock]

/-- Decodes `⌊w.length / encWidth M⌋` consecutive blocks of `w` as a list of elements in `M`. -/
noncomputable def decodeBlocks (M : Type*) [Monoid M] [Fintype M] (w : Word) : List M :=
  (List.range (w.length / encWidth M)).map fun s =>
    decElem M (sliceBlock w s (encWidth M))

/-- Target-specific word problem of finite monoid `M`: accepts `w` iff the product of decoded
blocks equals `target`. -/
noncomputable def wordProblemAt (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (target : M) (w : Word) : Bool :=
  decide ((decodeBlocks M w).prod = target)

private theorem flatten_encElem_getElem? (M : Type*) [Fintype M] (xs : List M)
    (t j0 : Nat) (ht : t < xs.length) (hj0 : j0 < encWidth M) :
    (xs.map (encElem M)).flatten[t * encWidth M + j0]? =
      let row := encElem M (xs[t]'ht)
      row[j0]? := by
  let b := encWidth M
  induction xs generalizing t with
  | nil => simp at ht
  | cons y ys ih =>
      cases t with
      | zero =>
          rw [Nat.zero_mul, Nat.zero_add]
          simp only [List.map_cons, List.flatten_cons, List.getElem_cons_zero]
          exact List.getElem?_append_left (by rw [encElem_length M]; exact hj0)
      | succ t' =>
          simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ]
          have hge : (encElem M y).length ≤ (t' + 1) * b + j0 := by
            rw [encElem_length M]
            have h1 := Nat.mul_le_mul_right b (show 1 ≤ t' + 1 by omega)
            omega
          rw [List.getElem?_append_right hge, encElem_length M]
          have hsub : (t' + 1) * b + j0 - b = t' * b + j0 := by
            rw [Nat.succ_mul]; omega
          rw [hsub]
          exact ih t' (Nat.lt_of_succ_lt_succ ht)

/-- Decodes concatenated fixed-width encodings `(ms.map (encElem M)).flatten` identically to `ms`. -/
theorem decodeBlocks_flatten_encElem (M : Type*) [Monoid M] [Fintype M] (ms : List M) :
    decodeBlocks M (ms.map (encElem M)).flatten = ms := by
  let b := encWidth M
  have hb_pos : 0 < b := encWidth_pos M
  have hlen : (ms.map (encElem M)).flatten.length = ms.length * b := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append,
          encElem_length, ih, List.length_cons, Nat.succ_mul]
        omega
  dsimp only [decodeBlocks]
  rw [hlen, Nat.mul_div_cancel _ hb_pos]
  apply List.ext_getElem?
  intro s
  by_cases hs : s < ms.length
  · rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, List.getElem?_eq_getElem hs]
    congr 1
    have hsl : sliceBlock (ms.map (encElem M)).flatten s b = encElem M (ms[s]'hs) := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < b
      · dsimp only [sliceBlock]
        rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
          List.getElem?_eq_getElem (by rw [encElem_length]; exact hj)]
        congr 1
        dsimp only [lookup]
        rw [flatten_encElem_getElem? M ms s j hs hj,
          List.getElem?_eq_getElem (by rw [encElem_length]; exact hj), Option.getD_some]
      · rw [List.getElem?_eq_none (by simp only [sliceBlock_length]; exact Nat.not_lt.mp hj),
          List.getElem?_eq_none (by rw [encElem_length]; exact Nat.not_lt.mp hj)]
    rw [hsl, decElem_encElem]
  · rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.not_lt.mp hs),
      List.getElem?_eq_none (Nat.not_lt.mp hs)]

/-! ### Pure `AC⁰` & `ACC⁰[m]` Layering via Parallel Circuit Wiring -/

/-- Purity predicate on `ACC0GateOp`: `true` iff the gate is not a modular counting gate. -/
def acc0GateIsPure : ACC0GateOp → Bool
  | .modGate _ => false
  | _ => true

/-- Purity predicate on `ACC0Circuit m`: all gates are pure `{const, input, neg, and, or}` gates. -/
def acc0CircuitIsPure {m : Nat} (C : ACC0Circuit m) : Prop :=
  ∀ g ∈ C.gates, acc0GateIsPure g = true

/-- Purity predicate on `ACC0MultiCircuit m`. -/
def acc0MultiIsPure {m : Nat} (C : ACC0MultiCircuit m) : Prop :=
  ∀ g ∈ C.gates, acc0GateIsPure g = true

/-- Converts a single-output `ACC0Circuit m` to an `ACC0MultiCircuit m`. -/
def acc0CircuitToMulti {m : Nat} (C : ACC0Circuit m) : ACC0MultiCircuit m :=
  ⟨C.varCount, C.gates, [C.output]⟩

/-- Unified `ACC⁰[m]` / pure `AC⁰` complexity predicate: `L` is computed by a constant-depth
polynomial-size `ACC0Circuit m` family whose gates are pure when `pure = true`. -/
def InACC0Cond (m : Nat) (pure : Bool) (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → ACC0Circuit m),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (pure = true → ∀ n, acc0CircuitIsPure (C n)) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Every `InACC0Cond m pure L` language lies in `InACC0 m L`. -/
theorem inACC0Cond_to_inACC0 {m : Nat} {pure : Bool} {L : Word → Bool}
    (h : InACC0Cond m pure L) : InACC0 m L := by
  rcases h with ⟨d, A, k, C, hwf, hvc, hdep, hsz, _, hev⟩
  exact ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩

/-- Target-wise word-problem computability for finite monoid `M` inside `InACC0Cond m pure`. -/
def WordProblemComputable (m : Nat) (pure : Bool) (M : Type*)
    [Monoid M] [Fintype M] [DecidableEq M] : Prop :=
  ∀ target : M, InACC0Cond m pure (wordProblemAt M target)

private theorem acc0AdaptGate_isPure (src : WireSrc) :
    acc0GateIsPure (PNP.AllenderKouckyTC0Amplification.acc0AdaptGate src) = true := by
  cases src <;> rfl

private theorem shiftACC0Gate_isPure (off base r : Nat) (inp : Nat → WireSrc)
    (g : ACC0GateOp) (hg : acc0GateIsPure g = true) :
    acc0GateIsPure (PNP.AllenderKouckyTC0Amplification.shiftACC0Gate off base r inp g) = true := by
  cases g with
  | const _ | neg _ | andGate _ | orGate _ => rfl
  | input idx =>
      dsimp only [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate]
      split_ifs
      · cases inp idx <;> rfl
      · rfl
  | modGate _ => simp [acc0GateIsPure] at hg

private theorem appendACC0Subcircuit_isPure {m : Nat} (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit m) (inp : Nat → WireSrc)
    (hpre : ∀ g ∈ pre, acc0GateIsPure g = true) (hC : acc0MultiIsPure C) :
    ∀ g ∈ (appendACC0Subcircuit pre C inp).1, acc0GateIsPure g = true := by
  intro g hg
  dsimp only [appendACC0Subcircuit] at hg
  rcases List.mem_append.mp hg with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact hpre g h1a
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b
      exact acc0AdaptGate_isPure _
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2
    exact shiftACC0Gate_isPure _ _ _ _ g0 (hC g0 hg0)

/-- Step helper for `appendParallelListACC0`. -/
def appendParallelStep {m : Nat} (st : List ACC0GateOp × List Nat)
    (t : ACC0MultiCircuit m × (Nat → WireSrc)) : List ACC0GateOp × List Nat :=
  let res := appendACC0Subcircuit st.1 t.1 t.2
  (res.1, st.2 ++ [res.2.headD 0])

/-- Appends a list of independent `(C, inp)` subcircuits in parallel onto `pre`, preserving all
existing wires `< pre.length` and gate depth slack `≤ D_prev + D_max`. -/
def appendParallelListACC0 {m : Nat} (pre : List ACC0GateOp)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) : List ACC0GateOp × List Nat :=
  tasks.foldl appendParallelStep (pre, [])

/-- Purity preservation under `appendParallelListACC0`. -/
theorem appendParallelListACC0_isPure {m : Nat} (pre : List ACC0GateOp)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)))
    (hpre : ∀ g ∈ pre, acc0GateIsPure g = true)
    (htasks : ∀ t ∈ tasks, acc0MultiIsPure t.1) :
    ∀ g ∈ (appendParallelListACC0 pre tasks).1, acc0GateIsPure g = true := by
  dsimp only [appendParallelListACC0]
  suffices hgen : ∀ (ts : List (ACC0MultiCircuit m × (Nat → WireSrc)))
      (st : List ACC0GateOp × List Nat),
      (∀ g ∈ st.1, acc0GateIsPure g = true) →
      (∀ t ∈ ts, acc0MultiIsPure t.1) →
      ∀ g ∈ (ts.foldl appendParallelStep st).1, acc0GateIsPure g = true from
    hgen tasks (pre, []) hpre htasks
  intro ts; induction ts with
  | nil => intro _ h _ g hg; exact h g hg
  | cons t ts ih =>
      intro st hst hts g hg
      rw [List.foldl_cons] at hg
      dsimp only [appendParallelStep] at hg
      exact ih ((appendACC0Subcircuit st.1 t.1 t.2).1,
          st.2 ++ [(appendACC0Subcircuit st.1 t.1 t.2).2.headD 0])
        (appendACC0Subcircuit_isPure st.1 t.1 t.2 hst (hts t (by simp)))
        (fun u hu => hts u (by simp [hu])) g hg

private theorem appendParallelListACC0_spec_aux {m : Nat} (totalVars D_prev D_max : Nat)
    (baseLen : Nat) (pre : List ACC0GateOp) (out : List Nat)
    (hbase : baseLen ≤ pre.length)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hout_lt : ∀ o ∈ out, o < pre.length)
    (hd_base : ∀ w < baseLen, (acc0Depths pre).getD w 0 ≤ D_prev)
    (hd_all : ∀ d ∈ acc0Depths pre, d ≤ D_prev + D_max)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)))
    (htasks : ∀ t ∈ tasks,
      t.1.WellFormed ∧ t.1.outputs.length = 1 ∧ t.1.depth ≤ D_max ∧
      (∀ j < t.1.varCount, (t.2 j).valid totalVars baseLen)) :
    let res := tasks.foldl appendParallelStep (pre, out)
    pre.length ≤ res.1.length ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + (tasks.map fun t => t.1.varCount + t.1.gates.length).sum ∧
    res.2.length = out.length + tasks.length ∧
    (∀ w < baseLen, (acc0Depths res.1).getD w 0 ≤ D_prev) ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_prev + D_max) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        out.map (lookup preVals) ++
          tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0) := by
  induction tasks generalizing pre out with
  | nil =>
      refine ⟨le_rfl, hout_lt, hpre_wf, by simp, by simp, hd_base, hd_all,
        fun _ => ⟨fun _ _ => rfl, by simp⟩⟩
  | cons t ts ih =>
      have ht := htasks t (by simp)
      obtain ⟨ht_wf, ht_out, ht_dep, ht_inp⟩ := ht
      have hts : ∀ u ∈ ts,
          u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ D_max ∧
          (∀ j < u.1.varCount, (u.2 j).valid totalVars baseLen) :=
        fun u hu => htasks u (by simp [hu])
      have hinp_pre : ∀ j < t.1.varCount, (t.2 j).valid totalVars pre.length := fun j hj => by
        have hv := ht_inp j hj; cases hsrc : t.2 j <;> rw [hsrc] at hv
        · trivial
        · exact hv
        · dsimp only [WireSrc.valid] at hv ⊢; omega
      have hinp_base : ∀ j < t.1.varCount,
          match t.2 j with | .wire w => w < baseLen | _ => True := fun j hj => by
        have hv := ht_inp j hj; cases hsrc : t.2 j <;> rw [hsrc] at hv <;> [trivial; trivial; exact hv]
      have hinp_wire : ∀ j < t.1.varCount,
          match t.2 j with | .wire w => w < pre.length | _ => True := fun j hj => by
        have hb := hinp_base j hj; cases hsrc : t.2 j <;> rw [hsrc] at hb <;> [trivial; trivial; omega]
      have hv_step := appendACC0Subcircuit_valid totalVars pre t.1 t.2 hpre_wf ht_wf hinp_pre
      have hd_step := appendACC0Subcircuit_depths baseLen D_prev (D_prev + D_max) pre t.1 t.2
        hbase hd_base hd_all (Nat.add_le_add_left ht_dep D_prev) hinp_base
      set r := appendACC0Subcircuit pre t.1 t.2
      have hpre_le_r : pre.length ≤ r.1.length := by dsimp only [r]; rw [hv_step.2.2.1]; omega
      have hhead_mem : r.2.headD 0 < r.1.length := by
        cases hro : r.2 with
        | nil => have hlen0 : r.2.length = t.1.outputs.length := hv_step.2.2.2; rw [hro, ht_out] at hlen0; simp at hlen0
        | cons a _ => exact hv_step.1 a (by rw [hro]; simp)
      have hout_step : ∀ o ∈ out ++ [r.2.headD 0], o < r.1.length := fun o ho => by
        rcases List.mem_append.mp ho with h1 | h2
        · exact Nat.lt_of_lt_of_le (hout_lt o h1) hpre_le_r
        · rw [List.mem_singleton.mp h2]; exact hhead_mem
      have ih_res := ih r.1 (out ++ [r.2.headD 0]) (Nat.le_trans hbase hpre_le_r)
        hv_step.2.1 hout_step hd_step.1 hd_step.2 hts
      obtain ⟨ih_le, ih_out, ih_wf, ih_len1, ih_len2, ih_dbase, ih_dall, ih_ev⟩ := ih_res
      refine ⟨Nat.le_trans hpre_le_r ih_le, ih_out, ih_wf,
        by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; dsimp only [appendParallelStep]
           rw [ih_len1, hv_step.2.2.1]; omega,
        by simp only [List.foldl_cons]; dsimp only [appendParallelStep]
           change _ = out.length + (ts.length + 1); rw [ih_len2, List.length_append, List.length_singleton]; omega,
        ih_dbase, ih_dall, fun x => ?_⟩
      obtain ⟨ih_pre, ih_map⟩ := ih_ev x
      have hev_step := appendACC0Subcircuit_eval pre t.1 t.2 ht_wf hinp_wire x
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [List.foldl_cons]
        dsimp only [appendParallelStep]
        exact (ih_pre w (Nat.lt_of_lt_of_le hw hpre_le_r)).trans (hev_step.1 w hw)
      · rw [List.foldl_cons]
        dsimp only [appendParallelStep]
        have ih_m := ih_map
        rw [List.map_append, List.map_singleton, List.append_assoc] at ih_m
        rw [ih_m]
        have hout_eq : out.map (lookup (acc0EvalGates m x r.1 [])) =
            out.map (lookup (acc0EvalGates m x pre [])) :=
          List.map_congr_left fun o ho => hev_step.1 o (hout_lt o ho)
        have hhead_eq : lookup (acc0EvalGates m x r.1 []) (r.2.headD 0) =
            lookup (t.1.eval (evalWireSrcWord x (acc0EvalGates m x pre []) t.1.varCount t.2)) 0 := by
          cases hro : r.2 with
          | nil =>
              have hlen0 : r.2.length = t.1.outputs.length := hv_step.2.2.2
              rw [hro, ht_out] at hlen0; simp at hlen0
          | cons a _ =>
              dsimp only [List.headD]
              have hget0 := congrArg (fun l => l[0]?) hev_step.2
              rw [hro] at hget0
              simp only [List.map_cons, List.getElem?_cons_zero] at hget0
              dsimp only [lookup]
              rw [← hget0]; rfl
        have htail_eq :
            (ts.map fun u => lookup (u.1.eval (evalWireSrcWord x (acc0EvalGates m x r.1 [])
              u.1.varCount u.2)) 0) =
            ts.map fun u => lookup (u.1.eval (evalWireSrcWord x (acc0EvalGates m x pre [])
              u.1.varCount u.2)) 0 := by
          apply List.map_congr_left; intro u hu
          congr 2; apply List.ext_getElem?; intro j
          by_cases hj : j < u.1.varCount
          · simp only [evalWireSrcWord, List.getElem?_map, List.getElem?_range hj, Option.map_some]
            congr 1
            have hbv := (hts u hu).2.2.2 j hj
            cases hsrc : u.2 j with
            | const _ | input _ => rfl
            | wire w =>
                rw [hsrc] at hbv
                dsimp only [WireSrc.eval]
                exact hev_step.1 w (Nat.lt_of_lt_of_le hbv hbase)
          · have hnone : ∀ f : Nat → Bool, ((List.range u.1.varCount).map f).length ≤ j := fun f => by
              simp [Nat.not_lt.mp hj]
            dsimp only [evalWireSrcWord]
            rw [List.getElem?_eq_none (hnone _), List.getElem?_eq_none (hnone _)]
        rw [hout_eq, hhead_eq, htail_eq, List.singleton_append]
        simp only [List.map_cons]

/-- Combined specification for `appendParallelListACC0`. -/
theorem appendParallelListACC0_spec {m : Nat} (totalVars D_prev D_max : Nat)
    (pre : List ACC0GateOp)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hd_all : ∀ d ∈ acc0Depths pre, d ≤ D_prev)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)))
    (htasks : ∀ t ∈ tasks,
      t.1.WellFormed ∧ t.1.outputs.length = 1 ∧ t.1.depth ≤ D_max ∧
      (∀ j < t.1.varCount, (t.2 j).valid totalVars pre.length)) :
    let res := appendParallelListACC0 pre tasks
    pre.length ≤ res.1.length ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + (tasks.map fun t => t.1.varCount + t.1.gates.length).sum ∧
    res.2.length = tasks.length ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_prev + D_max) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0) := by
  have hd_base : ∀ w < pre.length, (acc0Depths pre).getD w 0 ≤ D_prev := fun w hw => by
    have hlen := acc0Depths_length pre
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hd_all _ (List.getElem_mem (by omega))
  have hd_all' : ∀ d ∈ acc0Depths pre, d ≤ D_prev + D_max :=
    fun d hd => Nat.le_trans (hd_all d hd) (Nat.le_add_right _ _)
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ :=
    appendParallelListACC0_spec_aux totalVars D_prev D_max pre.length pre [] le_rfl hpre_wf
      (fun _ h => nomatch h) hd_base hd_all' tasks htasks
  dsimp only [appendParallelListACC0]
  refine ⟨h1, h2, h3, h4, ?_, h7, fun x => ?_⟩
  · simpa only [List.length_nil, Nat.zero_add] using h5
  · obtain ⟨ha, hb⟩ := h8 x
    exact ⟨ha, by simpa only [List.map_nil, List.nil_append] using hb⟩

private theorem sum_map_le_mul_const {α : Type*} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hf a (by simp); have htail := ih fun x hx => hf x (by simp [hx]); omega

private theorem fin_sup_le {α : Type*} [Fintype α] (f : α → Nat) (a : α) :
    f a ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ a)

private theorem poly_block_pow_le (r b n k kMax deg : Nat)
    (hr : r ≤ n + 2) (hk : k ≤ kMax) (hdeg : kMax ≤ deg) :
    (r * b + 2) ^ k ≤ (b + 2) ^ kMax * (n + 2) ^ deg := by
  have h1 : r * b + 2 ≤ (b + 2) * (n + 2) := by
    have hmul : r * b ≤ b * (n + 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left b hr
    rw [Nat.add_mul]; omega
  calc (r * b + 2) ^ k ≤ (r * b + 2) ^ kMax := Nat.pow_le_pow_right (by omega) hk
    _ ≤ ((b + 2) * (n + 2)) ^ kMax := Nat.pow_le_pow_left h1 _
    _ = (b + 2) ^ kMax * (n + 2) ^ kMax := Nat.mul_pow _ _ _
    _ ≤ (b + 2) ^ kMax * (n + 2) ^ deg := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hdeg)

private theorem poly_task_sz_bound {m : Nat} (C : ACC0Circuit m) (_hC : C.WellFormed)
    (t b r n A AMax k kMax deg : Nat) (hvc : C.varCount = t * b)
    (hsz : C.gates.length ≤ A * (t * b + 2) ^ k) (ht : t ≤ r) (hr : r ≤ n + 2)
    (hrp : r ≤ (n + 2) ^ deg) (hA : A ≤ AMax) (hk : k ≤ kMax) (hdeg : kMax ≤ deg) :
    (acc0CircuitToMulti C).varCount + (acc0CircuitToMulti C).gates.length ≤
      (b + AMax * (b + 2) ^ kMax) * (n + 2) ^ deg := by
  have hvc_eq : (acc0CircuitToMulti C).varCount = t * b := hvc
  have hgs_eq : (acc0CircuitToMulti C).gates.length = C.gates.length := rfl
  have htb : t * b ≤ b * (n + 2) ^ deg := by
    rw [Nat.mul_comm b]; exact le_trans (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ hrp)
  have hpow := poly_block_pow_le t b n k kMax deg (le_trans ht hr) hk hdeg
  have h2 : A * (t * b + 2) ^ k ≤ AMax * (b + 2) ^ kMax * (n + 2) ^ deg :=
    le_trans (Nat.mul_le_mul hA hpow) (le_of_eq (Nat.mul_assoc _ _ _).symm)
  rw [hvc_eq, hgs_eq, Nat.add_mul]; exact Nat.add_le_add htb (le_trans hsz h2)

private theorem getD_getElem {α : Type*} (l : List α) {i : Nat} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem acc0Depths_snoc (gs : List ACC0GateOp) (g : ACC0GateOp) :
    acc0Depths (gs ++ [g]) = acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
  dsimp only [acc0Depths]; rw [List.foldl_append]; rfl

private theorem foldl_max_le_bound (ds : List Nat) (D : Nat) (h : ∀ d ∈ ds, d ≤ D) :
    ds.foldl max 0 ≤ D := by
  suffices hgen : ∀ (xs : List Nat) (init : Nat), init ≤ D → (∀ d ∈ xs, d ≤ D) →
      xs.foldl max init ≤ D from hgen ds 0 (Nat.zero_le _) h
  intro xs; induction xs with
  | nil => intro init hi _; exact hi
  | cons a xs ih =>
      intro init hi hxs; rw [List.foldl_cons]
      exact ih _ (max_le hi (hxs a (by simp))) (fun d hd => hxs d (by simp [hd]))

private theorem foldl_max_getD_le (ds srcs : List Nat) (D : Nat) (hds : ∀ d ∈ ds, d ≤ D) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ D := by
  suffices hgen : ∀ (ss : List Nat) (init : Nat), init ≤ D →
      ss.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ D from hgen srcs 0 (Nat.zero_le _)
  intro ss; induction ss with
  | nil => intro init hi; exact hi
  | cons s ss ih =>
      intro init hi; rw [List.foldl_cons]; apply ih; apply max_le hi
      by_cases hs : s < ds.length
      · rw [getD_getElem _ _ hs]; exact hds _ (List.getElem_mem hs)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hs), Option.getD_none]
        exact Nat.zero_le _

private theorem acc0Depths_snoc_bound (gs : List ACC0GateOp) (g : ACC0GateOp) (D : Nat)
    (hgs : ∀ d ∈ acc0Depths gs, d ≤ D) (hg : acc0GateDepth (acc0Depths gs) g ≤ D + 1) :
    ∀ d ∈ acc0Depths (gs ++ [g]), d ≤ D + 1 := by
  intro d hd; rw [acc0Depths_snoc] at hd
  rcases List.mem_append.mp hd with h1 | h2
  · exact Nat.le_trans (hgs d h1) (Nat.le_succ D)
  · rw [List.mem_singleton.mp h2]; exact hg

private theorem acc0Circuit_depth_snoc_le {m vc out : Nat} (gs : List ACC0GateOp)
    (ws : List Nat) (D : Nat) (hgs : ∀ d ∈ acc0Depths gs, d ≤ D) (isAnd : Bool) :
    ({ varCount := vc, gates := gs ++ [if isAnd then .andGate ws else .orGate ws],
        output := out } : ACC0Circuit m).depth ≤ D + 1 := by
  dsimp only [ACC0Circuit.depth]; apply foldl_max_le_bound; apply acc0Depths_snoc_bound gs _ D hgs
  have hfg := foldl_max_getD_le (acc0Depths gs) ws D hgs
  cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true, acc0GateDepth] <;> omega

private theorem acc0EvalGates_snoc {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (g : ACC0GateOp) (prev : List Bool) :
    acc0EvalGates m x (gs ++ [g]) prev =
      let v := acc0EvalGates m x gs prev; v ++ [g.eval m x v] := by
  dsimp only [acc0EvalGates]; rw [List.foldl_append]; rfl

private theorem acc0EvalGates_length_pub {m : Nat} (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool),
      (acc0EvalGates m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [acc0EvalGates]
  | g :: gs, prev => by
      have hs : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [hs, acc0EvalGates_length_pub x gs, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem acc0EvalGates_snoc_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (g : ACC0GateOp) :
    lookup (acc0EvalGates m x (gs ++ [g]) []) gs.length = g.eval m x (acc0EvalGates m x gs []) := by
  have hlen : (acc0EvalGates m x gs []).length = gs.length := by simpa using acc0EvalGates_length_pub x gs []
  rw [acc0EvalGates_snoc]; dsimp only [lookup]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem lookup_acc0EvalGates_prefix {m : Nat} (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (acc0EvalGates m x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      have hs : acc0EvalGates m x (g :: gs) prev = acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [hs, lookup_acc0EvalGates_prefix x gs _ (by rw [List.length_append]; omega)]
      dsimp only [lookup]; rw [List.getElem?_append_left hw]

private theorem acc0Valid_snoc (vc : Nat) (gs : List ACC0GateOp) (g : ACC0GateOp)
    (hgs : ∀ idx : Fin gs.length, (gs[idx.val]).valid vc idx.val = true)
    (hg : g.valid vc gs.length = true) :
    ∀ idx : Fin (gs ++ [g]).length,
      let res := gs ++ [g]
      (res[idx.val]).valid vc idx.val = true := by
  intro ⟨i, hi⟩; rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < gs.length
  · simpa [hil] using hgs ⟨i, hil⟩
  · have hieq : i = gs.length := by omega
    subst hieq; simpa using hg

/-- Prefix layer `[input 0..n-1, neg 0..n-1]` providing literal wires at zero depth. -/
def posNegPre (n : Nat) : List ACC0GateOp :=
  (List.range n).map ACC0GateOp.input ++ (List.range n).map ACC0GateOp.neg

private theorem posNegPre_length (n : Nat) : (posNegPre n).length = 2 * n := by
  simp only [posNegPre, List.length_append, List.length_map, List.length_range]; omega

private theorem posNegPre_valid (n : Nat) :
    ∀ idx : Fin (posNegPre n).length,
      let pre := posNegPre n
      (pre[idx.val]).valid n idx.val = true := by
  intro ⟨i, hi⟩; dsimp only [posNegPre] at hi ⊢
  simp only [List.length_append, List.length_map, List.length_range] at hi
  by_cases hin : i < n
  · rw [List.getElem_append_left (by simp [hin])]
    simp only [List.getElem_map, List.getElem_range]; exact decide_eq_true hin
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    exact decide_eq_true (by omega)

private theorem posNegPre_depth_zero (n : Nat) :
    ∀ d ∈ acc0Depths (posNegPre n), d ≤ 0 := by
  have hstep : ∀ (l : List ACC0GateOp) (ds : List Nat), (∀ d ∈ ds, d ≤ 0) →
      (∀ g ∈ l, match g with | .input _ => True | .neg s => ds.getD s 0 = 0 ∧ s < ds.length | _ => False) →
      ∀ d ∈ l.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds, d ≤ 0 := by
    intro l; induction l with
    | nil => intro ds hds _ d hd; exact hds d hd
    | cons g l ih =>
        intro ds hds hl d hd; rw [List.foldl_cons] at hd; have hg := hl g (by simp)
        have hgd : acc0GateDepth ds g ≤ 0 := by
          cases g with
          | input _ => rfl | neg s => exact Nat.le_of_eq hg.1 | const _ | andGate _ | orGate _ | modGate _ => cases hg
        apply ih (ds ++ [acc0GateDepth ds g]) _ _ d hd
        · intro d' hd'; rcases List.mem_append.mp hd' with h1 | h2
          · exact hds d' h1
          · rw [List.mem_singleton.mp h2]; exact hgd
        · intro g' hg'; have hg'' := hl g' (by simp [hg'])
          cases g' with
          | input _ => trivial
          | neg s =>
              refine ⟨?_, Nat.lt_of_lt_of_le hg''.2 (by simp)⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hg''.2, ← List.getD_eq_getElem?_getD]
              exact hg''.1
          | const _ | andGate _ | orGate _ | modGate _ => exact hg''
  dsimp only [acc0Depths, posNegPre]; rw [List.foldl_append]
  have hpos : ∀ d ∈ ((List.range n).map ACC0GateOp.input).foldl
      (fun acc g => acc ++ [acc0GateDepth acc g]) [], d ≤ 0 :=
    hstep _ [] (fun _ h => by cases h) (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
  have hlen_pos : (((List.range n).map ACC0GateOp.input).foldl
      (fun acc g => acc ++ [acc0GateDepth acc g]) []).length = n := by
    have h1 := acc0Depths_length ((List.range n).map ACC0GateOp.input); simpa [acc0Depths] using h1
  apply hstep _ _ hpos
  intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have hi' : i < n := List.mem_range.mp hi
  refine ⟨?_, by omega⟩; rw [getD_getElem _ _ (by omega)]; exact Nat.le_zero.mp (hpos _ (List.getElem_mem (by omega)))

private theorem posNegPre_isPure (n : Nat) : ∀ g ∈ posNegPre n, acc0GateIsPure g = true := by
  intro g hg; dsimp only [posNegPre] at hg
  rcases List.mem_append.mp hg with h1 | h2
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl

private theorem acc0EvalGates_append_step {m : Nat} (x : Word) (gs1 gs2 : List ACC0GateOp) (prev : List Bool) :
    acc0EvalGates m x (gs1 ++ gs2) prev = acc0EvalGates m x gs2 (acc0EvalGates m x gs1 prev) := by
  dsimp only [acc0EvalGates]; rw [List.foldl_append]

private theorem posNegPre_eval {m : Nat} (x : Word) (n : Nat) :
    let vals := acc0EvalGates m x (posNegPre n) []
    vals.length = 2 * n ∧ (∀ i < n, lookup vals i = lookup x i) ∧
    (∀ i < n, lookup vals (n + i) = !(lookup x i)) := by
  have hlen_pos : (acc0EvalGates m x ((List.range n).map ACC0GateOp.input) []).length = n := by
    rw [acc0EvalGates_length_pub, List.length_nil, Nat.zero_add, List.length_map, List.length_range]
  have hpos_eval : ∀ k ≤ n, ∀ i < k,
      lookup (acc0EvalGates m x ((List.range k).map ACC0GateOp.input) []) i = lookup x i := by
    intro k; induction k with
    | zero => intro _ _ hi; omega
    | succ k ih =>
        intro hk i hi; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have hlk : (acc0EvalGates m x ((List.range k).map ACC0GateOp.input) []).length = k := by
          rw [acc0EvalGates_length_pub]; simp
        by_cases hik : i < k
        · rw [acc0EvalGates_snoc]; dsimp only [lookup]
          rw [List.getElem?_append_left (by omega)]; exact ih (by omega) i hik
        · have hieq : i = k := by omega
          subst hieq; rw [acc0EvalGates_snoc]; dsimp only [lookup]
          rw [List.getElem?_append_right (by omega), hlk, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          rfl
  have hneg_eval : ∀ (pre : List Bool), pre.length = n → (∀ i < n, lookup pre i = lookup x i) →
      ∀ k ≤ n, ∀ i < k,
        lookup (acc0EvalGates m x ((List.range k).map ACC0GateOp.neg) pre) (n + i) =
          !(lookup x i) := by
    intro pre hplen hpre k; induction k with
    | zero => intro _ _ hi; omega
    | succ k ih =>
        intro hk i hi; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have hlk : (acc0EvalGates m x ((List.range k).map ACC0GateOp.neg) pre).length = n + k := by
          rw [acc0EvalGates_length_pub, hplen, List.length_map, List.length_range]
        by_cases hik : i < k
        · rw [acc0EvalGates_snoc]; dsimp only [lookup]
          rw [List.getElem?_append_left (by omega)]; exact ih (by omega) i hik
        · have hieq : i = k := by omega
          subst hieq; rw [acc0EvalGates_snoc]; dsimp only [lookup]
          rw [List.getElem?_append_right (Nat.le_of_eq hlk), hlk, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have hp := lookup_acc0EvalGates_prefix (m := m) x ((List.range i).map ACC0GateOp.neg) pre
            (by rw [hplen]; exact Nat.lt_of_succ_le hk)
          dsimp only [ACC0GateOp.eval]; rw [hp, hpre i hk]; rfl
  dsimp only [posNegPre]; rw [acc0EvalGates_append_step]
  refine ⟨by rw [acc0EvalGates_length_pub, hlen_pos, List.length_map, List.length_range]; omega,
    fun i hi => ?_, fun i hi => hneg_eval _ hlen_pos (hpos_eval n le_rfl) n le_rfl i hi⟩
  rw [lookup_acc0EvalGates_prefix x _ _ (by rw [hlen_pos]; exact hi)]; exact hpos_eval n le_rfl i hi

private theorem parallel_any_eval {m : Nat} {α : Type*} (x : Word) (preVals resVals : List Bool)
    (outs : List Nat) (xs : List α) (Cfn : α → ACC0Circuit m) (inp : Nat → WireSrc) (pred : α → Bool)
    (hres : outs.map (lookup resVals) =
      (xs.map fun a => (acc0CircuitToMulti (Cfn a), inp)).map fun t =>
        lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0)
    (heach : ∀ a ∈ xs, lookup ((acc0CircuitToMulti (Cfn a)).eval
      (evalWireSrcWord x preVals (acc0CircuitToMulti (Cfn a)).varCount inp)) 0 = pred a) :
    outs.any (lookup resVals) = xs.any pred := by
  apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, List.any_eq_true]
  have heq : outs.map (lookup resVals) = xs.map pred := by
    rw [hres, List.map_map]; apply List.map_congr_left; intro a ha; exact heach a ha
  constructor
  · rintro ⟨o, ho, hval⟩
    have hm : true ∈ outs.map (lookup resVals) := List.mem_map.mpr ⟨o, ho, hval⟩
    rw [heq, List.mem_map] at hm; obtain ⟨a, ha, hp⟩ := hm; exact ⟨a, ha, hp⟩
  · rintro ⟨a, ha, hp⟩
    have hm : true ∈ xs.map pred := List.mem_map.mpr ⟨a, ha, hp⟩
    rw [← heq, List.mem_map] at hm; obtain ⟨o, ho, hv⟩ := hm; exact ⟨o, ho, hv⟩

private theorem acc0CircuitToMulti_spec {m : Nat} (C : ACC0Circuit m) (hC : C.WellFormed) :
    let M := acc0CircuitToMulti C
    M.WellFormed ∧ M.varCount = C.varCount ∧ M.outputs.length = 1 ∧ M.depth = C.depth ∧
    M.size = C.gates.length ∧ (∀ x : Word, M.eval x = [C.eval x]) :=
  toMultiACC0_spec C hC

private theorem parallel_wordProblem_task_eval {m : Nat} {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (x : Word) (preVals : List Bool) (res : List ACC0GateOp × List Nat)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) (idx : Nat) (C : ACC0Circuit m)
    (inp : Nat → WireSrc) (target : M) (ms : List M) (N : Nat)
    (hres_ev : res.2.map (lookup (acc0EvalGates m x res.1 [])) =
      tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0)
    (hres_len : idx < res.2.length) (htasks_len : idx < tasks.length)
    (htask_eq : tasks[idx]'htasks_len = (acc0CircuitToMulti C, inp))
    (hC : C.WellFormed) (hvc : C.varCount = N)
    (hword : evalWireSrcWord x preVals N inp = (ms.map (encElem M)).flatten)
    (hlen : (ms.map (encElem M)).flatten.length = N)
    (hev : ∀ w ∈ wordsOfLen N, C.eval w = wordProblemAt M target w) :
    lookup (acc0EvalGates m x res.1 []) (res.2.getD idx 0) = decide (ms.prod = target) := by
  rw [getD_getElem _ _ hres_len]
  have hmap := congrArg (fun l => l[idx]?) hres_ev
  rw [List.getElem?_map, List.getElem?_eq_getElem hres_len, Option.map_some,
    List.getElem?_map, List.getElem?_eq_getElem htasks_len, Option.map_some] at hmap
  have hlu := Option.some.inj hmap
  change lookup (acc0EvalGates m x res.1 []) (res.2[idx]'hres_len) = _
  rw [hlu, htask_eq]
  have hm := acc0CircuitToMulti_spec C hC
  rw [hm.2.1, hvc, hword]
  dsimp only [acc0CircuitToMulti] at hm ⊢
  rw [hm.2.2.2.2.2 _]
  dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
  rw [hev _ ((mem_wordsOfLen_iff _ _).mpr hlen)]
  dsimp only [wordProblemAt]; rw [decodeBlocks_flatten_encElem]

/-- Compiles any `PolyMonoidComputes M L` into `InACC0Cond m pure L` given
`WordProblemComputable m pure M`. -/
theorem polyMonoidComputes_inACC0Cond_of_wordProblem {m : Nat} {pure : Bool}
    (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hwp : WordProblemComputable m pure M) {L : Word → Bool}
    (hL : PolyMonoidComputes M L) : InACC0Cond m pure L := by
  classical
  let b := encWidth M
  have hb_pos : 0 < b := encWidth_pos M
  rcases hL with ⟨A_p, k_p, P, hlen_p, hev_p⟩
  choose d_t A_t k_t C_t hwf_t hvc_t hdep_t hsz_t hpure_t hev_t using hwp
  let targets : List M := Finset.univ.toList
  let dMax := Finset.univ.sup d_t
  let A_tMax := Finset.univ.sup A_t
  let k_tMax := Finset.univ.sup k_t
  let instrWire (n : Nat) (instr : MonoidInstr M n) (j : Nat) : WireSrc :=
    match instr.varIdx? with
    | none => .const ((encElem M instr.onFalse).getD j false)
    | some idx =>
        let bF := (encElem M instr.onFalse).getD j false
        let bT := (encElem M instr.onTrue).getD j false
        if bF == bT then .const bF
        else if bT then .input idx.val
        else .wire (n + idx.val)
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let L_n := (P n).instrs.length
    let pre := posNegPre n
    let inp (s_j : Nat) : WireSrc :=
      instrWire n ((P n).instrs.getD (s_j / b) ⟨none, 1, 1⟩) (s_j % b)
    let accTargets := targets.filter fun t => (P n).accept t
    let tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      accTargets.map fun t => (acc0CircuitToMulti (C_t t (L_n * b)), inp)
    let res := appendParallelListACC0 pre tasks
    { varCount := n, gates := res.1 ++ [.orGate res.2], output := res.1.length }
  let C_poly : Nat := 2 + Fintype.card M * (A_p * b + A_tMax * (A_p * b + 2) ^ k_tMax)
  have hstages : ∀ n : Nat,
      let C := buildCircuit n
      C.WellFormed ∧ C.depth ≤ dMax + 1 ∧ C.gates.length ≤ (C_poly + 1) * (n + 2) ^ (k_p * k_tMax + k_p + 1) ∧
      (pure = true → ∀ g ∈ C.gates, acc0GateIsPure g = true) ∧
      (∀ x ∈ wordsOfLen n, C.eval x = L x) := by
    intro n
    set L_n := (P n).instrs.length
    set pre := posNegPre n
    set inp := fun s_j : Nat =>
      instrWire n ((P n).instrs.getD (s_j / b) ⟨none, 1, 1⟩) (s_j % b)
    set accTargets := targets.filter fun t => (P n).accept t
    set tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      accTargets.map fun t => (acc0CircuitToMulti (C_t t (L_n * b)), inp)
    have htasks : ∀ u ∈ tasks,
        u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ dMax ∧
        (∀ j < u.1.varCount, (u.2 j).valid n pre.length) := fun u hu => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      have hm := acc0CircuitToMulti_spec (C_t t (L_n * b)) (hwf_t t (L_n * b))
      refine ⟨hm.1, hm.2.2.1, Nat.le_trans (by rw [hm.2.2.2.1]; exact hdep_t t _) (fin_sup_le d_t t), fun k _ => ?_⟩
      dsimp only [inp, instrWire]
      cases ((P n).instrs.getD (k / b) ⟨none, 1, 1⟩).varIdx? with
      | none => trivial
      | some idx => split_ifs; trivial; exact idx.isLt; dsimp only [WireSrc.valid]; rw [posNegPre_length n]; omega
    have hspec := appendParallelListACC0_spec n 0 dMax pre (posNegPre_valid n) (posNegPre_depth_zero n) tasks htasks
    set res := appendParallelListACC0 pre tasks
    have hwf : (buildCircuit n).WellFormed := by
      refine ⟨by simp [buildCircuit], acc0Valid_snoc n _ _ hspec.2.2.1 ?_⟩
      dsimp only [ACC0GateOp.valid]; rw [List.all_eq_true]; exact fun o ho => decide_eq_true (hspec.2.1 o ho)
    have hdep : (buildCircuit n).depth ≤ dMax + 1 :=
      acc0Circuit_depth_snoc_le res.1 res.2 dMax (by simpa [Nat.zero_add] using hspec.2.2.2.2.2.1) false
    have hsz : (buildCircuit n).gates.length ≤ (C_poly + 1) * (n + 2) ^ (k_p * k_tMax + k_p + 1) := by
      dsimp only [buildCircuit]
      rw [List.length_append, List.length_singleton, hspec.2.2.2.1, posNegPre_length n]
      let deg := k_p * k_tMax + k_p + 1
      have hLn : L_n ≤ A_p * (n + 2) ^ k_p := hlen_p n
      have hLnb : L_n * b ≤ (A_p * b) * (n + 2) ^ k_p :=
        le_trans (Nat.mul_le_mul_right b hLn) (le_of_eq (by ac_rfl))
      have hpow_deg1 : 1 ≤ (n + 2) ^ deg := Nat.pow_pos (by omega)
      have hpow_k : (n + 2) ^ k_p ≤ (n + 2) ^ deg :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)
      have hpow_kt : ∀ t : M, (L_n * b + 2) ^ k_t t ≤ (A_p * b + 2) ^ k_tMax * (n + 2) ^ (k_p * k_tMax) := fun t => by
        have hbase : L_n * b + 2 ≤ A_p * b * (n + 2) ^ k_p + 2 := Nat.add_le_add_right hLnb 2
        have h1 : A_p * b * (n + 2) ^ k_p + 2 ≤ (A_p * b + 2) * (n + 2) ^ k_p := by
          rw [Nat.add_mul]; have : 1 ≤ (n + 2) ^ k_p := Nat.pow_pos (by omega); omega
        calc (L_n * b + 2) ^ k_t t ≤ (L_n * b + 2) ^ k_tMax := Nat.pow_le_pow_right (by omega) (fin_sup_le k_t t)
          _ ≤ ((A_p * b + 2) * (n + 2) ^ k_p) ^ k_tMax := Nat.pow_le_pow_left (le_trans hbase h1) _
          _ = (A_p * b + 2) ^ k_tMax * (n + 2) ^ (k_p * k_tMax) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have htask_sz : ∀ u ∈ tasks,
          u.1.varCount + u.1.gates.length ≤ (A_p * b + A_tMax * (A_p * b + 2) ^ k_tMax) * (n + 2) ^ deg :=
        fun u hu => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
          have hvc_eq : (acc0CircuitToMulti (C_t t (L_n * b))).varCount = L_n * b := hvc_t t (L_n * b)
          have h1 : L_n * b ≤ (A_p * b) * (n + 2) ^ deg := Nat.le_trans hLnb (Nat.mul_le_mul_left _ hpow_k)
          have h2 : A_t t * (L_n * b + 2) ^ k_t t ≤ A_tMax * (A_p * b + 2) ^ k_tMax * (n + 2) ^ deg := by
            have hp' := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by dsimp only [deg]; omega : k_p * k_tMax ≤ deg)
            calc A_t t * (L_n * b + 2) ^ k_t t ≤ A_tMax * ((A_p * b + 2) ^ k_tMax * (n + 2) ^ (k_p * k_tMax)) :=
                  Nat.mul_le_mul (fin_sup_le A_t t) (hpow_kt t)
              _ = A_tMax * (A_p * b + 2) ^ k_tMax * (n + 2) ^ (k_p * k_tMax) := (Nat.mul_assoc _ _ _).symm
              _ ≤ A_tMax * (A_p * b + 2) ^ k_tMax * (n + 2) ^ deg := Nat.mul_le_mul_left _ hp'
          rw [hvc_eq, Nat.add_mul]; exact Nat.add_le_add h1 (le_trans (hsz_t t (L_n * b)) h2)
      have htasks_len : tasks.length ≤ Fintype.card M := by
        dsimp only [tasks, accTargets, targets]; rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hsum := sum_map_le_mul_const tasks (fun u => u.1.varCount + u.1.gates.length) _ htask_sz
      have hsum2 : (tasks.map fun u => u.1.varCount + u.1.gates.length).sum ≤
          Fintype.card M * (A_p * b + A_tMax * (A_p * b + 2) ^ k_tMax) * (n + 2) ^ deg :=
        le_trans hsum (le_trans (Nat.mul_le_mul_right _ htasks_len) (le_of_eq (Nat.mul_assoc _ _ _).symm))
      have h2n : 2 * n ≤ 2 * (n + 2) ^ deg :=
        Nat.mul_le_mul_left 2 (le_trans (by omega : n ≤ n + 2)
          (Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega))))
      dsimp only [C_poly]
      change 2 * n + (tasks.map fun u => u.1.varCount + u.1.gates.length).sum + 1 ≤
        (2 + Fintype.card M * (A_p * b + A_tMax * (A_p * b + 2) ^ k_tMax) + 1) * (n + 2) ^ deg
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hpure_ok : pure = true → ∀ g ∈ (buildCircuit n).gates, acc0GateIsPure g = true := fun hp g hg => by
      dsimp only [buildCircuit] at hg; rcases List.mem_append.mp hg with h1 | h2
      · apply appendParallelListACC0_isPure (posNegPre n) _ (posNegPre_isPure n) _ g h1
        intro u hu; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu; exact fun g' hg' => hpure_t t hp _ g' hg'
      · rw [List.mem_singleton.mp h2]; rfl
    refine ⟨hwf, hdep, hsz, hpure_ok, fun x hx => ?_⟩
    dsimp only [buildCircuit, ACC0Circuit.eval]; set resVals := acc0EvalGates m x res.1 []
    rw [acc0EvalGates_snoc_lookup x res.1 (.orGate res.2)]; dsimp only [ACC0GateOp.eval]
    have hword_len : ((P n).instrs.map fun i => encElem M (i.eval x)).flatten.length = L_n * b := by
      have hcomp : ((P n).instrs.map fun i => encElem M (i.eval x)) =
          ((P n).instrs.map fun i => i.eval x).map (encElem M) := by rw [List.map_map]; rfl
      rw [hcomp, flatten_encElem_length, List.length_map]
    have hword : evalWireSrcWord x (acc0EvalGates m x pre []) (L_n * b) inp =
        ((P n).instrs.map fun i => encElem M (i.eval x)).flatten := by
      apply List.ext_getElem?; intro k; by_cases hk : k < L_n * b
      · have hs : k / b < L_n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : k % b < b := Nat.mod_lt _ hb_pos
        dsimp only [evalWireSrcWord]; rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]
        have hidx_eq : k = (k / b) * b + k % b := (Nat.div_add_mod' k b).symm
        have hf := flatten_encElem_getElem? M ((P n).instrs.map fun i => i.eval x)
          (k / b) (k % b) (by rw [List.length_map]; exact hs) hj
        rw [← hidx_eq] at hf
        have hcomp : ((P n).instrs.map fun i => encElem M (i.eval x)) =
            ((P n).instrs.map fun i => i.eval x).map (encElem M) := by rw [List.map_map]; rfl
        rw [hcomp, hf]; dsimp only [inp, instrWire]; rw [getD_getElem _ _ hs, List.getElem_map]
        have hpre_ev := posNegPre_eval (m := m) x n; set instr := (P n).instrs[k / b]'hs
        let rowF := encElem M instr.onFalse; let rowT := encElem M instr.onTrue
        have hj_len : k % b < rowF.length := by dsimp only [rowF]; rw [encElem_length]; exact hj
        have hj_lenT : k % b < rowT.length := by dsimp only [rowT]; rw [encElem_length]; exact hj
        cases hvi : instr.varIdx? with
        | none =>
            have hev : instr.eval x = instr.onFalse := by simp [MonoidInstr.eval, hvi]
            rw [hev]; dsimp only [WireSrc.eval]; change some (rowF.getD (k % b) false) = rowF[k % b]?
            rw [getD_getElem _ _ hj_len, List.getElem?_eq_getElem hj_len]
        | some idx =>
            have hev : instr.eval x = if lookup x idx.val = true then instr.onTrue else instr.onFalse := by
              simp [MonoidInstr.eval, hvi]
            rw [hev]; set bF := rowF.getD (k % b) false; set bT := rowT.getD (k % b) false
            have hbF : rowF[k % b]? = some bF := by
              dsimp only [bF]; rw [getD_getElem _ _ hj_len, List.getElem?_eq_getElem hj_len]
            have hbT : rowT[k % b]? = some bT := by
              dsimp only [bT]; rw [getD_getElem _ _ hj_lenT, List.getElem?_eq_getElem hj_lenT]
            by_cases heq : bF = bT
            · have hbe : (bF == bT) = true := beq_iff_eq.mpr heq; simp only [hbe, ↓reduceIte, WireSrc.eval]
              cases hlu : lookup x idx.val
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbF.symm
              · simp only [↓reduceIte]; rw [hbT, heq]
            · have hbe : (bF == bT) = false := beq_false_of_ne heq; simp only [hbe, Bool.false_eq_true, ↓reduceIte]
              cases hbTv : bT
              · simp only [Bool.false_eq_true, ↓reduceIte, WireSrc.eval]
                have hneg := hpre_ev.2.2 idx.val idx.isLt
                change lookup (acc0EvalGates m x (posNegPre n) []) (n + idx.val) = !(lookup x idx.val) at hneg
                have hpre_eq : pre = posNegPre n := rfl; rw [hpre_eq, hneg]
                have hbFv : bF = true := by
                  cases hbv : bF
                  · exact False.elim (heq (hbv.trans hbTv.symm))
                  · rfl
                cases hlu : lookup x idx.val
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; rw [hbF, hbFv]
                · simp only [↓reduceIte, Bool.not_true]; rw [hbT, hbTv]
              · simp only [↓reduceIte, WireSrc.eval]
                have hbFv : bF = false := by
                  cases hbv : bF
                  · rfl
                  · exact False.elim (heq (hbv.trans hbTv.symm))
                cases hlu : lookup x idx.val
                · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hbF, hbFv]
                · simp only [↓reduceIte]; rw [hbT, hbTv]
      · have hn1 : (evalWireSrcWord x (acc0EvalGates m x pre []) (L_n * b) inp).length ≤ k := by
          simp [evalWireSrcWord, Nat.not_lt.mp hk]
        have hn2 : ((P n).instrs.map fun i => encElem M (i.eval x)).flatten.length ≤ k := by
          rw [hword_len]; exact Nat.not_lt.mp hk
        rw [List.getElem?_eq_none hn1, List.getElem?_eq_none hn2]
    have htask_eval : ∀ t : M,
        lookup ((acc0CircuitToMulti (C_t t (L_n * b))).eval
          (evalWireSrcWord x (acc0EvalGates m x pre []) (acc0CircuitToMulti (C_t t (L_n * b))).varCount inp)) 0 =
        decide ((P n).evalProd x = t) := fun t => by
      have hm := acc0CircuitToMulti_spec (C_t t (L_n * b)) (hwf_t t (L_n * b))
      rw [hm.2.1, hvc_t t (L_n * b), hword]
      have hm_ev := hm.2.2.2.2.2 ((P n).instrs.map fun i => encElem M (i.eval x)).flatten
      dsimp only [acc0CircuitToMulti] at hm_ev ⊢; rw [hm_ev]
      dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
      rw [hev_t t (L_n * b) _ ((mem_wordsOfLen_iff _ _).mpr hword_len)]; dsimp only [wordProblemAt]
      have hcomp : ((P n).instrs.map fun i => encElem M (i.eval x)) =
          ((P n).instrs.map fun i => i.eval x).map (encElem M) := by rw [List.map_map]; rfl
      rw [hcomp, decodeBlocks_flatten_encElem]; rfl
    have hany : res.2.any (lookup resVals) = accTargets.any fun t => decide ((P n).evalProd x = t) :=
      parallel_any_eval x (acc0EvalGates m x pre []) resVals res.2 accTargets
        (fun t => C_t t (L_n * b)) inp (fun t => decide ((P n).evalProd x = t))
        (hspec.2.2.2.2.2.2 x).2 (fun t _ => htask_eval t)
    rw [hany, ← hev_p n x hx]; dsimp only [MonoidProgram.eval]
    by_cases hacc : (P n).accept ((P n).evalProd x) = true
    · rw [hacc, List.any_eq_true]
      exact ⟨_, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), hacc⟩, by simp⟩
    · have hf : (P n).accept ((P n).evalProd x) = false := Bool.eq_false_iff.mpr hacc
      rw [hf, Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨t, ht_mem, ht_eq⟩
      have heq := of_decide_eq_true ht_eq; subst heq; exact absurd (List.mem_filter.mp ht_mem).2 hacc
  exact ⟨dMax + 1, C_poly + 1, k_p * k_tMax + k_p + 1, buildCircuit,
    fun n => (hstages n).1, fun _ => rfl, fun n => (hstages n).2.1,
    fun n => (hstages n).2.2.1, fun hp n => (hstages n).2.2.2.1 hp, fun n x hx => (hstages n).2.2.2.2 x hx⟩

/-! ### Block Decoder Layer & Closure of `WordProblemComputable` -/

/-- All bitstrings of length `encWidth M` decoding via `decElem M` to `a`. -/
noncomputable def matchingPatterns (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (a : M) : List Word :=
  (List.range (2 ^ encWidth M)).filterMap fun k =>
    let bs := natToLSB k (encWidth M)
    if decElem M bs = a then some bs else none

/-- Membership in `matchingPatterns M a` characterizes bitstrings of length `encWidth M`
decoding to `a`. -/
theorem matchingPatterns_mem_iff (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (a : M) (bs : Word) :
    bs ∈ matchingPatterns M a ↔ bs.length = encWidth M ∧ decElem M bs = a := by
  dsimp only [matchingPatterns]; rw [List.mem_filterMap]; constructor
  · rintro ⟨k, _, hEq⟩; split_ifs at hEq with hdec
    · have hbs := Option.some.inj hEq; subst hbs; exact ⟨natToLSB_length _ _, hdec⟩
  · rintro ⟨hlen, hdec⟩; refine ⟨lsbToNat bs, List.mem_range.mpr ?_, ?_⟩
    · have hlt := lsbToNat_lt_two_pow bs; rwa [hlen] at hlt
    · have hback : natToLSB (lsbToNat bs) (encWidth M) = bs := by rw [← hlen]; exact natToLSB_lsbToNat bs
      rw [hback]; simp [hdec]

/-- Every pattern in `matchingPatterns M a` has length `encWidth M`. -/
theorem matchingPatterns_elem_length (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    {a : M} {bs : Word} (hbs : bs ∈ matchingPatterns M a) : bs.length = encWidth M :=
  ((matchingPatterns_mem_iff M a bs).mp hbs).1

/-- Length upper bound `(matchingPatterns M a).length ≤ 2 ^ encWidth M`. -/
theorem matchingPatterns_length_le (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (a : M) : (matchingPatterns M a).length ≤ 2 ^ encWidth M := by
  dsimp only [matchingPatterns]
  have hle : ∀ {α β : Type _} (f : α → Option β) (l : List α), (l.filterMap f).length ≤ l.length := by
    intro α β f l; induction l with
    | nil => simp
    | cons x xs ih => dsimp only [List.filterMap_cons]; cases f x <;> simp only [List.length_cons] <;> omega
  exact Nat.le_trans (hle _ _) (by simp)

private theorem acc0Depths_append_ref_step {D_prev : Nat}
    (gs : List ACC0GateOp) (ds : List Nat) (hds : ∀ d ∈ ds, d ≤ D_prev)
    (hpre_len : ∀ g ∈ gs, ∀ s, s ∈ (match g with
      | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) → s < ds.length ∧ ds.getD s 0 ≤ D_prev)
    (hgs_pure : ∀ g ∈ gs, match g with | .modGate _ => False | _ => True) :
    ∀ d ∈ gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds, d ≤ D_prev + 1 := by
  have hgen : ∀ (l : List ACC0GateOp) (acc : List Nat),
      ds.length ≤ acc.length →
      (∀ w < ds.length, acc.getD w 0 = ds.getD w 0) →
      (∀ d ∈ acc, d ≤ D_prev + 1) →
      (∀ g ∈ l, ∀ s, s ∈ (match g with
        | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) →
          s < ds.length ∧ ds.getD s 0 ≤ D_prev) →
      (∀ g ∈ l, match g with | .modGate _ => False | _ => True) →
      ∀ d ∈ l.foldl (fun a g => a ++ [acc0GateDepth a g]) acc, d ≤ D_prev + 1 := by
    intro l; induction l with
    | nil => intro acc _ _ hacc _ _ d hd; exact hacc d hd
    | cons g l ih =>
        intro acc hlen hsame hacc hl hp d hd
        rw [List.foldl_cons] at hd
        have hgl := hl g (by simp)
        have hgp := hp g (by simp)
        have hnew : acc0GateDepth acc g ≤ D_prev + 1 := by
          cases g with
          | const _ | input _ => simp [acc0GateDepth]
          | neg w =>
              have hw := hgl w (by simp)
              dsimp only [acc0GateDepth]
              rw [hsame w hw.1]
              exact Nat.le_trans hw.2 (Nat.le_add_right _ _)
          | andGate ws | orGate ws =>
              dsimp only [acc0GateDepth]
              suffices hfold : ∀ (ls : List Nat) (acc0 : Nat), acc0 ≤ D_prev →
                  (∀ w ∈ ls, w < ds.length ∧ ds.getD w 0 ≤ D_prev) →
                  ls.foldl (fun m0 w => max m0 (acc.getD w 0)) acc0 ≤ D_prev by
                have := hfold ws 0 (Nat.zero_le _) hgl
                omega
              intro ls; induction ls with
              | nil => intro acc0 ha _; exact ha
              | cons u us ihu =>
                  intro acc0 ha hus
                  rw [List.foldl_cons]
                  apply ihu _ _ (fun w hw => hus w (by simp [hw]))
                  have hu := hus u (by simp)
                  rw [hsame u hu.1]
                  exact max_le ha hu.2
          | modGate _ => cases hgp
        apply ih (acc ++ [acc0GateDepth acc g]) (by simp; omega)
        · intro w hw
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hsame w hw
        · intro d' hd'
          rcases List.mem_append.mp hd' with h1 | h2
          · exact hacc d' h1
          · rw [List.mem_singleton.mp h2]; exact hnew
        · exact fun g' hg' => hl g' (by simp [hg'])
        · exact fun g' hg' => hp g' (by simp [hg'])
        · exact hd
  exact hgen gs ds le_rfl (fun _ _ => rfl) (fun d hd => Nat.le_trans (hds d hd) (Nat.le_add_right _ _))
    hpre_len hgs_pure

private def gateRefsPrefix (bound : Nat) : ACC0GateOp → Prop
  | .const _ => True
  | .input _ => True
  | .neg w => w < bound
  | .andGate ws | .orGate ws => ∀ w ∈ ws, w < bound
  | .modGate _ => False

private theorem appendRefPrefixGates_spec {m : Nat} (totalVars D_prev : Nat)
    (pre gs : List ACC0GateOp)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hpre_dep : ∀ d ∈ acc0Depths pre, d ≤ D_prev)
    (hgs_ref : ∀ g ∈ gs, gateRefsPrefix pre.length g)
    (hgs_inp : ∀ g ∈ gs, match g with | .input i => i < totalVars | _ => True) :
    let res := pre ++ gs
    (∀ idx : Fin res.length, (res[idx.val]).valid totalVars idx.val = true) ∧
    (∀ d ∈ acc0Depths res, d ≤ D_prev + 1) ∧
    (∀ g ∈ gs, acc0GateIsPure g = true) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      ∀ k (hk : k < gs.length),
        lookup newVals (pre.length + k) = (gs[k]'hk).eval m x preVals) := by
  have hres_wf : ∀ idx : Fin (pre ++ gs).length,
      let res := pre ++ gs
      (res[idx.val]).valid totalVars idx.val = true := by
    intro ⟨i, hi⟩
    rw [List.length_append] at hi
    by_cases hip : i < pre.length
    · dsimp only
      rw [List.getElem_append_left hip]; exact hpre_wf ⟨i, hip⟩
    · have his : i - pre.length < gs.length := by omega
      dsimp only
      rw [List.getElem_append_right (Nat.not_lt.mp hip)]
      set g := gs[i - pre.length]'his
      have hg_ref := hgs_ref g (List.getElem_mem his)
      have hg_inp := hgs_inp g (List.getElem_mem his)
      cases hgc : g with
      | const _ => trivial
      | input idx => rw [hgc] at hg_inp; exact decide_eq_true hg_inp
      | neg w => rw [hgc] at hg_ref; dsimp only [gateRefsPrefix] at hg_ref; exact decide_eq_true (by omega)
      | andGate ws | orGate ws =>
          rw [hgc] at hg_ref; dsimp only [gateRefsPrefix] at hg_ref
          dsimp only [ACC0GateOp.valid]; rw [List.all_eq_true]
          intro w hw; exact decide_eq_true (Nat.lt_of_lt_of_le (hg_ref w hw) (Nat.not_lt.mp hip))
      | modGate _ => rw [hgc] at hg_ref; exact absurd hg_ref id
  have hpre_refs : ∀ g ∈ gs, ∀ s, s ∈ (match g with
      | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) →
      s < (acc0Depths pre).length ∧ (acc0Depths pre).getD s 0 ≤ D_prev := fun g hg s hs => by
    have hlen := acc0Depths_length pre; have href := hgs_ref g hg
    have hs_lt : s < pre.length := by
      cases g with
      | const _ | input _ => simp at hs
      | neg w => rw [List.mem_singleton.mp hs]; exact href
      | andGate ws | orGate ws => exact href s hs
      | modGate _ => exact absurd href id
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hpre_dep _ (List.getElem_mem (by omega))
  have hgs_pure_false : ∀ g ∈ gs, match g with | .modGate _ => False | _ => True := fun g hg => by
    have hr := hgs_ref g hg; cases g <;> trivial
  have hdep_res : ∀ d ∈ acc0Depths (pre ++ gs), d ≤ D_prev + 1 := by
    dsimp only [acc0Depths]; rw [List.foldl_append]
    exact acc0Depths_append_ref_step gs (acc0Depths pre) hpre_dep hpre_refs hgs_pure_false
  have hgs_pure : ∀ g ∈ gs, acc0GateIsPure g = true := fun g hg => by
    have hr := hgs_ref g hg; cases g <;> [rfl; rfl; rfl; rfl; rfl; exact absurd hr id]
  refine ⟨hres_wf, hdep_res, hgs_pure, fun x => ?_⟩
  have hgen : ∀ (l : List ACC0GateOp) (acc : List Bool),
      (∀ g ∈ l, gateRefsPrefix pre.length g) →
      pre.length ≤ acc.length →
      (∀ w < pre.length, lookup acc w = lookup (acc0EvalGates m x pre []) w) →
      ∀ k (hk : k < l.length),
        lookup (acc0EvalGates m x l acc) (acc.length + k) =
          (l[k]'hk).eval m x (acc0EvalGates m x pre []) := by
    intro l; induction l with
    | nil => intro acc _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
    | cons g l ih =>
        intro acc hl hacc_len hacc_pre k hk
        have hstep : acc0EvalGates m x (g :: l) acc =
            acc0EvalGates m x l (acc ++ [g.eval m x acc]) := rfl
        have hg_same : g.eval m x acc = g.eval m x (acc0EvalGates m x pre []) := by
          have hg_ref := hl g (by simp)
          cases g with
          | const _ | input _ => rfl
          | neg w =>
              dsimp only [ACC0GateOp.eval]
              rw [hacc_pre w hg_ref]
          | andGate ws =>
              dsimp only [ACC0GateOp.eval]
              apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true]
              exact ⟨fun h w hw => by rw [← hacc_pre w (hg_ref w hw)]; exact h w hw,
                fun h w hw => by rw [hacc_pre w (hg_ref w hw)]; exact h w hw⟩
          | orGate ws =>
              dsimp only [ACC0GateOp.eval]
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true]
              exact ⟨fun ⟨w, hw, hvw⟩ => ⟨w, hw, by rwa [← hacc_pre w (hg_ref w hw)]⟩,
                fun ⟨w, hw, hvw⟩ => ⟨w, hw, by rwa [hacc_pre w (hg_ref w hw)]⟩⟩
          | modGate _ => exact absurd hg_ref id
        rw [hstep]
        cases k with
        | zero =>
            rw [Nat.add_zero, lookup_acc0EvalGates_prefix (m := m) x l
              (acc ++ [g.eval m x acc]) (by simp)]
            dsimp only [lookup]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some, hg_same]
            rfl
        | succ k' =>
            have hk' : k' < l.length := Nat.lt_of_succ_lt_succ hk
            have hidx : acc.length + (k' + 1) = (acc ++ [g.eval m x acc]).length + k' := by
              rw [List.length_append, List.length_singleton]; omega
            rw [hidx]
            exact ih (acc ++ [g.eval m x acc]) (fun g' hg' => hl g' (by simp [hg']))
              (by simp; omega) (fun w hw => by
                dsimp only [lookup]; rw [List.getElem?_append_left (by omega)]; exact hacc_pre w hw)
              k' hk'
  have hpre_len_ev : (acc0EvalGates m x pre []).length = pre.length := by
    simpa using acc0EvalGates_length_pub x pre []
  rw [acc0EvalGates_append_step]
  refine ⟨fun w hw => lookup_acc0EvalGates_prefix (m := m) x gs _ (by omega), fun k hk => ?_⟩
  simpa only [hpre_len_ev] using hgen gs _ hgs_ref (by omega) (fun _ _ => rfl) k hk

/-- Single-block equality multi-circuit for element `a : M`: outputs `true` on `bs` (first
`encWidth M` bits) iff `decElem M bs = a`, with depth `≤ 2` and pure gates. -/
noncomputable def blockMatchMulti (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    {m : Nat} (a : M) : ACC0MultiCircuit m :=
  let b := encWidth M
  let pats := matchingPatterns M a
  let pre := posNegPre b
  let ands : List ACC0GateOp := pats.map fun bs =>
    .andGate ((List.range b).map fun j => if bs.getD j false then j else b + j)
  let outGate : ACC0GateOp := .orGate ((List.range pats.length).map fun i => 2 * b + i)
  { varCount := b
    gates := pre ++ ands ++ [outGate]
    outputs := [2 * b + pats.length] }

/-- Specification of `blockMatchMulti`: well-formed, single output, depth `≤ 2`, pure, constant
size `2 * encWidth M + 2 ^ encWidth M + 1`, and exact `decElem` semantics. -/
theorem blockMatchMulti_spec (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    {m : Nat} (a : M) :
    let C := blockMatchMulti (m := m) M a
    C.WellFormed ∧ C.varCount = encWidth M ∧ C.outputs.length = 1 ∧ C.depth ≤ 2 ∧
    C.gates.length ≤ 2 * encWidth M + 2 ^ encWidth M + 1 ∧ acc0MultiIsPure C ∧
    ∀ bs : Word, bs.length = encWidth M →
      C.eval bs = [decide (decElem M bs = a)] := by
  let b := encWidth M
  let pats := matchingPatterns M a
  let pre := posNegPre b
  let ands : List ACC0GateOp := pats.map fun bs =>
    .andGate ((List.range b).map fun j => if bs.getD j false then j else b + j)
  let outGate : ACC0GateOp := .orGate ((List.range pats.length).map fun i => 2 * b + i)
  have hpre_len : pre.length = 2 * b := posNegPre_length b
  have hpre_ands_len : (pre ++ ands).length = 2 * b + pats.length := by simp [List.length_append, hpre_len, ands]
  have hands_ref : ∀ g ∈ ands, gateRefsPrefix pre.length g := fun g hg => by
    obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hg; intro w hw; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hjb : j < b := List.mem_range.mp hj; rw [hpre_len]
    cases hcond : bs.getD j false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hjb b) (Nat.two_mul b).symm
    · simp only [↓reduceIte]; omega
  have hand_spec := appendRefPrefixGates_spec (m := m) b 0 pre ands (posNegPre_valid b) (posNegPre_depth_zero b)
    hands_ref (fun g hg => by obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hg; trivial)
  have hout_ref : gateRefsPrefix (pre ++ ands).length outGate := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; have hip : i < pats.length := List.mem_range.mp hi
    rw [hpre_ands_len]; omega
  have hout_spec := appendRefPrefixGates_spec (m := m) b 1 (pre ++ ands) [outGate] hand_spec.1 hand_spec.2.1
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact hout_ref)
    (fun g hg => by rw [List.mem_singleton.mp hg]; trivial)
  have hglen : (pre ++ ands ++ [outGate]).length = 2 * b + pats.length + 1 := by
    rw [List.length_append, List.length_singleton, hpre_ands_len]
  have hwf : (blockMatchMulti (m := m) M a).WellFormed :=
    ⟨fun o ho => by
      dsimp only [blockMatchMulti] at ho ⊢; rw [List.mem_singleton.mp ho, hglen]; dsimp only [b, pats]; omega,
     hout_spec.1⟩
  have hdep : (blockMatchMulti (m := m) M a).depth ≤ 2 :=
    foldl_max_le_bound _ 2 hout_spec.2.1
  have hpure : acc0MultiIsPure (blockMatchMulti (m := m) M a) := fun g hg => by
    dsimp only [blockMatchMulti] at hg; rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact posNegPre_isPure b g h1a
      · exact hand_spec.2.2.1 g h1b
    · rw [List.mem_singleton.mp h2]; rfl
  refine ⟨hwf, rfl, rfl, hdep, ?_, hpure, fun bs hbs => ?_⟩
  · have hp := matchingPatterns_length_le M a
    change (pre ++ ands ++ [outGate]).length ≤ 2 * b + 2 ^ b + 1
    rw [hglen]; dsimp only [b, pats]; omega
  · dsimp only [ACC0MultiCircuit.eval, blockMatchMulti]
    change [lookup (acc0EvalGates m bs (pre ++ ands ++ [outGate]) []) (2 * b + pats.length)] =
      [decide (decElem M bs = a)]
    congr 1
    have hout_ev := (hout_spec.2.2.2 bs).2 0 (by simp)
    rw [hpre_ands_len, Nat.add_zero] at hout_ev; rw [hout_ev]
    dsimp only [outGate, List.getElem_cons_zero, ACC0GateOp.eval]
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
    have hpre_ev := posNegPre_eval (m := m) bs b
    have hand_eval : ∀ i (hi : i < pats.length),
        lookup (acc0EvalGates m bs (pre ++ ands) []) (2 * b + i) = decide (bs = pats[i]'hi) := fun i hi => by
      have ha := (hand_spec.2.2.2 bs).2 i (by dsimp only [ands]; rw [List.length_map]; exact hi)
      rw [hpre_len] at ha; rw [ha]; dsimp only [ands]; rw [List.getElem_map]; dsimp only [ACC0GateOp.eval]
      apply Bool.eq_iff_iff.mpr; rw [List.all_eq_true]
      let pat := pats[i]'hi
      have hplen : pat.length = b := matchingPatterns_elem_length M (List.getElem_mem hi)
      constructor
      · intro hall; simp only [decide_eq_true_eq]; apply List.ext_getElem?; intro j
        by_cases hj : j < b
        · have hj1 := hall (if pat.getD j false then j else b + j)
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
          have hbv : lookup bs j = pat.getD j false := by
            split_ifs at hj1 with hbit
            · rw [hpre_ev.2.1 j hj] at hj1; exact hj1.trans hbit.symm
            · rw [hpre_ev.2.2 j hj] at hj1
              have hf : pat.getD j false = false := Bool.eq_false_iff.mpr hbit
              cases hlu : lookup bs j <;> simp_all
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [hplen]; exact hj)]
          congr 1
          have h1 : lookup bs j = bs[j]'(by omega) := by
            dsimp only [lookup]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact h1.symm.trans (hbv.trans (getD_getElem pat false (by rw [hplen]; exact hj)))
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hplen]; exact Nat.not_lt.mp hj)]
      · intro heq_b; have hbeq : bs = pat := of_decide_eq_true heq_b; intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw; have hjb : j < b := List.mem_range.mp hj
        split_ifs with hbit
        · rw [hpre_ev.2.1 j hjb, hbeq]; dsimp only [lookup]; rw [← List.getD_eq_getElem?_getD]; exact hbit
        · rw [hpre_ev.2.2 j hjb, hbeq]; dsimp only [lookup]; rw [← List.getD_eq_getElem?_getD]
          have hf : pat.getD j false = false := Bool.eq_false_iff.mpr hbit; rw [hf]; rfl
    constructor
    · rintro ⟨w, hw_mem, hw_val⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw_mem
      have hip : i < pats.length := List.mem_range.mp hi
      rw [hand_eval i hip] at hw_val
      have hbeq : bs = pats[i]'hip := of_decide_eq_true hw_val
      have hmem : bs ∈ pats := hbeq ▸ List.getElem_mem hip
      exact decide_eq_true ((matchingPatterns_mem_iff M a bs).mp hmem).2
    · intro hdec
      have hmem : bs ∈ pats :=
        (matchingPatterns_mem_iff M a bs).mpr ⟨hbs, of_decide_eq_true hdec⟩
      obtain ⟨i, hi, heq_i⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨2 * b + i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        by rw [hand_eval i hi, heq_i]; simp⟩

/-- Appends parallel `blockMatchMulti M` decoders for `r` input blocks of width `encWidth M`. -/
noncomputable def blockMatchLayer (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    {m : Nat} (pre : List ACC0GateOp) (blockWire : Nat → Nat → WireSrc) (r : Nat) :
    List ACC0GateOp × (Nat → M → Nat) :=
  let K := Fintype.card M
  let tasks := (List.range (r * K)).map fun idx =>
    (blockMatchMulti (m := m) M
      ((Fintype.equivFin M).symm ⟨idx % K, Nat.mod_lt _ Fintype.card_pos⟩),
     blockWire (idx / K))
  let res := appendParallelListACC0 pre tasks
  (res.1, fun t a => res.2.getD (t * K + (Fintype.equivFin M a).val) 0)

/-- Specification of `blockMatchLayer`. -/
theorem blockMatchLayer_spec (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    {m : Nat} (totalVars D_prev : Nat) (pre : List ACC0GateOp)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hpre_dep : ∀ d ∈ acc0Depths pre, d ≤ D_prev)
    (blockWire : Nat → Nat → WireSrc) (r : Nat)
    (hbw : ∀ t < r, ∀ j < encWidth M, (blockWire t j).valid totalVars pre.length) :
    let res := blockMatchLayer (m := m) M pre blockWire r
    let b := encWidth M
    let K := Fintype.card M
    pre.length ≤ res.1.length ∧
    res.1.length ≤ pre.length + r * (K * (3 * b + 2 ^ b + 1)) ∧
    (∀ t < r, ∀ a : M, res.2 t a < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_prev + 2) ∧
    ((∀ g ∈ pre, acc0GateIsPure g = true) → ∀ g ∈ res.1, acc0GateIsPure g = true) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      ∀ t < r, ∀ a : M,
        lookup newVals (res.2 t a) =
          decide (decElem M ((List.range b).map fun j => (blockWire t j).eval x preVals) = a)) := by
  let b := encWidth M; let K := Fintype.card M
  have hK_pos : 0 < K := Fintype.card_pos
  let tasks := (List.range (r * K)).map fun idx =>
    (blockMatchMulti (m := m) M ((Fintype.equivFin M).symm ⟨idx % K, Nat.mod_lt _ hK_pos⟩),
     blockWire (idx / K))
  have htasks : ∀ u ∈ tasks,
      u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ 2 ∧
      (∀ j < u.1.varCount, (u.2 j).valid totalVars pre.length) := fun u hu => by
    obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hu
    have hdiv_lt : idx / K < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx_mem)
    have hm := blockMatchMulti_spec (m := m) M ((Fintype.equivFin M).symm ⟨idx % K, Nat.mod_lt _ hK_pos⟩)
    exact ⟨hm.1, hm.2.2.1, hm.2.2.2.1, fun j hj => by rw [hm.2.1] at hj; exact hbw (idx / K) hdiv_lt j hj⟩
  have hspec := appendParallelListACC0_spec (m := m) totalVars D_prev 2 pre hpre_wf hpre_dep tasks htasks
  set res := appendParallelListACC0 pre tasks
  have hidx_lt : ∀ t < r, ∀ a : M, t * K + (Fintype.equivFin M a).val < r * K := fun t ht a => by
    have ha := (Fintype.equivFin M a).isLt
    have hmul : (t + 1) * K ≤ r * K := Nat.mul_le_mul_right K ht; rw [Nat.succ_mul] at hmul; omega
  have hlen_res2 : res.2.length = r * K := by
    rw [hspec.2.2.2.2.1]; dsimp only [tasks]; simp [List.length_map, List.length_range]
  refine ⟨hspec.1, ?_, fun t ht a => ?_, hspec.2.2.1, hspec.2.2.2.2.2.1, fun hpre_p => ?_, fun x => ?_⟩
  · dsimp only [blockMatchLayer]; rw [hspec.2.2.2.1]
    have hper : ∀ u ∈ tasks, u.1.varCount + u.1.gates.length ≤ 3 * b + 2 ^ b + 1 := fun u hu => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hu
      have hm := blockMatchMulti_spec (m := m) M ((Fintype.equivFin M).symm ⟨idx % K, Nat.mod_lt _ hK_pos⟩)
      have h1 := hm.2.1; have h2 := hm.2.2.2.2.1; dsimp only [b] at h1 h2 ⊢; omega
    have hsum := sum_map_le_mul_const tasks (fun u => u.1.varCount + u.1.gates.length) (3 * b + 2 ^ b + 1) hper
    have htlen : tasks.length = r * K := by simp [tasks, List.length_map, List.length_range]
    rw [htlen, Nat.mul_assoc] at hsum; dsimp only [b, K] at hsum ⊢; omega
  · have hi := hidx_lt t ht a
    have hmem : res.2.getD (t * K + (Fintype.equivFin M a).val) 0 ∈ res.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    exact hspec.2.1 _ hmem
  · apply appendParallelListACC0_isPure pre tasks hpre_p; intro u hu
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hu; exact (blockMatchMulti_spec (m := m) M _).2.2.2.2.2.1
  · refine ⟨(hspec.2.2.2.2.2.2 x).1, fun t ht a => ?_⟩
    have hi := hidx_lt t ht a; have ha_lt := (Fintype.equivFin M a).isLt
    let idx := t * K + (Fintype.equivFin M a).val
    have hdiv : idx / K = t := by
      dsimp only [idx]; rw [Nat.mul_comm t K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt ha_lt, Nat.add_zero]
    have hmod : idx % K = (Fintype.equivFin M a).val := by
      dsimp only [idx]; rw [Nat.mul_comm t K, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
    have hget : res.2.getD idx 0 = res.2[idx]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    dsimp only [blockMatchLayer]; rw [show (appendParallelListACC0 pre _).2 = res.2 from rfl, hget]
    have hidx_tasks : idx < tasks.length := by dsimp only [tasks]; rw [List.length_map, List.length_range]; exact hi
    have hmap := congrArg (fun l => l[idx]?) (hspec.2.2.2.2.2.2 x).2
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      List.getElem?_map, List.getElem?_eq_getElem hidx_tasks, Option.map_some] at hmap
    change lookup (acc0EvalGates m x res.1 []) (res.2[idx]'(by omega)) = _; rw [Option.some.inj hmap]
    have htask_elem : tasks[idx]'hidx_tasks = (blockMatchMulti (m := m) M a, blockWire t) := by
      dsimp only [tasks]; rw [List.getElem_map, List.getElem_range]
      simp only [hdiv, hmod, Fin.eta, Equiv.symm_apply_apply]
    simp only [htask_elem]
    have hm := blockMatchMulti_spec (m := m) M a
    have hev := hm.2.2.2.2.2.2
      (evalWireSrcWord x (acc0EvalGates m x pre []) b (blockWire t)) (by simp [evalWireSrcWord, b])
    rw [show (blockMatchMulti (m := m) M a).varCount = b from hm.2.1, hev]; rfl

private theorem wordProblemAt_via_blockTranslate
    {m : Nat} {pure : Bool}
    (M₁ M₂ : Type*) [Monoid M₁] [Fintype M₁] [DecidableEq M₁]
    [Monoid M₂] [Fintype M₂] [DecidableEq M₂]
    (hwp₂ : WordProblemComputable m pure M₂)
    (idxFn : Nat → Nat → Nat)
    (hidxFn : ∀ r t', t' < r → idxFn r t' < r)
    (phi : M₁ → M₂)
    (acceptList : List M₂)
    (target₁ : M₁)
    (hequiv : ∀ ms : List M₁,
      ms.prod = target₁ ↔
        ((List.range ms.length).map fun t' => phi (ms.getD (idxFn ms.length t') 1)).prod ∈ acceptList) :
    InACC0Cond m pure (wordProblemAt M₁ target₁) := by
  classical
  have hwp₂' : ∀ y : M₂, InACC0Cond m pure (wordProblemAt M₂ y) := hwp₂
  choose d_t A_t k_t C_t hwf_t hvc_t hdep_t hsz_t hpure_t hev_t using hwp₂'
  let b₁ := encWidth M₁
  let b₂ := encWidth M₂
  let K₁ := Fintype.card M₁
  let dMax := Finset.univ.sup d_t
  let A_tMax := Finset.univ.sup A_t
  let k_tMax := Finset.univ.sup k_t
  let elems₁ : List M₁ := Finset.univ.toList
  let bw (n : Nat) : Nat → Nat → WireSrc := fun t j => .input (t * b₁ + j)
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let r := n / b₁
    let bm := blockMatchLayer (m := m) M₁ [] (bw n) r
    let baseTrans := bm.1.length
    let transGates : List ACC0GateOp := (List.range (r * b₂)).map fun k =>
      let t' := k / b₂
      let j' := k % b₂
      .orGate ((elems₁.filter fun a => (encElem M₂ (phi a)).getD j' false).map
        fun a => bm.2 (idxFn r t') a)
    let afterTrans := bm.1 ++ transGates
    let inp₂ : Nat → WireSrc := fun k => .wire (baseTrans + k)
    let tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      acceptList.map fun y => (acc0CircuitToMulti (C_t y (r * b₂)), inp₂)
    let res := appendParallelListACC0 afterTrans tasks
    { varCount := n, gates := res.1 ++ [.orGate res.2], output := res.1.length }
  let perBlock₁ := K₁ * (3 * b₁ + 2 ^ b₁ + 1)
  let C_poly : Nat := perBlock₁ + b₂ + acceptList.length * (b₂ + A_tMax * (b₂ + 2) ^ k_tMax) + 2
  have hstages : ∀ n : Nat,
      let C := buildCircuit n
      C.WellFormed ∧ C.depth ≤ dMax + 4 ∧ C.gates.length ≤ C_poly * (n + 2) ^ (k_tMax + 1) ∧
      (pure = true → ∀ g ∈ C.gates, acc0GateIsPure g = true) ∧
      (∀ x ∈ wordsOfLen n, C.eval x = wordProblemAt M₁ target₁ x) := by
    intro n
    set r := n / b₁
    have hbw_v : ∀ t < r, ∀ j < b₁, (bw n t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hmul : (t + 1) * b₁ ≤ r * b₁ := Nat.mul_le_mul_right b₁ ht
      have hrb : r * b₁ ≤ n := Nat.div_mul_le_self n b₁
      rw [Nat.succ_mul] at hmul; omega
    have hbm := blockMatchLayer_spec (m := m) M₁ n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) (bw n) r hbw_v
    set bm := blockMatchLayer (m := m) M₁ [] (bw n) r
    set transGates : List ACC0GateOp := (List.range (r * b₂)).map fun k =>
      .orGate ((elems₁.filter fun a => (encElem M₂ (phi a)).getD (k % b₂) false).map
        fun a => bm.2 (idxFn r (k / b₂)) a)
    have htrans_ref : ∀ g ∈ transGates, gateRefsPrefix bm.1.length g := by
      intro g hg; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have ht' : k / b₂ < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hk)
      intro w hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
      exact hbm.2.2.1 _ (hidxFn r _ ht') a
    have htrans := appendRefPrefixGates_spec (m := m) n 2 bm.1 transGates
      hbm.2.2.2.1 hbm.2.2.2.2.1 htrans_ref (fun g hg => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
    set afterTrans := bm.1 ++ transGates
    set inp₂ : Nat → WireSrc := fun k => .wire (bm.1.length + k)
    set tasks := acceptList.map fun y => (acc0CircuitToMulti (C_t y (r * b₂)), inp₂)
    have htasks : ∀ u ∈ tasks,
        u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ dMax ∧
        (∀ j < u.1.varCount, (u.2 j).valid n afterTrans.length) := fun u hu => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
      have hm := acc0CircuitToMulti_spec (C_t y (r * b₂)) (hwf_t y (r * b₂))
      refine ⟨hm.1, hm.2.2.1, Nat.le_trans (by rw [hm.2.2.2.1]; exact hdep_t y _) (fin_sup_le d_t y), fun k hk => ?_⟩
      rw [hm.2.1, hvc_t y (r * b₂)] at hk; dsimp only [WireSrc.valid]
      rw [List.length_append, List.length_map, List.length_range]; omega
    have hspec := appendParallelListACC0_spec (m := m) n 3 dMax afterTrans htrans.1 htrans.2.1 tasks htasks
    set res := appendParallelListACC0 afterTrans tasks
    have hwf : (buildCircuit n).WellFormed := by
      refine ⟨by simp [buildCircuit], acc0Valid_snoc n _ _ hspec.2.2.1 ?_⟩
      dsimp only [ACC0GateOp.valid]; rw [List.all_eq_true]; exact fun o ho => decide_eq_true (hspec.2.1 o ho)
    have hdep : (buildCircuit n).depth ≤ dMax + 4 :=
      acc0Circuit_depth_snoc_le res.1 res.2 (dMax + 3) (fun d hd => by have := hspec.2.2.2.2.2.1 d hd; omega) false
    have hsz : (buildCircuit n).gates.length ≤ C_poly * (n + 2) ^ (k_tMax + 1) := by
      dsimp only [buildCircuit]; rw [List.length_append, List.length_singleton, hspec.2.2.2.1]
      have hbm_len : bm.1.length ≤ r * perBlock₁ := by simpa [perBlock₁] using hbm.2.1
      have htrans_len : transGates.length = r * b₂ := by simp [transGates]
      have hr_le : r ≤ n + 2 := Nat.le_trans (Nat.div_le_self n b₁) (by omega)
      let deg := k_tMax + 1
      have hr_pow : r ≤ (n + 2) ^ deg := Nat.le_trans hr_le
        (Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)))
      have hpow_pos : 1 ≤ (n + 2) ^ deg := Nat.pow_pos (by omega)
      have htask_sz : ∀ u ∈ tasks,
          u.1.varCount + u.1.gates.length ≤ (b₂ + A_tMax * (b₂ + 2) ^ k_tMax) * (n + 2) ^ deg := by
        intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
        exact poly_task_sz_bound (C_t y (r * b₂)) (hwf_t y _) r b₂ r n (A_t y) A_tMax (k_t y) k_tMax deg
          (hvc_t y _) (hsz_t y _) le_rfl hr_le hr_pow (fin_sup_le A_t y) (fin_sup_le k_t y) (by dsimp [deg]; omega)
      have hsum := sum_map_le_mul_const tasks (fun u => u.1.varCount + u.1.gates.length) _ htask_sz
      have htlen : tasks.length = acceptList.length := by simp [tasks]
      rw [htlen] at hsum
      have h1 : bm.1.length ≤ perBlock₁ * (n + 2) ^ deg := by
        rw [Nat.mul_comm perBlock₁]; exact le_trans hbm_len (Nat.mul_le_mul_right _ hr_pow)
      have h2 : transGates.length ≤ b₂ * (n + 2) ^ deg := by
        rw [htrans_len, Nat.mul_comm b₂]; exact Nat.mul_le_mul_right _ hr_pow
      dsimp only [afterTrans, C_poly]; rw [List.length_append]
      calc bm.1.length + transGates.length + (tasks.map fun u => u.1.varCount + u.1.gates.length).sum + 1
          ≤ perBlock₁ * (n + 2) ^ deg + b₂ * (n + 2) ^ deg +
            acceptList.length * ((b₂ + A_tMax * (b₂ + 2) ^ k_tMax) * (n + 2) ^ deg) + 2 * (n + 2) ^ deg := by omega
        _ = _ := by ring
    have hpure_ok : pure = true → ∀ g ∈ (buildCircuit n).gates, acc0GateIsPure g = true := fun hp g hg => by
      dsimp only [buildCircuit] at hg; rcases List.mem_append.mp hg with h1 | h2
      · apply appendParallelListACC0_isPure _ _ _ _ g h1
        · intro g' hg'; rcases List.mem_append.mp hg' with ha | hb
          · exact hbm.2.2.2.2.2.1 (fun _ h => by cases h) g' ha
          · exact htrans.2.2.1 g' hb
        · intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact fun g' hg' => hpure_t y hp (r * b₂) g' hg'
      · rw [List.mem_singleton.mp h2]; rfl
    refine ⟨hwf, hdep, hsz, hpure_ok, fun x hx => ?_⟩
    dsimp only [buildCircuit, ACC0Circuit.eval]; have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    set resVals := acc0EvalGates m x res.1 []
    rw [acc0EvalGates_snoc_lookup x res.1 (.orGate res.2)]; dsimp only [ACC0GateOp.eval]
    set ms := decodeBlocks M₁ x
    have hms_len : ms.length = r := by dsimp only [ms, decodeBlocks, r]; rw [hlen_x, List.length_map, List.length_range]
    let mapped := (List.range r).map fun t' => phi (ms.getD (idxFn r t') 1)
    have hmapped_len : (mapped.map (encElem M₂)).flatten.length = r * b₂ := by
      rw [flatten_encElem_length]; simp [mapped, b₂]
    have hbm_ev := (hbm.2.2.2.2.2.2 x).2; have htrans_ev := htrans.2.2.2 x
    have hword : evalWireSrcWord x (acc0EvalGates m x afterTrans []) (r * b₂) inp₂ =
        (mapped.map (encElem M₂)).flatten := by
      have hb2_pos : 0 < b₂ := encWidth_pos M₂
      apply List.ext_getElem?; intro k; by_cases hk : k < r * b₂
      · have ht' : k / b₂ < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj' : k % b₂ < b₂ := Nat.mod_lt _ hb2_pos
        dsimp only [evalWireSrcWord]; rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]
        have hidx_eq : k = (k / b₂) * b₂ + k % b₂ := (Nat.div_add_mod' k b₂).symm
        have hflat := flatten_encElem_getElem? M₂ mapped (k / b₂) (k % b₂) (by simp [mapped, ht']) hj'
        rw [← hidx_eq] at hflat; rw [hflat, List.getElem?_eq_getElem (by rw [encElem_length]; exact hj')]
        dsimp only [mapped]; rw [List.getElem_map, List.getElem_range]; congr 1; dsimp only [inp₂, WireSrc.eval]
        have hk_trans : k < transGates.length := by simp [transGates, hk]
        rw [htrans_ev.2 k hk_trans, List.getElem_map, List.getElem_range]; dsimp only [ACC0GateOp.eval]
        apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
        let t_src := idxFn r (k / b₂); have ht_src : t_src < r := hidxFn r (k / b₂) ht'; let cur := ms.getD t_src 1
        have hcur_eq : decElem M₁ ((List.range b₁).map fun j => (bw n t_src j).eval x []) = cur := by
          dsimp only [cur, ms, decodeBlocks]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hlen_x]; exact ht_src),
            Option.map_some, Option.getD_some]; rfl
        constructor
        · rintro ⟨w, hw_mem, hw_val⟩; obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hw_mem
          have ha_f := (List.mem_filter.mp ha_mem).2
          have hbm1 : lookup (acc0EvalGates m x bm.1 []) (bm.2 t_src a) =
              decide (decElem M₁ ((List.range b₁).map fun j => (bw n t_src j).eval x []) = a) := hbm_ev t_src ht_src a
          rw [hbm1, hcur_eq] at hw_val; rw [← of_decide_eq_true hw_val] at ha_f
          rwa [getD_getElem _ _ (by rw [encElem_length]; exact hj')] at ha_f
        · intro hbit
          refine ⟨bm.2 t_src cur, List.mem_map.mpr ⟨cur, List.mem_filter.mpr
            ⟨Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩, rfl⟩, ?_⟩
          · rw [getD_getElem _ _ (by rw [encElem_length]; exact hj')]; exact hbit
          · have hbm1 : lookup (acc0EvalGates m x bm.1 []) (bm.2 t_src cur) =
                decide (decElem M₁ ((List.range b₁).map fun j => (bw n t_src j).eval x []) = cur) :=
              hbm_ev t_src ht_src cur
            rw [hbm1, hcur_eq]; simp
      · have hn1 : (evalWireSrcWord x (acc0EvalGates m x afterTrans []) (r * b₂) inp₂).length ≤ k := by
          simp [evalWireSrcWord, Nat.not_lt.mp hk]
        have hn2 : (mapped.map (encElem M₂)).flatten.length ≤ k := by rw [hmapped_len]; exact Nat.not_lt.mp hk
        dsimp only [evalWireSrcWord]
        rw [List.getElem?_eq_none (by simpa [evalWireSrcWord] using hn1), List.getElem?_eq_none hn2]
    have htask_ev : ∀ y : M₂,
        lookup ((acc0CircuitToMulti (C_t y (r * b₂))).eval
          (evalWireSrcWord x (acc0EvalGates m x afterTrans []) (acc0CircuitToMulti (C_t y (r * b₂))).varCount inp₂)) 0 =
        decide (mapped.prod = y) := fun y => by
      have hm := acc0CircuitToMulti_spec (C_t y (r * b₂)) (hwf_t y (r * b₂))
      rw [hm.2.1, hvc_t y (r * b₂), hword]; have hm_ev := hm.2.2.2.2.2 (mapped.map (encElem M₂)).flatten
      dsimp only [acc0CircuitToMulti] at hm_ev ⊢; rw [hm_ev]
      dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
      rw [hev_t y (r * b₂) _ ((mem_wordsOfLen_iff _ _).mpr hmapped_len)]
      dsimp only [wordProblemAt]; rw [decodeBlocks_flatten_encElem]
    have hany : res.2.any (lookup resVals) = acceptList.any fun y => decide (mapped.prod = y) :=
      parallel_any_eval x (acc0EvalGates m x afterTrans []) resVals res.2 acceptList
        (fun y => C_t y (r * b₂)) inp₂ (fun y => decide (mapped.prod = y))
        (hspec.2.2.2.2.2.2 x).2 (fun y _ => htask_ev y)
    rw [hany]; apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
    dsimp only [wordProblemAt]; simp only [decide_eq_true_eq]
    have heqv := hequiv ms; rw [hms_len] at heqv; rw [heqv]
    exact ⟨fun ⟨y, hy_acc, hy_eq⟩ => hy_eq ▸ hy_acc, fun hm_mem => ⟨mapped.prod, hm_mem, rfl⟩⟩
  exact ⟨dMax + 4, C_poly, k_tMax + 1, buildCircuit, fun n => (hstages n).1, fun _ => rfl, fun n => (hstages n).2.1,
    fun n => (hstages n).2.2.1, fun hp n => (hstages n).2.2.2.1 hp, fun n x hx => (hstages n).2.2.2.2 x hx⟩

/-- Divisibility preserves `WordProblemComputable` in `ACC⁰[m]` and pure `AC⁰`. -/
theorem wordProblemComputable_of_divides {m : Nat} {pure : Bool}
    {M₁ M₂ : Type*} [Monoid M₁] [Fintype M₁] [DecidableEq M₁]
    [Monoid M₂] [Fintype M₂] [DecidableEq M₂]
    (d : MonoidDiv M₁ M₂) (h₂ : WordProblemComputable m pure M₂) :
    WordProblemComputable m pure M₁ := by
  classical
  intro target₁
  let sec : M₁ → d.sub := fun a => Classical.choose (d.surj a)
  let phi : M₁ → M₂ := fun a => (sec a).1
  let acceptList : List M₂ := Finset.univ.toList.filter fun y =>
    if hy : y ∈ d.sub then d.hom ⟨y, hy⟩ = target₁ else false
  refine wordProblemAt_via_blockTranslate M₁ M₂ h₂ (fun _ t => t) (fun _ _ h => h) phi acceptList target₁ (fun ms => ?_)
  have hmap_eq : (List.range ms.length).map (fun t' => phi (ms.getD t' 1)) = ms.map phi := by
    apply List.ext_getElem?; intro t; by_cases ht : t < ms.length
    · simp [ht, List.getD_eq_getElem?_getD]
    · simp [Nat.not_lt.mp ht]
  rw [hmap_eq]
  have hmem_sub : (ms.map phi).prod ∈ d.sub := d.sub.list_prod_mem fun y hy => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact (sec a).2
  have hhom_prod : d.hom ⟨(ms.map phi).prod, hmem_sub⟩ = ms.prod := by
    have hcoe : ∀ xs : List M₁, ((xs.map sec).prod : M₂) = (xs.map phi).prod := fun xs => by
      induction xs with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, phi]; rw [ih]
    have hhom1 : d.hom ⟨(ms.map phi).prod, hmem_sub⟩ = d.hom (ms.map sec).prod :=
      congrArg d.hom (Subtype.ext (hcoe ms).symm)
    have hcomp : d.hom ∘ sec = id := funext fun a => Classical.choose_spec (d.surj a)
    rw [hhom1, map_list_prod, List.map_map, hcomp, List.map_id]
  dsimp only [acceptList]; rw [List.mem_filter]; constructor
  · intro hm
    exact ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
      by simp only [hmem_sub, ↓reduceDIte, decide_eq_true (hhom_prod.trans hm)]⟩
  · rintro ⟨_, hcond⟩; simp only [hmem_sub, ↓reduceDIte] at hcond; exact hhom_prod.symm.trans (of_decide_eq_true hcond)

/- Fintype instance on the opposite monoid `Mᵐᵒᵖ`. -/
noncomputable instance instFintypeMulOpposite {M : Type*} [Fintype M] : Fintype Mᵐᵒᵖ :=
  Fintype.ofEquiv M MulOpposite.opEquiv

/-- Reversing the monoid operation preserves `WordProblemComputable` in `ACC⁰[m]` and pure `AC⁰`. -/
theorem wordProblemComputable_op {m : Nat} {pure : Bool}
    {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (h : WordProblemComputable m pure M) : WordProblemComputable m pure Mᵐᵒᵖ := by
  intro target
  refine wordProblemAt_via_blockTranslate Mᵐᵒᵖ M h (fun r t' => r - 1 - t')
    (fun r t' ht' => by omega) MulOpposite.unop [MulOpposite.unop target] target (fun ms => ?_)
  have hmap_rev : ((List.range ms.length).map fun t' =>
      MulOpposite.unop (ms.getD (ms.length - 1 - t') 1)) = ms.reverse.map MulOpposite.unop := by
    apply List.ext_getElem?; intro t; by_cases ht : t < ms.length
    · rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; exact ht), Option.map_some, List.getElem_reverse,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · simp [Nat.not_lt.mp ht]
  rw [hmap_rev, List.mem_singleton]
  have hunop_prod : ∀ l : List Mᵐᵒᵖ, (l.reverse.map MulOpposite.unop).prod = MulOpposite.unop l.prod := fun l => by
    induction l with
    | nil => simp
    | cons a rest ih => simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, MulOpposite.unop_mul]
  rw [hunop_prod ms]; exact ⟨fun h => by rw [h], fun h => MulOpposite.unop_injective h⟩

private theorem wreath_list_prod_top {Top Base : Type*} [Monoid Top] [Monoid Base] :
    ∀ ms : List (WreathProd Top Base), ms.prod.top = (ms.map WreathProd.top).prod
  | [] => rfl
  | m :: ms => by
      have hmul : (m * ms.prod).top = m.top * ms.prod.top := rfl
      rw [List.prod_cons, hmul, wreath_list_prod_top ms, List.map_cons, List.prod_cons]

private theorem wreath_list_prod_base {Top Base : Type*} [Monoid Top] [Monoid Base] :
    ∀ (ms : List (WreathProd Top Base)) (q : Top),
      ms.prod.base q =
        ((List.range ms.length).map fun t =>
          (ms.getD t 1).base (q * ((ms.take t).map WreathProd.top).prod)).prod
  | [], q => rfl
  | m :: ms, q => by
      have hmul : (m * ms.prod).base q = m.base q * ms.prod.base (q * m.top) := rfl
      rw [List.prod_cons, hmul, wreath_list_prod_base ms (q * m.top)]
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons,
        List.take_zero, List.map_nil, List.prod_nil, mul_one, List.getD_cons_zero]
      congr 1
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      dsimp only [Function.comp_def]
      rw [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc]

private theorem tripleIdx_spec (B C a b c : Nat) (hb : b < B) (hc : c < C) :
    let idx := a * (B * C) + b * C + c
    idx < (a + 1) * (B * C) ∧ idx / (B * C) = a ∧
      (idx % (B * C)) / C = b ∧ (idx % (B * C)) % C = c := by
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hBC : 0 < B * C := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hb) hC
  have hrem_lt : b * C + c < B * C := by
    have hm := Nat.mul_le_mul_right C hb; rw [Nat.succ_mul] at hm; omega
  have heq : a * (B * C) + b * C + c = (B * C) * a + (b * C + c) := by ring
  refine ⟨by rw [Nat.succ_mul]; omega, ?_, ?_, ?_⟩
  · rw [heq, Nat.mul_add_div hBC, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt, Nat.mul_comm b C,
      Nat.mul_add_div hC, Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt, Nat.mul_comm b C,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Wreath-product layering theorem (BT88 Lemma): `WordProblemComputable` is closed under
wreath products `WreathProd Top Base` in both `ACC⁰[m]` and pure `AC⁰`. -/
theorem wordProblemComputable_wreath {m : Nat} {pure : Bool}
    (Top Base : Type*)
    [Monoid Top] [Fintype Top] [DecidableEq Top]
    [Monoid Base] [Fintype Base] [DecidableEq Base]
    (hTop : WordProblemComputable m pure Top) (hBase : WordProblemComputable m pure Base) :
    WordProblemComputable m pure (WreathProd Top Base) := by
  classical
  let W := WreathProd Top Base
  intro target
  choose dT AT kT CT hwfT hvcT hdepT hszT hpureT hevT using hTop
  choose dB AB kB CB hwfB hvcB hdepB hszB hpureB hevB using hBase
  let bW := encWidth W; let bT := encWidth Top; let bB := encWidth Base
  let KW := Fintype.card W; let KT := Fintype.card Top
  have hbT_pos : 0 < bT := encWidth_pos Top
  have hbB_pos : 0 < bB := encWidth_pos Base
  have hKW_pos : 0 < KW := Fintype.card_pos
  have hKT_pos : 0 < KT := Fintype.card_pos
  let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top
  let dMaxT := Finset.univ.sup dT; let ATMax := Finset.univ.sup AT; let kTMax := Finset.univ.sup kT
  let dMaxB := Finset.univ.sup dB; let ABMax := Finset.univ.sup AB; let kBMax := Finset.univ.sup kB
  let elemsW : List W := Finset.univ.toList
  let pairList : List (Top × W) := Finset.univ.toList ×ˢ elemsW
  let bw (n : Nat) : Nat → Nat → WireSrc := fun t j => .input (t * bW + j)
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let r := n / bW
    let bm := blockMatchLayer (m := m) W [] (bw n) r
    let topGates : List ACC0GateOp := (List.range (r * bT)).map fun k =>
      .orGate ((elemsW.filter fun w => (encElem Top w.top).getD (k % bT) false).map
        fun w => bm.2 (k / bT) w)
    let afterTop := bm.1 ++ topGates
    let prefInp : Nat → WireSrc := fun k => .wire (bm.1.length + k)
    let prefTasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      ((List.range (r * KT)).map fun idx =>
        (acc0CircuitToMulti (CT (eT.symm ⟨idx % KT, Nat.mod_lt _ hKT_pos⟩) ((idx / KT) * bT)),
         prefInp)) ++ [(acc0CircuitToMulti (CT target.top (r * bT)), prefInp)]
    let prefRes := appendParallelListACC0 afterTop prefTasks
    let prefW (t : Nat) (u : Top) : Nat := prefRes.2.getD (t * KT + (eT u).val) 0
    let pairAnds : List ACC0GateOp := (List.range (r * (KT * KW))).map fun idx =>
      let t := idx / (KT * KW); let rem := idx % (KT * KW)
      let u := eT.symm ⟨rem / KW, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hKT_pos hKW_pos))⟩
      let w := eW.symm ⟨rem % KW, Nat.mod_lt _ hKW_pos⟩
      .andGate [prefW t u, bm.2 t w]
    let afterPairs := prefRes.1 ++ pairAnds
    let pairW (t : Nat) (u : Top) (w : W) : Nat :=
      prefRes.1.length + (t * (KT * KW) + (eT u).val * KW + (eW w).val)
    let baseBits : List ACC0GateOp := (List.range (KT * (r * bB))).map fun idx =>
      let q := eT.symm ⟨(idx / (r * bB)) % KT, Nat.mod_lt _ hKT_pos⟩
      let k := idx % (r * bB); let t := k / bB; let j := k % bB
      .orGate ((pairList.filter fun p => (encElem Base (p.2.base (q * p.1))).getD j false).map
        fun p => pairW t p.1 p.2)
    let afterBaseBits := afterPairs ++ baseBits
    let baseTasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      (List.range KT).map fun qIdx =>
        (acc0CircuitToMulti (CB (target.base (eT.symm ⟨qIdx % KT, Nat.mod_lt _ hKT_pos⟩)) (r * bB)),
         fun k => .wire (afterPairs.length + qIdx * (r * bB) + k))
    let baseRes := appendParallelListACC0 afterBaseBits baseTasks
    let topGoalW : Nat := prefRes.2.getD (r * KT) 0
    { varCount := n, gates := baseRes.1 ++ [.andGate (topGoalW :: baseRes.2)], output := baseRes.1.length }
  let perBlockW := KW * (3 * bW + 2 ^ bW + 1)
  let cTopTask := bT + ATMax * (bT + 2) ^ kTMax
  let cBaseTask := bB + ABMax * (bB + 2) ^ kBMax
  let C_poly : Nat := perBlockW + bT + (KT + 1) * cTopTask + KT * KW + KT * bB + KT * cBaseTask + 2
  let deg := max kTMax kBMax + 2
  have hstages : ∀ n : Nat,
      let C := buildCircuit n
      C.WellFormed ∧ C.depth ≤ dMaxT + dMaxB + 6 ∧ C.gates.length ≤ C_poly * (n + 2) ^ deg ∧
      (pure = true → ∀ g ∈ C.gates, acc0GateIsPure g = true) ∧
      (∀ x ∈ wordsOfLen n, C.eval x = wordProblemAt W target x) := by
    intro n
    set r := n / bW
    have hbw_v : ∀ t < r, ∀ j < bW, (bw n t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hmul := Nat.mul_le_mul_right bW ht; have hrb := Nat.div_mul_le_self n bW
      dsimp only [r] at hmul hrb; rw [Nat.succ_mul] at hmul; dsimp only [bW] at *; omega
    have hbm := blockMatchLayer_spec (m := m) W n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) (bw n) r hbw_v
    set bm := blockMatchLayer (m := m) W [] (bw n) r
    set topGates : List ACC0GateOp := (List.range (r * bT)).map fun k =>
      .orGate ((elemsW.filter fun w => (encElem Top w.top).getD (k % bT) false).map fun w => bm.2 (k / bT) w)
    have htop_ref : ∀ g ∈ topGates, gateRefsPrefix bm.1.length g := fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have ht : k / bT < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hk)
      intro w hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw; exact hbm.2.2.1 _ ht a
    have htop := appendRefPrefixGates_spec (m := m) n 2 bm.1 topGates hbm.2.2.2.1 hbm.2.2.2.2.1
      htop_ref (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
    set afterTop := bm.1 ++ topGates
    set prefInp : Nat → WireSrc := fun k => .wire (bm.1.length + k)
    set prefTasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
      ((List.range (r * KT)).map fun idx =>
        (acc0CircuitToMulti (CT (eT.symm ⟨idx % KT, Nat.mod_lt _ hKT_pos⟩) ((idx / KT) * bT)),
         prefInp)) ++ [(acc0CircuitToMulti (CT target.top (r * bT)), prefInp)]
    have hpref_tasks : ∀ u ∈ prefTasks,
        u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ dMaxT ∧
        (∀ j < u.1.varCount, (u.2 j).valid n afterTop.length) := fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
        have ht : idx / KT ≤ r := Nat.le_of_lt (Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact List.mem_range.mp hidx))
        let q := eT.symm ⟨idx % KT, Nat.mod_lt _ hKT_pos⟩
        have hm := acc0CircuitToMulti_spec (CT q ((idx / KT) * bT)) (hwfT q _)
        refine ⟨hm.1, hm.2.2.1, Nat.le_trans (by rw [hm.2.2.2.1]; exact hdepT q _) (fin_sup_le dT q), fun k hk => ?_⟩
        rw [hm.2.1, hvcT q _] at hk; have hmul := Nat.mul_le_mul_right bT ht
        dsimp only [prefInp, WireSrc.valid, afterTop]; rw [List.length_append]; simp [topGates]; omega
      · rw [List.mem_singleton.mp h2]
        have hm := acc0CircuitToMulti_spec (CT target.top (r * bT)) (hwfT target.top _)
        refine ⟨hm.1, hm.2.2.1, Nat.le_trans (by rw [hm.2.2.2.1]; exact hdepT target.top _)
          (fin_sup_le dT target.top), fun k hk => ?_⟩
        rw [hm.2.1, hvcT target.top _] at hk
        dsimp only [prefInp, WireSrc.valid, afterTop]; rw [List.length_append]; simp [topGates]; omega
    have hpref := appendParallelListACC0_spec (m := m) n 3 dMaxT afterTop htop.1 htop.2.1 prefTasks hpref_tasks
    set prefRes := appendParallelListACC0 afterTop prefTasks
    have hpref_res2_len : prefRes.2.length = r * KT + 1 := by rw [hpref.2.2.2.2.1]; simp [prefTasks]
    set prefW := fun t (u : Top) => prefRes.2.getD (t * KT + (eT u).val) 0
    have hprefW_lt : ∀ t < r, ∀ u : Top, prefW t u < prefRes.1.length := fun t ht u => by
      have hi : t * KT + (eT u).val < r * KT := by
        have := (eT u).isLt; have hm := Nat.mul_le_mul_right KT ht; rw [Nat.succ_mul] at hm; omega
      have hmem : prefW t u ∈ prefRes.2 := by
        dsimp only [prefW]; rw [getD_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      exact hpref.2.1 _ hmem
    set topGoalW : Nat := prefRes.2.getD (r * KT) 0
    have htopGoalW_lt : topGoalW < prefRes.1.length := by
      have hr_lt : r * KT < prefRes.2.length := by rw [hpref_res2_len]; omega
      dsimp only [topGoalW]; rw [getD_getElem _ _ hr_lt]; exact hpref.2.1 _ (List.getElem_mem hr_lt)
    set pairAnds : List ACC0GateOp := (List.range (r * (KT * KW))).map fun idx =>
      let t := idx / (KT * KW); let rem := idx % (KT * KW)
      let u := eT.symm ⟨rem / KW, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hKT_pos hKW_pos))⟩
      let w := eW.symm ⟨rem % KW, Nat.mod_lt _ hKW_pos⟩
      .andGate [prefW t u, bm.2 t w]
    have hpair_ref : ∀ g ∈ pairAnds, gateRefsPrefix prefRes.1.length g := fun g hg => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have ht : idx / (KT * KW) < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hprefW_lt _ ht _
      · exact Nat.lt_of_lt_of_le (hbm.2.2.1 _ ht _) (Nat.le_trans (by
          dsimp only [bm, afterTop]; rw [List.length_append]; omega) hpref.1)
    have hpair := appendRefPrefixGates_spec (m := m) n (3 + dMaxT) prefRes.1 pairAnds
      hpref.2.2.1 hpref.2.2.2.2.2.1 hpair_ref (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
    set afterPairs := prefRes.1 ++ pairAnds
    set pairW := fun t (u : Top) (w : W) => prefRes.1.length + (t * (KT * KW) + (eT u).val * KW + (eW w).val)
    have hpairW_lt : ∀ t < r, ∀ u : Top, ∀ w : W, pairW t u w < afterPairs.length := fun t ht u w => by
      have hti := tripleIdx_spec KT KW t (eT u).val (eW w).val (eT u).isLt (eW w).isLt
      have hmul := Nat.mul_le_mul_right (KT * KW) ht; rw [Nat.succ_mul] at hmul
      have hpl : pairAnds.length = r * (KT * KW) := by simp [pairAnds]
      dsimp only [pairW, afterPairs]; rw [List.length_append, hpl]
      have hlt : t * (KT * KW) + (eT u).val * KW + (eW w).val < r * (KT * KW) :=
        Nat.lt_of_lt_of_le hti.1 (by rw [Nat.succ_mul]; exact hmul)
      omega
    set baseBits : List ACC0GateOp := (List.range (KT * (r * bB))).map fun idx =>
      let q := eT.symm ⟨(idx / (r * bB)) % KT, Nat.mod_lt _ hKT_pos⟩
      let k := idx % (r * bB); let t := k / bB; let j := k % bB
      .orGate ((pairList.filter fun p => (encElem Base (p.2.base (q * p.1))).getD j false).map fun p => pairW t p.1 p.2)
    have hbaseBits_ref : ∀ g ∈ baseBits, gateRefsPrefix afterPairs.length g := fun g hg => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg; have hlt := List.mem_range.mp hidx
      have hrb_pos : 0 < r * bB := by
        cases Nat.eq_zero_or_pos (r * bB) with | inl hz => simp [hz] at hlt | inr hp => exact hp
      have ht : (idx % (r * bB)) / bB < r :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt idx hrb_pos) (Nat.mul_comm r bB))
      intro w hw; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw; exact hpairW_lt _ ht p.1 p.2
    have hbaseBits := appendRefPrefixGates_spec (m := m) n (3 + dMaxT + 1) afterPairs baseBits
      hpair.1 hpair.2.1 hbaseBits_ref (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
    set afterBaseBits := afterPairs ++ baseBits
    set baseTasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) := (List.range KT).map fun qIdx =>
      (acc0CircuitToMulti (CB (target.base (eT.symm ⟨qIdx % KT, Nat.mod_lt _ hKT_pos⟩)) (r * bB)),
       fun k => .wire (afterPairs.length + qIdx * (r * bB) + k))
    have hbase_tasks : ∀ u ∈ baseTasks,
        u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ dMaxB ∧
        (∀ j < u.1.varCount, (u.2 j).valid n afterBaseBits.length) := fun u hu => by
      obtain ⟨qIdx, hqIdx, rfl⟩ := List.mem_map.mp hu; have hqLt : qIdx < KT := List.mem_range.mp hqIdx
      let q := eT.symm ⟨qIdx % KT, Nat.mod_lt _ hKT_pos⟩
      have hm := acc0CircuitToMulti_spec (CB (target.base q) (r * bB)) (hwfB (target.base q) _)
      refine ⟨hm.1, hm.2.2.1, Nat.le_trans (by rw [hm.2.2.2.1]; exact hdepB (target.base q) _)
        (fin_sup_le dB (target.base q)), fun k hk => ?_⟩
      rw [hm.2.1, hvcB (target.base q) _] at hk
      have hmul := Nat.mul_le_mul_right (r * bB) hqLt; rw [Nat.succ_mul] at hmul
      have hbl : baseBits.length = KT * (r * bB) := by dsimp only [baseBits]; rw [List.length_map, List.length_range]
      have hlen_ab : afterBaseBits.length = afterPairs.length + KT * (r * bB) := by
        dsimp only [afterBaseBits]; rw [List.length_append, hbl]
      have hlen_ap : afterPairs.length = prefRes.1.length + pairAnds.length := by
        dsimp only [afterPairs]; rw [List.length_append]
      dsimp only [WireSrc.valid]; rw [hlen_ab, hlen_ap]; omega
    have hbase := appendParallelListACC0_spec (m := m) n (3 + dMaxT + 1 + 1) dMaxB afterBaseBits
      hbaseBits.1 hbaseBits.2.1 baseTasks hbase_tasks
    set baseRes := appendParallelListACC0 afterBaseBits baseTasks
    have hfinal_lt : ∀ w ∈ topGoalW :: baseRes.2, w < baseRes.1.length := fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Nat.lt_of_lt_of_le htopGoalW_lt (Nat.le_trans (by
          dsimp only [afterBaseBits, afterPairs]; rw [List.length_append, List.length_append]; omega) hbase.1)
      · exact hbase.2.1 w hmem
    have hwf : (buildCircuit n).WellFormed := by
      refine ⟨by simp [buildCircuit], acc0Valid_snoc n _ _ hbase.2.2.1 ?_⟩
      dsimp only [ACC0GateOp.valid]; rw [List.all_eq_true]; exact fun w hw => decide_eq_true (hfinal_lt w hw)
    have hdep : (buildCircuit n).depth ≤ dMaxT + dMaxB + 6 :=
      acc0Circuit_depth_snoc_le baseRes.1 (topGoalW :: baseRes.2) (dMaxT + dMaxB + 5)
        (fun d hd => by have := hbase.2.2.2.2.2.1 d hd; omega) true
    have hsz : (buildCircuit n).gates.length ≤ C_poly * (n + 2) ^ deg := by
      have hpow_pos : 1 ≤ (n + 2) ^ deg := Nat.pow_pos (by omega)
      have hr_le : r ≤ n + 2 := Nat.le_trans (Nat.div_le_self n bW) (by omega)
      have hr_pow : r ≤ (n + 2) ^ deg := Nat.le_trans hr_le
        (Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)))
      have hbm_sz : bm.1.length ≤ perBlockW * (n + 2) ^ deg := by
        rw [Nat.mul_comm perBlockW]; exact le_trans (by simpa [perBlockW] using hbm.2.1) (Nat.mul_le_mul_right _ hr_pow)
      have htop_sz : topGates.length ≤ bT * (n + 2) ^ deg := by
        have h1 : topGates.length = r * bT := by simp [topGates]
        rw [h1, Nat.mul_comm bT]; exact Nat.mul_le_mul_right _ hr_pow
      have hpref_task_sz : ∀ u ∈ prefTasks, u.1.varCount + u.1.gates.length ≤ cTopTask * (n + 2) ^ (kTMax + 1) := by
        intro u hu
        have hp1 : r ≤ (n + 2) ^ (kTMax + 1) := Nat.le_trans hr_le
          (Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by omega)))
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
          have hdiv_lt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
          exact poly_task_sz_bound _ (hwfT _ _) (idx / KT) bT r n (AT _) ATMax (kT _) kTMax (kTMax + 1)
            (hvcT _ _) (hszT _ _) (Nat.le_of_lt hdiv_lt) hr_le hp1 (fin_sup_le AT _) (fin_sup_le kT _) (Nat.le_succ _)
        · rw [List.mem_singleton.mp h2]
          exact poly_task_sz_bound _ (hwfT _ _) r bT r n (AT _) ATMax (kT _) kTMax (kTMax + 1)
            (hvcT _ _) (hszT _ _) le_rfl hr_le hp1 (fin_sup_le AT _) (fin_sup_le kT _) (Nat.le_succ _)
      have hpref_sum : (prefTasks.map fun u => u.1.varCount + u.1.gates.length).sum ≤
          (KT + 1) * cTopTask * (n + 2) ^ deg := by
        have hsum := sum_map_le_mul_const prefTasks (fun u => u.1.varCount + u.1.gates.length) _ hpref_task_sz
        have hlen_pt : prefTasks.length ≤ (KT + 1) * (n + 2) := by
          have h1 : prefTasks.length = r * KT + 1 := by simp [prefTasks]
          have h2 : r * KT ≤ KT * (n + 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hr_le
          rw [h1, Nat.add_mul, Nat.one_mul]; omega
        calc (prefTasks.map fun u => u.1.varCount + u.1.gates.length).sum
            ≤ ((KT + 1) * (n + 2)) * (cTopTask * (n + 2) ^ (kTMax + 1)) :=
              le_trans hsum (Nat.mul_le_mul_right _ hlen_pt)
          _ = (KT + 1) * cTopTask * (n + 2) ^ (kTMax + 2) := by rw [Nat.pow_succ]; ring
          _ ≤ (KT + 1) * cTopTask * (n + 2) ^ deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega))
      have hbase_sum : (baseTasks.map fun u => u.1.varCount + u.1.gates.length).sum ≤
          KT * cBaseTask * (n + 2) ^ deg := by
        have hsum := sum_map_le_mul_const baseTasks (fun u => u.1.varCount + u.1.gates.length) _ fun u hu => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
          exact poly_task_sz_bound _ (hwfB _ _) r bB r n (AB _) ABMax (kB _) kBMax deg
            (hvcB _ _) (hszB _ _) le_rfl hr_le hr_pow (fin_sup_le AB _) (fin_sup_le kB _) (by dsimp only [deg]; omega)
        have hbtlen : baseTasks.length = KT := by dsimp only [baseTasks]; rw [List.length_map, List.length_range]
        rw [hbtlen, ← Nat.mul_assoc] at hsum; exact hsum
      have hpands_sz : pairAnds.length ≤ KT * KW * (n + 2) ^ deg := by
        have h1 : pairAnds.length = r * (KT * KW) := by simp [pairAnds]
        rw [h1, Nat.mul_comm (KT * KW)]; exact Nat.mul_le_mul_right _ hr_pow
      have hbbits_sz : baseBits.length ≤ KT * bB * (n + 2) ^ deg := by
        have h1 : baseBits.length = KT * (r * bB) := by simp [baseBits]
        rw [h1, show KT * (r * bB) = r * (KT * bB) by ring, Nat.mul_comm (KT * bB)]
        exact Nat.mul_le_mul_right _ hr_pow
      dsimp only [buildCircuit, afterBaseBits, afterPairs, afterTop, C_poly]
      rw [List.length_append, List.length_singleton, hbase.2.2.2.1,
        List.length_append, List.length_append, hpref.2.2.2.1, List.length_append]
      calc bm.1.length + topGates.length + (prefTasks.map fun t => t.1.varCount + t.1.gates.length).sum +
            pairAnds.length + baseBits.length + (baseTasks.map fun t => t.1.varCount + t.1.gates.length).sum + 1
          ≤ perBlockW * (n + 2) ^ deg + bT * (n + 2) ^ deg + (KT + 1) * cTopTask * (n + 2) ^ deg +
            KT * KW * (n + 2) ^ deg + KT * bB * (n + 2) ^ deg + KT * cBaseTask * (n + 2) ^ deg +
            2 * (n + 2) ^ deg := by omega
        _ = _ := by ring
    have hpure_ok : pure = true → ∀ g ∈ (buildCircuit n).gates, acc0GateIsPure g = true := fun hp g hg => by
      dsimp only [buildCircuit] at hg
      rcases List.mem_append.mp hg with h1 | h2
      · apply appendParallelListACC0_isPure _ _ _ _ g h1
        · intro g' hg'; rcases List.mem_append.mp hg' with hA | hB
          · rcases List.mem_append.mp hA with hA1 | hA2
            · apply appendParallelListACC0_isPure _ _ _ _ g' hA1
              · intro g'' hg''; rcases List.mem_append.mp hg'' with hX | hY
                · exact hbm.2.2.2.2.2.1 (fun _ h => by cases h) g'' hX
                · exact htop.2.2.1 g'' hY
              · intro u hu; rcases List.mem_append.mp hu with ha | hb
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact fun g'' hg'' => hpureT _ hp _ g'' hg''
                · rw [List.mem_singleton.mp hb]; exact fun g'' hg'' => hpureT _ hp _ g'' hg''
            · exact hpair.2.2.1 g' hA2
          · exact hbaseBits.2.2.1 g' hB
        · intro u hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact fun g' hg' => hpureB _ hp _ g' hg'
      · rw [List.mem_singleton.mp h2]; rfl
    refine ⟨hwf, hdep, hsz, hpure_ok, fun x hx => ?_⟩
    have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    dsimp only [buildCircuit, ACC0Circuit.eval]
    set baseVals := acc0EvalGates m x baseRes.1 []
    rw [acc0EvalGates_snoc_lookup x baseRes.1 (.andGate (topGoalW :: baseRes.2))]
    dsimp only [ACC0GateOp.eval]
    set ms := decodeBlocks W x
    have hms_len : ms.length = r := by dsimp only [ms, decodeBlocks, r]; rw [hlen_x, List.length_map, List.length_range]
    have hbm_ev := hbm.2.2.2.2.2.2 x; have htop_ev := htop.2.2.2 x; have hpref_ev := hpref.2.2.2.2.2.2 x
    have hpair_ev := hpair.2.2.2 x; have hbaseBits_ev := hbaseBits.2.2.2 x; have hbase_ev := hbase.2.2.2.2.2.2 x
    have hle_pref_pairs : prefRes.1.length ≤ afterPairs.length := by dsimp only [afterPairs]; simp [List.length_append]
    have hle_pairs_base : afterPairs.length ≤ afterBaseBits.length := by
      dsimp only [afterBaseBits]; simp [List.length_append]
    have hpres_pref : ∀ w < prefRes.1.length,
        lookup baseVals w = lookup (acc0EvalGates m x prefRes.1 []) w := fun w hw => by
      have hw2 := Nat.lt_of_lt_of_le hw hle_pref_pairs; have hw1 := Nat.lt_of_lt_of_le hw2 hle_pairs_base
      rw [hbase_ev.1 w hw1, hbaseBits_ev.1 w hw2, hpair_ev.1 w hw]
    have htopWord : ∀ t ≤ r, evalWireSrcWord x (acc0EvalGates m x afterTop []) (t * bT) prefInp =
        (((ms.take t).map WreathProd.top).map (encElem Top)).flatten := fun t ht => by
      have hm_len : (((ms.take t).map WreathProd.top).map (encElem Top)).flatten.length = t * bT := by
        rw [flatten_encElem_length, List.length_map, List.length_take, hms_len, Nat.min_eq_left ht]
      apply List.ext_getElem?; intro k; by_cases hk : k < t * bT
      · have hkt : k / bT < t := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hkj : k % bT < bT := Nat.mod_lt _ hbT_pos
        dsimp only [evalWireSrcWord]; rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]
        have hidx_eq : k = (k / bT) * bT + k % bT := (Nat.div_add_mod' k bT).symm
        have hflat := flatten_encElem_getElem? Top ((ms.take t).map WreathProd.top) (k / bT) (k % bT)
          (by simp [List.length_take, hms_len, Nat.min_eq_left ht, hkt]) hkj
        rw [← hidx_eq] at hflat
        rw [hflat, List.getElem?_eq_getElem (by rw [encElem_length]; exact hkj)]
        let tops := List.map WreathProd.top (List.take t ms)
        have htake_eq : tops[k / bT]'(by simp [tops, List.length_take, hms_len, Nat.min_eq_left ht, hkt]) =
            (ms[k / bT]'(by omega)).top := by dsimp only [tops]; rw [List.getElem_map, List.getElem_take]
        dsimp only [tops] at htake_eq; simp only [htake_eq]; congr 1
        dsimp only [prefInp, WireSrc.eval]
        have hk_top : k < topGates.length := by
          have : t * bT ≤ r * bT := Nat.mul_le_mul_right _ ht; simp [topGates]; omega
        rw [htop_ev.2 k hk_top]; dsimp only [topGates]; rw [List.getElem_map, List.getElem_range]
        dsimp only [ACC0GateOp.eval]; apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
        have hkr : k / bT < r := Nat.lt_of_lt_of_le hkt ht
        let cur := ms[k / bT]'(by omega)
        have hcur_eq : decElem W ((List.range bW).map fun j => (bw n (k / bT) j).eval x []) = cur := by
          apply Option.some.inj; rw [← List.getElem?_eq_getElem (by omega)]; dsimp only [ms, decodeBlocks]
          rw [List.getElem?_map, List.getElem?_range (by rw [hlen_x]; exact hkr), Option.map_some]; rfl
        constructor
        · rintro ⟨w, hw_mem, hw_val⟩; obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hw_mem
          have ha_f := (List.mem_filter.mp ha_mem).2
          have hbm1 : lookup (acc0EvalGates m x bm.1 []) (bm.2 (k / bT) a) =
              decide (decElem W ((List.range bW).map fun j => (bw n (k / bT) j).eval x []) = a) :=
            hbm_ev.2 (k / bT) hkr a
          rw [hbm1, hcur_eq] at hw_val; rw [← of_decide_eq_true hw_val] at ha_f
          rwa [getD_getElem _ _ (by rw [encElem_length]; exact hkj)] at ha_f
        · intro hbit
          refine ⟨bm.2 (k / bT) cur, List.mem_map.mpr ⟨cur, List.mem_filter.mpr
            ⟨Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩, rfl⟩, ?_⟩
          · rw [getD_getElem _ _ (by rw [encElem_length]; exact hkj)]; exact hbit
          · have hbm1 : lookup (acc0EvalGates m x bm.1 []) (bm.2 (k / bT) cur) =
                decide (decElem W ((List.range bW).map fun j => (bw n (k / bT) j).eval x []) = cur) :=
              hbm_ev.2 (k / bT) hkr cur
            rw [hbm1, hcur_eq]; simp
      · have hn1 : (evalWireSrcWord x (acc0EvalGates m x afterTop []) (t * bT) prefInp).length ≤ k := by
          simp [evalWireSrcWord, Nat.not_lt.mp hk]
        have hn2 : (((ms.take t).map WreathProd.top).map (encElem Top)).flatten.length ≤ k := by
          rw [hm_len]; exact Nat.not_lt.mp hk
        dsimp only [evalWireSrcWord]
        rw [List.getElem?_eq_none (by simpa [evalWireSrcWord] using hn1), List.getElem?_eq_none hn2]
    have hpref_eval_ok : ∀ (t : Nat) (ht : t < r) (u : Top),
        lookup (acc0EvalGates m x prefRes.1 []) (prefW t u) =
          decide (((ms.take t).map WreathProd.top).prod = u) := fun t ht u => by
      let idx := t * KT + (eT u).val
      have hi : idx < r * KT := by
        have := (eT u).isLt; have hm := Nat.mul_le_mul_right KT ht; rw [Nat.succ_mul] at hm; omega
      have hdiv : idx / KT = t := by
        dsimp only [idx]; rw [Nat.mul_comm t KT, Nat.mul_add_div hKT_pos, Nat.div_eq_of_lt (eT u).isLt, Nat.add_zero]
      have hmod : idx % KT = (eT u).val := by
        dsimp only [idx]; rw [Nat.mul_comm t KT, Nat.mul_add_mod, Nat.mod_eq_of_lt (eT u).isLt]
      have hidx_pt : idx < prefTasks.length := by simp [prefTasks]; omega
      have hpelem : prefTasks[idx]'hidx_pt = (acc0CircuitToMulti (CT u (t * bT)), prefInp) := by
        dsimp only [prefTasks]
        rw [List.getElem_append_left (by simp; exact hi), List.getElem_map, List.getElem_range]; simp [hdiv, hmod]
      have hm_len : (((ms.take t).map WreathProd.top).map (encElem Top)).flatten.length = t * bT := by
        rw [flatten_encElem_length, List.length_map, List.length_take, hms_len, Nat.min_eq_left (Nat.le_of_lt ht)]
      exact parallel_wordProblem_task_eval x (acc0EvalGates m x afterTop []) prefRes prefTasks idx
        (CT u (t * bT)) prefInp u ((ms.take t).map WreathProd.top) (t * bT) hpref_ev.2 (by omega) hidx_pt
        hpelem (hwfT u _) (hvcT u _) (htopWord t (Nat.le_of_lt ht)) hm_len (hevT u (t * bT))
    have htopGoal_ok : lookup baseVals topGoalW = decide (ms.prod.top = target.top) := by
      rw [hpres_pref topGoalW htopGoalW_lt]
      have hidx_pt : r * KT < prefTasks.length := by simp [prefTasks]
      have hpelem : prefTasks[r * KT]'hidx_pt = (acc0CircuitToMulti (CT target.top (r * bT)), prefInp) := by
        dsimp only [prefTasks]; simp [List.getElem_append_right]
      have hm_len : (((ms.take r).map WreathProd.top).map (encElem Top)).flatten.length = r * bT := by
        rw [flatten_encElem_length, List.length_map, List.length_take, hms_len, Nat.min_self]
      have hres := parallel_wordProblem_task_eval x (acc0EvalGates m x afterTop []) prefRes prefTasks (r * KT)
        (CT target.top (r * bT)) prefInp target.top ((ms.take r).map WreathProd.top) (r * bT) hpref_ev.2
        (by omega) hidx_pt hpelem (hwfT target.top _) (hvcT target.top _) (htopWord r le_rfl)
        hm_len (hevT target.top (r * bT))
      have htk : ms.take r = ms := by rw [← hms_len, List.take_length]
      dsimp only [topGoalW]; rw [htk, ← wreath_list_prod_top] at hres; exact hres
    have hpair_eval_ok : ∀ t (ht : t < r) (u : Top) (w : W),
        lookup (acc0EvalGates m x afterPairs []) (pairW t u w) =
          decide (((ms.take t).map WreathProd.top).prod = u ∧ ms.getD t 1 = w) := fun t ht u w => by
      have hti := tripleIdx_spec KT KW t (eT u).val (eW w).val (eT u).isLt (eW w).isLt
      let idx := t * (KT * KW) + (eT u).val * KW + (eW w).val
      have hidx_lt : idx < pairAnds.length := by
        dsimp only [pairAnds]; rw [List.length_map, List.length_range]; have hm := Nat.mul_le_mul_right (KT * KW) ht
        exact Nat.lt_of_lt_of_le hti.1 hm
      dsimp only [pairW]; rw [hpair_ev.2 idx hidx_lt]; dsimp only [pairAnds]; rw [List.getElem_map, List.getElem_range]
      dsimp only [ACC0GateOp.eval, List.all_cons, List.all_nil, Bool.and_true]
      have hu_eq : ∀ {k} (hk : k = (eT u).val) (hp : k < Fintype.card Top), eT.symm ⟨k, hp⟩ = u := by
        rintro _ rfl _; exact eT.symm_apply_apply u
      have hw_eq : ∀ {k} (hk : k = (eW w).val) (hp : k < Fintype.card W), eW.symm ⟨k, hp⟩ = w := by
        rintro _ rfl _; exact eW.symm_apply_apply w
      rw [hti.2.1, hu_eq hti.2.2.1 _, hw_eq hti.2.2.2 _, hpref_eval_ok t ht u]
      have hbm_lt_top : bm.2 t w < afterTop.length := by
        have hlt : bm.2 t w < bm.1.length := hbm.2.2.1 t ht w
        have hlen_at : afterTop.length = bm.1.length + topGates.length := by
          dsimp only [afterTop]; simp [List.length_append]
        omega
      rw [hpref_ev.1 _ hbm_lt_top, htop_ev.1 _ (hbm.2.2.1 t ht w), hbm_ev.2 t ht w]
      have hcur_eq : decElem W ((List.range bW).map fun j => (bw n t j).eval x []) = ms.getD t 1 := by
        dsimp only [ms, decodeBlocks]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by rw [hlen_x]; exact ht), Option.map_some, Option.getD_some]; rfl
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
      change ((ms.take t).map WreathProd.top).prod = u ∧
        decElem W ((List.range bW).map fun j => (bw n t j).eval x []) = w ↔ _
      rw [hcur_eq]
    have hbase_eval_ok : ∀ qIdx (hqIdx : qIdx < KT),
        let q := eT.symm ⟨qIdx, hqIdx⟩
        lookup baseVals (baseRes.2.getD qIdx 0) = decide (ms.prod.base q = target.base q) := fun qIdx hqIdx => by
      let q := eT.symm ⟨qIdx, hqIdx⟩
      have hres2_len : baseRes.2.length = KT := by rw [hbase.2.2.2.2.1]; simp [baseTasks]
      have hidx_bt : qIdx < baseTasks.length := by simp [baseTasks, hqIdx]
      have hbelem : baseTasks[qIdx]'hidx_bt = (acc0CircuitToMulti (CB (target.base q) (r * bB)),
          fun k => .wire (afterPairs.length + qIdx * (r * bB) + k)) := by
        dsimp only [baseTasks, q]; rw [List.getElem_map, List.getElem_range]; simp only [Nat.mod_eq_of_lt hqIdx]
      let facs := (List.range r).map fun t => (ms.getD t 1).base (q * ((ms.take t).map WreathProd.top).prod)
      have hfacs_len : (facs.map (encElem Base)).flatten.length = r * bB := by
        rw [flatten_encElem_length]; simp [facs, bB]
      have hwordB : evalWireSrcWord x (acc0EvalGates m x afterBaseBits []) (r * bB)
          (fun k => .wire (afterPairs.length + qIdx * (r * bB) + k)) = (facs.map (encElem Base)).flatten := by
        apply List.ext_getElem?; intro k; by_cases hk : k < r * bB
        · have ht : k / bB < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hj : k % bB < bB := Nat.mod_lt _ hbB_pos
          dsimp only [evalWireSrcWord]; rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]
          have hidx_eq : k = (k / bB) * bB + k % bB := (Nat.div_add_mod' k bB).symm
          have hflat := flatten_encElem_getElem? Base facs (k / bB) (k % bB) (by simp [facs, ht]) hj
          rw [← hidx_eq] at hflat; rw [hflat, List.getElem?_eq_getElem (by rw [encElem_length]; exact hj)]
          dsimp only [facs]; rw [List.getElem_map, List.getElem_range]; congr 1; dsimp only [WireSrc.eval]
          have hti := tripleIdx_spec r bB qIdx (k / bB) (k % bB) ht hj
          let bIdx := qIdx * (r * bB) + k / bB * bB + k % bB
          have hbIdx_lt : bIdx < baseBits.length := by
            dsimp only [baseBits]; rw [List.length_map, List.length_range]
            have hm := Nat.mul_le_mul_right (r * bB) hqIdx; exact Nat.lt_of_lt_of_le hti.1 hm
          rw [show afterPairs.length + qIdx * (r * bB) + k = afterPairs.length + bIdx by
              dsimp only [bIdx]; omega, hbaseBits_ev.2 bIdx hbIdx_lt]
          dsimp only [baseBits]; rw [List.getElem_map, List.getElem_range]; dsimp only [ACC0GateOp.eval]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          have hq_mod : eT.symm ⟨(bIdx / (r * bB)) % KT, Nat.mod_lt _ hKT_pos⟩ = q := by
            dsimp only [q]; congr 1; apply Fin.ext; dsimp only; rw [hti.2.1, Nat.mod_eq_of_lt hqIdx]
          rw [hq_mod, hti.2.2.1, hti.2.2.2]
          let prefT := ((ms.take (k / bB)).map WreathProd.top).prod; let msT := ms.getD (k / bB) 1
          constructor
          · rintro ⟨w, hw_mem, hw_val⟩; obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hw_mem
            have hp_f := (List.mem_filter.mp hp_mem).2; rw [hpair_eval_ok (k / bB) ht p.1 p.2] at hw_val
            obtain ⟨hp1, hp2⟩ := of_decide_eq_true hw_val; rw [← hp1, ← hp2] at hp_f
            rwa [getD_getElem _ _ (by rw [encElem_length]; exact hj)] at hp_f
          · intro hbit
            have hpm : (prefT, msT) ∈ pairList := List.mem_product.mpr
              ⟨Finset.mem_toList.mpr (Finset.mem_univ _), Finset.mem_toList.mpr (Finset.mem_univ _)⟩
            refine ⟨pairW (k / bB) prefT msT, List.mem_map.mpr ⟨(prefT, msT), List.mem_filter.mpr ⟨hpm, ?_⟩, rfl⟩, ?_⟩
            · rw [getD_getElem _ _ (by rw [encElem_length]; exact hj)]; exact hbit
            · rw [hpair_eval_ok (k / bB) ht prefT msT]; simp [prefT, msT]
        · have hn1 : (evalWireSrcWord x (acc0EvalGates m x afterBaseBits []) (r * bB)
              (fun k => .wire (afterPairs.length + qIdx * (r * bB) + k))).length ≤ k := by
            simp [evalWireSrcWord, Nat.not_lt.mp hk]
          have hn2 : (facs.map (encElem Base)).flatten.length ≤ k := by rw [hfacs_len]; exact Nat.not_lt.mp hk
          dsimp only [evalWireSrcWord]
          rw [List.getElem?_eq_none (by simpa [evalWireSrcWord] using hn1), List.getElem?_eq_none hn2]
      have hres := parallel_wordProblem_task_eval x (acc0EvalGates m x afterBaseBits []) baseRes baseTasks qIdx
        (CB (target.base q) (r * bB)) (fun k => .wire (afterPairs.length + qIdx * (r * bB) + k))
        (target.base q) facs (r * bB) hbase_ev.2 (by omega) hidx_bt hbelem (hwfB (target.base q) _)
        (hvcB (target.base q) _) hwordB hfacs_len (hevB (target.base q) (r * bB))
      have hb_eq := wreath_list_prod_base ms q
      dsimp only [q] at hb_eq hres ⊢
      rw [hb_eq, hms_len]; exact hres
    rw [List.all_cons, htopGoal_ok]; apply Bool.eq_iff_iff.mpr; dsimp only [wordProblemAt]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ht_eq, hq_all⟩; ext q
      · exact ht_eq
      · have hqIdx := (eT q).isLt; have hlen_br : baseRes.2.length = KT := by rw [hbase.2.2.2.2.1]; simp [baseTasks]
        have hmem : baseRes.2.getD (eT q).val 0 ∈ baseRes.2 := by
          rw [getD_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hval := hq_all _ hmem; rw [hbase_eval_ok (eT q).val hqIdx, decide_eq_true_eq] at hval
        simpa only [Fin.eta, Equiv.symm_apply_apply] using hval
    · intro hprod; refine ⟨congrArg WreathProd.top hprod, fun w hw => ?_⟩
      obtain ⟨qIdx, hqIdx, rfl⟩ := List.mem_iff_getElem.mp hw
      have hres2_len : baseRes.2.length = KT := by rw [hbase.2.2.2.2.1]; simp [baseTasks]
      rw [← getD_getElem baseRes.2 0 hqIdx, hbase_eval_ok qIdx (by omega), decide_eq_true_eq]
      exact congrFun (congrArg WreathProd.base hprod) _
  exact ⟨dMaxT + dMaxB + 6, C_poly, deg, buildCircuit,
    fun n => (hstages n).1, fun _ => rfl, fun n => (hstages n).2.1,
    fun n => (hstages n).2.2.1, fun hp n => (hstages n).2.2.2.1 hp,
    fun n x hx => (hstages n).2.2.2.2 x hx⟩

/-! ## Section 4: Balanced Binary-Tree `NC¹` Evaluator for Fixed Finite Monoids -/

/-- Chained conjunction (`isAnd = true`) or disjunction (`isAnd = false`) over `NC1Formula`s. -/
def nc1ListFold (isAnd : Bool) : List NC1Formula → NC1Formula
  | [] => .const isAnd
  | [f] => f
  | f :: fs => if isAnd then .and f (nc1ListFold true fs) else .or f (nc1ListFold false fs)

private theorem nc1ListFold_eval (isAnd : Bool) (x : Word) : ∀ fs : List NC1Formula,
    (nc1ListFold isAnd fs).eval x = if isAnd then fs.all (·.eval x) else fs.any (·.eval x)
  | [] => by cases isAnd <;> rfl
  | [f] => by cases isAnd <;> simp [nc1ListFold]
  | f :: g :: fs => by
      have ih := nc1ListFold_eval isAnd x (g :: fs)
      cases isAnd <;> simp only [nc1ListFold, NC1Formula.eval, List.all_cons, List.any_cons, ih,
        Bool.false_eq_true, ↓reduceIte]

private theorem nc1ListFold_valid (isAnd : Bool) (n : Nat) : ∀ fs : List NC1Formula,
    (∀ f ∈ fs, f.valid n = true) → (nc1ListFold isAnd fs).valid n = true
  | [], _ => rfl
  | [f], hf => hf f (by simp)
  | f :: g :: fs, hf => by
      have ih := nc1ListFold_valid isAnd n (g :: fs) (fun u hu => hf u (by simp [hu]))
      cases isAnd <;> simp only [nc1ListFold, NC1Formula.valid, Bool.and_eq_true, ↓reduceIte,
        Bool.false_eq_true] <;> exact ⟨hf f (by simp), ih⟩

private theorem nc1ListFold_depth_le (isAnd : Bool) (D : Nat) : ∀ fs : List NC1Formula,
    (∀ f ∈ fs, f.depth ≤ D) → (nc1ListFold isAnd fs).depth ≤ fs.length + D
  | [], _ => by simp [nc1ListFold, NC1Formula.depth]
  | [f], hf => by
      have := hf f (by simp); simp only [nc1ListFold, List.length_singleton]; omega
  | f :: g :: fs, hf => by
      have h1 := hf f (by simp)
      have h2 := nc1ListFold_depth_le isAnd D (g :: fs) (fun u hu => hf u (by simp [hu]))
      cases isAnd <;> simp only [nc1ListFold, NC1Formula.depth, List.length_cons, ↓reduceIte,
        Bool.false_eq_true] at h2 ⊢ <;> omega

private theorem nc1ListFold_size_le (isAnd : Bool) (S : Nat) : ∀ fs : List NC1Formula,
    (∀ f ∈ fs, f.size ≤ S) → (nc1ListFold isAnd fs).size ≤ fs.length * (S + 1) + 1
  | [], _ => by simp [nc1ListFold, NC1Formula.size]
  | [f], hf => by
      have := hf f (by simp); simp only [nc1ListFold, List.length_singleton, Nat.one_mul]; omega
  | f :: g :: fs, hf => by
      have h1 := hf f (by simp)
      have h2 := nc1ListFold_size_le isAnd S (g :: fs) (fun u hu => hf u (by simp [hu]))
      cases isAnd <;> simp only [nc1ListFold, NC1Formula.size, List.length_cons, Nat.succ_mul,
        ↓reduceIte, Bool.false_eq_true] at h2 ⊢ <;> omega

/-- Balanced binary-tree `NC1Formula` testing whether the product of `2 ^ d` monoid elements
starting at leaf index `l` equals `m : M`. -/
noncomputable def nc1ProdTree {M : Type*} (f : Nat → M → NC1Formula)
    (pairs : M → List (M × M)) : Nat → Nat → M → NC1Formula
  | 0, l, m => f l m
  | d + 1, l, m =>
      let left := nc1ProdTree f pairs d l
      let right := nc1ProdTree f pairs d (l + 2 ^ d)
      nc1ListFold false ((pairs m).map fun p => .and (left p.1) (right p.2))

private theorem nc1ProdTree_spec {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (n D₀ S₀ : Nat) (hS₀ : 1 ≤ S₀) (f : Nat → M → NC1Formula) (pairs : M → List (M × M))
    (hp_len : ∀ m : M, (pairs m).length ≤ Fintype.card M * Fintype.card M)
    (hp_mem : ∀ m (p : M × M), p ∈ pairs m ↔ p.1 * p.2 = m)
    (hf_wf : ∀ l m, (f l m).valid n = true) (hf_dep : ∀ l m, (f l m).depth ≤ D₀)
    (hf_sz : ∀ l m, (f l m).size ≤ S₀)
    (x : Word) (elemFn : Nat → M) (hf_ev : ∀ l m, (f l m).eval x = decide (elemFn l = m)) :
    ∀ d l m,
      let F := nc1ProdTree f pairs d l m
      let K := Fintype.card M
      F.valid n = true ∧ F.depth ≤ D₀ + d * (K * K + 1) ∧
      F.size ≤ S₀ * (4 * K * K + 1) ^ d ∧
      F.eval x = decide (((List.range (2 ^ d)).map (fun k => elemFn (l + k))).prod = m) := by
  let K := Fintype.card M
  let B := 4 * K * K + 1
  intro d; induction d with
  | zero =>
      intro l m
      exact ⟨hf_wf l m, by simpa [nc1ProdTree] using hf_dep l m,
        by simpa [nc1ProdTree] using hf_sz l m, by simpa [nc1ProdTree] using hf_ev l m⟩
  | succ d ih =>
      intro l m
      let left := nc1ProdTree f pairs d l; let right := nc1ProdTree f pairs d (l + 2 ^ d)
      let terms := (pairs m).map fun p => NC1Formula.and (left p.1) (right p.2)
      have hwf : (nc1ListFold false terms).valid n = true := by
        apply nc1ListFold_valid; intro g hg; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
        simp only [NC1Formula.valid, Bool.and_eq_true]; exact ⟨(ih l p.1).1, (ih _ p.2).1⟩
      have hdep : (nc1ListFold false terms).depth ≤ D₀ + (d + 1) * (K * K + 1) := by
        have ht : ∀ g ∈ terms, g.depth ≤ 1 + (D₀ + d * (K * K + 1)) := fun g hg => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; dsimp only [NC1Formula.depth]
          have h1 : (left p.1).depth ≤ D₀ + d * (K * K + 1) := (ih l p.1).2.1
          have h2 : (right p.2).depth ≤ D₀ + d * (K * K + 1) := (ih (l + 2 ^ d) p.2).2.1
          omega
        have hld := nc1ListFold_depth_le false _ terms ht
        have htl : terms.length ≤ K * K := by dsimp only [terms]; rw [List.length_map]; exact hp_len m
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hsz : (nc1ListFold false terms).size ≤ S₀ * B ^ (d + 1) := by
        have hSpos : 1 ≤ S₀ * B ^ d := Nat.mul_pos hS₀ (Nat.pow_pos (by omega))
        have ht : ∀ g ∈ terms, g.size ≤ 2 * (S₀ * B ^ d) + 1 := fun g hg => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; dsimp only [NC1Formula.size]
          have h1 : (left p.1).size ≤ S₀ * B ^ d := (ih l p.1).2.2.1
          have h2 : (right p.2).size ≤ S₀ * B ^ d := (ih (l + 2 ^ d) p.2).2.2.1
          omega
        have hls := nc1ListFold_size_le false _ terms ht
        have htl : terms.length ≤ K * K := by dsimp only [terms]; rw [List.length_map]; exact hp_len m
        have hmul1 : terms.length * (2 * (S₀ * B ^ d) + 1 + 1) ≤ (K * K) * (4 * (S₀ * B ^ d)) :=
          Nat.mul_le_mul htl (by omega)
        calc (nc1ListFold false terms).size
            ≤ terms.length * (2 * (S₀ * B ^ d) + 1 + 1) + 1 := hls
          _ ≤ (K * K) * (4 * (S₀ * B ^ d)) + 1 := Nat.add_le_add_right hmul1 1
          _ = 4 * K * K * (S₀ * B ^ d) + 1 := by ring
          _ ≤ 4 * K * K * (S₀ * B ^ d) + S₀ * B ^ d := by omega
          _ = S₀ * B ^ (d + 1) := by rw [Nat.pow_succ]; dsimp only [B]; ring
      have hev : (nc1ListFold false terms).eval x =
          decide (((List.range (2 ^ (d + 1))).map (fun k => elemFn (l + k))).prod = m) := by
        rw [nc1ListFold_eval]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        have hr : (List.range (2 ^ (d + 1))).map (fun k => elemFn (l + k)) =
            (List.range (2 ^ d)).map (fun k => elemFn (l + k)) ++
            (List.range (2 ^ d)).map (fun k => elemFn ((l + 2 ^ d) + k)) := by
          rw [h2d, List.range_add, List.map_append, List.map_map]; congr 1
          apply List.map_congr_left; intro k _; simp [Nat.add_assoc]
        rw [hr, List.prod_append]
        set Lp := ((List.range (2 ^ d)).map (fun k => elemFn (l + k))).prod
        set Rp := ((List.range (2 ^ d)).map (fun k => elemFn ((l + 2 ^ d) + k))).prod
        apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
        constructor
        · rintro ⟨g, hg, hgv⟩; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          simp only [NC1Formula.eval, Bool.and_eq_true] at hgv
          have hL1 : Lp = p.1 := of_decide_eq_true ((ih l p.1).2.2.2.symm.trans hgv.1)
          have hR1 : Rp = p.2 := of_decide_eq_true ((ih (l + 2 ^ d) p.2).2.2.2.symm.trans hgv.2)
          rw [hL1, hR1]; exact decide_eq_true ((hp_mem m p).mp hp)
        · intro heqm; have hmul := of_decide_eq_true heqm
          refine ⟨.and (left Lp) (right Rp), List.mem_map.mpr ⟨(Lp, Rp), (hp_mem m _).mpr hmul, rfl⟩, ?_⟩
          simp only [NC1Formula.eval, Bool.and_eq_true]
          exact ⟨(ih l Lp).2.2.2.trans (by simp [Lp]), (ih (l + 2 ^ d) Rp).2.2.2.trans (by simp [Rp])⟩
      exact ⟨hwf, hdep, hsz, hev⟩

private theorem lt_pow_succ_log2_bt : ∀ m : Nat, m < 2 ^ (Nat.log2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      rcases le_or_gt 2 m with hm | hm
      · rw [Nat.log2_def]; simp only [hm, ↓reduceIte, Nat.pow_succ]
        have ih' := ih (m / 2) (Nat.div_lt_self (by omega) (by omega))
        omega
      · interval_cases m <;> decide

private theorem nat_log2_tree_bounds (L A k n : Nat) (hL : L ≤ A * (n + 2) ^ k) :
    let d := Nat.log2 L + 1
    L ≤ 2 ^ d ∧ 2 ^ d ≤ 2 * (A + 1) * (n + 2) ^ k ∧
    d ≤ k * Nat.log2 (n + 2) + (k + Nat.clog 2 (A + 1) + 1) := by
  let d := Nat.log2 L + 1
  have h1 : L ≤ 2 ^ d := Nat.le_of_lt (lt_pow_succ_log2_bt L)
  have h2 : 2 ^ d ≤ 2 * (A + 1) * (n + 2) ^ k := by
    by_cases hL0 : L = 0
    · subst hL0; have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega); simp [d]; nlinarith
    · have hle : 2 ^ Nat.log2 L ≤ L := Nat.log2_self_le hL0
      have hpow : 2 ^ d = 2 * 2 ^ Nat.log2 L := by dsimp only [d]; rw [Nat.pow_succ']
      have hA : A ≤ A + 1 := Nat.le_succ A
      have hAp := Nat.mul_le_mul_right ((n + 2) ^ k) hA
      have hL' := le_trans hle (le_trans hL hAp)
      rw [hpow]; nlinarith
  have h3 : d ≤ k * Nat.log2 (n + 2) + (k + Nat.clog 2 (A + 1) + 1) := by
    let T := k * Nat.log2 (n + 2) + (k + Nat.clog 2 (A + 1))
    have hn2 : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := lt_pow_succ_log2_bt (n + 2)
    have hA1 : A + 1 ≤ 2 ^ Nat.clog 2 (A + 1) := Nat.le_pow_clog (by omega) (A + 1)
    have hLt : L < 2 ^ T := by
      have hp1 : L < (A + 1) * (n + 2) ^ k := by
        have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
        calc L ≤ A * (n + 2) ^ k := hL
          _ < A * (n + 2) ^ k + (n + 2) ^ k := by omega
          _ = (A + 1) * (n + 2) ^ k := by rw [Nat.add_mul, Nat.one_mul]
      have hp2 : (n + 2) ^ k ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ k := Nat.pow_le_pow_left (le_of_lt hn2) k
      calc L < (A + 1) * (n + 2) ^ k := hp1
        _ ≤ 2 ^ Nat.clog 2 (A + 1) * (2 ^ (Nat.log2 (n + 2) + 1)) ^ k := Nat.mul_le_mul hA1 hp2
        _ = 2 ^ T := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    by_cases hL0 : L = 0
    · subst hL0; simp [d]; omega
    · have hpow : 2 ^ Nat.log2 L < 2 ^ T := lt_of_le_of_lt (Nat.log2_self_le hL0) hLt
      have hlt : Nat.log2 L < T := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      dsimp only [d]; omega
  exact ⟨h1, h2, h3⟩

private theorem list_prod_take_range_one {M : Type*} [Monoid M] (ms : List M) (N : Nat) (hN : ms.length ≤ N) :
    ((List.range N).map fun i => ms.getD i 1).prod = ms.prod := by
  have hsplit : N = ms.length + (N - ms.length) := by omega
  conv_lhs => rw [hsplit, List.range_add, List.map_append, List.prod_append]
  have h1 : (List.range ms.length).map (fun i => ms.getD i 1) = ms := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < ms.length
    · simp [hi, List.getD_eq_getElem?_getD]
    · simp [Nat.not_lt.mp hi]
  have h2 : ∀ k ∈ (List.range (N - ms.length)).map (fun j => ms.getD (ms.length + j) 1), k = (1 : M) := by
    intro k hk; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  rw [h1, List.map_map]
  change ms.prod * ((List.range (N - ms.length)).map fun j => ms.getD (ms.length + j) 1).prod = ms.prod
  rw [List.prod_eq_one h2, mul_one]

private theorem nc1ProdTree_inNC1 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (D₀ S₀ A k : Nat) (hS₀ : 1 ≤ S₀) (lenFn : Nat → Nat) (hlen : ∀ n, lenFn n ≤ A * (n + 2) ^ k)
    (leaf : (n : Nat) → Nat → M → NC1Formula)
    (hl_wf : ∀ n l m, (leaf n l m).valid n = true) (hl_dep : ∀ n l m, (leaf n l m).depth ≤ D₀)
    (hl_sz : ∀ n l m, (leaf n l m).size ≤ S₀)
    (elemFn : Nat → Word → Nat → M)
    (hl_ev : ∀ n x l m, (leaf n l m).eval x = decide (elemFn n x l = m))
    (accept : Nat → M → Bool) {L : Word → Bool}
    (hL : ∀ n, ∀ x ∈ wordsOfLen n,
      accept n ((List.range (lenFn n)).map (elemFn n x)).prod = L x) :
    InNC1 L := by
  classical
  let K := Fintype.card M
  let elems : List M := Finset.univ.toList
  let allPairs : List (M × M) := Finset.univ.toList
  let pairs (m : M) : List (M × M) := allPairs.filter fun p => decide (p.1 * p.2 = m)
  have hp_len : ∀ m : M, (pairs m).length ≤ K * K := fun m =>
    Nat.le_trans (List.length_filter_le _ _) (by simp [allPairs, K, Fintype.card_prod])
  have hp_mem : ∀ m (p : M × M), p ∈ pairs m ↔ p.1 * p.2 = m := fun m p => by
    simp [pairs, allPairs]
  let B := 4 * K * K + 1; let eB := Nat.clog 2 B
  let leafPad (n l : Nat) (m : M) : NC1Formula :=
    if l < lenFn n then leaf n l m else .const (decide (m = 1))
  let F (n : Nat) : NC1Formula :=
    let tree := nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0
    nc1ListFold false ((elems.filter (accept n)).map tree)
  let c := k * (K * K + 1)
  let d₀ := D₀ + K + (k + Nat.clog 2 (A + 1) + 1) * (K * K + 1)
  let A_out := K * (S₀ * (2 * (A + 1)) ^ eB + 1) + 1
  have hleaf : ∀ n x (elemFn : Nat → M)
      (hl : ∀ l m, (leaf n l m).eval x = decide (elemFn l = m)),
      let padFn (l : Nat) : M := if l < lenFn n then elemFn l else 1
      ∀ d l m,
        let G := nc1ProdTree (leafPad n) pairs d l m
        G.valid n = true ∧ G.depth ≤ D₀ + d * (K * K + 1) ∧ G.size ≤ S₀ * B ^ d ∧
        G.eval x = decide (((List.range (2 ^ d)).map (fun k => padFn (l + k))).prod = m) := by
    intro n x elemFn hl padFn
    exact nc1ProdTree_spec n D₀ S₀ hS₀ (leafPad n) pairs hp_len hp_mem
      (fun l m => by dsimp [leafPad]; split_ifs; exact hl_wf _ _ _; rfl)
      (fun l m => by dsimp [leafPad]; split_ifs; exact hl_dep _ _ _; simp [NC1Formula.depth])
      (fun l m => by dsimp [leafPad]; split_ifs; exact hl_sz _ _ _; simp [NC1Formula.size]; exact hS₀)
      x padFn (fun l m => by dsimp [leafPad, padFn]; split_ifs <;> simp [hl, NC1Formula.eval, eq_comm])
  refine ⟨c, d₀, A_out, k * eB, F, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · apply nc1ListFold_valid; intro g hg; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hg
    exact (hleaf n [] (elemFn n []) (hl_ev n []) _ 0 m).1
  · have hb := nat_log2_tree_bounds (lenFn n) A k n (hlen n)
    have ht : ∀ g ∈ (elems.filter (accept n)).map (nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0),
        g.depth ≤ D₀ + (Nat.log2 (lenFn n) + 1) * (K * K + 1) := fun g hg => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hg
      exact (hleaf n [] (elemFn n []) (hl_ev n []) _ 0 m).2.1
    have hld := nc1ListFold_depth_le false _ _ ht
    have hfl : ((elems.filter (accept n)).map
        (nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0)).length ≤ K := by
      rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp [elems, K])
    have hmul : (Nat.log2 (lenFn n) + 1) * (K * K + 1) ≤
        (k * Nat.log2 (n + 2) + (k + Nat.clog 2 (A + 1) + 1)) * (K * K + 1) :=
      Nat.mul_le_mul_right (K * K + 1) hb.2.2
    dsimp only [F, c, d₀]
    calc (nc1ListFold false ((elems.filter (accept n)).map
            (nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0))).depth
        ≤ ((elems.filter (accept n)).map
            (nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0)).length +
            (D₀ + (Nat.log2 (lenFn n) + 1) * (K * K + 1)) := hld
      _ ≤ K + (D₀ + (k * Nat.log2 (n + 2) + (k + Nat.clog 2 (A + 1) + 1)) * (K * K + 1)) := by omega
      _ = k * (K * K + 1) * Nat.log2 (n + 2) +
            (D₀ + K + (k + Nat.clog 2 (A + 1) + 1) * (K * K + 1)) := by ring
  · have hb := nat_log2_tree_bounds (lenFn n) A k n (hlen n)
    let d := Nat.log2 (lenFn n) + 1
    have hB : B ^ d ≤ (2 * (A + 1)) ^ eB * (n + 2) ^ (k * eB) := by
      have hBe : B ≤ 2 ^ eB := Nat.le_pow_clog (by omega) B
      calc B ^ d ≤ (2 ^ eB) ^ d := Nat.pow_le_pow_left hBe d
        _ = (2 ^ d) ^ eB := by rw [← Nat.pow_mul, Nat.mul_comm eB d, Nat.pow_mul]
        _ ≤ (2 * (A + 1) * (n + 2) ^ k) ^ eB := Nat.pow_le_pow_left hb.2.1 eB
        _ = (2 * (A + 1)) ^ eB * (n + 2) ^ (k * eB) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have ht : ∀ g ∈ (elems.filter (accept n)).map (nc1ProdTree (leafPad n) pairs d 0),
        g.size ≤ S₀ * (2 * (A + 1)) ^ eB * (n + 2) ^ (k * eB) := fun g hg => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hg
      have hs := (hleaf n [] (elemFn n []) (hl_ev n []) d 0 m).2.2.1
      exact le_trans hs (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S₀ hB)
    have hls := nc1ListFold_size_le false _ _ ht
    have hfl : ((elems.filter (accept n)).map (nc1ProdTree (leafPad n) pairs d 0)).length ≤ K := by
      rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp [elems, K])
    have hp1 : 1 ≤ (n + 2) ^ (k * eB) := Nat.pow_pos (by omega)
    have h1 : S₀ * (2 * (A + 1)) ^ eB * (n + 2) ^ (k * eB) + 1 ≤
        (S₀ * (2 * (A + 1)) ^ eB + 1) * (n + 2) ^ (k * eB) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul hfl h1
    dsimp only [F, A_out]
    calc (nc1ListFold false ((elems.filter (accept n)).map (nc1ProdTree (leafPad n) pairs d 0))).size
        ≤ ((elems.filter (accept n)).map (nc1ProdTree (leafPad n) pairs d 0)).length *
            (S₀ * (2 * (A + 1)) ^ eB * (n + 2) ^ (k * eB) + 1) + 1 := hls
      _ ≤ K * ((S₀ * (2 * (A + 1)) ^ eB + 1) * (n + 2) ^ (k * eB)) + (n + 2) ^ (k * eB) := by omega
      _ = (K * (S₀ * (2 * (A + 1)) ^ eB + 1) + 1) * (n + 2) ^ (k * eB) := by ring
  · have hb := nat_log2_tree_bounds (lenFn n) A k n (hlen n)
    let ms := (List.range (lenFn n)).map (elemFn n x)
    have htree : ∀ m : M, (nc1ProdTree (leafPad n) pairs (Nat.log2 (lenFn n) + 1) 0 m).eval x =
        decide (ms.prod = m) := fun m => by
      have hsp := (hleaf n x (elemFn n x) (hl_ev n x) (Nat.log2 (lenFn n) + 1) 0 m).2.2.2
      rw [hsp]; congr 1
      have hms_len : ms.length = lenFn n := by simp [ms]
      have heq : (List.range (2 ^ (Nat.log2 (lenFn n) + 1))).map
            (fun k => if 0 + k < lenFn n then elemFn n x (0 + k) else 1) =
          (List.range (2 ^ (Nat.log2 (lenFn n) + 1))).map fun i => ms.getD i 1 := by
        apply List.map_congr_left; intro i _; simp only [Nat.zero_add]
        by_cases hi : i < lenFn n
        · simp [hi, ms, List.getD_eq_getElem?_getD]
        · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (hms_len ▸ Nat.not_lt.mp hi), Option.getD_none]
      rw [heq, list_prod_take_range_one ms _ (hms_len ▸ hb.1)]
    dsimp only [F]; rw [nc1ListFold_eval]; simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
    rw [← hL n x hx]
    by_cases hacc : accept n ms.prod = true
    · rw [hacc, List.any_eq_true]
      exact ⟨ms.prod, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), hacc⟩, by simp [htree]⟩
    · have hf : accept n ms.prod = false := Bool.eq_false_iff.mpr hacc
      rw [hf, Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨m, hm, hev⟩; have hmeq := of_decide_eq_true ((htree m).symm.trans hev)
      subst hmeq; exact absurd (List.mem_filter.mp hm).2 hacc

/-- `NC1Formula` predicate testing whether instruction `instr` emits monoid element `m`. -/
def nc1InstrPred (M : Type*) [DecidableEq M] {n : Nat} (instr : MonoidInstr M n) (m : M) : NC1Formula :=
  match instr.varIdx? with
  | none => .const (decide (instr.onFalse = m))
  | some idx =>
      match decide (instr.onTrue = m), decide (instr.onFalse = m) with
      | true, true => .const true
      | true, false => .input idx.val
      | false, true => .neg (.input idx.val)
      | false, false => .const false

/-- **Balanced-Tree `NC¹` Upper Bound (`polyMonoidComputes_inNC1`):**
For every fixed finite monoid `M`, every polynomial-length `M`-program computes a language in `InNC1`. -/
theorem polyMonoidComputes_inNC1 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {L : Word → Bool} (hL : PolyMonoidComputes M L) : InNC1 L := by
  rcases hL with ⟨A, k, P, hlen, hev⟩
  refine nc1ProdTree_inNC1 0 2 A k (by omega) (fun n => (P n).instrs.length) hlen
    (fun n l m => nc1InstrPred M ((P n).instrs.getD l ⟨none, 1, 1⟩) m)
    (fun n l m => by
      rcases ((P n).instrs.getD l ⟨none, 1, 1⟩) with ⟨_ | idx, _, _⟩
      · rfl
      · dsimp [nc1InstrPred]; split <;> simp [NC1Formula.valid, idx.isLt])
    (fun n l m => by
      rcases ((P n).instrs.getD l ⟨none, 1, 1⟩) with ⟨_ | _, _, _⟩
      · rfl
      · dsimp [nc1InstrPred]; split <;> simp [NC1Formula.depth])
    (fun n l m => by
      rcases ((P n).instrs.getD l ⟨none, 1, 1⟩) with ⟨_ | _, _, _⟩
      · simp [nc1InstrPred, NC1Formula.size]
      · dsimp [nc1InstrPred]; split <;> simp [NC1Formula.size])
    (fun n x l => ((P n).instrs.getD l ⟨none, 1, 1⟩).eval x)
    (fun n x l m => by
      rcases ((P n).instrs.getD l ⟨none, 1, 1⟩) with ⟨_ | idx, onF, onT⟩
      · rfl
      · dsimp [nc1InstrPred, MonoidInstr.eval]
        by_cases hlu : lookup x idx.val = true <;> by_cases ht : onT = m <;> by_cases hf : onF = m <;>
          simp [NC1Formula.eval, hlu, ht, hf])
    (fun n m => (P n).accept m) (fun n x hx => by
      have hmap : (List.range (P n).instrs.length).map (fun l => ((P n).instrs.getD l ⟨none, 1, 1⟩).eval x) =
          (P n).instrs.map (·.eval x) := by
        apply List.ext_getElem?; intro i
        by_cases hi : i < (P n).instrs.length <;> simp [hi, List.getD_eq_getElem?_getD]
      rw [hmap]; exact hev n x hx)

/-- **Word Problem `W(M)` in `NC¹` (`wordProblemAt_inNC1`):**
For every fixed finite monoid `M` and target `target : M`, `wordProblemAt M target` lies in `InNC1`. -/
theorem wordProblemAt_inNC1 (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] (target : M) :
    InNC1 (wordProblemAt M target) := by
  let b := encWidth M
  let leaf (n l : Nat) (m : M) : NC1Formula :=
    nc1ListFold false ((matchingPatterns M m).map fun bs =>
      nc1ListFold true ((List.range b).map fun j =>
        if bs.getD j false then .input (l * b + j) else .neg (.input (l * b + j))))
  refine nc1ProdTree_inNC1 (b + 2 ^ b) (2 ^ b * (b * 3 + 2) + 1) 1 1 (by omega)
    (fun n => n / b) (fun n => by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_trans (Nat.div_le_self n b) (by omega))
    (fun n l m => if l * b + b ≤ n then leaf n l m else .const (decide (m = 1)))
    (fun n l m => by
      split_ifs with hlt
      · apply nc1ListFold_valid; intro g hg; obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hg
        apply nc1ListFold_valid; intro u hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        have hjb : j < b := List.mem_range.mp hj; split_ifs <;> exact decide_eq_true (by omega)
      · rfl)
    (fun n l m => by
      split_ifs
      · apply Nat.le_trans (nc1ListFold_depth_le false b _ (fun g hg => by
          obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hg
          apply Nat.le_trans (nc1ListFold_depth_le true 0 _ (fun u hu => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; split_ifs <;> simp [NC1Formula.depth]))
          simp [List.length_map, List.length_range]))
        have hml : (matchingPatterns M m).length ≤ 2 ^ b := matchingPatterns_length_le M m
        rw [List.length_map]; omega
      · simp [NC1Formula.depth])
    (fun n l m => by
      split_ifs
      · apply Nat.le_trans (nc1ListFold_size_le false (b * 3 + 1) _ (fun g hg => by
          obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hg
          apply Nat.le_trans (nc1ListFold_size_le true 2 _ (fun u hu => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; split_ifs <;> simp [NC1Formula.size]))
          simp [List.length_map, List.length_range]))
        have hml : (matchingPatterns M m).length ≤ 2 ^ b := matchingPatterns_length_le M m
        rw [List.length_map]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hml) 1
      · simp [NC1Formula.size])
    (fun n x l => if l * b + b ≤ n then decElem M (sliceBlock x l b) else 1)
    (fun n x l m => by
      split_ifs with hlt
      · dsimp only [leaf]; rw [nc1ListFold_eval]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨g, hg, hgv⟩; obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hg
          rw [nc1ListFold_eval] at hgv; simp only [↓reduceIte, List.all_eq_true] at hgv
          have hbs_len := matchingPatterns_elem_length M hbs
          have hsb : sliceBlock x l b = bs := by
            apply List.ext_getElem?; intro j; by_cases hj : j < b
            · have hjv := hgv _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
              dsimp only [sliceBlock]; rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
                List.getElem?_eq_getElem (by omega)]; congr 1
              have hgd : bs.getD j false = bs[j]'(by omega) := getD_getElem bs false (by omega)
              split_ifs at hjv with hbit
              · exact hjv.trans (hgd ▸ hbit).symm
              · simp [NC1Formula.eval] at hjv; exact hjv.trans (hgd ▸ Bool.eq_false_iff.mpr hbit).symm
            · rw [List.getElem?_eq_none (by simp [Nat.not_lt.mp hj]),
                List.getElem?_eq_none (by rw [hbs_len]; exact Nat.not_lt.mp hj)]
          rw [hsb]; exact ((matchingPatterns_mem_iff M m bs).mp hbs).2
        · intro hdec
          have hbs : sliceBlock x l b ∈ matchingPatterns M m :=
            (matchingPatterns_mem_iff M m _).mpr ⟨sliceBlock_length x l b, hdec⟩
          refine ⟨_, List.mem_map.mpr ⟨sliceBlock x l b, hbs, rfl⟩, ?_⟩
          rw [nc1ListFold_eval]; simp only [↓reduceIte, List.all_eq_true]
          intro u hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; have hjb : j < b := List.mem_range.mp hj
          have hbit_eq : (sliceBlock x l b).getD j false = lookup x (l * b + j) := by
            dsimp only [sliceBlock]; rw [getD_getElem _ _ (by simp [hjb])]; simp
          rw [hbit_eq]; split_ifs with hbit
          · exact hbit
          · simp [NC1Formula.eval]; exact Bool.eq_false_iff.mpr hbit
      · simp [NC1Formula.eval, eq_comm])
    (fun _ m => decide (m = target))
    (fun n x hx => by
      have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      have hbl : (List.range (n / b)).map (fun l => if l * b + b ≤ n then decElem M (sliceBlock x l b) else 1) =
          decodeBlocks M x := by
        dsimp only [decodeBlocks]; rw [hlen_x]; apply List.map_congr_left; intro l hl
        have hlb : l < n / b := List.mem_range.mp hl
        have hmul := Nat.mul_le_mul_right b hlb; have hdiv := Nat.div_mul_le_self n b
        rw [Nat.succ_mul] at hmul; simp only [show l * b + b ≤ n by omega, ↓reduceIte]; rfl
      rw [hbl]; rfl)

end PNP.BT88MonoidProgramCore


