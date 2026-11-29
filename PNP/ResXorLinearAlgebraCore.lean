/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.TreeCPVsDAGCP

/-!
# Itsykson–Sokolov Parity Resolution (`Res(⊕)`), `𝔽₂` RREF Engine, & Rado 1-Pivot Theorem

This module builds the proof-theoretic and `𝔽₂` linear-algebraic foundation for the unconditional
exponential separation `TreeRes(⊕) ⊊_p DAG-Res(⊕)` (completed in `PNP.TreeResXorAndAtlas`):

1. **Full Itsykson–Sokolov (*APAL 2020*) Linear Resolution `Res(⊕)`:**
   - Defines `𝔽₂` linear literals `LinLit n` (`⟨v, x⟩ = b`) and linear clauses `LinClause n`,
     syntactically checkable linear-combination tautology and weakening certificates (`linNegSum`),
     `TreeResXorTree` / `TreeResXorProof` (`treeResXorSystem`), and `DAGResXorStep` /
     `DAGResXorProof` (`dagResXorSystem`).
   - Proves soundness (`treeResXor_sound`, `dagResXor_sound`), exact `p`-simulations
     (`dagResXor_p_simulates_treeResXor`, `dagResXor_p_simulates_dagRes`,
     `parityExtended_to_dagResXor`), and the affine-subspace Prover–Delayer lower bound
     (`prover_delayer_treeResXor_lb`).
2. **Self-Contained `𝔽₂` Reduced Row-Echelon Engine & Rado's 1-Pivot-Per-Block Theorem:**
   - Constructs ordered reduced row-echelon bases (`rrefReduce`, `rrefInsert`, `rrefBuild`,
     `rrefSolve`), proves exact solution-count invariance (`rref_sols_length` = `2 ^ (n - |B|)`),
     dimension invariance (`rref_length_eq_of_same_sols`), coordinate projection Rank-Nullity
     (`f2_rank_nullity`, `f2SubDim_cons_le`, `f2SubDim_proj_eq`), and the 2-case inductive proof
     of Rado's 1-pivot-per-block theorem (`rado_one_pivot_per_block`, `affine_one_pivot_rref`).

Prior-art attribution: extends the resolution and parity-resolution infrastructure in `pnp` while
acknowledging prior parity-system and Cutting Planes formalizations in `cslib-frontier`
(`Logics/Propositional/CuttingPlanes/*`, `Logics/Propositional/ParitySystem/*`),
`bernborgess/lean-cutting-planes`, and `open-goat/pequalnp-proofs` (`L107`).
-/

namespace PNP.ResXorLinearAlgebraCore

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.PudlakRealMonotoneCore
open PNP.TreeCPCommunicationCore
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP

/-! ## Section 1: `𝔽₂` Vectors, Linear Clauses, and Itsykson–Sokolov `Res(⊕)` -/

/-- Boolean vector in `𝔽₂^n`. -/
abbrev F2Vec (n : Nat) := Fin n → Bool

/-- Zero vector in `𝔽₂^n`. -/
def f2Zero (n : Nat) : F2Vec n := fun _ => false

/-- Standard basis vector `e_i` in `𝔽₂^n`. -/
def f2Unit (n : Nat) (i : Fin n) : F2Vec n := fun j => decide (j = i)

/-- Componentwise `𝔽₂` vector addition (`xor`). -/
def f2Add {n : Nat} (u v : F2Vec n) : F2Vec n := fun i => xor (u i) (v i)

/-- `𝔽₂` inner product `⟨u, a⟩ = ⨁_{i < n} (u i ∧ a i)`. -/
def f2Dot {n : Nat} (u a : F2Vec n) : Bool :=
  (List.finRange n).foldr (fun i acc => xor (u i && a i) acc) false

/-- Commutativity of `f2Add`. -/
theorem f2Add_comm {n : Nat} (u v : F2Vec n) : f2Add u v = f2Add v u :=
  funext fun i => Bool.xor_comm (u i) (v i)

/-- Associativity of `f2Add`. -/
theorem f2Add_assoc {n : Nat} (u v w : F2Vec n) : f2Add (f2Add u v) w = f2Add u (f2Add v w) :=
  funext fun i => Bool.xor_assoc (u i) (v i) (w i)

/-- Self-cancellation of `f2Add`. -/
theorem f2Add_self {n : Nat} (u : F2Vec n) : f2Add u u = f2Zero n :=
  funext fun i => Bool.xor_self (u i)

/-- Left zero identity of `f2Add`. -/
theorem f2Add_zero_left {n : Nat} (u : F2Vec n) : f2Add (f2Zero n) u = u :=
  funext fun i => Bool.false_xor (u i)

/-- Right zero identity of `f2Add`. -/
theorem f2Add_zero_right {n : Nat} (u : F2Vec n) : f2Add u (f2Zero n) = u :=
  funext fun i => Bool.xor_false (u i)

private theorem foldr_xor_zero {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) :
    l.foldr (fun i acc => xor (f i) acc) false = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, h x List.mem_cons_self, Bool.false_xor]
      exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem foldr_xor_add {α : Type} (l : List α) (f g : α → Bool) :
    l.foldr (fun i acc => xor (xor (f i) (g i)) acc) false =
      xor (l.foldr (fun i acc => xor (f i) acc) false)
          (l.foldr (fun i acc => xor (g i) acc) false) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      cases f x <;> cases g x <;>
        cases xs.foldr (fun i acc => xor (f i) acc) false <;>
        cases xs.foldr (fun i acc => xor (g i) acc) false <;> rfl

/-- Left zero vanishing of `f2Dot`. -/
theorem f2Dot_zero_left {n : Nat} (a : F2Vec n) : f2Dot (f2Zero n) a = false :=
  foldr_xor_zero (List.finRange n) _ (fun _ _ => rfl)

/-- Right zero vanishing of `f2Dot`. -/
theorem f2Dot_zero_right {n : Nat} (u : F2Vec n) : f2Dot u (f2Zero n) = false :=
  foldr_xor_zero (List.finRange n) _ (fun i _ => by simp [f2Zero])

/-- Left additivity of `f2Dot`. -/
theorem f2Dot_add_left {n : Nat} (u v a : F2Vec n) :
    f2Dot (f2Add u v) a = xor (f2Dot u a) (f2Dot v a) := by
  dsimp only [f2Dot, f2Add]
  have hcongr : ∀ l : List (Fin n),
      l.foldr (fun i acc => xor (xor (u i) (v i) && a i) acc) false =
      l.foldr (fun i acc => xor (xor (u i && a i) (v i && a i)) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        cases u x <;> cases v x <;> cases a x <;> rfl
  rw [hcongr, foldr_xor_add]

/-- Right additivity of `f2Dot`. -/
theorem f2Dot_add_right {n : Nat} (u a b : F2Vec n) :
    f2Dot u (f2Add a b) = xor (f2Dot u a) (f2Dot u b) := by
  dsimp only [f2Dot, f2Add]
  have hcongr : ∀ l : List (Fin n),
      l.foldr (fun i acc => xor (u i && xor (a i) (b i)) acc) false =
      l.foldr (fun i acc => xor (xor (u i && a i) (u i && b i)) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        cases u x <;> cases a x <;> cases b x <;> rfl
  rw [hcongr, foldr_xor_add]

/-- Inner product with a standard basis vector `f2Unit n j` extracts `a j`. -/
theorem f2Dot_unit_left {n : Nat} (j : Fin n) (a : F2Vec n) : f2Dot (f2Unit n j) a = a j := by
  dsimp only [f2Dot, f2Unit]
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun i acc => xor (decide (i = j) && a i) acc) false =
      if j ∈ l then a j else false := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, ih hxs_nd]
        by_cases hxj : x = j
        · subst hxj
          simp [hx_not]
        · have hne : j ≠ x := fun h => hxj h.symm
          by_cases hmem : j ∈ xs <;> simp [hxj, hne, hmem]
  rw [haux (List.finRange n) (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

/-- Symmetry of `f2Dot`. -/
theorem f2Dot_comm {n : Nat} (u a : F2Vec n) : f2Dot u a = f2Dot a u := by
  dsimp only [f2Dot]
  have haux : ∀ l : List (Fin n),
      l.foldr (fun i acc => xor (u i && a i) acc) false =
      l.foldr (fun i acc => xor (a i && u i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, ih, Bool.and_comm]
  exact haux (List.finRange n)

/-- Inner product with a standard basis vector `f2Unit n j` on the right extracts `u j`. -/
theorem f2Dot_unit_right {n : Nat} (u : F2Vec n) (j : Fin n) : f2Dot u (f2Unit n j) = u j := by
  rw [f2Dot_comm, f2Dot_unit_left]

/-- Congruence of `f2Dot` on the support of `u`. -/
theorem f2Dot_congr_on_supp {n : Nat} {u a b : F2Vec n}
    (h : ∀ i : Fin n, u i = true → a i = b i) : f2Dot u a = f2Dot u b := by
  dsimp only [f2Dot]
  have haux : ∀ l : List (Fin n),
      l.foldr (fun i acc => xor (u i && a i) acc) false =
      l.foldr (fun i acc => xor (u i && b i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        cases hux : u x with
        | false => rfl
        | true => rw [h x hux]
  exact haux (List.finRange n)

/-- Splitting out a single coordinate `p` from `f2Dot u a`. -/
theorem f2Dot_split_coord {n : Nat} (u a : F2Vec n) (p : Fin n) :
    f2Dot u a = xor (u p && a p) (f2Dot (fun i => if i == p then false else u i) a) := by
  have hdecomp : u = f2Add (fun i => if i == p then u p else false)
      (fun i => if i == p then false else u i) := by
    funext i
    dsimp only [f2Add]
    by_cases hip : i = p
    · subst hip; simp
    · have hb : (i == p) = false := beq_false_of_ne hip
      simp [hb]
  conv_lhs => rw [hdecomp]
  rw [f2Dot_add_left]
  congr 1
  cases hup : u p with
  | false =>
      have h0 : (fun i : Fin n => if i == p then false else false) = f2Zero n :=
        funext fun i => by cases (i == p) <;> rfl
      rw [h0, f2Dot_zero_left]; rfl
  | true =>
      have h1 : (fun i : Fin n => if i == p then true else false) = f2Unit n p :=
        funext fun i => by
          dsimp only [f2Unit]
          by_cases hip : i = p
          · subst hip; simp
          · have hb : (i == p) = false := beq_false_of_ne hip
            simp [hb, hip]
      rw [h1, f2Dot_unit_left]; rfl

/-- An `𝔽₂` linear literal `⟨vec, x⟩ = rhs`. -/
structure LinLit (n : Nat) where
  vec : F2Vec n
  rhs : Bool
  deriving DecidableEq

/-- Evaluate `LinLit` under Boolean assignment `a`. -/
def LinLit.eval {n : Nat} (l : LinLit n) (a : F2Vec n) : Bool :=
  f2Dot l.vec a == l.rhs

/-- Negation of a linear literal: `¬(⟨v, x⟩ = b) ↔ (⟨v, x⟩ = !b)`. -/
def LinLit.neg {n : Nat} (l : LinLit n) : LinLit n :=
  ⟨l.vec, !l.rhs⟩

/-- `𝔽₂` linear sum of two linear equations `⟨v₁, x⟩ = b₁` and `⟨v₂, x⟩ = b₂`. -/
def LinLit.add {n : Nat} (l₁ l₂ : LinLit n) : LinLit n :=
  ⟨f2Add l₁.vec l₂.vec, xor l₁.rhs l₂.rhs⟩

/-- Exact evaluation of `LinLit.neg`. -/
theorem LinLit.eval_neg {n : Nat} (l : LinLit n) (a : F2Vec n) :
    l.neg.eval a = !l.eval a := by
  dsimp only [LinLit.eval, LinLit.neg]
  cases f2Dot l.vec a <;> cases l.rhs <;> rfl

/-- Double negation identity for `LinLit`. -/
theorem LinLit.neg_neg {n : Nat} (l : LinLit n) : l.neg.neg = l := by
  cases l with
  | mk v b => cases b <;> rfl

/-- Soundness of adding two satisfied `LinLit` equations. -/
theorem LinLit.eval_add_of_true {n : Nat} {l₁ l₂ : LinLit n} {a : F2Vec n}
    (h1 : l₁.eval a = true) (h2 : l₂.eval a = true) : (l₁.add l₂).eval a = true := by
  dsimp only [LinLit.eval, LinLit.add] at h1 h2 ⊢
  rw [f2Dot_add_left, eq_of_beq h1, eq_of_beq h2]
  exact beq_self_eq_true _

/-- Adding a satisfied `LinLit` equation preserves the truth value of any other `LinLit`. -/
theorem LinLit.eval_add_eq_of_true {n : Nat} {l₁ l₂ : LinLit n} {a : F2Vec n}
    (h2 : l₂.eval a = true) : (l₁.add l₂).eval a = l₁.eval a := by
  dsimp only [LinLit.eval, LinLit.add] at h2 ⊢
  rw [f2Dot_add_left, eq_of_beq h2]
  cases f2Dot l₁.vec a <;> cases l₁.rhs <;> cases l₂.rhs <;> rfl

/-- Embed an ordinary Boolean literal `Lit n` into `LinLit n`. -/
def litToLinLit {n : Nat} (l : Lit n) : LinLit n :=
  ⟨f2Unit n l.var, l.sign⟩

/-- Exact semantic agreement of `litToLinLit`. -/
theorem eval_litToLinLit {n : Nat} (l : Lit n) (a : F2Vec n) :
    (litToLinLit l).eval a = l.eval a := by
  dsimp only [LinLit.eval, litToLinLit, Lit.eval]
  rw [f2Dot_unit_left]

/-- A linear clause `LinClause n` is a disjunction of `𝔽₂` linear literals. -/
abbrev LinClause (n : Nat) := List (LinLit n)

/-- Evaluate a `LinClause` under Boolean assignment `a`. -/
def LinClause.eval {n : Nat} (C : LinClause n) (a : F2Vec n) : Bool :=
  C.any fun l => l.eval a

/-- Embed a standard CNF `Clause n` into a `LinClause n`. -/
def clauseToLinClause {n : Nat} (C : Clause n) : LinClause n :=
  C.map litToLinLit

/-- Exact semantic agreement of `clauseToLinClause`. -/
theorem eval_clauseToLinClause {n : Nat} (C : Clause n) (a : F2Vec n) :
    (clauseToLinClause C).eval a = C.eval a := by
  dsimp only [LinClause.eval, clauseToLinClause, Clause.eval]
  rw [List.any_map]
  have haux : ∀ l : List (Lit n),
      (l.any fun x => (litToLinLit x).eval a) = l.any fun x => x.eval a := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs _ => simp only [List.any_cons, eval_litToLinLit]
  exact haux C

/-- Sum of the negated linear equations `{d.neg : d ∈ S}` used as syntactic certificates for
`𝔽₂`-linear tautologies and linear-combination weakening in Itsykson–Sokolov `Res(⊕)`. -/
def linNegSum {n : Nat} : List (LinLit n) → LinLit n
  | [] => ⟨f2Zero n, false⟩
  | d :: ds => d.neg.add (linNegSum ds)

/-- Soundness of `linNegSum`: if every literal in `S` evaluates to `false` under `a`, then
`linNegSum S` evaluates to `true` under `a`. -/
theorem linNegSum_sound {n : Nat} :
    ∀ (S : List (LinLit n)) {a : F2Vec n},
      (∀ d ∈ S, d.eval a = false) → (linNegSum S).eval a = true
  | [], a, _ => by dsimp only [linNegSum, LinLit.eval]; rw [f2Dot_zero_left]; rfl
  | d :: ds, a, h => by
      have hd : d.neg.eval a = true := by
        rw [LinLit.eval_neg, h d List.mem_cons_self]; rfl
      have hds := linNegSum_sound ds (fun x hx => h x (List.mem_cons_of_mem d hx))
      exact LinLit.eval_add_of_true hd hds

/-- Syntactic certificate that `LinClause` `C` is an `𝔽₂` tautology (`S ⊆ C` with `¬S ⊢ (0 = 1)`). -/
def isLinTautCert {n : Nat} (C S : LinClause n) : Bool :=
  S.all (fun d => decide (d ∈ C)) && decide (linNegSum S = ⟨f2Zero n, true⟩)

/-- Soundness of `isLinTautCert`: every certified tautology holds on every assignment. -/
theorem isLinTautCert_sound {n : Nat} {C S : LinClause n} (h : isLinTautCert C S = true)
    (a : F2Vec n) : C.eval a = true := by
  dsimp only [isLinTautCert] at h
  obtain ⟨hsub, hsum⟩ := Bool.and_eq_true_iff.mp h
  cases hc : C.eval a with
  | true => rfl
  | false =>
      have hall : ∀ d ∈ S, d.eval a = false := fun d hd => by
        have hdC : d ∈ C := of_decide_eq_true (List.all_eq_true.mp hsub d hd)
        cases hda : d.eval a with
        | false => rfl
        | true =>
            have ht : C.eval a = true := List.any_eq_true.mpr ⟨d, hdC, hda⟩
            rw [ht] at hc; cases hc
      have h1 := linNegSum_sound S hall
      rw [of_decide_eq_true hsum] at h1
      dsimp only [LinLit.eval] at h1
      rw [f2Dot_zero_left] at h1
      cases h1

/-- Syntactic certificate that linear clause `C₀` semantically entails `C` over `𝔽₂`: for each
`e ∈ C₀`, `W` supplies a subset `S_e ⊆ C` with `linNegSum S_e = e.neg`. -/
def isLinWeakenCert {n : Nat} (C₀ C : LinClause n) (W : List (LinLit n × LinClause n)) : Bool :=
  C₀.all fun e =>
    W.any fun pr =>
      decide (pr.1 = e) &&
      pr.2.all (fun d => decide (d ∈ C)) &&
      decide (linNegSum pr.2 = e.neg)

/-- Soundness of `isLinWeakenCert`: whenever `C₀` is satisfied by `a`, so is `C`. -/
theorem isLinWeakenCert_sound {n : Nat} {C₀ C : LinClause n}
    {W : List (LinLit n × LinClause n)} (h : isLinWeakenCert C₀ C W = true)
    {a : F2Vec n} (h0 : C₀.eval a = true) : C.eval a = true := by
  obtain ⟨e, heC₀, hea⟩ := List.any_eq_true.mp h0
  cases hc : C.eval a with
  | true => rfl
  | false =>
      have hWe := List.all_eq_true.mp h e heC₀
      obtain ⟨⟨e', S⟩, _, hpr⟩ := List.any_eq_true.mp hWe
      obtain ⟨h12, hsum⟩ := Bool.and_eq_true_iff.mp hpr
      obtain ⟨heq, hsub⟩ := Bool.and_eq_true_iff.mp h12
      have heq' : e' = e := of_decide_eq_true heq
      subst heq'
      have hall : ∀ d ∈ S, d.eval a = false := fun d hd => by
        have hdC : d ∈ C := of_decide_eq_true (List.all_eq_true.mp hsub d hd)
        cases hda : d.eval a with
        | false => rfl
        | true =>
            have ht : C.eval a = true := List.any_eq_true.mpr ⟨d, hdC, hda⟩
            rw [ht] at hc; cases hc
      have h1 := linNegSum_sound S hall
      rw [of_decide_eq_true hsum, LinLit.eval_neg, hea] at h1
      cases h1

/-- Standard subset weakening certificate `C₀ ⊆ C` as a `isLinWeakenCert` witness. -/
def subsetWeakenCert {n : Nat} (C₀ : LinClause n) : List (LinLit n × LinClause n) :=
  C₀.map fun e => (e, [e])

/-- Every subset inclusion `C₀ ⊆ C` validates `subsetWeakenCert C₀`. -/
theorem isLinWeakenCert_subset {n : Nat} {C₀ C : LinClause n} (h : ∀ e ∈ C₀, e ∈ C) :
    isLinWeakenCert C₀ C (subsetWeakenCert C₀) = true := by
  dsimp only [isLinWeakenCert, subsetWeakenCert]
  rw [List.all_eq_true]
  intro e he
  refine List.any_eq_true.mpr ⟨(e, [e]), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  have hsum : linNegSum [e] = e.neg := by
    dsimp only [linNegSum, LinLit.add, LinLit.neg]
    congr 1
    · exact f2Add_zero_right e.vec
    · exact Bool.xor_false (!e.rhs)
  simp [h e he, hsum]

/-- Tree-like `Res(⊕)` derivation of a `LinClause n` from `cnf` without DAG sharing. -/
inductive TreeResXorTree {n : Nat} (cnf : CNF n) : LinClause n → Type where
  | axiomClause (C : Clause n) (hC : C ∈ cnf) : TreeResXorTree cnf (clauseToLinClause C)
  | taut (C S : LinClause n) (ht : isLinTautCert C S = true) : TreeResXorTree cnf C
  | weaken {C₀ : LinClause n} (C : LinClause n) (W : List (LinLit n × LinClause n))
      (hw : isLinWeakenCert C₀ C W = true) (t : TreeResXorTree cnf C₀) : TreeResXorTree cnf C
  | resolve (l : LinLit n) {C₁ C₂ : LinClause n} (C : LinClause n)
      (h1 : l ∈ C₁) (h2 : l.neg ∈ C₂)
      (hs1 : ∀ e ∈ C₁, e = l ∨ e ∈ C) (hs2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C)
      (t₁ : TreeResXorTree cnf C₁) (t₂ : TreeResXorTree cnf C₂) : TreeResXorTree cnf C

/-- Total node count of a `TreeResXorTree`. -/
def TreeResXorTree.size {n : Nat} {cnf : CNF n} : {C : LinClause n} → TreeResXorTree cnf C → Nat
  | _, .axiomClause _ _ => 1
  | _, .taut _ _ _ => 1
  | _, .weaken _ _ _ t => t.size + 1
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.size + t₂.size + 1

/-- Leaf count of a `TreeResXorTree`. -/
def TreeResXorTree.leaves {n : Nat} {cnf : CNF n} : {C : LinClause n} → TreeResXorTree cnf C → Nat
  | _, .axiomClause _ _ => 1
  | _, .taut _ _ _ => 1
  | _, .weaken _ _ _ t => t.leaves
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.leaves + t₂.leaves

/-- Every `TreeResXorTree` has at least one leaf. -/
theorem TreeResXorTree.leaves_pos {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → (t : TreeResXorTree cnf C) → 1 ≤ t.leaves
  | _, .axiomClause _ _ => Nat.le_refl 1
  | _, .taut _ _ _ => Nat.le_refl 1
  | _, .weaken _ _ _ t => t.leaves_pos
  | _, .resolve _ _ _ _ _ _ t₁ _ => Nat.le_trans t₁.leaves_pos (Nat.le_add_right _ _)

/-- Leaf count is bounded by total node size. -/
theorem TreeResXorTree.leaves_le_size {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → (t : TreeResXorTree cnf C) → t.leaves ≤ t.size
  | _, .axiomClause _ _ => Nat.le_refl 1
  | _, .taut _ _ _ => Nat.le_refl 1
  | _, .weaken _ _ _ t => Nat.le_trans t.leaves_le_size (Nat.le_succ _)
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => by
      have h1 := t₁.leaves_le_size; have h2 := t₂.leaves_le_size
      dsimp only [TreeResXorTree.leaves, TreeResXorTree.size]; omega

/-- Soundness of `TreeResXorTree`. -/
theorem TreeResXorTree.sound {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → (t : TreeResXorTree cnf C) →
    ∀ a : F2Vec n, cnf.eval a = true → C.eval a = true
  | _, .axiomClause C hC, a, ha => by
      rw [eval_clauseToLinClause]
      exact (CNF.eval_eq_true_iff cnf a).mp ha C hC
  | _, .taut _ _ ht, a, _ => isLinTautCert_sound ht a
  | _, .weaken _ _ hw t, a, ha => isLinWeakenCert_sound hw (t.sound a ha)
  | _, .resolve l _ _ _ hs1 hs2 t₁ t₂, a, ha => by
      have h1 := t₁.sound a ha
      have h2 := t₂.sound a ha
      cases hl : l.eval a with
      | false =>
          obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp h1
          rcases hs1 e he1 with rfl | heC
          · rw [hl] at hea; cases hea
          · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
      | true =>
          obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp h2
          rcases hs2 e he2 with rfl | heC
          · rw [LinLit.eval_neg, hl] at hea; cases hea
          · exact List.any_eq_true.mpr ⟨e, heC, hea⟩

/-- Tree-like `Res(⊕)` refutation of `cnf` (derives the empty linear clause `[]`). -/
structure TreeResXorProof {n : Nat} (cnf : CNF n) where
  tree : TreeResXorTree cnf []

/-- Size of a `TreeResXorProof`. -/
def TreeResXorProof.size {n : Nat} {cnf : CNF n} (π : TreeResXorProof cnf) : Nat :=
  π.tree.size

/-- Leaf count of a `TreeResXorProof`. -/
def TreeResXorProof.leaves {n : Nat} {cnf : CNF n} (π : TreeResXorProof cnf) : Nat :=
  π.tree.leaves

/-- Soundness of `TreeResXorProof`. -/
theorem treeResXor_sound {n : Nat} {cnf : CNF n} (π : TreeResXorProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      have h := π.tree.sound a ha
      cases h

/-- Sound `CNFProofSystem` for Tree-like Parity Resolution (`TreeRes(⊕)`). -/
def treeResXorSystem : CNFProofSystem where
  Proof := fun cnf => TreeResXorProof cnf
  size := fun π => π.size
  sound := fun π => treeResXor_sound π

/-- A single inference step in a DAG-like `Res(⊕)` refutation. -/
inductive DAGResXorStep (n : Nat) where
  | axiomClause (C : Clause n)
  | taut (C S : LinClause n)
  | weaken (idx : Nat) (C : LinClause n) (W : List (LinLit n × LinClause n))
  | resolve (l : LinLit n) (iL iR : Nat) (C : LinClause n)
  deriving DecidableEq

/-- Output linear clause of a `DAGResXorStep`. -/
def DAGResXorStep.clause {n : Nat} : DAGResXorStep n → LinClause n
  | .axiomClause C => clauseToLinClause C
  | .taut C _ => C
  | .weaken _ C _ => C
  | .resolve _ _ _ C => C

/-- Syntactic validity checker for a `DAGResXorStep` against `cnf` and previously derived clauses. -/
def DAGResXorStep.isValid {n : Nat} (cnf : CNF n) (prev : List (LinClause n)) :
    DAGResXorStep n → Bool
  | .axiomClause C => decide (C ∈ cnf)
  | .taut C S => isLinTautCert C S
  | .weaken idx C W =>
      match prev[idx]? with
      | some C₀ => isLinWeakenCert C₀ C W
      | none => false
  | .resolve l iL iR C =>
      match prev[iL]?, prev[iR]? with
      | some C₁, some C₂ =>
          decide (l ∈ C₁) && decide (l.neg ∈ C₂) &&
          C₁.all (fun e => decide (e = l) || decide (e ∈ C)) &&
          C₂.all (fun e => decide (e = l.neg) || decide (e ∈ C))
      | _, _ => false

/-- Sequential validity checker for a list of `DAGResXorStep`s. -/
def dagResXorStepsValid {n : Nat} (cnf : CNF n) (prev : List (LinClause n)) :
    List (DAGResXorStep n) → Bool
  | [] => true
  | s :: rest => s.isValid cnf prev && dagResXorStepsValid cnf (prev ++ [s.clause]) rest

/-- DAG-like `Res(⊕)` refutation of `cnf` deriving `[]` at its final step. -/
structure DAGResXorProof {n : Nat} (cnf : CNF n) where
  steps : List (DAGResXorStep n)
  valid : dagResXorStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (step count) of a `DAGResXorProof`. -/
def DAGResXorProof.size {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) : Nat :=
  π.steps.length

private theorem dagResXorStep_sound {n : Nat} {cnf : CNF n} {prev : List (LinClause n)}
    {s : DAGResXorStep n} {a : F2Vec n}
    (ha : cnf.eval a = true) (hprev : ∀ C ∈ prev, C.eval a = true)
    (hs : s.isValid cnf prev = true) : s.clause.eval a = true := by
  cases s with
  | axiomClause C =>
      dsimp only [DAGResXorStep.isValid, DAGResXorStep.clause] at hs ⊢
      rw [eval_clauseToLinClause]
      exact (CNF.eval_eq_true_iff cnf a).mp ha C (of_decide_eq_true hs)
  | taut C S =>
      dsimp only [DAGResXorStep.isValid, DAGResXorStep.clause] at hs ⊢
      exact isLinTautCert_sound hs a
  | weaken idx C W =>
      dsimp only [DAGResXorStep.isValid, DAGResXorStep.clause] at hs ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some C₀ =>
          rw [hget] at hs
          exact isLinWeakenCert_sound hs (hprev C₀ (List.mem_of_getElem? hget))
  | resolve l iL iR C =>
      dsimp only [DAGResXorStep.isValid, DAGResXorStep.clause] at hs ⊢
      cases hL : prev[iL]? with
      | none => rw [hL] at hs; cases hs
      | some C₁ =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hs; cases hs
          | some C₂ =>
              rw [hL, hR] at hs
              obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
              obtain ⟨_, h3⟩ := Bool.and_eq_true_iff.mp h123
              have hC1 := hprev C₁ (List.mem_of_getElem? hL)
              have hC2 := hprev C₂ (List.mem_of_getElem? hR)
              cases hl : l.eval a with
              | false =>
                  obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hC1
                  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e he1) with heq | hmem
                  · rw [of_decide_eq_true heq, hl] at hea; cases hea
                  · exact List.any_eq_true.mpr ⟨e, of_decide_eq_true hmem, hea⟩
              | true =>
                  obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hC2
                  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e he2) with heq | hmem
                  · rw [of_decide_eq_true heq, LinLit.eval_neg, hl] at hea; cases hea
                  · exact List.any_eq_true.mpr ⟨e, of_decide_eq_true hmem, hea⟩

private theorem dagResXorStepsValid_sound {n : Nat} {cnf : CNF n} {a : F2Vec n}
    (ha : cnf.eval a = true) :
    ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n)),
      (∀ C ∈ prev, C.eval a = true) →
      dagResXorStepsValid cnf prev steps = true →
      ∀ s ∈ steps, s.clause.eval a = true
  | [], _, _, _, _, hs => by cases hs
  | s :: rest, prev, hprev, hval, t, ht => by
      dsimp only [dagResXorStepsValid] at hval
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      have hs_ok := dagResXorStep_sound ha hprev hs
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs_ok
      · refine dagResXorStepsValid_sound ha rest (prev ++ [s.clause]) (fun C hC => ?_) hrest t ht'
        rcases List.mem_append.mp hC with h1 | h2
        · exact hprev C h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hs_ok

/-- Soundness of `DAGResXorProof`. -/
theorem dagResXor_sound {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      have h := dagResXorStepsValid_sound ha π.steps [] (fun _ h => by cases h) π.valid
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
      rw [π.last_nil] at h
      cases h

/-- Sound `CNFProofSystem` for DAG-like Parity Resolution (`DAG-Res(⊕)`). -/
def dagResXorSystem : CNFProofSystem where
  Proof := fun cnf => DAGResXorProof cnf
  size := fun π => π.size
  sound := fun π => dagResXor_sound π

/-! ### Constructive `DAGResXorBuilder` and Polynomial Simulations -/

/-- Monotone constructive builder for `DAGResXorProof` lists. -/
structure DAGResXorBuilder {n : Nat} (cnf : CNF n) where
  steps : List (DAGResXorStep n)
  valid : dagResXorStepsValid cnf [] steps = true

/-- Empty `DAGResXorBuilder`. -/
def DAGResXorBuilder.empty {n : Nat} (cnf : CNF n) : DAGResXorBuilder cnf := ⟨[], rfl⟩

/-- List of derived linear clauses in a `DAGResXorBuilder`. -/
def DAGResXorBuilder.clauses {n : Nat} {cnf : CNF n} (b : DAGResXorBuilder cnf) :
    List (LinClause n) :=
  b.steps.map DAGResXorStep.clause

private theorem dagResXorStepsValid_append {n : Nat} {cnf : CNF n} :
    ∀ (s₁ s₂ : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev (s₁ ++ s₂) =
        (dagResXorStepsValid cnf prev s₁ &&
          dagResXorStepsValid cnf (prev ++ s₁.map DAGResXorStep.clause) s₂)
  | [], s₂, prev => by simp [dagResXorStepsValid]
  | s :: rest, s₂, prev => by
      dsimp only [List.cons_append, dagResXorStepsValid, List.map_cons]
      rw [dagResXorStepsValid_append rest s₂ (prev ++ [s.clause]), ← Bool.and_assoc]
      have hacc : prev ++ [s.clause] ++ rest.map DAGResXorStep.clause =
          prev ++ s.clause :: rest.map DAGResXorStep.clause := by simp [List.append_assoc]
      rw [hacc]
      simp only [List.map_cons]

/-- Append one valid step to a `DAGResXorBuilder`. -/
def DAGResXorBuilder.push {n : Nat} {cnf : CNF n} (b : DAGResXorBuilder cnf) (s : DAGResXorStep n)
    (hs : s.isValid cnf b.clauses = true) :
    { p : DAGResXorBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      p.2 = b.steps.length ∧
      (∀ (i : Nat) (C : LinClause n), b.clauses[i]? = some C → p.1.clauses[i]? = some C) ∧
      p.1.clauses[p.2]? = some s.clause } := by
  refine ⟨(⟨b.steps ++ [s], ?_⟩, b.steps.length), ?_, rfl, ?_, ?_⟩
  · rw [dagResXorStepsValid_append, b.valid, List.nil_append]
    dsimp only [dagResXorStepsValid, DAGResXorBuilder.clauses] at hs ⊢
    simp [hs]
  · simp
  · intro i C hi
    dsimp only [DAGResXorBuilder.clauses] at hi ⊢
    rw [List.map_append]
    have hlt : i < (b.steps.map DAGResXorStep.clause).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    rw [List.getElem?_append_left hlt]; exact hi
  · dsimp only [DAGResXorBuilder.clauses]
    rw [List.map_append, List.map_singleton]
    have hlen : (b.steps.map DAGResXorStep.clause).length = b.steps.length := List.length_map _
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

/-- Finalize a `DAGResXorBuilder` whose last clause is `[]` into a `DAGResXorProof`. -/
def DAGResXorBuilder.finish {n : Nat} {cnf : CNF n} (b : DAGResXorBuilder cnf)
    (hne : b.steps ≠ []) (hlast : b.clauses[b.steps.length - 1]? = some []) :
    { π : DAGResXorProof cnf // π.size = b.steps.length } := by
  refine ⟨⟨b.steps, b.valid, hne, ?_⟩, rfl⟩
  dsimp only [DAGResXorBuilder.clauses] at hlast
  rw [List.getLast_eq_getElem]
  have hlt : b.steps.length - 1 < (b.steps.map DAGResXorStep.clause).length := by
    rw [List.length_map]; have := List.length_pos_of_ne_nil hne; omega
  let cs := b.steps.map DAGResXorStep.clause
  have hget : cs[b.steps.length - 1]? =
      some (b.steps[b.steps.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)).clause := by
    dsimp only [cs]
    rw [List.getElem?_eq_getElem hlt, List.getElem_map]
  change cs[b.steps.length - 1]? = some [] at hlast
  rw [hget] at hlast; exact Option.some.inj hlast

private def compileTreeResXorExact {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → (t : TreeResXorTree cnf C) → (b : DAGResXorBuilder cnf) →
    { p : DAGResXorBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + t.size ∧
      p.2 = p.1.steps.length - 1 ∧
      (∀ (i : Nat) (D : LinClause n), b.clauses[i]? = some D → p.1.clauses[i]? = some D) ∧
      p.1.clauses[p.2]? = some C }
  | _, .axiomClause C hC, b => by
      obtain ⟨⟨b', idx⟩, hl, hi, hm, hg⟩ := b.push (.axiomClause C) (decide_eq_true hC)
      exact ⟨(b', idx), hl, by omega, hm, hg⟩
  | _, .taut C S ht, b => by
      obtain ⟨⟨b', idx⟩, hl, hi, hm, hg⟩ := b.push (.taut C S) ht
      exact ⟨(b', idx), hl, by omega, hm, hg⟩
  | _, .weaken C W hw t, b => by
      obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ := compileTreeResXorExact t b
      have hv : (DAGResXorStep.weaken i1 C W).isValid cnf b1.clauses = true := by
        dsimp only [DAGResXorStep.isValid]; rw [hg1]; exact hw
      obtain ⟨⟨b2, i2⟩, hl2, hi2, hm2, hg2⟩ := b1.push (.weaken i1 C W) hv
      exact ⟨(b2, i2), by simp only [TreeResXorTree.size]; dsimp only at *; omega,
        by dsimp only at *; omega, fun i D hi => hm2 _ _ (hm1 _ _ hi), hg2⟩
  | _, .resolve l C h1 h2 hs1 hs2 t₁ t₂, b => by
      obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ := compileTreeResXorExact t₁ b
      obtain ⟨⟨b2, i2⟩, hl2, _, hm2, hg2⟩ := compileTreeResXorExact t₂ b1
      have hg1' := hm2 _ _ hg1
      have hv : (DAGResXorStep.resolve l i1 i2 C).isValid cnf b2.clauses = true := by
        dsimp only [DAGResXorStep.isValid]; rw [hg1', hg2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        exact ⟨⟨⟨h1, h2⟩, fun e he => hs1 e he⟩, fun e he => hs2 e he⟩
      obtain ⟨⟨b3, i3⟩, hl3, hi3, hm3, hg3⟩ := b2.push (.resolve l i1 i2 C) hv
      exact ⟨(b3, i3), by simp only [TreeResXorTree.size]; dsimp only at *; omega,
        by dsimp only at *; omega, fun i D hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), hg3⟩

/-- **DAG-Res(⊕) `p`-simulates Tree-Res(⊕)** with exact unit size preservation. -/
theorem dagResXor_p_simulates_treeResXor : PSimulates dagResXorSystem treeResXorSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨⟨b, idx⟩, hl, hidx, _, hg⟩ := compileTreeResXorExact π.tree (DAGResXorBuilder.empty cnf)
  simp only [DAGResXorBuilder.empty, List.length_nil, Nat.zero_add] at hl
  have hpos : 1 ≤ π.tree.size := Nat.le_trans π.tree.leaves_pos π.tree.leaves_le_size
  have hne : b.steps ≠ [] := fun h => by rw [h, List.length_nil] at hl; omega
  obtain ⟨δ, hsz⟩ := b.finish hne (hidx ▸ hg)
  refine ⟨δ, ?_⟩
  show δ.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [hsz, hl, Nat.pow_one, Nat.one_mul]
  change π.tree.size ≤ π.tree.size + cnfSize cnf + n + 2
  omega

/-- Stepwise translation of a `DAGResStep` into a `DAGResXorStep`. -/
def dagResStepToXor {n : Nat} : DAGResStep n → DAGResXorStep n
  | .axiomClause C => .axiomClause C
  | .weaken idx C => .weaken idx (clauseToLinClause C) (subsetWeakenCert (clauseToLinClause C))
  | .resolve v iL iR C => .resolve (litToLinLit ⟨v, true⟩) iL iR (clauseToLinClause C)

private theorem dagRes_to_dagResXor_steps {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      ∃ out : List (DAGResXorStep n),
        out.length = steps.length ∧
        out.map DAGResXorStep.clause = (steps.map DAGResStep.clause).map clauseToLinClause ∧
        dagResXorStepsValid cnf (prev.map clauseToLinClause) out = true
  | [], _, _ => ⟨[], rfl, rfl, rfl⟩
  | s :: rest, prev, hval => by
      dsimp only [dagStepsValid] at hval
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      have hstep : ∃ s' : DAGResXorStep n,
          s'.clause = clauseToLinClause s.clause ∧
          s'.isValid cnf (prev.map clauseToLinClause) = true := by
        cases s with
        | axiomClause C =>
            exact ⟨.axiomClause C, rfl, hs⟩
        | weaken idx C =>
            dsimp only [DAGResStep.isValid] at hs
            cases hget : prev[idx]? with
            | none => rw [hget] at hs; cases hs
            | some C₀ =>
                rw [hget] at hs
                refine ⟨.weaken idx (clauseToLinClause C) (subsetWeakenCert (clauseToLinClause C₀)),
                  rfl, ?_⟩
                dsimp only [DAGResXorStep.isValid]
                let pmap := prev.map clauseToLinClause
                have hm : pmap[idx]? = some (clauseToLinClause C₀) := by
                  dsimp only [pmap]; rw [List.getElem?_map, hget]; rfl
                change (match pmap[idx]? with | some C₀ => _ | none => false) = true
                rw [hm]
                refine isLinWeakenCert_subset fun e he => ?_
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                exact List.mem_map.mpr ⟨l, of_decide_eq_true (List.all_eq_true.mp hs l hl), rfl⟩
        | resolve v iL iR C =>
            dsimp only [DAGResStep.isValid] at hs
            cases hL : prev[iL]? with
            | none => rw [hL] at hs; cases hs
            | some C₁ =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hs; cases hs
                | some C₂ =>
                    rw [hL, hR] at hs
                    obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                    refine ⟨.resolve (litToLinLit ⟨v, true⟩) iL iR (clauseToLinClause C), rfl, ?_⟩
                    dsimp only [DAGResXorStep.isValid]
                    let pmap := prev.map clauseToLinClause
                    have hmL : pmap[iL]? = some (clauseToLinClause C₁) := by
                      dsimp only [pmap]; rw [List.getElem?_map, hL]; rfl
                    have hmR : pmap[iR]? = some (clauseToLinClause C₂) := by
                      dsimp only [pmap]; rw [List.getElem?_map, hR]; rfl
                    change (match pmap[iL]?, pmap[iR]? with | some _, some _ => _ | _, _ => false) = true
                    rw [hmL, hmR]
                    have hneg : (litToLinLit ⟨v, true⟩).neg = litToLinLit ⟨v, false⟩ := rfl
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                    refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, of_decide_eq_true h1, rfl⟩,
                      hneg ▸ List.mem_map.mpr ⟨⟨v, false⟩, of_decide_eq_true h2, rfl⟩⟩,
                      fun e he => ?_⟩, fun e he => ?_⟩
                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 l hl) with heq | hm
                      · exact Or.inl (congrArg litToLinLit (of_decide_eq_true heq))
                      · exact Or.inr (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)
                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 l hl) with heq | hm
                      · exact Or.inl (hneg ▸ congrArg litToLinLit (of_decide_eq_true heq))
                      · exact Or.inr (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)
      obtain ⟨s', hs'_cl, hs'_val⟩ := hstep
      obtain ⟨rest', hlen, hmap, hrest_val⟩ :=
        dagRes_to_dagResXor_steps rest (prev ++ [s.clause]) hrest
      refine ⟨s' :: rest', by simp [hlen], by simp [hs'_cl, hmap], ?_⟩
      dsimp only [dagResXorStepsValid]
      rw [hs'_val, Bool.true_and, hs'_cl]
      simpa [List.map_append] using hrest_val

/-- **Exact Size-Preserving Embedding `DAGRes → DAG-Res(⊕)`:**
Every `DAGResProof cnf` compiles to a `DAGResXorProof cnf` of identical size. -/
theorem dagRes_to_dagResXor {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ δ : DAGResXorProof cnf, δ.size = π.size := by
  obtain ⟨out, hlen, hmap, hval⟩ := dagRes_to_dagResXor_steps π.steps [] π.valid
  have hne : out ≠ [] := fun h => by
    rw [h, List.length_nil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  have hlast : (out.getLast hne).clause = [] := by
    have h1 : (out.map DAGResXorStep.clause).getLast (by simp [hne]) =
        (out.getLast hne).clause := List.getLast_map _
    have h2 : ((π.steps.map DAGResStep.clause).map clauseToLinClause).getLast
        (by simp [π.nonempty]) =
        clauseToLinClause (π.steps.getLast π.nonempty).clause := by
      rw [List.getLast_map, List.getLast_map]
    have h3 : (out.map DAGResXorStep.clause).getLast (by simp [hne]) =
        ((π.steps.map DAGResStep.clause).map clauseToLinClause).getLast (by simp [π.nonempty]) := by
      congr 1
    rw [← h1, h3, h2, π.last_nil]; rfl
  exact ⟨⟨out, hval, hne, hlast⟩, hlen⟩

/-- **DAG-Res(⊕) `p`-simulates DAG Resolution** with exact unit size preservation. -/
theorem dagResXor_p_simulates_dagRes : PSimulates dagResXorSystem dagResSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨δ, hsz⟩ := dagRes_to_dagResXor π
  refine ⟨δ, ?_⟩
  show δ.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]; omega

/-- Vector representation of a list of variables `vs` (`⨁_{v ∈ vs} e_v`). -/
def f2VecOfList (n : Nat) : List (Fin n) → F2Vec n
  | [] => f2Zero n
  | v :: vs => f2Add (f2Unit n v) (f2VecOfList n vs)

private theorem f2Dot_f2VecOfList {n : Nat} (a : F2Vec n) :
    ∀ vs : List (Fin n), f2Dot (f2VecOfList n vs) a = xorList a vs
  | [] => by dsimp only [f2VecOfList, xorList]; exact f2Dot_zero_left a
  | v :: vs => by
      dsimp only [f2VecOfList, xorList]
      rw [f2Dot_add_left, f2Dot_unit_left, f2Dot_f2VecOfList a vs]

/-- Derive `[⟨f2VecOfList n vs, rhs⟩] ++ Γ` in `DAG-Res(⊕)` from the CNF parity clauses
`parityClausesAux vs rhs` (prefixed by `Γ`). -/
private def deriveParityFromCNF {n : Nat} {cnf : CNF n} :
    ∀ (vs : List (Fin n)) (rhs : Bool) (Γ : Clause n),
      (∀ C ∈ parityClausesAux vs rhs, (Γ ++ C) ∈ cnf) →
      (b : DAGResXorBuilder cnf) →
      { p : DAGResXorBuilder cnf × Nat //
        p.1.steps.length ≤ b.steps.length + (5 * 2 ^ vs.length - 3) ∧
        (∀ (i : Nat) (D : LinClause n), b.clauses[i]? = some D → p.1.clauses[i]? = some D) ∧
        p.1.clauses[p.2]? = some (clauseToLinClause Γ ++ [⟨f2VecOfList n vs, rhs⟩]) }
  | [], false, Γ, _, b => by
      let out := clauseToLinClause Γ ++ [⟨f2Zero n, false⟩]
      have ht : isLinTautCert out [⟨f2Zero n, false⟩] = true := by
        dsimp only [isLinTautCert, out, linNegSum, LinLit.add, LinLit.neg]
        simp [f2Add_zero_right]
      obtain ⟨⟨b', idx⟩, hl, _, hm, hg⟩ := b.push (.taut out [⟨f2Zero n, false⟩]) ht
      dsimp only at hl
      exact ⟨(b', idx), by simp only [List.length_nil, Nat.pow_zero]; omega, hm, hg⟩
  | [], true, Γ, hmem, b => by
      have hΓ : Γ ∈ cnf := by
        have h := hmem [] List.mem_cons_self
        simpa using h
      obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ := b.push (.axiomClause Γ) (decide_eq_true hΓ)
      let out := clauseToLinClause Γ ++ [⟨f2Zero n, true⟩]
      have hw : (DAGResXorStep.weaken i1 out (subsetWeakenCert (clauseToLinClause Γ))).isValid
          cnf b1.clauses = true := by
        dsimp only [DAGResXorStep.isValid]; rw [hg1]
        exact isLinWeakenCert_subset fun e he => List.mem_append_left _ he
      obtain ⟨⟨b2, i2⟩, hl2, _, hm2, hg2⟩ :=
        b1.push (.weaken i1 out (subsetWeakenCert (clauseToLinClause Γ))) hw
      dsimp only at hl1 hl2
      exact ⟨(b2, i2), by simp only [List.length_nil, Nat.pow_zero]; omega,
        fun i D hi => hm2 _ _ (hm1 _ _ hi), hg2⟩
  | v :: vs, rhs, Γ, hmem, b => by
      -- Split `parityClausesAux (v :: vs) rhs` into the `⟨v, true⟩` and `⟨v, false⟩` halves.
      have hmemT : ∀ C ∈ parityClausesAux vs rhs, ((Γ ++ [⟨v, true⟩]) ++ C) ∈ cnf := by
        intro C hC
        have h1 : (⟨v, true⟩ :: C) ∈ parityClausesAux (v :: vs) rhs := by
          dsimp only [parityClausesAux]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
        have h2 := hmem _ h1
        simpa [List.append_assoc] using h2
      have hmemF : ∀ C ∈ parityClausesAux vs (!rhs), ((Γ ++ [⟨v, false⟩]) ++ C) ∈ cnf := by
        intro C hC
        have h1 : (⟨v, false⟩ :: C) ∈ parityClausesAux (v :: vs) rhs := by
          dsimp only [parityClausesAux]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
        have h2 := hmem _ h1
        simpa [List.append_assoc] using h2
      obtain ⟨⟨b1, i1⟩, hl1, hm1, hg1⟩ := deriveParityFromCNF vs rhs (Γ ++ [⟨v, true⟩]) hmemT b
      obtain ⟨⟨b2, i2⟩, hl2, hm2, hg2⟩ := deriveParityFromCNF vs (!rhs) (Γ ++ [⟨v, false⟩]) hmemF b1
      let eAll : LinLit n := ⟨f2VecOfList n (v :: vs), rhs⟩
      let lPos : LinLit n := litToLinLit ⟨v, true⟩
      let lNeg : LinLit n := litToLinLit ⟨v, false⟩
      let cT := clauseToLinClause Γ ++ [lPos, eAll]
      let cF := clauseToLinClause Γ ++ [lNeg, eAll]
      let cOut := clauseToLinClause Γ ++ [eAll]
      -- Weaken `i1` (`Γ ++ [v=1, vec vs = rhs]`) to `cT` (`Γ ++ [v=1, v + vec vs = rhs]`):
      -- `¬(v=1) + ¬(v + vec vs = rhs) = (v=0) + (v + vec vs = !rhs) = (vec vs = !rhs) = ¬(vec vs = rhs)`.
      let wT : List (LinLit n × LinClause n) :=
        subsetWeakenCert (clauseToLinClause Γ ++ [lPos]) ++
        [(⟨f2VecOfList n vs, rhs⟩, [lPos, eAll])]
      have hwT_ok : isLinWeakenCert (clauseToLinClause (Γ ++ [⟨v, true⟩]) ++ [⟨f2VecOfList n vs, rhs⟩])
          cT wT = true := by
        dsimp only [isLinWeakenCert]
        rw [List.all_eq_true]
        intro e he
        rcases List.mem_append.mp he with hleft | hright
        · have he' : e ∈ clauseToLinClause Γ ++ [lPos] := by
            simpa [clauseToLinClause, lPos] using hleft
          refine List.any_eq_true.mpr ⟨(e, [e]), List.mem_append_left _
            (List.mem_map.mpr ⟨e, he', rfl⟩), ?_⟩
          have heIn : e ∈ cT := by
            dsimp only [cT]
            rcases List.mem_append.mp he' with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_singleton.mp h2 with rfl
              exact List.mem_append_right _ List.mem_cons_self
          have hsum : linNegSum [e] = e.neg := by
            dsimp only [linNegSum, LinLit.add, LinLit.neg]
            congr 1; exact f2Add_zero_right _; exact Bool.xor_false _
          simp [heIn, hsum]
        · rcases List.mem_singleton.mp hright with rfl
          refine List.any_eq_true.mpr ⟨(⟨f2VecOfList n vs, rhs⟩, [lPos, eAll]),
            List.mem_append_right _ List.mem_cons_self, ?_⟩
          have hsum : linNegSum [lPos, eAll] = (⟨f2VecOfList n vs, rhs⟩ : LinLit n).neg := by
            dsimp only [linNegSum, lPos, eAll, litToLinLit, LinLit.add, LinLit.neg, f2VecOfList]
            congr 1
            · rw [f2Add_zero_right, ← f2Add_assoc, f2Add_self, f2Add_zero_left]
            · cases rhs <;> rfl
          simp [cT, hsum]
      have hv3 : (DAGResXorStep.weaken i1 cT wT).isValid cnf b2.clauses = true := by
        dsimp only [DAGResXorStep.isValid]; rw [hm2 _ _ hg1]; exact hwT_ok
      obtain ⟨⟨b3, i3⟩, hl3, _, hm3, hg3⟩ := b2.push (.weaken i1 cT wT) hv3
      -- Weaken `i2` (`Γ ++ [v=0, vec vs = !rhs]`) to `cF` (`Γ ++ [v=0, v + vec vs = rhs]`):
      let wF : List (LinLit n × LinClause n) :=
        subsetWeakenCert (clauseToLinClause Γ ++ [lNeg]) ++
        [(⟨f2VecOfList n vs, !rhs⟩, [lNeg, eAll])]
      have hwF_ok : isLinWeakenCert (clauseToLinClause (Γ ++ [⟨v, false⟩]) ++ [⟨f2VecOfList n vs, !rhs⟩])
          cF wF = true := by
        dsimp only [isLinWeakenCert]
        rw [List.all_eq_true]
        intro e he
        rcases List.mem_append.mp he with hleft | hright
        · have he' : e ∈ clauseToLinClause Γ ++ [lNeg] := by
            simpa [clauseToLinClause, lNeg] using hleft
          refine List.any_eq_true.mpr ⟨(e, [e]), List.mem_append_left _
            (List.mem_map.mpr ⟨e, he', rfl⟩), ?_⟩
          have heIn : e ∈ cF := by
            dsimp only [cF]
            rcases List.mem_append.mp he' with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_singleton.mp h2 with rfl
              exact List.mem_append_right _ List.mem_cons_self
          have hsum : linNegSum [e] = e.neg := by
            dsimp only [linNegSum, LinLit.add, LinLit.neg]
            congr 1; exact f2Add_zero_right _; exact Bool.xor_false _
          simp [heIn, hsum]
        · rcases List.mem_singleton.mp hright with rfl
          refine List.any_eq_true.mpr ⟨(⟨f2VecOfList n vs, !rhs⟩, [lNeg, eAll]),
            List.mem_append_right _ List.mem_cons_self, ?_⟩
          have hsum : linNegSum [lNeg, eAll] = (⟨f2VecOfList n vs, !rhs⟩ : LinLit n).neg := by
            dsimp only [linNegSum, lNeg, eAll, litToLinLit, LinLit.add, LinLit.neg, f2VecOfList]
            congr 1
            · rw [f2Add_zero_right, ← f2Add_assoc, f2Add_self, f2Add_zero_left]
            · cases rhs <;> rfl
          simp [cF, hsum]
      have hv4 : (DAGResXorStep.weaken i2 cF wF).isValid cnf b3.clauses = true := by
        dsimp only [DAGResXorStep.isValid]; rw [hm3 _ _ hg2]; exact hwF_ok
      obtain ⟨⟨b4, i4⟩, hl4, _, hm4, hg4⟩ := b3.push (.weaken i2 cF wF) hv4
      -- Resolve `cT` and `cF` on `lPos` vs `lNeg = lPos.neg` to obtain `cOut`.
      have hneg_eq : lPos.neg = lNeg := rfl
      have hv5 : (DAGResXorStep.resolve lPos i3 i4 cOut).isValid cnf b4.clauses = true := by
        dsimp only [DAGResXorStep.isValid]
        rw [hm4 _ _ hg3, hg4, hneg_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨List.mem_append_right _ List.mem_cons_self,
          List.mem_append_right _ List.mem_cons_self⟩, fun e he => ?_⟩, fun e he => ?_⟩
        · rcases List.mem_append.mp he with h1 | h2
          · exact Or.inr (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ h3)
        · rcases List.mem_append.mp he with h1 | h2
          · exact Or.inr (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ h3)
      obtain ⟨⟨b5, i5⟩, hl5, _, hm5, hg5⟩ := b4.push (.resolve lPos i3 i4 cOut) hv5
      refine ⟨(b5, i5), ?_, fun i D hi => hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))), hg5⟩
      dsimp only at *
      have hpow : 5 * 2 ^ (v :: vs).length = 5 * 2 ^ vs.length + 5 * 2 ^ vs.length := by
        simp only [List.length_cons, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      have h1 : 1 ≤ 2 ^ vs.length := Nat.pow_pos (by decide)
      omega

private theorem parityClausesAux_length_eq (n : Nat) :
    ∀ (vs : List (Fin n)) (rhs : Bool),
      vs ≠ [] → (parityClausesAux vs rhs).length = 2 ^ (vs.length - 1)
  | [], _, h => False.elim (h rfl)
  | [v], false, _ => rfl
  | [v], true, _ => rfl
  | v :: w :: ws, rhs, _ => by
      show ((parityClausesAux (w :: ws) (!rhs)).map (fun c => ⟨v, false⟩ :: c) ++
            (parityClausesAux (w :: ws) rhs).map (fun c => ⟨v, true⟩ :: c)).length =
          2 ^ ((v :: w :: ws).length - 1)
      rw [List.length_append, List.length_map, List.length_map,
        parityClausesAux_length_eq n (w :: ws) (!rhs) (by simp),
        parityClausesAux_length_eq n (w :: ws) rhs (by simp)]
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_two]

/-- **Polynomial Compilation `ParityExtendedResProof → DAGResXorProof`:**
Every `ParityExtendedResProof cnf` compiles into a `DAGResXorProof cnf` of size
`≤ (10 * cnfSize cnf + 4) * π.size + 1`, linking our general Itsykson–Sokolov `Res(⊕)` system
directly to the existing `ParityExtendedResProof` Tseitin refutations in `DAGResolutionWidthSize`. -/
theorem parityExtended_to_dagResXor {n : Nat} {cnf : CNF n} (π : ParityExtendedResProof cnf) :
    ∃ δ : DAGResXorProof cnf, δ.size ≤ (10 * cnfSize cnf + 4) * π.size + 1 := by
  let lineToClause : ProofLine n → LinClause n
    | .inl C => clauseToLinClause C
    | .inr eq => [⟨f2VecOfList n eq.vars, eq.rhs⟩]
  have hcomp : ∀ (steps : List (ParityExtendedStep n)) (prev : List (ProofLine n))
      (b : DAGResXorBuilder cnf) (idxMap : Nat → Nat),
      (∀ (i : Nat) (pl : ProofLine n), prev[i]? = some pl →
        b.clauses[idxMap i]? = some (lineToClause pl)) →
      parityExtStepsValid cnf prev steps = true →
      ∃ (b' : DAGResXorBuilder cnf) (idxMap' : Nat → Nat),
        b'.steps.length ≤ b.steps.length + (10 * cnfSize cnf + 4) * steps.length ∧
        (∀ (i : Nat) (pl : ProofLine n),
          (let L := prev ++ steps.map ParityExtendedStep.line; L[i]?) = some pl →
          b'.clauses[idxMap' i]? = some (lineToClause pl)) := by
    intro steps
    induction steps with
    | nil =>
        intro prev b idxMap hmap _
        exact ⟨b, idxMap, by simp, by simpa using hmap⟩
    | cons s rest ih =>
        intro prev b idxMap hmap hval
        dsimp only [parityExtStepsValid] at hval
        obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
        have hstep : ∃ (b1 : DAGResXorBuilder cnf) (iOut : Nat),
            b1.steps.length ≤ b.steps.length + (10 * cnfSize cnf + 4) ∧
            (∀ (i : Nat) (D : LinClause n), b.clauses[i]? = some D → b1.clauses[i]? = some D) ∧
            b1.clauses[iOut]? = some (lineToClause s.line) := by
          cases s with
          | clauseStep ds =>
              cases ds with
              | axiomClause C =>
                  obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ := b.push (.axiomClause C) hs
                  dsimp only at hl1
                  exact ⟨b1, i1, by omega, hm1, hg1⟩
              | weaken idx C =>
                  dsimp only [ParityExtendedStep.isValid] at hs
                  cases hget : prev[idx]? with
                  | none => rw [hget] at hs; cases hs
                  | some pl =>
                      cases pl with
                      | inr _ => rw [hget] at hs; cases hs
                      | inl C₀ =>
                          rw [hget] at hs
                          have hv : (DAGResXorStep.weaken (idxMap idx) (clauseToLinClause C)
                              (subsetWeakenCert (clauseToLinClause C₀))).isValid cnf b.clauses = true := by
                            dsimp only [DAGResXorStep.isValid]
                            rw [hmap idx (.inl C₀) hget]
                            refine isLinWeakenCert_subset fun e he => ?_
                            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                            exact List.mem_map.mpr
                              ⟨l, of_decide_eq_true (List.all_eq_true.mp hs l hl), rfl⟩
                          obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ :=
                            b.push (.weaken (idxMap idx) (clauseToLinClause C)
                              (subsetWeakenCert (clauseToLinClause C₀))) hv
                          dsimp only at hl1
                          exact ⟨b1, i1, by omega, hm1, hg1⟩
              | resolve v iL iR C =>
                  dsimp only [ParityExtendedStep.isValid] at hs
                  cases hL : prev[iL]? with
                  | none => rw [hL] at hs; cases hs
                  | some plL =>
                      cases plL with
                      | inr _ => rw [hL] at hs; cases hs
                      | inl C₁ =>
                          cases hR : prev[iR]? with
                          | none => rw [hL, hR] at hs; cases hs
                          | some plR =>
                              cases plR with
                              | inr _ => rw [hL, hR] at hs; cases hs
                              | inl C₂ =>
                                  rw [hL, hR] at hs
                                  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                                  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                                  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                                  have hneg : (litToLinLit ⟨v, true⟩).neg = litToLinLit ⟨v, false⟩ := rfl
                                  have hv : (DAGResXorStep.resolve (litToLinLit ⟨v, true⟩)
                                      (idxMap iL) (idxMap iR) (clauseToLinClause C)).isValid
                                      cnf b.clauses = true := by
                                    dsimp only [DAGResXorStep.isValid]
                                    rw [hmap iL (.inl C₁) hL, hmap iR (.inl C₂) hR]
                                    simp only [Bool.and_eq_true, decide_eq_true_eq,
                                      List.all_eq_true, Bool.or_eq_true]
                                    refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, of_decide_eq_true h1, rfl⟩,
                                      hneg ▸ List.mem_map.mpr ⟨⟨v, false⟩, of_decide_eq_true h2, rfl⟩⟩,
                                      fun e he => ?_⟩, fun e he => ?_⟩
                                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 l hl) with
                                          heq | hm
                                      · exact Or.inl (congrArg litToLinLit (of_decide_eq_true heq))
                                      · exact Or.inr (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)
                                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 l hl) with
                                          heq | hm
                                      · exact Or.inl (hneg ▸ congrArg litToLinLit (of_decide_eq_true heq))
                                      · exact Or.inr (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)
                                  obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ :=
                                    b.push (.resolve (litToLinLit ⟨v, true⟩)
                                      (idxMap iL) (idxMap iR) (clauseToLinClause C)) hv
                                  dsimp only at hl1
                                  exact ⟨b1, i1, by omega, hm1, hg1⟩
          | parityFromCNF vs rhs =>
              dsimp only [ParityExtendedStep.isValid] at hs
              have hmem : ∀ C ∈ parityClausesAux vs rhs, ([] ++ C) ∈ cnf := fun C hC =>
                of_decide_eq_true (List.all_eq_true.mp hs C hC)
              obtain ⟨⟨b1, i1⟩, hl1, hm1, hg1⟩ := deriveParityFromCNF vs rhs [] hmem b
              dsimp only at hl1
              have hpow_le : 5 * 2 ^ vs.length - 3 ≤ 10 * cnfSize cnf + 4 := by
                by_cases hv0 : vs = []
                · subst hv0; simp
                · have hlen := parityClausesAux_length_eq n vs rhs hv0
                  -- All clauses of `parityClausesAux vs rhs` are distinct and belong to `cnf`.
                  have hnd : ∀ (ws : List (Fin n)) (b : Bool), (parityClausesAux ws b).Nodup := by
                    intro ws
                    induction ws with
                    | nil => intro b; cases b <;> simp [parityClausesAux]
                    | cons u us ihu =>
                        intro b
                        dsimp only [parityClausesAux]
                        refine List.nodup_append.mpr
                          ⟨(ihu (!b)).map (fun _ _ h => (List.cons.inj h).2),
                           (ihu b).map (fun _ _ h => (List.cons.inj h).2),
                           fun x hx y hy hxy => ?_⟩
                        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
                        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
                        cases hxy
                  have hsub := list_nodup_len_le_of_sub (parityClausesAux vs rhs) cnf (hnd vs rhs)
                    (fun C hC => of_decide_eq_true (List.all_eq_true.mp hs C hC))
                  have hcnf_ge : cnf.length ≤ cnfSize cnf := by
                    clear * -
                    induction cnf with
                    | nil => exact Nat.le_refl 0
                    | cons c cs ihc => simp only [cnfSize, List.length_cons]; omega
                  have hpos : 1 ≤ vs.length := List.length_pos_of_ne_nil hv0
                  have h2eq : 2 ^ vs.length = 2 * 2 ^ (vs.length - 1) := by
                    have h1 : vs.length = (vs.length - 1) + 1 := by omega
                    conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
                  omega
              exact ⟨b1, i1, by omega, hm1, by
                dsimp only [ParityExtendedStep.line, lineToClause]
                simpa [clauseToLinClause] using hg1⟩
          | parityAdd i j outVars outRhs =>
              dsimp only [ParityExtendedStep.isValid] at hs
              cases hi : prev[i]? with
              | none => rw [hi] at hs; cases hs
              | some pl1 =>
                  cases pl1 with
                  | inl _ => rw [hi] at hs; cases hs
                  | inr e1 =>
                      cases hj : prev[j]? with
                      | none => rw [hi, hj] at hs; cases hs
                      | some pl2 =>
                          cases pl2 with
                          | inl _ => rw [hi, hj] at hs; cases hs
                          | inr e2 =>
                              rw [hi, hj] at hs
                              obtain ⟨hvars, hrhs⟩ := Bool.and_eq_true_iff.mp hs
                              have hv_eq : f2VecOfList n outVars =
                                  f2Add (f2VecOfList n e1.vars) (f2VecOfList n e2.vars) := by
                                rw [of_decide_eq_true hvars]
                                funext x
                                have hdot := xorList_parityCancel (f2Unit n x) (e1.vars ++ e2.vars)
                                have hL := f2Dot_f2VecOfList (f2Unit n x)
                                  (parityCancel n (e1.vars ++ e2.vars))
                                have hR := f2Dot_f2VecOfList (f2Unit n x) (e1.vars ++ e2.vars)
                                have hsym : ∀ u : F2Vec n, f2Dot u (f2Unit n x) = u x := fun u => by
                                  have hc : f2Dot u (f2Unit n x) = f2Dot (f2Unit n x) u := by
                                    dsimp only [f2Dot]
                                    have : ∀ l : List (Fin n),
                                        l.foldr (fun k acc => xor (u k && f2Unit n x k) acc) false =
                                        l.foldr (fun k acc => xor (f2Unit n x k && u k) acc) false := by
                                      intro l
                                      induction l with
                                      | nil => rfl
                                      | cons k ks ihk => simp only [List.foldr_cons, ihk, Bool.and_comm]
                                    exact this (List.finRange n)
                                  rw [hc, f2Dot_unit_left]
                                have happ : f2VecOfList n (e1.vars ++ e2.vars) =
                                    f2Add (f2VecOfList n e1.vars) (f2VecOfList n e2.vars) := by
                                  clear * -
                                  induction e1.vars with
                                  | nil => simp [f2VecOfList, f2Add_zero_left]
                                  | cons u us ihu =>
                                      simp only [List.cons_append, f2VecOfList, ihu, f2Add_assoc]
                                rw [← hsym (f2VecOfList n _), hL, hdot, ← hR, happ, hsym]
                              let l1 : LinLit n := ⟨f2VecOfList n e1.vars, e1.rhs⟩
                              let l2 : LinLit n := ⟨f2VecOfList n e2.vars, e2.rhs⟩
                              let l3 : LinLit n := ⟨f2VecOfList n outVars, outRhs⟩
                              have hl3 : l3 = l1.add l2 := by
                                dsimp only [l1, l2, l3, LinLit.add]
                                congr 1
                                exact of_decide_eq_true hrhs
                              -- Step 1: tautology `[l1.neg, l2.neg, l3]`.
                              have ht : isLinTautCert [l1.neg, l2.neg, l3] [l1.neg, l2.neg, l3] = true := by
                                dsimp only [isLinTautCert]
                                have hsum : linNegSum [l1.neg, l2.neg, l3] = ⟨f2Zero n, true⟩ := by
                                  rw [hl3]
                                  dsimp only [linNegSum, LinLit.add, LinLit.neg]
                                  congr 1
                                  · rw [f2Add_zero_right, ← f2Add_assoc, f2Add_self]
                                  · cases l1.rhs <;> cases l2.rhs <;> rfl
                                simp [hsum]
                              obtain ⟨⟨b1, iT⟩, hl1, _, hm1, hg1⟩ :=
                                b.push (.taut [l1.neg, l2.neg, l3] [l1.neg, l2.neg, l3]) ht
                              -- Step 2: resolve `[l1]` with `[l1.neg, l2.neg, l3]` -> `[l2.neg, l3]`.
                              have hv2 : (DAGResXorStep.resolve l1 (idxMap i) iT [l2.neg, l3]).isValid
                                  cnf b1.clauses = true := by
                                dsimp only [DAGResXorStep.isValid]
                                rw [hm1 _ _ (hmap i (.inr e1) hi), hg1]
                                dsimp only [DAGResXorStep.clause, lineToClause, l1]; simp
                              obtain ⟨⟨b2, iM⟩, hl2, _, hm2, hg2⟩ :=
                                b1.push (.resolve l1 (idxMap i) iT [l2.neg, l3]) hv2
                              -- Step 3: resolve `[l2]` with `[l2.neg, l3]` -> `[l3]`.
                              have hv3 : (DAGResXorStep.resolve l2 (idxMap j) iM [l3]).isValid
                                  cnf b2.clauses = true := by
                                dsimp only [DAGResXorStep.isValid]
                                rw [hm2 _ _ (hm1 _ _ (hmap j (.inr e2) hj)), hg2]
                                dsimp only [DAGResXorStep.clause, lineToClause, l2]; simp
                              obtain ⟨⟨b3, iO⟩, hl3', _, hm3, hg3⟩ :=
                                b2.push (.resolve l2 (idxMap j) iM [l3]) hv3
                              dsimp only at hl1 hl2 hl3'
                              exact ⟨b3, iO, by omega,
                                fun k D hk => hm3 _ _ (hm2 _ _ (hm1 _ _ hk)), hg3⟩
          | contraFromXor i =>
              dsimp only [ParityExtendedStep.isValid] at hs
              cases hi : prev[i]? with
              | none => rw [hi] at hs; cases hs
              | some pl =>
                  cases pl with
                  | inl _ => rw [hi] at hs; cases hs
                  | inr e =>
                      rw [hi] at hs
                      have heq : e = ⟨[], true⟩ := of_decide_eq_true hs
                      subst heq
                      -- `[⟨f2Zero n, true⟩]` entails `[]` via `linNegSum [] = ⟨f2Zero n, false⟩ = (⟨0, true⟩).neg`!
                      let w : List (LinLit n × LinClause n) := [(⟨f2Zero n, true⟩, [])]
                      have hv : (DAGResXorStep.weaken (idxMap i) [] w).isValid cnf b.clauses = true := by
                        dsimp only [DAGResXorStep.isValid]
                        rw [hmap i (.inr ⟨[], true⟩) hi]
                        dsimp only [lineToClause, f2VecOfList, isLinWeakenCert, w, linNegSum, LinLit.neg]
                        simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil,
                          Bool.and_true, Bool.or_false, decide_true, Bool.not_true, linNegSum]
                      obtain ⟨⟨b1, i1⟩, hl1, _, hm1, hg1⟩ := b.push (.weaken (idxMap i) [] w) hv
                      dsimp only at hl1
                      exact ⟨b1, i1, by omega, hm1, hg1⟩
        obtain ⟨b1, iOut, hlen1, hm1, hg1⟩ := hstep
        let idxMap1 : Nat → Nat := fun k => if k = prev.length then iOut else idxMap k
        have hmap1 : ∀ (i : Nat) (pl : ProofLine n),
            (let L := prev ++ [s.line]; L[i]?) = some pl →
            b1.clauses[idxMap1 i]? = some (lineToClause pl) := by
          intro i pl hi
          dsimp only at hi
          dsimp only [idxMap1]
          by_cases hlt : i < prev.length
          · have hne : i ≠ prev.length := by omega
            simp only [hne, ↓reduceIte]
            rw [List.getElem?_append_left hlt] at hi
            exact hm1 _ _ (hmap i pl hi)
          · have heq : i = prev.length := by
              have : i < (prev ++ [s.line]).length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
              simp at this; omega
            subst heq
            simp only [↓reduceIte]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
            cases hi; exact hg1
        obtain ⟨b', idxMap', hlen', hmap'⟩ := ih (prev ++ [s.line]) b1 idxMap1 hmap1 hrest
        refine ⟨b', idxMap', ?_, ?_⟩
        · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        · intro i pl hi
          have heq : prev ++ (s :: rest).map ParityExtendedStep.line =
              (prev ++ [s.line]) ++ rest.map ParityExtendedStep.line := by
            simp [List.append_assoc]
          rw [heq] at hi
          exact hmap' i pl hi
  obtain ⟨b, idxMap, hlen, hmap⟩ :=
    hcomp π.steps [] (DAGResXorBuilder.empty cnf) (fun _ => 0) (fun _ _ h => by cases h) π.valid
  simp only [DAGResXorBuilder.empty, List.length_nil, Nat.zero_add] at hlen
  simp only [List.nil_append] at hmap
  have hlast_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let stepLines := π.steps.map ParityExtendedStep.line
  have hlast_get : stepLines[π.steps.length - 1]? = some (.inl []) := by
    dsimp only [stepLines]
    have hlt : π.steps.length - 1 < (π.steps.map ParityExtendedStep.line).length := by
      rw [List.length_map]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_map]
    have hgl : π.steps[π.steps.length - 1]'(by omega) = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    rw [hgl, π.last_nil]
  have hnil_at : b.clauses[idxMap (π.steps.length - 1)]? = some [] := by
    simpa [lineToClause, clauseToLinClause] using hmap (π.steps.length - 1) (.inl []) hlast_get
  have hv_fin : (DAGResXorStep.weaken (idxMap (π.steps.length - 1)) [] []).isValid
      cnf b.clauses = true := by
    dsimp only [DAGResXorStep.isValid]; rw [hnil_at]; rfl
  obtain ⟨⟨bFin, iFin⟩, hlFin, hiFin, _, hgFin⟩ :=
    b.push (.weaken (idxMap (π.steps.length - 1)) [] []) hv_fin
  dsimp only at hlFin hiFin
  have hne : bFin.steps ≠ [] := fun h => by rw [h, List.length_nil] at hlFin; omega
  obtain ⟨δ, hsz⟩ := bFin.finish hne (by rw [show bFin.steps.length - 1 = iFin by omega]; exact hgFin)
  exact ⟨δ, by dsimp only [ParityExtendedResProof.size]; omega⟩

/-- **Affine-Subspace Prover–Delayer Lower Bound for `TreeRes(⊕)`:**
If a Delayer invariant `Good σ A rem` guarantees that `A` is satisfiable, never falsifies any
axiom of `cnf`, and on every genuine `𝔽₂` linear split `l` vs `l.neg` (when `1 ≤ rem`) either
maintains `rem` on one branch or branches into both children with `rem - 1`, then every
`TreeResXorTree cnf D` whose conclusion `D` is identically `false` on `A` has at least `2 ^ rem`
leaves. -/
theorem prover_delayer_treeResXor_lb {n : Nat} {cnf : CNF n} {State : Type}
    (Good : State → List (LinLit n) → Nat → Prop)
    (hleaf : ∀ σ A rem, Good σ A rem →
      (∃ a : F2Vec n, ∀ e ∈ A, e.eval a = true) ∧
      ∀ C ∈ cnf, ∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ C.eval a = true)
    (hstep : ∀ σ A rem (l : LinLit n), 1 ≤ rem → Good σ A rem →
      (∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = true) →
      (∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = false) →
      (∃ σ', Good σ' (l.neg :: A) rem) ∨
      (∃ σ', Good σ' (l :: A) rem) ∨
      ((∃ σF, Good σF (l.neg :: A) (rem - 1)) ∧ (∃ σT, Good σT (l :: A) (rem - 1)))) :
    ∀ {D : LinClause n} (t : TreeResXorTree cnf D) (σ : State) (A : List (LinLit n)) (rem : Nat),
      Good σ A rem →
      (∀ a : F2Vec n, (∀ e ∈ A, e.eval a = true) → D.eval a = false) →
      2 ^ rem ≤ t.leaves := by
  intro D t
  induction t with
  | axiomClause C hC =>
      intro σ A rem hG hfal
      obtain ⟨a, hA, hCtrue⟩ := (hleaf σ A rem hG).2 C hC
      have h1 := hfal a hA
      rw [eval_clauseToLinClause, hCtrue] at h1; cases h1
  | taut C S ht =>
      intro σ A rem hG hfal
      obtain ⟨a, hA⟩ := (hleaf σ A rem hG).1
      have h1 := hfal a hA
      rw [isLinTautCert_sound ht a] at h1; cases h1
  | @weaken C₀ C W hw t ih =>
      intro σ A rem hG hfal
      refine ih σ A rem hG fun a hA => ?_
      cases h0 : C₀.eval a with
      | false => rfl
      | true =>
          have h1 := isLinWeakenCert_sound hw h0
          rw [hfal a hA] at h1; cases h1
  | @resolve l C₁ C₂ C h1 h2 hs1 hs2 t₁ t₂ ih₁ ih₂ =>
      intro σ A rem hG hfal
      by_cases hrem0 : rem = 0
      · subst hrem0; exact TreeResXorTree.leaves_pos _
      · have hrem1 : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
        have hC1_fal : ∀ a : F2Vec n, (∀ e ∈ l.neg :: A, e.eval a = true) → C₁.eval a = false := by
          intro a hA
          have hln : l.neg.eval a = true := hA l.neg List.mem_cons_self
          have hlF : l.eval a = false := by
            rw [LinLit.eval_neg] at hln; cases h : l.eval a <;> simp [h] at hln ⊢
          have hCF : C.eval a = false := hfal a fun e he => hA e (List.mem_cons_of_mem _ he)
          cases hc : C₁.eval a with
          | false => rfl
          | true =>
              obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hc
              rcases hs1 e he1 with rfl | heC
              · rw [hlF] at hea; cases hea
              · have ht : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
                rw [ht] at hCF; cases hCF
        have hC2_fal : ∀ a : F2Vec n, (∀ e ∈ l :: A, e.eval a = true) → C₂.eval a = false := by
          intro a hA
          have hlT : l.eval a = true := hA l List.mem_cons_self
          have hlnF : l.neg.eval a = false := by rw [LinLit.eval_neg, hlT]; rfl
          have hCF : C.eval a = false := hfal a fun e he => hA e (List.mem_cons_of_mem _ he)
          cases hc : C₂.eval a with
          | false => rfl
          | true =>
              obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hc
              rcases hs2 e he2 with rfl | heC
              · rw [hlnF] at hea; cases hea
              · have ht : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
                rw [ht] at hCF; cases hCF
        by_cases hexT : ∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = true
        · by_cases hexF : ∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = false
          · rcases hstep σ A rem l hrem1 hG hexT hexF with
                ⟨σ', hG'⟩ | ⟨σ', hG'⟩ | ⟨⟨σF, hGF⟩, ⟨σT, hGT⟩⟩
            · exact Nat.le_trans (ih₁ σ' (l.neg :: A) rem hG' hC1_fal) (Nat.le_add_right _ _)
            · exact Nat.le_trans (ih₂ σ' (l :: A) rem hG' hC2_fal) (Nat.le_add_left _ _)
            · have hb1 := ih₁ σF (l.neg :: A) (rem - 1) hGF hC1_fal
              have hb2 := ih₂ σT (l :: A) (rem - 1) hGT hC2_fal
              have hpow : 2 ^ rem = 2 ^ (rem - 1) + 2 ^ (rem - 1) := by
                have h1 : rem = (rem - 1) + 1 := by omega
                conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_two]
              dsimp only [TreeResXorTree.leaves]; omega
          · -- `l` is forced `true` on `A` -> `C₂` is falsified on `A`.
            have hC2_A : ∀ a : F2Vec n, (∀ e ∈ A, e.eval a = true) → C₂.eval a = false := by
              intro a hA
              have hlT : l.eval a = true := by
                cases hv : l.eval a with
                | true => rfl
                | false => exact False.elim (hexF ⟨a, hA, hv⟩)
              exact hC2_fal a fun e he => by
                rcases List.mem_cons.mp he with rfl | h'
                · exact hlT
                · exact hA e h'
            exact Nat.le_trans (ih₂ σ A rem hG hC2_A) (Nat.le_add_left _ _)
        · -- `l` is forced `false` on `A` -> `C₁` is falsified on `A`.
          have hC1_A : ∀ a : F2Vec n, (∀ e ∈ A, e.eval a = true) → C₁.eval a = false := by
            intro a hA
            have hlF : l.eval a = false := by
              cases hv : l.eval a with
              | false => rfl
              | true => exact False.elim (hexT ⟨a, hA, hv⟩)
            exact hC1_fal a fun e he => by
              rcases List.mem_cons.mp he with rfl | h'
              · rw [LinLit.eval_neg, hlF]; rfl
              · exact hA e h'
          exact Nat.le_trans (ih₁ σ A rem hG hC1_A) (Nat.le_add_right _ _)

/-! ## Section 2: `𝔽₂` Reduced Row-Echelon Engine, Rank-Nullity, & Rado 1-Pivot Theorem -/

/-- Reduced row-echelon form predicate for a list of `(pivot, equation)` pairs over `𝔽₂^n`. -/
def IsRREF {n : Nat} (B : List (Fin n × LinLit n)) : Prop :=
  (B.map Prod.fst).Nodup ∧
  (∀ pr ∈ B, pr.2.vec pr.1 = true) ∧
  (∀ pr₁ ∈ B, ∀ pr₂ ∈ B, pr₁.1 ≠ pr₂.1 → pr₂.2.vec pr₁.1 = false)

/-- Reduce equation `e` modulo an RREF basis `B`, zeroing all pivot coordinates of `B`. -/
def rrefReduce {n : Nat} (B : List (Fin n × LinLit n)) (e : LinLit n) : LinLit n :=
  B.foldl (fun acc pr => if acc.vec pr.1 then acc.add pr.2 else acc) e

/-- Insert a reduced equation `e'` with fresh pivot `p` (`e'.vec p = true`) into `B`, maintaining
full RREF by eliminating `p` from all existing rows of `B`. -/
def rrefInsert {n : Nat} (B : List (Fin n × LinLit n)) (p : Fin n) (e' : LinLit n) :
    List (Fin n × LinLit n) :=
  (p, e') :: B.map fun pr => if pr.2.vec p then (pr.1, pr.2.add e') else pr

/-- Construct an RREF basis for `eqs` selecting pivots preferentially along `order : List (Fin n)`;
returns `none` iff `eqs` is unsatisfiable over `𝔽₂^n`. -/
def rrefBuild {n : Nat} (order : List (Fin n)) (eqs : List (LinLit n)) :
    Option (List (Fin n × LinLit n)) :=
  eqs.foldlM (fun B e =>
    let e' := rrefReduce B e
    match order.find? (fun i => e'.vec i) with
    | some p => some (rrefInsert B p e')
    | none => if e'.rhs then none else some B) []

/-- Exact affine solver for an RREF basis `B`: sets all non-pivot variables to `xFree` and
computes every pivot variable uniquely so that all equations in `B` hold. -/
def rrefSolve {n : Nat} (B : List (Fin n × LinLit n)) (xFree : F2Vec n) : F2Vec n :=
  fun i =>
    match B.find? (fun pr => pr.1 == i) with
    | some (_, e) => xor e.rhs (f2Dot (fun j => if j == i then false else e.vec j) xFree)
    | none => xFree i

/-- Non-pivot coordinates are left untouched by `rrefSolve`. -/
theorem rrefSolve_nonpivot {n : Nat} (B : List (Fin n × LinLit n)) (xFree : F2Vec n)
    {i : Fin n} (hi : i ∉ B.map Prod.fst) : rrefSolve B xFree i = xFree i := by
  dsimp only [rrefSolve]
  cases hf : B.find? (fun pr => pr.1 == i) with
  | none => rfl
  | some pr =>
      have hm := List.mem_of_find?_eq_some hf
      have heq : pr.1 = i := by
        have h := List.find?_some hf; exact eq_of_beq h
      exact False.elim (hi (List.mem_map.mpr ⟨pr, hm, heq⟩))

/-- Every RREF basis `B` is satisfied by `rrefSolve B xFree` for every choice of `xFree`. -/
theorem rrefSolve_sat {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B) (xFree : F2Vec n) :
    ∀ pr ∈ B, pr.2.eval (rrefSolve B xFree) = true := by
  obtain ⟨hnd, hdiag, hoff⟩ := hB
  intro ⟨p, e⟩ hmem
  dsimp only [LinLit.eval]
  rw [f2Dot_split_coord e.vec (rrefSolve B xFree) p, hdiag (p, e) hmem, Bool.true_and]
  have hfind : B.find? (fun pr => pr.1 == p) = some (p, e) := by
    cases hf : B.find? (fun pr => pr.1 == p) with
    | none =>
        have hfl := List.find?_eq_none.mp hf (p, e) hmem
        simp at hfl
    | some pr =>
        have hpm := List.mem_of_find?_eq_some hf
        have hpeq : pr.1 = p := by
          have h := List.find?_some hf; exact eq_of_beq h
        have hsame : pr = (p, e) := by
          clear hf
          have haux : ∀ L : List (Fin n × LinLit n), (L.map Prod.fst).Nodup →
              ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := by
            intro L hL
            induction L with
            | nil => intro _ h; cases h
            | cons x xs ih =>
                obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hL
                intro a ha b hb hab
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exact False.elim (hx_not (List.mem_map.mpr ⟨b, hb', hab.symm⟩))
                · exact False.elim (hx_not (List.mem_map.mpr ⟨a, ha', hab⟩))
                · exact ih hxs a ha' b hb' hab
          exact haux B hnd pr hpm (p, e) hmem hpeq
        rw [hsame]
  have hp_val : rrefSolve B xFree p =
      xor e.rhs (f2Dot (fun j => if j == p then false else e.vec j) xFree) := by
    dsimp only [rrefSolve]; rw [hfind]
  have hrest : f2Dot (fun j => if j == p then false else e.vec j) (rrefSolve B xFree) =
      f2Dot (fun j => if j == p then false else e.vec j) xFree := by
    refine f2Dot_congr_on_supp fun j hj => ?_
    by_cases hjp : j = p
    · subst hjp; simp at hj
    · have hb : (j == p) = false := beq_false_of_ne hjp
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hj
      refine rrefSolve_nonpivot B xFree fun hmemJ => ?_
      obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hmemJ
      have h0 := hoff pr hpr (p, e) hmem (by rw [hpr1]; exact hjp)
      rw [hpr1] at h0; rw [h0] at hj; cases hj
  rw [hp_val, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact beq_self_eq_true _

/-- Uniqueness of `rrefSolve`: any solution `a` of `B` equals `rrefSolve B a`. -/
theorem rrefSolve_of_sat {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B) {a : F2Vec n}
    (hsat : ∀ pr ∈ B, pr.2.eval a = true) : rrefSolve B a = a := by
  obtain ⟨hnd, hdiag, _⟩ := hB
  funext i
  dsimp only [rrefSolve]
  cases hf : B.find? (fun pr => pr.1 == i) with
  | none => rfl
  | some pe =>
      rcases pe with ⟨p, e⟩
      dsimp only
      have hpm := List.mem_of_find?_eq_some hf
      have hpi : p = i := by
        have h := List.find?_some hf; exact eq_of_beq h
      subst hpi
      have hev := eq_of_beq (hsat (p, e) hpm)
      dsimp only at hev
      rw [f2Dot_split_coord e.vec a p, hdiag (p, e) hpm, Bool.true_and] at hev
      rw [← hev, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem rrefReduce_spec {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B)
    (e : LinLit n) :
    (∀ pr ∈ B, (rrefReduce B e).vec pr.1 = false) ∧
    (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) → (rrefReduce B e).eval a = e.eval a) := by
  obtain ⟨hnd, hdiag, hoff⟩ := hB
  have haux : ∀ (L : List (Fin n × LinLit n)) (acc : LinLit n),
      (∀ pr ∈ L, pr ∈ B) →
      (∀ pr ∈ B, pr ∉ L → acc.vec pr.1 = false) →
      (∀ pr ∈ B, (L.foldl (fun a pr => if a.vec pr.1 then a.add pr.2 else a) acc).vec pr.1 = false) ∧
      (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) →
        (L.foldl (fun a pr => if a.vec pr.1 then a.add pr.2 else a) acc).eval a = acc.eval a) := by
    intro L
    induction L with
    | nil =>
        intro acc _ h0
        exact ⟨fun pr hpr => h0 pr hpr (by simp), fun _ _ => rfl⟩
    | cons x xs ih =>
        intro acc hsub h0
        have hxB : x ∈ B := hsub x List.mem_cons_self
        let acc' := if acc.vec x.1 then acc.add x.2 else acc
        have h0' : ∀ pr ∈ B, pr ∉ xs → acc'.vec pr.1 = false := by
          intro pr hpr hnotxs
          by_cases hprx : pr.1 = x.1
          · dsimp only [acc']
            cases hv : acc.vec x.1 with
            | false => rw [hprx]; simp [hv]
            | true =>
                simp only [↓reduceIte, LinLit.add, f2Add, hprx, hv, hdiag x hxB]
                rfl
          · have hpr_ne : pr ≠ x := fun h => hprx (congrArg Prod.fst h)
            have hnot_cons : pr ∉ x :: xs := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hpr_ne rfl
              · exact hnotxs h'
            have hacc0 := h0 pr hpr hnot_cons
            dsimp only [acc']
            cases hv : acc.vec x.1 with
            | false => exact hacc0
            | true =>
                simp only [↓reduceIte, LinLit.add, f2Add, hacc0, hoff pr hpr x hxB hprx]
                rfl
        obtain ⟨h1, h2⟩ := ih acc' (fun pr hpr => hsub pr (List.mem_cons_of_mem x hpr)) h0'
        refine ⟨h1, fun a ha => ?_⟩
        rw [List.foldl_cons, h2 a ha]
        dsimp only [acc']
        cases acc.vec x.1 with
        | false => rfl
        | true => exact LinLit.eval_add_eq_of_true (ha x hxB)
  exact haux B e (fun _ h => h) (fun _ h hnot => False.elim (hnot h))

private theorem rrefInsert_spec {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B)
    {p : Fin n} {e' : LinLit n}
    (h0 : ∀ pr ∈ B, e'.vec pr.1 = false) (hp : e'.vec p = true) :
    IsRREF (rrefInsert B p e') ∧
    (rrefInsert B p e').length = B.length + 1 ∧
    (∀ a : F2Vec n, (∀ pr ∈ rrefInsert B p e', pr.2.eval a = true) ↔
      (e'.eval a = true ∧ ∀ pr ∈ B, pr.2.eval a = true)) := by
  obtain ⟨hnd, hdiag, hoff⟩ := hB
  have hp_not : p ∉ B.map Prod.fst := fun hm => by
    obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hm
    have := h0 pr hpr; rw [hpr1, hp] at this; cases this
  have hfst_map : (rrefInsert B p e').map Prod.fst = p :: B.map Prod.fst := by
    dsimp only [rrefInsert]; rw [List.map_cons, List.map_map]
    congr 1
    clear * -
    induction B with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, Function.comp, ih]
        cases x.2.vec p <;> rfl
  refine ⟨⟨hfst_map ▸ List.nodup_cons.mpr ⟨hp_not, hnd⟩, ?_, ?_⟩,
    by simp [rrefInsert], fun a => ?_⟩
  · intro pr hpr
    rcases List.mem_cons.mp hpr with rfl | hrest
    · exact hp
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hrest
      cases hqv : q.2.vec p with
      | false => simp [hdiag q hqB]
      | true =>
          simp only [↓reduceIte, LinLit.add, f2Add, hdiag q hqB, h0 q hqB]; rfl
  · intro pr₁ h1 pr₂ h2 hne
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · exact False.elim (hne rfl)
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp h2'
      cases hqv : q.2.vec p with
      | false => exact hqv
      | true => simp only [↓reduceIte, LinLit.add, f2Add, hqv, hp]; rfl
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp h1'
      cases hqv : q.2.vec p <;> simp [h0 q hqB]
    · obtain ⟨q₁, hq1, rfl⟩ := List.mem_map.mp h1'
      obtain ⟨q₂, hq2, rfl⟩ := List.mem_map.mp h2'
      have hqne : q₁.1 ≠ q₂.1 := by
        cases h1v : q₁.2.vec p <;> cases h2v : q₂.2.vec p <;> simpa [h1v, h2v] using hne
      have hq1_fst : (if q₁.2.vec p = true then (q₁.1, q₁.2.add e') else q₁).1 = q₁.1 := by
        cases q₁.2.vec p <;> rfl
      rw [hq1_fst]
      cases hq2v : q₂.2.vec p with
      | false => exact hoff q₁ hq1 q₂ hq2 hqne
      | true =>
          simp only [↓reduceIte, LinLit.add, f2Add, hoff q₁ hq1 q₂ hq2 hqne, h0 q₁ hq1]; rfl
  · constructor
    · intro hall
      have he' : e'.eval a = true := hall (p, e') List.mem_cons_self
      refine ⟨he', fun q hqB => ?_⟩
      have hq' := hall _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hqB, rfl⟩))
      cases hqv : q.2.vec p with
      | false => simpa [hqv] using hq'
      | true =>
          simp only [hqv, ↓reduceIte] at hq'
          rwa [LinLit.eval_add_eq_of_true he'] at hq'
    · rintro ⟨he', hBall⟩ pr hpr
      rcases List.mem_cons.mp hpr with rfl | hrest
      · exact he'
      · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hrest
        cases hqv : q.2.vec p with
        | false => exact hBall q hqB
        | true =>
            simp only [↓reduceIte]
            exact LinLit.eval_add_of_true (hBall q hqB) he'

/-- Full specification of `rrefBuild order eqs` when `order` contains every `i : Fin n`:
returns `none` iff `eqs` is unsatisfiable over `𝔽₂^n`, and `some B` with `IsRREF B` having the
exact same solution set as `eqs`; furthermore, if `order = outside ++ inside`, then every row in
`B` whose pivot lies in `inside` vanishes on all of `outside`. -/
theorem rrefBuild_spec {n : Nat} (outside inside : List (Fin n))
    (hfull : ∀ i : Fin n, i ∈ outside ++ inside) (eqs : List (LinLit n)) :
    match rrefBuild (outside ++ inside) eqs with
    | none => ∀ a : F2Vec n, ¬ (∀ e ∈ eqs, e.eval a = true)
    | some B =>
        IsRREF B ∧
        (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) ↔ (∀ e ∈ eqs, e.eval a = true)) ∧
        (∀ pr ∈ B, pr.1 ∉ outside → ∀ q ∈ outside, pr.2.vec q = false) := by
  let order := outside ++ inside
  let step : List (Fin n × LinLit n) → LinLit n → Option (List (Fin n × LinLit n)) :=
    fun B e =>
      let e' := rrefReduce B e
      match order.find? (fun i => e'.vec i) with
      | some p => some (rrefInsert B p e')
      | none => if e'.rhs then none else some B
  have haux : ∀ (es : List (LinLit n)) (B0 : List (Fin n × LinLit n)),
      IsRREF B0 →
      (∀ pr ∈ B0, pr.1 ∉ outside → ∀ q ∈ outside, pr.2.vec q = false) →
      match es.foldlM step B0 with
      | none => ∀ a : F2Vec n, ¬ ((∀ pr ∈ B0, pr.2.eval a = true) ∧ ∀ e ∈ es, e.eval a = true)
      | some B =>
          IsRREF B ∧
          (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) ↔
            ((∀ pr ∈ B0, pr.2.eval a = true) ∧ ∀ e ∈ es, e.eval a = true)) ∧
          (∀ pr ∈ B, pr.1 ∉ outside → ∀ q ∈ outside, pr.2.vec q = false) := by
    intro es
    induction es with
    | nil =>
        intro B0 hB0 hout0
        exact ⟨hB0, fun a => by simp, hout0⟩
    | cons e rest ih =>
        intro B0 hB0 hout0
        rw [List.foldlM_cons]
        let e' := rrefReduce B0 e
        obtain ⟨he'0, he'eval⟩ := rrefReduce_spec hB0 e
        cases hf : order.find? (fun i => e'.vec i) with
        | none =>
            have hall0 : ∀ i : Fin n, e'.vec i = false := fun i => by
              cases hv : e'.vec i with
              | false => rfl
              | true =>
                  exact absurd hv (List.find?_eq_none.mp hf i (hfull i))
            have he'vec : e'.vec = f2Zero n := funext hall0
            cases hrhs : e'.rhs with
            | true =>
                have hstep_eq : step B0 e = none := by
                  dsimp only [step, e']; rw [hf, hrhs]; rfl
                change match (step B0 e >>= fun b => rest.foldlM step b) with
                  | none => _ | some _ => _
                rw [hstep_eq]
                dsimp only [Bind.bind, Option.bind]
                intro a ⟨hB0a, hca⟩
                have he_ok : e.eval a = true := hca e List.mem_cons_self
                have he'_ok : e'.eval a = true := (he'eval a hB0a).trans he_ok
                dsimp only [LinLit.eval] at he'_ok
                rw [he'vec, f2Dot_zero_left, hrhs] at he'_ok; cases he'_ok
            | false =>
                have hstep_eq : step B0 e = some B0 := by
                  dsimp only [step, e']; rw [hf, hrhs]; rfl
                change match (step B0 e >>= fun b => rest.foldlM step b) with
                  | none => _ | some _ => _
                rw [hstep_eq]
                dsimp only [Bind.bind, Option.bind]
                have hrec := ih B0 hB0 hout0
                have he_taut : ∀ a : F2Vec n, (∀ pr ∈ B0, pr.2.eval a = true) → e.eval a = true := by
                  intro a hB0a
                  rw [← he'eval a hB0a]
                  dsimp only [LinLit.eval]; rw [he'vec, f2Dot_zero_left, hrhs]; rfl
                cases hfl : rest.foldlM step B0 with
                | none =>
                    rw [hfl] at hrec
                    intro a ⟨hB0a, hca⟩
                    exact hrec a ⟨hB0a, fun x hx => hca x (List.mem_cons_of_mem e hx)⟩
                | some B =>
                    rw [hfl] at hrec
                    obtain ⟨h1, h2, h3⟩ := hrec
                    refine ⟨h1, fun a => ?_, h3⟩
                    rw [h2 a]
                    constructor
                    · rintro ⟨hB0a, hrest⟩
                      refine ⟨hB0a, fun x hx => ?_⟩
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact he_taut a hB0a
                      · exact hrest x hx'
                    · rintro ⟨hB0a, hall⟩
                      exact ⟨hB0a, fun x hx => hall x (List.mem_cons_of_mem e hx)⟩
        | some p =>
            have hp : e'.vec p = true := List.find?_some hf
            obtain ⟨hB1, _, hsat1⟩ := rrefInsert_spec hB0 he'0 hp
            have hstep_eq : step B0 e = some (rrefInsert B0 p e') := by
              dsimp only [step, e']; rw [hf]
            have hout1 : ∀ pr ∈ rrefInsert B0 p e', pr.1 ∉ outside →
                ∀ q ∈ outside, pr.2.vec q = false := by
              have hpe'_out : p ∉ outside → ∀ q ∈ outside, e'.vec q = false := by
                intro hpnot q hq
                cases hqv : e'.vec q with
                | false => rfl
                | true =>
                    -- `q ∈ outside` appears BEFORE `p ∉ outside` in `outside ++ inside`,
                    -- contradicting `order.find? = some p`.
                    exfalso
                    have hfind_out : ∃ q₀ ∈ outside, (outside.find? fun i => e'.vec i) = some q₀ := by
                      cases hfo : outside.find? (fun i => e'.vec i) with
                      | none =>
                          exact absurd hqv (List.find?_eq_none.mp hfo q hq)
                      | some q₀ => exact ⟨q₀, List.mem_of_find?_eq_some hfo, rfl⟩
                    obtain ⟨q₀, hq₀, hfo⟩ := hfind_out
                    have happ : (outside ++ inside).find? (fun i => e'.vec i) = some q₀ := by
                      clear * - hfo
                      induction outside with
                      | nil => cases hfo
                      | cons x xs ih =>
                          simp only [List.cons_append, List.find?_cons] at hfo ⊢
                          cases hxv : e'.vec x with
                          | true => simp only [hxv] at hfo ⊢; exact hfo
                          | false => simp only [hxv] at hfo ⊢; exact ih hfo
                    dsimp only [order] at hf
                    rw [happ] at hf
                    have : q₀ = p := Option.some.inj hf
                    exact hpnot (this ▸ hq₀)
              intro pr hpr hprnot q hq
              rcases List.mem_cons.mp hpr with rfl | hrest
              · exact hpe'_out hprnot q hq
              · obtain ⟨r, hrB0, rfl⟩ := List.mem_map.mp hrest
                have hr_fst : (if r.2.vec p = true then (r.1, r.2.add e') else r).1 = r.1 := by
                  cases r.2.vec p <;> rfl
                rw [hr_fst] at hprnot
                have hr_out := hout0 r hrB0 hprnot
                by_cases hpout : p ∈ outside
                · have hrp : r.2.vec p = false := hr_out p hpout
                  simp [hrp, hr_out q hq]
                · cases hrv : r.2.vec p with
                  | false => exact hr_out q hq
                  | true =>
                      simp only [↓reduceIte, LinLit.add, f2Add, hr_out q hq, hpe'_out hpout q hq]
                      rfl
            change match (step B0 e >>= fun b => rest.foldlM step b) with
              | none => _ | some _ => _
            rw [hstep_eq]
            dsimp only [Bind.bind, Option.bind]
            have hrec := ih (rrefInsert B0 p e') hB1 hout1
            cases hfl : rest.foldlM step (rrefInsert B0 p e') with
            | none =>
                rw [hfl] at hrec
                intro a ⟨hB0a, hca⟩
                have he'a : e'.eval a = true := (he'eval a hB0a).trans (hca e List.mem_cons_self)
                exact hrec a ⟨(hsat1 a).mpr ⟨he'a, hB0a⟩,
                  fun x hx => hca x (List.mem_cons_of_mem e hx)⟩
            | some B =>
                rw [hfl] at hrec
                obtain ⟨h1, h2, h3⟩ := hrec
                refine ⟨h1, fun a => ?_, h3⟩
                rw [h2 a, hsat1 a]
                constructor
                · rintro ⟨⟨he'a, hB0a⟩, hrest⟩
                  refine ⟨hB0a, fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact (he'eval a hB0a).symm.trans he'a
                  · exact hrest x hx'
                · rintro ⟨hB0a, hall⟩
                  exact ⟨⟨(he'eval a hB0a).trans (hall e List.mem_cons_self), hB0a⟩,
                    fun x hx => hall x (List.mem_cons_of_mem e hx)⟩
  have h0 := haux eqs [] ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (fun _ h => by cases h)
  dsimp only [rrefBuild]
  cases hf : eqs.foldlM step [] with
  | none =>
      rw [hf] at h0
      exact fun a ha => h0 a ⟨(fun _ h => by cases h), ha⟩
  | some B =>
      rw [hf] at h0
      obtain ⟨h1, h2, h3⟩ := h0
      exact ⟨h1, fun a => by simpa using h2 a, h3⟩

/-- Complete duplicate-free enumeration of `F2Vec n` (`length = 2 ^ n`). -/
def allF2Vecs (n : Nat) : List (F2Vec n) :=
  allFinFuns n [false, true]

private theorem allF2Vecs_nodup (n : Nat) : (allF2Vecs n).Nodup := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (allFinFuns k [false, true]).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih =>
        dsimp only [allFinFuns]
        have hinj : ∀ b : Bool,
            Function.Injective (fun (f : Fin k → Bool) => (Fin.cases b f : Fin (k + 1) → Bool)) := by
          intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
        refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        have h0 := congrFun hfg 0; cases h0
  exact haux n

private theorem mem_allF2Vecs {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool), f ∈ allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i; cases i using Fin.cases <;> rfl
  exact haux n a

private theorem allF2Vecs_length (n : Nat) : (allF2Vecs n).length = 2 ^ n := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (allFinFuns k [false, true]).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [allFinFuns]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  exact haux n

/-- Exact solution count of an RREF basis `B`:
`((allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a)).length = 2 ^ (n - B.length)`. -/
theorem rref_sols_length {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B) :
    ((allF2Vecs n).filter fun a => B.all fun pr => pr.2.eval a).length = 2 ^ (n - B.length) := by
  let pivs := B.map Prod.fst
  let free := (List.finRange n).filter fun i => decide (i ∉ pivs)
  have hfree_len : free.length = n - B.length := by
    have hcomp : ((List.finRange n).filter fun i => decide (i ∈ pivs)).length = B.length := by
      have hperm : ((List.finRange n).filter fun i => decide (i ∈ pivs)).Perm pivs := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hB.1).mpr fun i => ?_
        simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
        rfl
      rw [hperm.length_eq]; exact List.length_map _
    have hsplit : ∀ l : List (Fin n),
        (l.filter fun i => decide (i ∈ pivs)).length +
        (l.filter fun i => decide (i ∉ pivs)).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hx : x ∈ pivs
          · simp only [hx, decide_true, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · simp only [hx, decide_false, not_false_eq_true, decide_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    have htot := hsplit (List.finRange n)
    rw [List.length_finRange, hcomp] at htot
    dsimp only [free]; omega
  let liftFree : F2Vec free.length → F2Vec n := fun g =>
    rrefSolve B (fun i =>
      match free.idxOf? i with
      | some k => if hk : k < free.length then g ⟨k, hk⟩ else false
      | none => false)
  have hfree_nd : free.Nodup := (List.nodup_finRange n).filter _
  have hidx_get : ∀ (k : Fin free.length), free.idxOf? (free[k.val]'k.isLt) = some k.val := by
    intro k
    have haux : ∀ (L : List (Fin n)), L.Nodup →
        ∀ (j : Nat) (hj : j < L.length), L.idxOf? (L[j]'hj) = some j := by
      intro L hnd
      induction L with
      | nil => intro _ hj; cases hj
      | cons x xs ih =>
          obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hnd
          intro j hj
          cases j with
          | zero => simp [List.idxOf?_cons]
          | succ j' =>
              have hne : x ≠ xs[j']'(by simp at hj; omega) := fun h =>
                hx_not (h ▸ List.getElem_mem _)
              have hb : (x == xs[j']'(by simp at hj; omega)) = false := beq_false_of_ne hne
              simp only [List.getElem_cons_succ, List.idxOf?_cons, hb, Bool.false_eq_true, ↓reduceIte]
              rw [ih hxs j' (by simp at hj; omega)]; rfl
    exact haux free hfree_nd k.val k.isLt
  have hlift_inj : Function.Injective liftFree := by
    intro g₁ g₂ hEq
    funext k
    have hmem : free[k.val]'k.isLt ∈ free := List.getElem_mem k.isLt
    have hnotpiv : free[k.val]'k.isLt ∉ pivs := of_decide_eq_true (List.mem_filter.mp hmem).2
    have h1 := congrFun hEq (free[k.val]'k.isLt)
    dsimp only [liftFree] at h1
    rw [rrefSolve_nonpivot B _ hnotpiv, rrefSolve_nonpivot B _ hnotpiv, hidx_get k] at h1
    simpa [k.isLt] using h1
  let sols := (allF2Vecs n).filter fun a => B.all fun pr => pr.2.eval a
  have hperm : ((allF2Vecs free.length).map liftFree).Perm sols := by
    refine (List.perm_ext_iff_of_nodup ((allF2Vecs_nodup free.length).map hlift_inj)
      ((allF2Vecs_nodup n).filter _)).mpr fun a => ?_
    constructor
    · intro ha
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr ⟨mem_allF2Vecs _, List.all_eq_true.mpr (rrefSolve_sat hB _)⟩
    · intro ha
      have hsat : ∀ pr ∈ B, pr.2.eval a = true := List.all_eq_true.mp (List.mem_filter.mp ha).2
      let g : F2Vec free.length := fun k => a (free[k.val]'k.isLt)
      refine List.mem_map.mpr ⟨g, mem_allF2Vecs g, ?_⟩
      have hagree : rrefSolve B (fun i =>
          match free.idxOf? i with
          | some k => if hk : k < free.length then g ⟨k, hk⟩ else false
          | none => false) = rrefSolve B a := by
        -- `rrefSolve B xFree` depends ONLY on non-pivot coordinates of `xFree`!
        have hnp : ∀ i : Fin n, i ∉ pivs →
            (match free.idxOf? i with
            | some k => if hk : k < free.length then g ⟨k, hk⟩ else false
            | none => false) = a i := by
          intro i hi
          have hmem : i ∈ free := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
          rw [← hget, hidx_get ⟨k, hk⟩]; simp [hk, g]
        funext i
        dsimp only [rrefSolve]
        cases hf : B.find? (fun pr => pr.1 == i) with
        | none =>
            have hni : i ∉ pivs := fun hm => by
              obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hm
              have := List.find?_eq_none.mp hf pr hpr
              rw [hpr1] at this; simp at this
            exact hnp i hni
        | some pe =>
            rcases pe with ⟨p, e⟩
            dsimp only
            have hpm := List.mem_of_find?_eq_some hf
            have hpi : p = i := by
              have h := List.find?_some hf; exact eq_of_beq h
            subst hpi
            congr 1
            refine f2Dot_congr_on_supp fun j hj => ?_
            by_cases hjp : j = p
            · subst hjp; simp at hj
            · have hb : (j == p) = false := beq_false_of_ne hjp
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hj
              refine hnp j fun hmemJ => ?_
              obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hmemJ
              have h0 := hB.2.2 pr hpr (p, e) hpm (by rw [hpr1]; exact hjp)
              rw [hpr1] at h0; rw [h0] at hj; cases hj
      exact hagree.trans (rrefSolve_of_sat hB hsat)
  rw [← hperm.length_eq, List.length_map, allF2Vecs_length, hfree_len]

/-- **Dimension Invariance of RREF Bases:**
Any two RREF bases with identical solution sets have the same length. -/
theorem rref_length_eq_of_same_sols {n : Nat} {B₁ B₂ : List (Fin n × LinLit n)}
    (h1 : IsRREF B₁) (h2 : IsRREF B₂)
    (hsame : ∀ a : F2Vec n, (∀ pr ∈ B₁, pr.2.eval a = true) ↔ (∀ pr ∈ B₂, pr.2.eval a = true)) :
    B₁.length = B₂.length := by
  have hle1 : B₁.length ≤ n := by
    have := list_nodup_len_le_of_sub (B₁.map Prod.fst) (List.finRange n) h1.1
      (fun i _ => List.mem_finRange i)
    rwa [List.length_map, List.length_finRange] at this
  have hle2 : B₂.length ≤ n := by
    have := list_nodup_len_le_of_sub (B₂.map Prod.fst) (List.finRange n) h2.1
      (fun i _ => List.mem_finRange i)
    rwa [List.length_map, List.length_finRange] at this
  have hfilt : ((allF2Vecs n).filter fun a => B₁.all fun pr => pr.2.eval a) =
      ((allF2Vecs n).filter fun a => B₂.all fun pr => pr.2.eval a) := by
    congr 1; funext a
    cases hb1 : B₁.all fun pr => pr.2.eval a with
    | true =>
        symm; exact List.all_eq_true.mpr ((hsame a).mp (List.all_eq_true.mp hb1))
    | false =>
        cases hb2 : B₂.all fun pr => pr.2.eval a with
        | false => rfl
        | true =>
            have ht : (B₁.all fun pr => pr.2.eval a) = true :=
              List.all_eq_true.mpr ((hsame a).mpr (List.all_eq_true.mp hb2))
            rw [ht] at hb1; cases hb1
  have hpow : 2 ^ (n - B₁.length) = 2 ^ (n - B₂.length) := by
    rw [← rref_sols_length h1, ← rref_sols_length h2, hfilt]
  have hsub : n - B₁.length = n - B₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt; omega
    · have := Nat.pow_lt_pow_right (a := 2) (by decide) hgt; omega
  omega

/-- Homogeneous RREF basis of a list of `𝔽₂` vectors ordered by `outside ++ inside` (always
succeeds because `0` satisfies every homogeneous equation `⟨v, x⟩ = false`). -/
def homRREF {n : Nat} (outside inside : List (Fin n)) (vecs : List (F2Vec n)) :
    List (Fin n × LinLit n) :=
  (rrefBuild (outside ++ inside) (vecs.map fun v => ⟨v, false⟩)).getD []

/-- Specification of `homRREF`: always yields an RREF basis with the same homogeneous kernel and
exact block-support separation between `outside` and `inside`. -/
theorem homRREF_spec {n : Nat} (outside inside : List (Fin n))
    (hfull : ∀ i : Fin n, i ∈ outside ++ inside) (vecs : List (F2Vec n)) :
    let B := homRREF outside inside vecs
    IsRREF B ∧
    (∀ pr ∈ B, pr.2.rhs = false) ∧
    (∀ a : F2Vec n, (∀ pr ∈ B, f2Dot pr.2.vec a = false) ↔ (∀ v ∈ vecs, f2Dot v a = false)) ∧
    (∀ pr ∈ B, pr.1 ∉ outside → ∀ q ∈ outside, pr.2.vec q = false) := by
  have hspec := rrefBuild_spec outside inside hfull (vecs.map fun v => ⟨v, false⟩)
  cases hb : rrefBuild (outside ++ inside) (vecs.map fun v => ⟨v, false⟩) with
  | none =>
      rw [hb] at hspec
      exfalso
      refine hspec (f2Zero n) fun e he => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
      dsimp only [LinLit.eval]; rw [f2Dot_zero_right]; rfl
  | some B =>
      rw [hb] at hspec
      obtain ⟨hR, hsat, hout⟩ := hspec
      have hrhs : ∀ pr ∈ B, pr.2.rhs = false := fun pr hpr => by
        have h0 := (hsat (f2Zero n)).mpr (fun e he => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
          dsimp only [LinLit.eval]; rw [f2Dot_zero_right]; rfl) pr hpr
        dsimp only [LinLit.eval] at h0
        rw [f2Dot_zero_right] at h0
        exact (eq_of_beq h0).symm
      dsimp only [homRREF]
      rw [hb]
      dsimp only [Option.getD]
      refine ⟨hR, hrhs, fun a => ?_, hout⟩
      have ha := hsat a
      constructor
      · intro hB v hv
        have h1 := ha.mp (fun pr hpr => by
          dsimp only [LinLit.eval]; rw [hB pr hpr, hrhs pr hpr]; rfl)
          ⟨v, false⟩ (List.mem_map.mpr ⟨v, hv, rfl⟩)
        exact eq_of_beq h1
      · intro hv pr hpr
        have h1 := ha.mpr (fun e he => by
          obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp he
          dsimp only [LinLit.eval]; rw [hv v hvm]; rfl) pr hpr
        dsimp only [LinLit.eval] at h1
        rw [hrhs pr hpr] at h1; exact eq_of_beq h1

/-- Dimension of the `𝔽₂` linear span of `vecs`. -/
def f2Dim {n : Nat} (vecs : List (F2Vec n)) : Nat :=
  (homRREF [] (List.finRange n) vecs).length

/-- Dimension of the restricted subspace `span(vecs) |_coords` consisting of vectors in
`span(vecs)` supported inside `coords`. -/
def f2SubDim {n : Nat} (vecs : List (F2Vec n)) (coords : List (Fin n)) : Nat :=
  let out := (List.finRange n).filter fun i => decide (i ∉ coords)
  ((homRREF out coords vecs).filter fun pr => decide (pr.1 ∉ out)).length

/-- Exact dimension of `span(vecs)` equals the length of ANY homogeneous RREF basis of `vecs`. -/
theorem f2Dim_eq_homRREF_length {n : Nat} (outside inside : List (Fin n))
    (hfull : ∀ i : Fin n, i ∈ outside ++ inside) (vecs : List (F2Vec n)) :
    (homRREF outside inside vecs).length = f2Dim vecs := by
  obtain ⟨hR1, hr1, hs1, _⟩ := homRREF_spec outside inside hfull vecs
  obtain ⟨hR2, hr2, hs2, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) vecs
  refine rref_length_eq_of_same_sols hR1 hR2 fun a => ?_
  have hconv : ∀ (B : List (Fin n × LinLit n)), (∀ pr ∈ B, pr.2.rhs = false) →
      ((∀ pr ∈ B, pr.2.eval a = true) ↔ (∀ pr ∈ B, f2Dot pr.2.vec a = false)) := by
    intro B hr
    constructor
    · intro h pr hpr
      have := h pr hpr; dsimp only [LinLit.eval] at this; rw [hr pr hpr] at this; exact eq_of_beq this
    · intro h pr hpr
      dsimp only [LinLit.eval]; rw [h pr hpr, hr pr hpr]; rfl
  rw [hconv _ hr1, hconv _ hr2, hs1 a, hs2 a]

/-- `f2Dim` depends only on the homogeneous kernel (`span`) of `vecs`. -/
theorem f2Dim_eq_of_same_ker {n : Nat} {v₁ v₂ : List (F2Vec n)}
    (h : ∀ a : F2Vec n, (∀ u ∈ v₁, f2Dot u a = false) ↔ (∀ u ∈ v₂, f2Dot u a = false)) :
    f2Dim v₁ = f2Dim v₂ := by
  obtain ⟨hR1, hr1, hs1, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) v₁
  obtain ⟨hR2, hr2, hs2, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) v₂
  refine rref_length_eq_of_same_sols hR1 hR2 fun a => ?_
  have hconv : ∀ (B : List (Fin n × LinLit n)), (∀ pr ∈ B, pr.2.rhs = false) →
      ((∀ pr ∈ B, pr.2.eval a = true) ↔ (∀ pr ∈ B, f2Dot pr.2.vec a = false)) := by
    intro B hr
    constructor
    · intro hb pr hpr
      have := hb pr hpr; dsimp only [LinLit.eval] at this; rw [hr pr hpr] at this; exact eq_of_beq this
    · intro hb pr hpr
      dsimp only [LinLit.eval]; rw [hb pr hpr, hr pr hpr]; rfl
  rw [hconv _ hr1, hconv _ hr2, hs1 a, hs2 a, h a]

/-- Adding one vector increases `f2Dim` by at most `1`. -/
theorem f2Dim_cons_le {n : Nat} (w : F2Vec n) (vecs : List (F2Vec n)) :
    f2Dim (w :: vecs) ≤ f2Dim vecs + 1 := by
  have hcomm : f2Dim (w :: vecs) = f2Dim (vecs ++ [w]) :=
    f2Dim_eq_of_same_ker fun a => by
      constructor
      · intro h u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact h u (List.mem_cons_of_mem w h1)
        · rcases List.mem_singleton.mp h2 with rfl; exact h u List.mem_cons_self
      · intro h u hu
        rcases List.mem_cons.mp hu with rfl | h'
        · exact h u (List.mem_append_right _ List.mem_cons_self)
        · exact h u (List.mem_append_left _ h')
  rw [hcomm]
  dsimp only [f2Dim, homRREF, rrefBuild]
  rw [List.map_append, List.foldlM_append, List.map_singleton]
  have hspec := rrefBuild_spec [] (List.finRange n) (fun i => List.mem_finRange i)
    (vecs.map fun v => ⟨v, false⟩)
  dsimp only [rrefBuild] at hspec
  let step : List (Fin n × LinLit n) → LinLit n → Option (List (Fin n × LinLit n)) :=
    fun B e =>
      let e' := rrefReduce B e
      match ([] ++ List.finRange n).find? (fun i => e'.vec i) with
      | some p => some (rrefInsert B p e')
      | none => if e'.rhs then none else some B
  change ((List.foldlM step [] (vecs.map fun v => ⟨v, false⟩) >>=
      fun b => List.foldlM step b [⟨w, false⟩]).getD []).length ≤
      ((List.foldlM step [] (vecs.map fun v => ⟨v, false⟩)).getD []).length + 1
  cases hb : List.foldlM step [] (vecs.map fun v => ⟨v, false⟩) with
  | none =>
      change (match List.foldlM step [] (vecs.map fun v => ⟨v, false⟩) with
        | none => _ | some _ => _) at hspec
      rw [hb] at hspec
      exfalso
      refine hspec (f2Zero n) fun e he => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
      dsimp only [LinLit.eval]; rw [f2Dot_zero_right]; rfl
  | some B =>
      dsimp only [Bind.bind, Option.bind]
      simp only [List.foldlM_cons, List.foldlM_nil, step, List.nil_append, bind_pure]
      cases hf : (List.finRange n).find? (fun i => (rrefReduce B ⟨w, false⟩).vec i) with
      | some p =>
          simp only [Option.getD_some, rrefInsert, List.length_cons, List.length_map]
          exact Nat.le_refl _
      | none =>
          cases (rrefReduce B ⟨w, false⟩).rhs with
          | true => simp
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]; omega

/-- Zero out all coordinates NOT in `keep` (linear projection `π_keep`). -/
def projVec {n : Nat} (keep : List (Fin n)) (v : F2Vec n) : F2Vec n :=
  fun i => if i ∈ keep then v i else false

/-- Exact Rank-Nullity for coordinate projection `π_out` and kernel support `coords`:
`f2Dim (vecs.map (projVec out)) + f2SubDim vecs coords = f2Dim vecs`. -/
theorem f2_rank_nullity {n : Nat} (vecs : List (F2Vec n)) (coords : List (Fin n)) :
    let out := (List.finRange n).filter fun i => decide (i ∉ coords)
    f2Dim (vecs.map (projVec out)) + f2SubDim vecs coords = f2Dim vecs := by
  intro out
  have hfull : ∀ i : Fin n, i ∈ out ++ coords := fun i => by
    by_cases hc : i ∈ coords
    · exact List.mem_append_right _ hc
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
  let B := homRREF out coords vecs
  obtain ⟨hR, hrhs, hker, hout⟩ := homRREF_spec out coords hfull vecs
  let Bout := B.filter fun pr => decide (pr.1 ∈ out)
  let Bin := B.filter fun pr => decide (pr.1 ∉ out)
  have hsplit : Bout.length + Bin.length = B.length := by
    dsimp only [Bout, Bin]
    clear * -
    induction B with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hx : x.1 ∈ out
        · simp only [hx, decide_true, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hx, decide_false, not_false_eq_true, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  -- Projecting `Bout` onto `out` gives an RREF basis of `vecs.map (projVec out)`!
  let BoutProj : List (Fin n × LinLit n) := Bout.map fun pr => (pr.1, ⟨projVec out pr.2.vec, false⟩)
  have hBp_rref : IsRREF BoutProj := by
    have hfst : BoutProj.map Prod.fst = Bout.map Prod.fst := by
      dsimp only [BoutProj]; rw [List.map_map]; rfl
    refine ⟨hfst ▸ hR.1.sublist ((List.filter_sublist).map Prod.fst), ?_, ?_⟩
    · intro pr hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hqB, hqout⟩ := List.mem_filter.mp hq
      dsimp only [projVec]
      simp [of_decide_eq_true hqout, hR.2.1 q hqB]
    · intro pr₁ h1 pr₂ h2 hne
      obtain ⟨q₁, hq1, rfl⟩ := List.mem_map.mp h1
      obtain ⟨q₂, hq2, rfl⟩ := List.mem_map.mp h2
      obtain ⟨hq1B, hq1out⟩ := List.mem_filter.mp hq1
      obtain ⟨hq2B, _⟩ := List.mem_filter.mp hq2
      dsimp only [projVec]
      simp [of_decide_eq_true hq1out, hR.2.2 q₁ hq1B q₂ hq2B hne]
  -- Show `BoutProj` has the exact same homogeneous kernel as `vecs.map (projVec out)`!
  have hBp_ker : ∀ a : F2Vec n,
      (∀ pr ∈ BoutProj, pr.2.eval a = true) ↔
      (∀ v ∈ vecs.map (projVec out), f2Dot v a = false) := by
    intro a
    -- Notice `f2Dot (projVec out v) a = f2Dot v (projVec out a)`.
    have hdot_proj : ∀ v : F2Vec n, f2Dot (projVec out v) a = f2Dot v (projVec out a) := by
      intro v; dsimp only [f2Dot, projVec]
      have : ∀ l : List (Fin n),
          l.foldr (fun i acc => xor ((if i ∈ out then v i else false) && a i) acc) false =
          l.foldr (fun i acc => xor (v i && (if i ∈ out then a i else false)) acc) false := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.foldr_cons, ih]
            by_cases hx : x ∈ out <;> simp [hx]
      exact this (List.finRange n)
    constructor
    · intro hBp u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      rw [hdot_proj]
      -- Complete `projVec out a` on `coords` to a solution `a'` of `B` using `Bin`!
      have hBin_rref : IsRREF Bin :=
        ⟨hR.1.sublist ((List.filter_sublist).map Prod.fst),
         fun pr hpr => hR.2.1 pr (List.mem_filter.mp hpr).1,
         fun p1 h1 p2 h2 hne => hR.2.2 p1 (List.mem_filter.mp h1).1 p2 (List.mem_filter.mp h2).1 hne⟩
      let a' := rrefSolve Bin (projVec out a)
      -- Wait: `a'` agrees with `projVec out a` on all of `out`, because no pivot of `Bin` is in `out`!
      have ha'_out : ∀ q ∈ out, a' q = projVec out a q := fun q hq =>
        rrefSolve_nonpivot Bin (projVec out a) fun hm => by
          obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hm
          exact of_decide_eq_true (List.mem_filter.mp hpr).2 (hpr1 ▸ hq)
      -- Check: Wait! `Bout` may ALSO have nonzero entries on `coords`, so `a'` might NOT satisfy `Bout`!
      -- Correct construction: `rrefSolve B (projVec out a)`? NO: if `a` satisfies `BoutProj`,
      -- then `projVec out a` ALREADY satisfies `Bout` when `coords` are set to `0`!
      -- Wait: for `a₀ := projVec out a`, does `a₀` satisfy ALL of `Bin`? YES (`Bin` vanishes on `out`,
      -- and `a₀` vanishes on `coords`, so `f2Dot pr.2.vec a₀ = false` for ALL `pr ∈ Bin`!!)!
      have ha0_B : ∀ pr ∈ B, f2Dot pr.2.vec (projVec out a) = false := by
        intro pr hpr
        by_cases hpout : pr.1 ∈ out
        · have hmem : (pr.1, ⟨projVec out pr.2.vec, false⟩) ∈ BoutProj :=
            List.mem_map.mpr ⟨pr, List.mem_filter.mpr ⟨hpr, decide_eq_true hpout⟩, rfl⟩
          have h1 := eq_of_beq (hBp _ hmem)
          rwa [← hdot_proj]
        · -- `pr.1 ∉ out` -> `pr.2.vec` vanishes on `out`, while `projVec out a` vanishes outside `out`!
          have h0 := hout pr hpr hpout
          have : f2Dot pr.2.vec (projVec out a) = f2Dot (f2Zero n) (projVec out a) := by
            dsimp only [f2Dot, projVec, f2Zero]
            have : ∀ l : List (Fin n),
                l.foldr (fun i acc => xor (pr.2.vec i && (if i ∈ out then a i else false)) acc) false =
                l.foldr (fun i acc => xor (false && (if i ∈ out then a i else false)) acc) false := by
              intro l
              induction l with
              | nil => rfl
              | cons x xs ih =>
                  simp only [List.foldr_cons, ih]
                  by_cases hx : x ∈ out
                  · simp [hx, h0 x hx]
                  · simp [hx]
            exact this (List.finRange n)
          rw [this, f2Dot_zero_left]
      exact (hker (projVec out a)).mp ha0_B v hv
    · intro hvecs pr hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hqB, _⟩ := List.mem_filter.mp hq
      dsimp only [LinLit.eval]
      rw [hdot_proj]
      have ha0_vecs : ∀ v ∈ vecs, f2Dot v (projVec out a) = false := fun v hv => by
        rw [← hdot_proj]; exact hvecs _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      rw [(hker (projVec out a)).mpr ha0_vecs q hqB]; rfl
  obtain ⟨hRp, hrp, hkp, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i)
    (vecs.map (projVec out))
  have hdim_out : f2Dim (vecs.map (projVec out)) = Bout.length := by
    have heq := rref_length_eq_of_same_sols hRp hBp_rref fun a => by
      have hconv : (∀ pr ∈ homRREF [] (List.finRange n) (vecs.map (projVec out)), pr.2.eval a = true) ↔
          (∀ pr ∈ homRREF [] (List.finRange n) (vecs.map (projVec out)), f2Dot pr.2.vec a = false) := by
        constructor
        · intro h pr hpr; have := h pr hpr; dsimp only [LinLit.eval] at this
          rw [hrp pr hpr] at this; exact eq_of_beq this
        · intro h pr hpr; dsimp only [LinLit.eval]; rw [h pr hpr, hrp pr hpr]; rfl
      rw [hconv, hkp a, ← hBp_ker a]
    dsimp only [f2Dim]; rw [heq]; exact List.length_map _
  have hBlen : B.length = f2Dim vecs := f2Dim_eq_homRREF_length out coords hfull vecs
  dsimp only [f2SubDim]
  rw [hdim_out, ← hBlen]
  exact hsplit

/-- Monotonicity of `f2SubDim` when adding one vector: increases by at most `1`. -/
theorem f2SubDim_cons_le {n : Nat} (w : F2Vec n) (vecs : List (F2Vec n)) (coords : List (Fin n)) :
    f2SubDim (w :: vecs) coords ≤ f2SubDim vecs coords + 1 := by
  let out := (List.finRange n).filter fun i => decide (i ∉ coords)
  have hrn1 := f2_rank_nullity vecs coords
  have hrn2 := f2_rank_nullity (w :: vecs) coords
  have hdim_le := f2Dim_cons_le w vecs
  -- Also `f2Dim (vecs.map (projVec out)) ≤ f2Dim ((w :: vecs).map (projVec out))`!
  have hmono : ∀ (u : F2Vec n) (ls : List (F2Vec n)), f2Dim ls ≤ f2Dim (u :: ls) := by
    intro u ls
    obtain ⟨hR1, hr1, hk1, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) ls
    obtain ⟨hR2, hr2, hk2, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) (u :: ls)
    have hle1 : (homRREF [] (List.finRange n) ls).length ≤ n := by
      have := list_nodup_len_le_of_sub ((homRREF [] (List.finRange n) ls).map Prod.fst)
        (List.finRange n) hR1.1 (fun i _ => List.mem_finRange i)
      rwa [List.length_map, List.length_finRange] at this
    have hle2 : (homRREF [] (List.finRange n) (u :: ls)).length ≤ n := by
      have := list_nodup_len_le_of_sub ((homRREF [] (List.finRange n) (u :: ls)).map Prod.fst)
        (List.finRange n) hR2.1 (fun i _ => List.mem_finRange i)
      rwa [List.length_map, List.length_finRange] at this
    have hsub : ∀ a ∈ (allF2Vecs n).filter (fun a => (homRREF [] (List.finRange n) (u :: ls)).all
        fun pr => pr.2.eval a),
        a ∈ (allF2Vecs n).filter (fun a => (homRREF [] (List.finRange n) ls).all
          fun pr => pr.2.eval a) := by
      intro a ha
      have hsat2 := List.all_eq_true.mp (List.mem_filter.mp ha).2
      have hker2 : ∀ pr ∈ homRREF [] (List.finRange n) (u :: ls), f2Dot pr.2.vec a = false :=
        fun pr hpr => by
          have := hsat2 pr hpr; dsimp only [LinLit.eval] at this; rw [hr2 pr hpr] at this
          exact eq_of_beq this
      have hker1 : ∀ pr ∈ homRREF [] (List.finRange n) ls, f2Dot pr.2.vec a = false :=
        (hk1 a).mpr fun v hv => (hk2 a).mp hker2 v (List.mem_cons_of_mem u hv)
      exact List.mem_filter.mpr ⟨mem_allF2Vecs a, List.all_eq_true.mpr fun pr hpr => by
        dsimp only [LinLit.eval]; rw [hker1 pr hpr, hr1 pr hpr]; rfl⟩
    have hlen_le := list_nodup_len_le_of_sub _ _ ((allF2Vecs_nodup n).filter _) hsub
    rw [rref_sols_length hR2, rref_sols_length hR1] at hlen_le
    by_contra hgt
    dsimp only [f2Dim] at hgt
    have hlt : n - (homRREF [] (List.finRange n) ls).length <
        n - (homRREF [] (List.finRange n) (u :: ls)).length := by omega
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt
    omega
  have hm := hmono (projVec out w) (vecs.map (projVec out))
  dsimp only [] at hrn1 hrn2
  rw [List.map_cons] at hrn2
  dsimp only [out] at hm
  omega

/-- Subspace dimension `f2SubDim` of a projected space `vecs.map (projVec K)` on `S ⊆ K` equals
`f2SubDim vecs (S ∪ Kᶜ) - f2SubDim vecs Kᶜ` (exact Rank-Nullity for iterated restriction). -/
theorem f2SubDim_proj_eq {n : Nat} (vecs : List (F2Vec n)) (T K : List (Fin n))
    (_hdisj : ∀ i ∈ K, i ∉ T) :
    let outT := (List.finRange n).filter fun i => decide (i ∉ T)
    f2SubDim (vecs.map (projVec outT)) K + f2SubDim vecs T = f2SubDim vecs (T ++ K) := by
  intro outT
  let outTK := (List.finRange n).filter fun i => decide (i ∉ T ++ K)
  have hrn1 := f2_rank_nullity vecs T
  have hrn2 := f2_rank_nullity vecs (T ++ K)
  have hrn3 := f2_rank_nullity (vecs.map (projVec outT)) K
  -- Notice `projVec outK (projVec outT v) = projVec outTK v`!
  let outK := (List.finRange n).filter fun i => decide (i ∉ K)
  have hproj_comp : (vecs.map (projVec outT)).map (projVec outK) = vecs.map (projVec outTK) := by
    rw [List.map_map]
    congr 1; funext v; funext i
    dsimp only [Function.comp, projVec, outT, outK, outTK]
    by_cases hT : i ∈ T <;> by_cases hK : i ∈ K <;>
      simp [List.mem_filter, List.mem_finRange, List.mem_append, hT, hK]
  dsimp only [] at hrn1 hrn2 hrn3
  dsimp only [outK] at hproj_comp
  rw [hproj_comp] at hrn3
  dsimp only [outTK] at hrn2 hrn3
  dsimp only [outT] at hrn1 hrn3 ⊢
  omega

/-- Subspace dimension `f2SubDim` vanishes on the empty coordinate set `[]`. -/
theorem f2SubDim_nil {n : Nat} (vecs : List (F2Vec n)) : f2SubDim vecs [] = 0 := by
  dsimp only [f2SubDim]
  have hout : (List.finRange n).filter (fun i => decide (i ∉ ([] : List (Fin n)))) = List.finRange n :=
    List.filter_eq_self.mpr fun _ _ => decide_eq_true (by simp)
  rw [hout]
  have hfilt : (homRREF (List.finRange n) [] vecs).filter (fun pr => decide (pr.1 ∉ List.finRange n)) = [] := by
    clear * -
    induction homRREF (List.finRange n) [] vecs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.filter_cons]
        have hm : x.1 ∈ List.finRange n := List.mem_finRange x.1
        simp only [hm, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  rw [hfilt]; rfl

/-- When `vecs` is already supported on `coords`, `f2SubDim vecs coords = f2Dim vecs`. -/
theorem f2SubDim_eq_f2Dim_of_supp {n : Nat} (vecs : List (F2Vec n)) (coords : List (Fin n))
    (hsupp : ∀ v ∈ vecs, ∀ i : Fin n, i ∉ coords → v i = false) :
    f2SubDim vecs coords = f2Dim vecs := by
  have hrn := f2_rank_nullity vecs coords
  let out := (List.finRange n).filter fun i => decide (i ∉ coords)
  have h0 : f2Dim (vecs.map (projVec out)) = 0 := by
    have hker : ∀ a : F2Vec n,
        (∀ u ∈ vecs.map (projVec out), f2Dot u a = false) ↔
        (∀ u ∈ ([] : List (F2Vec n)), f2Dot u a = false) := by
      intro a; constructor
      · intro _ _ h; cases h
      · intro _ u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        have hv0 : projVec out v = f2Zero n := funext fun i => by
          dsimp only [projVec, out, f2Zero]
          by_cases h : i ∈ (List.finRange n).filter fun j => decide (j ∉ coords)
          · simp only [h, ↓reduceIte]
            exact hsupp v hv i (of_decide_eq_true (List.mem_filter.mp h).2)
          · simp only [h, ↓reduceIte]
        rw [hv0, f2Dot_zero_left]
    rw [f2Dim_eq_of_same_ker hker]; rfl
  dsimp only [out] at h0
  dsimp only [] at hrn
  omega

/-- Coordinate indices belonging to a block list `J` in a `3`-variables-per-block system `3 * N`. -/
def blockCoords (N : Nat) (J : List (Fin N)) : List (Fin (3 * N)) :=
  J.flatMap fun v =>
    (List.finRange 3).map fun j => ⟨3 * v.val + j.val, by omega⟩

private theorem mem_blockCoords_iff {N : Nat} {J : List (Fin N)} {i : Fin (3 * N)} :
    i ∈ blockCoords N J ↔ (⟨i.val / 3, by omega⟩ : Fin N) ∈ J := by
  dsimp only [blockCoords]
  constructor
  · intro hi
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hm
    have hv_eq : (⟨i.val / 3, by omega⟩ : Fin N) = v := by
      apply Fin.ext
      have hval : i.val = 3 * v.val + j.val := (congrArg Fin.val heq).symm
      have hj : j.val < 3 := j.isLt
      dsimp only; omega
    rwa [hv_eq]
  · intro hv
    refine List.mem_flatMap.mpr ⟨⟨i.val / 3, by omega⟩, hv,
      List.mem_map.mpr ⟨⟨i.val % 3, by omega⟩, List.mem_finRange _, ?_⟩⟩
    apply Fin.ext; dsimp only; omega

private theorem blockCoords_append (N : Nat) (J₁ J₂ : List (Fin N)) :
    blockCoords N (J₁ ++ J₂) = blockCoords N J₁ ++ blockCoords N J₂ :=
  List.flatMap_append

private theorem f2SubDim_congr_coords {n : Nat} (vecs : List (F2Vec n)) {c₁ c₂ : List (Fin n)}
    (h : ∀ i : Fin n, i ∈ c₁ ↔ i ∈ c₂) : f2SubDim vecs c₁ = f2SubDim vecs c₂ := by
  have hrn1 := f2_rank_nullity vecs c₁
  have hrn2 := f2_rank_nullity vecs c₂
  have hout : ((List.finRange n).filter fun i => decide (i ∉ c₁)) =
      ((List.finRange n).filter fun i => decide (i ∉ c₂)) := by
    congr 1; funext i
    by_cases h1 : i ∈ c₁
    · have h2 : i ∈ c₂ := (h i).mp h1; simp [h1, h2]
    · have h2 : i ∉ c₂ := fun hm => h1 ((h i).mpr hm); simp [h1, h2]
  rw [hout] at hrn1; omega

/-- Self-adjointness of coordinate projection under `f2Dot`. -/
theorem f2Dot_projVec {n : Nat} (keep : List (Fin n)) (u a : F2Vec n) :
    f2Dot (projVec keep u) a = f2Dot u (projVec keep a) := by
  dsimp only [f2Dot, projVec]
  have haux : ∀ l : List (Fin n),
      l.foldr (fun i acc => xor ((if i ∈ keep then u i else false) && a i) acc) false =
      l.foldr (fun i acc => xor (u i && (if i ∈ keep then a i else false)) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, ih]; by_cases hx : x ∈ keep <;> simp [hx]
  exact haux (List.finRange n)

/-- Coordinate projection cannot increase linear-span dimension. -/
theorem f2Dim_proj_le {n : Nat} (vecs : List (F2Vec n)) (P : List (Fin n)) :
    f2Dim (vecs.map (projVec P)) ≤ f2Dim vecs := by
  let compl := (List.finRange n).filter fun i => decide (i ∉ P)
  have hrn := f2_rank_nullity vecs compl
  have hproj_eq : vecs.map (projVec ((List.finRange n).filter fun i => decide (i ∉ compl))) =
      vecs.map (projVec P) := by
    congr 1; funext v; funext i; dsimp only [projVec, compl]
    by_cases h : i ∈ P <;> simp [h]
  dsimp only [] at hrn
  rw [hproj_eq] at hrn; omega

/-- Monotonicity of `f2SubDim` under subspace inclusion (`ker(v₂) ⊆ ker(v₁)`). -/
theorem f2SubDim_le_of_ker_imp {n : Nat} {v₁ v₂ : List (F2Vec n)} (S : List (Fin n))
    (hker : ∀ a : F2Vec n, (∀ v ∈ v₂, f2Dot v a = false) → ∀ v ∈ v₁, f2Dot v a = false) :
    f2SubDim v₁ S ≤ f2SubDim v₂ S := by
  let outS := (List.finRange n).filter fun i => decide (i ∉ S)
  have hfullS : ∀ i : Fin n, i ∈ outS ++ S := fun i => by
    by_cases hc : i ∈ S
    · exact List.mem_append_right _ hc
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
  let B1 := homRREF outS S v₁
  let B2 := homRREF outS S v₂
  obtain ⟨hR1, hr1, hk1, ho1⟩ := homRREF_spec outS S hfullS v₁
  obtain ⟨hR2, hr2, hk2, _⟩ := homRREF_spec outS S hfullS v₂
  let B1in := B1.filter fun pr => decide (pr.1 ∉ outS)
  let B2in := B2.filter fun pr => decide (pr.1 ∉ outS)
  have hR1in : IsRREF B1in :=
    ⟨hR1.1.sublist ((List.filter_sublist).map Prod.fst),
     fun pr hpr => hR1.2.1 pr (List.mem_filter.mp hpr).1,
     fun p1 h1 p2 h2 hne =>
       hR1.2.2 p1 (List.mem_filter.mp h1).1 p2 (List.mem_filter.mp h2).1 hne⟩
  have hR2in : IsRREF B2in :=
    ⟨hR2.1.sublist ((List.filter_sublist).map Prod.fst),
     fun pr hpr => hR2.2.1 pr (List.mem_filter.mp hpr).1,
     fun p1 h1 p2 h2 hne =>
       hR2.2.2 p1 (List.mem_filter.mp h1).1 p2 (List.mem_filter.mp h2).1 hne⟩
  have hsol_sub : ∀ a ∈ (allF2Vecs n).filter (fun a => B2in.all fun pr => pr.2.eval a),
      a ∈ (allF2Vecs n).filter (fun a => B1in.all fun pr => pr.2.eval a) := by
    intro a ha
    have hsat2in := List.all_eq_true.mp (List.mem_filter.mp ha).2
    let a' := rrefSolve B2 a
    have ha'_B2 : ∀ pr ∈ B2, f2Dot pr.2.vec a' = false := fun pr hpr => by
      have := rrefSolve_sat hR2 a pr hpr
      dsimp only [LinLit.eval] at this; rw [hr2 pr hpr] at this; exact eq_of_beq this
    have ha'_S : ∀ i ∈ S, a' i = a i := by
      intro i hi
      have hni : i ∉ outS := fun hm => of_decide_eq_true (List.mem_filter.mp hm).2 hi
      dsimp only [a', rrefSolve]
      cases hf : B2.find? (fun pr => pr.1 == i) with
      | none => rfl
      | some pe =>
          rcases pe with ⟨p, e⟩
          dsimp only
          have hpm := List.mem_of_find?_eq_some hf
          have hpi : p = i := by
            have h := List.find?_some hf; exact eq_of_beq h
          subst hpi
          have hmem_in : (p, e) ∈ B2in := List.mem_filter.mpr ⟨hpm, decide_eq_true hni⟩
          have hev := eq_of_beq (hsat2in (p, e) hmem_in)
          dsimp only at hev
          rw [f2Dot_split_coord e.vec a p, hR2.2.1 (p, e) hpm, Bool.true_and] at hev
          rw [← hev, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have ha'_B1 : ∀ pr ∈ B1, f2Dot pr.2.vec a' = false :=
      (hk1 a').mpr (hker a' ((hk2 a').mp ha'_B2))
    refine List.mem_filter.mpr ⟨mem_allF2Vecs a, List.all_eq_true.mpr fun pr hpr => ?_⟩
    obtain ⟨hpr1, hprNot⟩ := List.mem_filter.mp hpr
    dsimp only [LinLit.eval]
    have hdot_eq : f2Dot pr.2.vec a = f2Dot pr.2.vec a' := by
      refine f2Dot_congr_on_supp fun i hi => ?_
      by_cases hiS : i ∈ S
      · exact (ha'_S i hiS).symm
      · have hiout : i ∈ outS := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hiS⟩
        have h0 := ho1 pr hpr1 (of_decide_eq_true hprNot) i hiout
        rw [h0] at hi; cases hi
    rw [hdot_eq, ha'_B1 pr hpr1, hr1 pr hpr1]; rfl
  have hlen_le := list_nodup_len_le_of_sub _ _ ((allF2Vecs_nodup n).filter _) hsol_sub
  rw [rref_sols_length hR2in, rref_sols_length hR1in] at hlen_le
  have hle1 : B1in.length ≤ n := by
    have := list_nodup_len_le_of_sub (B1in.map Prod.fst) (List.finRange n) hR1in.1
      (fun i _ => List.mem_finRange i)
    rwa [List.length_map, List.length_finRange] at this
  have hle2 : B2in.length ≤ n := by
    have := list_nodup_len_le_of_sub (B2in.map Prod.fst) (List.finRange n) hR2in.1
      (fun i _ => List.mem_finRange i)
    rwa [List.length_map, List.length_finRange] at this
  by_contra hgt
  change ¬ (B1in.length ≤ B2in.length) at hgt
  have hlt : n - B1in.length < n - B2in.length := by omega
  have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt
  omega

/-- Block-sparsity predicate: for every sublist `J ⊆ U`, `f2SubDim vecs (blockCoords N J) ≤ J.length`. -/
def BlockSparse (N : Nat) (U : List (Fin N)) (vecs : List (F2Vec (3 * N))) : Prop :=
  ∀ J : List (Fin N), J.Nodup → (∀ v ∈ J, v ∈ U) → f2SubDim vecs (blockCoords N J) ≤ J.length

/-- **Rado's 1-Pivot-Per-Block Theorem over `𝔽₂`:**
If `vecs : List (F2Vec (3 * N))` is supported on the blocks `U` (`U.Nodup`) and satisfies
`BlockSparse N U vecs`, then there exists a list of pivot coordinates `pivs : List (Fin (3 * N))`
containing **at most 1 coordinate per block in `U`** (`(pivs.map (·.val / 3)).Nodup`) such that
the projection of `span(vecs)` onto `pivs` has full rank `f2Dim vecs`
(i.e., `f2Dim (vecs.map (projVec pivs)) = f2Dim vecs`). -/
theorem rado_one_pivot_per_block (N : Nat) :
    ∀ (k : Nat) (U : List (Fin N)) (vecs : List (F2Vec (3 * N))),
      U.length ≤ k → U.Nodup →
      (∀ v ∈ vecs, ∀ i : Fin (3 * N), i ∉ blockCoords N U → v i = false) →
      BlockSparse N U vecs →
      ∃ pivs : List (Fin (3 * N)),
        pivs.Nodup ∧
        pivs.length = f2Dim vecs ∧
        (∀ i ∈ pivs, i ∈ blockCoords N U) ∧
        (pivs.map fun i => i.val / 3).Nodup ∧
        f2Dim (vecs.map (projVec pivs)) = f2Dim vecs := by
  intro k
  induction k with
  | zero =>
      intro U vecs hlen _ hsupp _
      have hUnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hUnil
      have hd0 : f2Dim vecs = 0 := by
        rw [← f2SubDim_eq_f2Dim_of_supp vecs (blockCoords N []) hsupp]
        exact f2SubDim_nil vecs
      refine ⟨[], List.nodup_nil, by simp [hd0], (fun _ h => by cases h), List.nodup_nil, ?_⟩
      rw [hd0]
      have hker : ∀ a : F2Vec (3 * N),
          (∀ u ∈ vecs.map (projVec []), f2Dot u a = false) ↔
          (∀ u ∈ ([] : List (F2Vec (3 * N))), f2Dot u a = false) := fun a =>
        ⟨(fun _ _ h => by cases h), (fun _ u hu => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
          have : projVec ([] : List (Fin (3 * N))) v = f2Zero (3 * N) := funext fun _ => rfl
          rw [this, f2Dot_zero_left])⟩
      exact f2Dim_eq_of_same_ker hker
  | succ k ih =>
      intro U vecs hlen hUnd hsupp hsp
      by_cases hd0 : f2Dim vecs = 0
      · refine ⟨[], List.nodup_nil, by simp [hd0], (fun _ h => by cases h), List.nodup_nil, ?_⟩
        rw [hd0]
        have hker : ∀ a : F2Vec (3 * N),
            (∀ u ∈ vecs.map (projVec []), f2Dot u a = false) ↔
            (∀ u ∈ ([] : List (F2Vec (3 * N))), f2Dot u a = false) := fun a =>
          ⟨(fun _ _ h => by cases h), (fun _ u hu => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
            have : projVec ([] : List (Fin (3 * N))) v = f2Zero (3 * N) := funext fun _ => rfl
            rw [this, f2Dot_zero_left])⟩
        exact f2Dim_eq_of_same_ker hker
      · -- Case 1: Check whether there is a proper nonempty tight subset `T ⊊ U`.
        by_cases htight : ∃ T : List (Fin N),
            T ≠ [] ∧ T.Nodup ∧ T.length < U.length ∧ (∀ v ∈ T, v ∈ U) ∧
            f2SubDim vecs (blockCoords N T) = T.length
        · obtain ⟨T, hTne, hTnd, hTlt, hTsub, hTeq⟩ := htight
          let U2 := U.filter fun v => decide (v ∉ T)
          have hU2nd : U2.Nodup := hUnd.filter _
          have hU2_disj : ∀ v ∈ U2, v ∉ T := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
          have hTU2_len : T.length + U2.length = U.length := by
            have hcomp : (U.filter fun v => decide (v ∈ T)).length = T.length := by
              have hperm : (U.filter fun v => decide (v ∈ T)).Perm T := by
                refine (List.perm_ext_iff_of_nodup (hUnd.filter _) hTnd).mpr fun v => ?_
                rw [List.mem_filter, decide_eq_true_eq]
                exact ⟨fun h => h.2, fun h => ⟨hTsub v h, h⟩⟩
              exact hperm.length_eq
            have hsplit : ∀ l : List (Fin N),
                (l.filter fun v => decide (v ∈ T)).length +
                (l.filter fun v => decide (v ∉ T)).length = l.length := by
              intro l
              induction l with
              | nil => rfl
              | cons x xs ihx =>
                  simp only [List.filter_cons, List.length_cons]
                  by_cases hx : x ∈ T
                  · simp only [hx, decide_true, not_true_eq_false, decide_false,
                      Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                  · simp only [hx, decide_false, not_false_eq_true, decide_true,
                      Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            have := hsplit U; dsimp only [U2]; omega
          have hU2lt : U2.length ≤ k := by have := List.length_pos_of_ne_nil hTne; omega
          -- Subspace `vecs1`: basis of `span(vecs) |_T`!
          let outT := (List.finRange (3 * N)).filter fun i => decide (i ∉ blockCoords N T)
          have hfullT : ∀ i : Fin (3 * N), i ∈ outT ++ blockCoords N T := fun i => by
            by_cases hc : i ∈ blockCoords N T
            · exact List.mem_append_right _ hc
            · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
          let BT := homRREF outT (blockCoords N T) vecs
          obtain ⟨hBT_rref, hBT_rhs, hBT_ker, hBT_out⟩ := homRREF_spec outT (blockCoords N T) hfullT vecs
          let BTin := BT.filter fun pr => decide (pr.1 ∉ outT)
          let vecs1 := BTin.map fun pr => pr.2.vec
          have hvecs1_supp : ∀ v ∈ vecs1, ∀ i : Fin (3 * N), i ∉ blockCoords N T → v i = false := by
            intro v hv i hi
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
            obtain ⟨hprB, hprNot⟩ := List.mem_filter.mp hpr
            exact hBT_out pr hprB (of_decide_eq_true hprNot) i
              (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)
          have hvecs1_dim : f2Dim vecs1 = T.length := by
            have hBin_rref : IsRREF BTin :=
              ⟨hBT_rref.1.sublist ((List.filter_sublist).map Prod.fst),
               fun pr hpr => hBT_rref.2.1 pr (List.mem_filter.mp hpr).1,
               fun p1 h1 p2 h2 hne =>
                 hBT_rref.2.2 p1 (List.mem_filter.mp h1).1 p2 (List.mem_filter.mp h2).1 hne⟩
            obtain ⟨hR1, hr1, hk1, _⟩ := homRREF_spec [] (List.finRange (3 * N))
              (fun i => List.mem_finRange i) vecs1
            have hlen_eq : f2Dim vecs1 = BTin.length := by
              refine rref_length_eq_of_same_sols hR1 hBin_rref fun a => ?_
              have hc1 : (∀ pr ∈ homRREF [] (List.finRange (3 * N)) vecs1, pr.2.eval a = true) ↔
                  (∀ pr ∈ homRREF [] (List.finRange (3 * N)) vecs1, f2Dot pr.2.vec a = false) :=
                ⟨fun h pr hpr => by
                    have := h pr hpr; dsimp only [LinLit.eval] at this
                    rw [hr1 pr hpr] at this; exact eq_of_beq this,
                 fun h pr hpr => by dsimp only [LinLit.eval]; rw [h pr hpr, hr1 pr hpr]; rfl⟩
              rw [hc1, hk1 a]
              constructor
              · intro h pr hpr
                dsimp only [LinLit.eval]
                rw [h pr.2.vec (List.mem_map.mpr ⟨pr, hpr, rfl⟩), hBT_rhs pr (List.mem_filter.mp hpr).1]; rfl
              · intro h v hv
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
                have := h pr hpr; dsimp only [LinLit.eval] at this
                rw [hBT_rhs pr (List.mem_filter.mp hpr).1] at this; exact eq_of_beq this
            rw [hlen_eq]; exact hTeq
          have hvecs1_sp : BlockSparse N T vecs1 := fun J hJnd hJsub =>
            Nat.le_trans
              (f2SubDim_le_of_ker_imp (blockCoords N J) fun a ha v hv => by
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
                exact (hBT_ker a).mpr ha pr (List.mem_filter.mp hpr).1)
              (hsp J hJnd fun v hv => hTsub v (hJsub v hv))
          -- Subspace `vecs2`: projection of `vecs` onto `outT` (`U2`)!
          let vecs2 := vecs.map (projVec outT)
          have hvecs2_supp : ∀ v ∈ vecs2, ∀ i : Fin (3 * N), i ∉ blockCoords N U2 → v i = false := by
            intro v hv i hi
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            dsimp only [projVec]
            by_cases hiout : i ∈ outT
            · simp only [hiout, ↓reduceIte]
              have hi_notT : (⟨i.val / 3, by omega⟩ : Fin N) ∉ T := fun hm =>
                of_decide_eq_true (List.mem_filter.mp hiout).2 (mem_blockCoords_iff.mpr hm)
              have hi_notU : i ∉ blockCoords N U := fun hm => by
                have hU := mem_blockCoords_iff.mp hm
                have hU2 : (⟨i.val / 3, by omega⟩ : Fin N) ∈ U2 :=
                  List.mem_filter.mpr ⟨hU, decide_eq_true hi_notT⟩
                exact hi (mem_blockCoords_iff.mpr hU2)
              exact hsupp u hu i hi_notU
            · simp [hiout]
          have hvecs2_sp : BlockSparse N U2 vecs2 := by
            intro K hKnd hKsub
            have hdisj_c : ∀ i ∈ blockCoords N K, i ∉ blockCoords N T := fun i hi hm =>
              hU2_disj _ (hKsub _ (mem_blockCoords_iff.mp hi)) (mem_blockCoords_iff.mp hm)
            have hpr := f2SubDim_proj_eq vecs (blockCoords N T) (blockCoords N K) hdisj_c
            rw [← blockCoords_append] at hpr
            have hTK_nd : (T ++ K).Nodup := List.nodup_append.mpr
              ⟨hTnd, hKnd, fun a ha b hb hab => by subst hab; exact hU2_disj a (hKsub a hb) ha⟩
            have hTK_sub : ∀ v ∈ T ++ K, v ∈ U := fun v hv => by
              rcases List.mem_append.mp hv with h1 | h2
              · exact hTsub v h1
              · exact (List.mem_filter.mp (hKsub v h2)).1
            have hspTK := hsp (T ++ K) hTK_nd hTK_sub
            rw [List.length_append] at hspTK
            dsimp only [vecs2, outT] at hpr ⊢
            omega
          have hrn_T := f2_rank_nullity vecs (blockCoords N T)
          have hvecs2_dim : f2Dim vecs2 + T.length = f2Dim vecs := by
            dsimp only [vecs2, outT]; rw [← hTeq]; exact hrn_T
          obtain ⟨p1, hp1_nd, hp1_len, hp1_sub, hp1_blk, hp1_rk⟩ :=
            ih T vecs1 (by omega) hTnd hvecs1_supp hvecs1_sp
          obtain ⟨p2, hp2_nd, hp2_len, hp2_sub, hp2_blk, hp2_rk⟩ :=
            ih U2 vecs2 hU2lt hU2nd hvecs2_supp hvecs2_sp
          have hp_disj_blk : ∀ a ∈ p1.map (·.val / 3), ∀ b ∈ p2.map (·.val / 3), a ≠ b := by
            intro a ha b hb hab
            subst hab
            obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp ha
            obtain ⟨i2, hi2, hEq⟩ := List.mem_map.mp hb
            have h1T : (⟨i1.val / 3, by omega⟩ : Fin N) ∈ T := mem_blockCoords_iff.mp (hp1_sub i1 hi1)
            have h2U2 : (⟨i2.val / 3, by omega⟩ : Fin N) ∈ U2 := mem_blockCoords_iff.mp (hp2_sub i2 hi2)
            have hfin : (⟨i2.val / 3, by omega⟩ : Fin N) = ⟨i1.val / 3, by omega⟩ := Fin.ext hEq
            exact hU2_disj _ h2U2 (hfin ▸ h1T)
          have hp_disj : ∀ a ∈ p1, ∀ b ∈ p2, a ≠ b := fun a ha b hb hab => by
            subst hab
            exact hp_disj_blk (a.val / 3) (List.mem_map.mpr ⟨a, ha, rfl⟩)
              (a.val / 3) (List.mem_map.mpr ⟨a, hb, rfl⟩) rfl
          refine ⟨p1 ++ p2, List.nodup_append.mpr ⟨hp1_nd, hp2_nd, hp_disj⟩,
            by rw [List.length_append, hp1_len, hp2_len, hvecs1_dim]; omega,
            fun i hi => by
              rcases List.mem_append.mp hi with h1 | h2
              · exact mem_blockCoords_iff.mpr (hTsub _ (mem_blockCoords_iff.mp (hp1_sub i h1)))
              · exact mem_blockCoords_iff.mpr
                  ((List.mem_filter.mp (mem_blockCoords_iff.mp (hp2_sub i h2))).1),
            by rw [List.map_append]; exact List.nodup_append.mpr ⟨hp1_blk, hp2_blk, hp_disj_blk⟩,
            ?_⟩
          have hle_top : f2Dim (vecs.map (projVec (p1 ++ p2))) ≤ f2Dim vecs :=
            f2Dim_proj_le vecs (p1 ++ p2)
          have hge_top : f2Dim vecs ≤ f2Dim (vecs.map (projVec (p1 ++ p2))) := by
            let V := vecs.map (projVec (p1 ++ p2))
            let outp1 := (List.finRange (3 * N)).filter fun i => decide (i ∉ p1)
            have hrnV := f2_rank_nullity V p1
            have hVout : V.map (projVec outp1) = vecs2.map (projVec p2) := by
              dsimp only [V, vecs2]
              rw [List.map_map, List.map_map]
              congr 1; funext v; funext i
              dsimp only [Function.comp, projVec, outp1, outT]
              by_cases h2 : i ∈ p2
              · have h1 : i ∉ p1 := fun hm => hp_disj i hm i h2 rfl
                have hnt : i ∉ blockCoords N T := fun hm =>
                  hU2_disj _ (mem_blockCoords_iff.mp (hp2_sub i h2)) (mem_blockCoords_iff.mp hm)
                simp [h1, h2, hnt]
              · by_cases h1 : i ∈ p1 <;> simp [h1, h2]
            have hVin : f2Dim (vecs1.map (projVec p1)) ≤ f2SubDim V p1 := by
              have hsupp_p1 : ∀ u ∈ vecs1.map (projVec p1), ∀ i : Fin (3 * N), i ∉ p1 → u i = false := by
                intro u hu i hi
                obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
                dsimp only [projVec]; simp [hi]
              rw [← f2SubDim_eq_f2Dim_of_supp _ p1 hsupp_p1]
              refine f2SubDim_le_of_ker_imp p1 fun a ha u hu => ?_
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
              have hv_eq : projVec p1 v = projVec (p1 ++ p2) v := funext fun i => by
                dsimp only [projVec]
                by_cases h1 : i ∈ p1
                · simp [h1]
                · by_cases h2 : i ∈ p2
                  · have hnt : i ∉ blockCoords N T := fun hm =>
                      hU2_disj _ (mem_blockCoords_iff.mp (hp2_sub i h2)) (mem_blockCoords_iff.mp hm)
                    simp [h1, h2, hvecs1_supp v hv i hnt]
                  · simp [h1, h2]
              rw [hv_eq, f2Dot_projVec]
              have ha_vecs : ∀ w ∈ vecs, f2Dot w (projVec (p1 ++ p2) a) = false := fun w hw => by
                rw [← f2Dot_projVec]; exact ha _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
              exact (hBT_ker (projVec (p1 ++ p2) a)).mpr ha_vecs pr (List.mem_filter.mp hpr).1
            dsimp only [outp1, V] at hrnV hVout hVin
            rw [hVout, hp2_rk] at hrnV
            rw [hp1_rk, hvecs1_dim] at hVin
            omega
          omega
        · -- Case 2: No proper nonempty subset `T ⊊ U` is tight!
          let B0 := homRREF [] (List.finRange (3 * N)) vecs
          obtain ⟨hB0_rref, hB0_rhs, hB0_ker, _⟩ :=
            homRREF_spec [] (List.finRange (3 * N)) (fun i => List.mem_finRange i) vecs
          have hB0_pos : 0 < B0.length := Nat.pos_of_ne_zero hd0
          obtain ⟨⟨q, eq0⟩, hq_mem⟩ := List.exists_mem_of_length_pos hB0_pos
          have hq_inU : q ∈ blockCoords N U := by
            by_contra hnot
            have hker_q : ∀ v ∈ vecs, f2Dot v (f2Unit (3 * N) q) = false := fun v hv => by
              rw [f2Dot_unit_right]; exact hsupp v hv q hnot
            have h0 := (hB0_ker (f2Unit (3 * N) q)).mpr hker_q (q, eq0) hq_mem
            rw [f2Dot_unit_right, hB0_rref.2.1 (q, eq0) hq_mem] at h0; cases h0
          let v₀ : Fin N := ⟨q.val / 3, by omega⟩
          have hv₀U : v₀ ∈ U := mem_blockCoords_iff.mp hq_inU
          by_cases hU1 : U.length = 1
          · have hd1 : f2Dim vecs = 1 := by
              have hle := hsp U hUnd (fun _ h => h)
              rw [f2SubDim_eq_f2Dim_of_supp vecs (blockCoords N U) hsupp] at hle
              omega
            refine ⟨[q], List.nodup_singleton q, by simp [hd1],
              fun i hi => by rcases List.mem_singleton.mp hi with rfl; exact hq_inU,
              List.nodup_singleton _, ?_⟩
            have hle1 : f2Dim (vecs.map (projVec [q])) ≤ 1 := by
              have h := list_nodup_len_le_of_sub ((homRREF [] (List.finRange (3 * N))
                (vecs.map (projVec [q]))).map Prod.fst) [q]
                (homRREF_spec [] (List.finRange (3 * N)) (fun i => List.mem_finRange i) _).1.1
                fun i hi => by
                  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hi
                  by_contra hne
                  have hnq : pr.1 ≠ q := fun h => hne (h ▸ List.mem_cons_self)
                  obtain ⟨hRp, _, hkp, _⟩ := homRREF_spec [] (List.finRange (3 * N))
                    (fun j => List.mem_finRange j) (vecs.map (projVec [q]))
                  have hker_i : ∀ u ∈ vecs.map (projVec [q]), f2Dot u (f2Unit (3 * N) pr.1) = false := by
                    intro u hu
                    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
                    rw [f2Dot_unit_right]; dsimp only [projVec]; simp [hnq]
                  have h0 := (hkp (f2Unit (3 * N) pr.1)).mpr hker_i pr hpr
                  rw [f2Dot_unit_right, hRp.2.1 pr hpr] at h0; cases h0
              rwa [List.length_map] at h
            have hne0 : f2Dim (vecs.map (projVec [q])) ≠ 0 := by
              intro h0
              obtain ⟨_, _, hkp, _⟩ := homRREF_spec [] (List.finRange (3 * N))
                (fun j => List.mem_finRange j) (vecs.map (projVec [q]))
              have hnil : homRREF [] (List.finRange (3 * N)) (vecs.map (projVec [q])) = [] :=
                List.eq_nil_of_length_eq_zero h0
              have hker_q : ∀ v ∈ vecs, f2Dot v (f2Unit (3 * N) q) = false := fun v hv => by
                have h1 := (hkp (f2Unit (3 * N) q)).mp (fun _ h => by rw [hnil] at h; cases h)
                  _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
                rw [f2Dot_unit_right] at h1 ⊢
                simpa [projVec] using h1
              have hf0 := (hB0_ker (f2Unit (3 * N) q)).mpr hker_q (q, eq0) hq_mem
              rw [f2Dot_unit_right, hB0_rref.2.1 (q, eq0) hq_mem] at hf0; cases hf0
            omega
          · have hU2 : 2 ≤ U.length := by
              have : 1 ≤ U.length := List.length_pos_of_mem hv₀U; omega
            have hv0_zero : f2SubDim vecs (blockCoords N [v₀]) = 0 := by
              have hle := hsp [v₀] (List.nodup_singleton v₀)
                (fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact hv₀U)
              by_contra hne
              have heq1 : f2SubDim vecs (blockCoords N [v₀]) = 1 := by simp at hle; omega
              exact htight ⟨[v₀], by simp, List.nodup_singleton v₀, by simp; omega,
                fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact hv₀U, heq1⟩
            let U' := U.filter fun v => decide (v ≠ v₀)
            have hU'nd : U'.Nodup := hUnd.filter _
            have hU'len : U'.length + 1 = U.length := by
              have hperm : (v₀ :: U').Perm U := by
                refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr
                  ⟨fun hm => by dsimp only [U'] at hm; exact of_decide_eq_true (List.mem_filter.mp hm).2 rfl,
                   hU'nd⟩) hUnd).mpr fun v => ?_
                by_cases hv : v = v₀
                · subst hv; simp [hv₀U]
                · simp [U', hv]
              have := hperm.length_eq; simp at this; omega
            let restQ := (List.finRange (3 * N)).filter fun i => decide (i ≠ q)
            have hfullQ : ∀ i : Fin (3 * N), i ∈ [q] ++ restQ := fun i => by
              by_cases h : i = q
              · subst h; exact List.mem_append_left _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩)
            let Bq := homRREF [q] restQ vecs
            obtain ⟨hBq_rref, hBq_rhs, hBq_ker, hBq_out⟩ := homRREF_spec [q] restQ hfullQ vecs
            let BqRest := Bq.filter fun pr => decide (pr.1 ≠ q)
            have hq_piv : ∃ pr ∈ Bq, pr.1 = q := by
              by_contra hno
              have hall_f : ∀ pr ∈ Bq, pr.2.vec q = false := fun pr hpr =>
                hBq_out pr hpr (fun hm => hno ⟨pr, hpr, List.mem_singleton.mp hm⟩) q List.mem_cons_self
              have hker_q : ∀ pr ∈ Bq, f2Dot pr.2.vec (f2Unit (3 * N) q) = false := fun pr hpr => by
                rw [f2Dot_unit_right, hall_f pr hpr]
              have h0 := (hB0_ker (f2Unit (3 * N) q)).mpr ((hBq_ker _).mp hker_q) (q, eq0) hq_mem
              rw [f2Dot_unit_right, hB0_rref.2.1 (q, eq0) hq_mem] at h0; cases h0
            have hBqRest_len : BqRest.length + 1 = f2Dim vecs := by
              have hBq_len : Bq.length = f2Dim vecs := f2Dim_eq_homRREF_length [q] restQ hfullQ vecs
              obtain ⟨prq, hprq, hprq1⟩ := hq_piv
              have huniq : ∀ a ∈ Bq, ∀ b ∈ Bq, a.1 = b.1 → a = b := by
                have haux : ∀ L : List (Fin (3 * N) × LinLit (3 * N)), (L.map Prod.fst).Nodup →
                    ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := by
                  intro L hL
                  induction L with
                  | nil => intro _ h'; cases h'
                  | cons x xs ihx =>
                      obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hL
                      intro a ha b hb hab
                      rcases List.mem_cons.mp ha with rfl | ha' <;>
                        rcases List.mem_cons.mp hb with rfl | hb'
                      · rfl
                      · exact False.elim (hx_not (List.mem_map.mpr ⟨b, hb', hab.symm⟩))
                      · exact False.elim (hx_not (List.mem_map.mpr ⟨a, ha', hab⟩))
                      · exact ihx hxs a ha' b hb' hab
                exact haux Bq hBq_rref.1
              have hperm : (prq :: BqRest).Perm Bq := by
                have hnot_mem : prq ∉ BqRest := fun hm =>
                  of_decide_eq_true (List.mem_filter.mp hm).2 hprq1
                refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr
                  ⟨hnot_mem, (hBq_rref.1.of_map Prod.fst).filter _⟩)
                  (hBq_rref.1.of_map Prod.fst)).mpr fun pr => ?_
                by_cases heq : pr = prq
                · subst heq
                  exact ⟨fun _ => hprq, fun _ => List.mem_cons_self⟩
                · by_cases hprB : pr ∈ Bq
                  · have hne1 : pr.1 ≠ q := fun h => heq (huniq pr hprB prq hprq (h.trans hprq1.symm))
                    exact ⟨fun _ => hprB, fun _ =>
                      List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hprB, decide_eq_true hne1⟩)⟩
                  · exact ⟨fun h => by
                      rcases List.mem_cons.mp h with rfl | h'
                      · exact False.elim (heq rfl)
                      · exact False.elim (hprB (List.mem_filter.mp h').1),
                      fun h => False.elim (hprB h)⟩
              have := hperm.length_eq; simp at this; omega
            let vecs0 := BqRest.map fun pr => pr.2.vec
            let outV0 := (List.finRange (3 * N)).filter fun i => decide (i ∉ blockCoords N [v₀])
            let vecs' := vecs0.map (projVec outV0)
            have hvecs0_dim : f2Dim vecs0 = BqRest.length := by
              have hR0 : IsRREF BqRest :=
                ⟨hBq_rref.1.sublist ((List.filter_sublist).map Prod.fst),
                 fun pr hpr => hBq_rref.2.1 pr (List.mem_filter.mp hpr).1,
                 fun p1 h1 p2 h2 hne =>
                   hBq_rref.2.2 p1 (List.mem_filter.mp h1).1 p2 (List.mem_filter.mp h2).1 hne⟩
              obtain ⟨hR1, hr1, hk1, _⟩ := homRREF_spec [] (List.finRange (3 * N))
                (fun i => List.mem_finRange i) vecs0
              refine rref_length_eq_of_same_sols hR1 hR0 fun a => ?_
              have hc1 : (∀ pr ∈ homRREF [] (List.finRange (3 * N)) vecs0, pr.2.eval a = true) ↔
                  (∀ pr ∈ homRREF [] (List.finRange (3 * N)) vecs0, f2Dot pr.2.vec a = false) :=
                ⟨fun h pr hpr => by
                    have := h pr hpr; dsimp only [LinLit.eval] at this
                    rw [hr1 pr hpr] at this; exact eq_of_beq this,
                 fun h pr hpr => by dsimp only [LinLit.eval]; rw [h pr hpr, hr1 pr hpr]; rfl⟩
              rw [hc1, hk1 a]
              constructor
              · intro h pr hpr
                dsimp only [LinLit.eval]
                rw [h pr.2.vec (List.mem_map.mpr ⟨pr, hpr, rfl⟩), hBq_rhs pr (List.mem_filter.mp hpr).1]; rfl
              · intro h v hv
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
                have := h pr hpr; dsimp only [LinLit.eval] at this
                rw [hBq_rhs pr (List.mem_filter.mp hpr).1] at this; exact eq_of_beq this
            have hsub0_le : ∀ (S : List (Fin (3 * N))), f2SubDim vecs0 S ≤ f2SubDim vecs S := fun S =>
              f2SubDim_le_of_ker_imp S fun a ha v hv => by
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv
                exact (hBq_ker a).mpr ha pr (List.mem_filter.mp hpr).1
            have hvecs'_dim : f2Dim vecs' + 1 = f2Dim vecs := by
              have hrn0 := f2_rank_nullity vecs0 (blockCoords N [v₀])
              have h0le := hsub0_le (blockCoords N [v₀])
              dsimp only [vecs', outV0] at hrn0 ⊢
              omega
            have hvecs'_supp : ∀ v ∈ vecs', ∀ i : Fin (3 * N), i ∉ blockCoords N U' → v i = false := by
              intro v hv i hi
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              dsimp only [projVec]
              by_cases hiout : i ∈ outV0
              · simp only [hiout, ↓reduceIte]
                have hnev0 : (⟨i.val / 3, by omega⟩ : Fin N) ≠ v₀ := fun h =>
                  of_decide_eq_true (List.mem_filter.mp hiout).2
                    (mem_blockCoords_iff.mpr (h ▸ List.mem_cons_self))
                have hi_notU : i ∉ blockCoords N U := fun hm =>
                  hi (mem_blockCoords_iff.mpr
                    (List.mem_filter.mpr ⟨mem_blockCoords_iff.mp hm, decide_eq_true hnev0⟩))
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hu
                have hker_i : ∀ w ∈ vecs, f2Dot w (f2Unit (3 * N) i) = false := fun w hw => by
                  rw [f2Dot_unit_right]; exact hsupp w hw i hi_notU
                have h0 := (hBq_ker (f2Unit (3 * N) i)).mpr hker_i pr (List.mem_filter.mp hpr).1
                rwa [f2Dot_unit_right] at h0
              · simp [hiout]
            have hvecs'_sp : BlockSparse N U' vecs' := by
              intro K hKnd hKsub
              have hK_notv0 : v₀ ∉ K := fun hm =>
                of_decide_eq_true (List.mem_filter.mp (hKsub v₀ hm)).2 rfl
              have hdisj_c : ∀ i ∈ blockCoords N K, i ∉ blockCoords N [v₀] := fun i hi hm => by
                have hvK : (⟨i.val / 3, by omega⟩ : Fin N) ∈ K := mem_blockCoords_iff.mp hi
                have hv0 : (⟨i.val / 3, by omega⟩ : Fin N) = v₀ :=
                  List.mem_singleton.mp (mem_blockCoords_iff.mp hm)
                exact hK_notv0 (hv0 ▸ hvK)
              have hpr := f2SubDim_proj_eq vecs0 (blockCoords N [v₀]) (blockCoords N K) hdisj_c
              rw [← blockCoords_append] at hpr
              have hle0 := hsub0_le (blockCoords N ([v₀] ++ K))
              have hv0K_nd : (v₀ :: K).Nodup := List.nodup_cons.mpr ⟨hK_notv0, hKnd⟩
              have hv0K_sub : ∀ v ∈ v₀ :: K, v ∈ U := fun v hv => by
                rcases List.mem_cons.mp hv with rfl | h'
                · exact hv₀U
                · exact (List.mem_filter.mp (hKsub v h')).1
              by_cases hKfull : K.length = U'.length
              · have hdim_le : f2SubDim vecs' (blockCoords N K) ≤ f2Dim vecs' := by
                  have := f2_rank_nullity vecs' (blockCoords N K); omega
                have hUsp := hsp U hUnd (fun _ h => h)
                rw [f2SubDim_eq_f2Dim_of_supp vecs (blockCoords N U) hsupp] at hUsp
                omega
              · have hKlt : K.length < U'.length := by
                  have := list_nodup_len_le_of_sub K U' hKnd hKsub; omega
                have hsp1 := hsp (v₀ :: K) hv0K_nd hv0K_sub
                have hne_tight : f2SubDim vecs (blockCoords N (v₀ :: K)) ≠ (v₀ :: K).length := fun heq =>
                  htight ⟨v₀ :: K, by simp, hv0K_nd, by simp; omega, hv0K_sub, heq⟩
                dsimp only [vecs', outV0] at hpr ⊢
                simp only [List.singleton_append, List.length_cons] at hpr hle0 hsp1 hne_tight
                omega
            obtain ⟨p', hp'_nd, hp'_len, hp'_sub, hp'_blk, hp'_rk⟩ :=
              ih U' vecs' (by omega) hU'nd hvecs'_supp hvecs'_sp
            have hq_not_p' : q ∉ p' := fun hm =>
              of_decide_eq_true (List.mem_filter.mp (mem_blockCoords_iff.mp (hp'_sub q hm))).2 rfl
            have hv0_not_blk : q.val / 3 ∉ p'.map (·.val / 3) := fun hm => by
              obtain ⟨i, hi, hEq⟩ := List.mem_map.mp hm
              have hfin : (⟨i.val / 3, by omega⟩ : Fin N) = v₀ := Fin.ext hEq
              exact of_decide_eq_true (List.mem_filter.mp (mem_blockCoords_iff.mp (hp'_sub i hi))).2 hfin
            refine ⟨q :: p', List.nodup_cons.mpr ⟨hq_not_p', hp'_nd⟩,
              by simp only [List.length_cons, hp'_len]; omega,
              fun i hi => by
                rcases List.mem_cons.mp hi with rfl | h'
                · exact hq_inU
                · exact mem_blockCoords_iff.mpr
                    ((List.mem_filter.mp (mem_blockCoords_iff.mp (hp'_sub i h'))).1),
              List.nodup_cons.mpr ⟨hv0_not_blk, hp'_blk⟩, ?_⟩
            have hle_top : f2Dim (vecs.map (projVec (q :: p'))) ≤ f2Dim vecs :=
              f2Dim_proj_le vecs (q :: p')
            have hge_top : f2Dim vecs ≤ f2Dim (vecs.map (projVec (q :: p'))) := by
              let V := vecs.map (projVec (q :: p'))
              let outp' := (List.finRange (3 * N)).filter fun i => decide (i ∉ p')
              have hrnV := f2_rank_nullity V p'
              have hq_ge1 : 1 ≤ f2Dim (V.map (projVec outp')) := by
                by_contra h0
                have hdim0 : f2Dim (V.map (projVec outp')) = 0 := by omega
                obtain ⟨_, _, hkp, _⟩ := homRREF_spec [] (List.finRange (3 * N))
                  (fun j => List.mem_finRange j) (V.map (projVec outp'))
                have hnil : homRREF [] (List.finRange (3 * N)) (V.map (projVec outp')) = [] :=
                  List.eq_nil_of_length_eq_zero hdim0
                have hker_q : ∀ v ∈ vecs, f2Dot v (f2Unit (3 * N) q) = false := fun v hv => by
                  have h1 := (hkp (f2Unit (3 * N) q)).mp (fun _ h => by rw [hnil] at h; cases h)
                    _ (List.mem_map.mpr ⟨projVec (q :: p') v, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)
                  rw [f2Dot_unit_right] at h1 ⊢
                  simpa [projVec, outp', hq_not_p'] using h1
                have hf0 := (hB0_ker (f2Unit (3 * N) q)).mpr hker_q (q, eq0) hq_mem
                rw [f2Dot_unit_right, hB0_rref.2.1 (q, eq0) hq_mem] at hf0; cases hf0
              have hVin : f2Dim (vecs'.map (projVec p')) ≤ f2SubDim V p' := by
                have hsupp_p' : ∀ u ∈ vecs'.map (projVec p'), ∀ i : Fin (3 * N), i ∉ p' → u i = false := by
                  intro u hu i hi
                  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
                  dsimp only [projVec]; simp [hi]
                rw [← f2SubDim_eq_f2Dim_of_supp _ p' hsupp_p']
                refine f2SubDim_le_of_ker_imp p' fun a ha u hu => ?_
                obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hu
                obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv'
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv0
                obtain ⟨hprBq, hprNeq⟩ := List.mem_filter.mp hpr
                have hpr_q0 : pr.2.vec q = false :=
                  hBq_out pr hprBq (fun hm => of_decide_eq_true hprNeq (List.mem_singleton.mp hm))
                    q List.mem_cons_self
                have hv_eq : projVec p' (projVec outV0 pr.2.vec) = projVec (q :: p') pr.2.vec :=
                  funext fun i => by
                    dsimp only [projVec, outV0]
                    by_cases hip : i ∈ p'
                    · have hnotv0 : i ∉ blockCoords N [v₀] := fun hm =>
                        of_decide_eq_true (List.mem_filter.mp (mem_blockCoords_iff.mp (hp'_sub i hip))).2
                          (List.mem_singleton.mp (mem_blockCoords_iff.mp hm))
                      simp [hip, hnotv0]
                    · by_cases hiq : i = q
                      · subst hiq; simp [hip, hpr_q0]
                      · simp [hip, hiq]
                rw [hv_eq, f2Dot_projVec]
                have ha_vecs : ∀ w ∈ vecs, f2Dot w (projVec (q :: p') a) = false := fun w hw => by
                  rw [← f2Dot_projVec]; exact ha _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
                exact (hBq_ker (projVec (q :: p') a)).mpr ha_vecs pr hprBq
              dsimp only [outp', V] at hrnV hq_ge1 hVin
              rw [hp'_rk] at hVin
              omega
            omega

/-- **Affine 1-Pivot-Per-Block Solver (`[propext, Quot.sound, Classical.choice]`):**
Given any consistent `𝔽₂` affine system `eqs : List (LinLit (3 * N))` supported on blocks `U`
(`U.Nodup`) whose linear part is `BlockSparse N U`, there exists an RREF basis `Bpiv` with the
exact same solution set as `eqs` and **at most one pivot per block `v ∈ U`**
(`(Bpiv.map (·.1.val / 3)).Nodup`), so any choice of ≥ 2 non-pivot bits per block extends to a
solution of `eqs`. -/
theorem affine_one_pivot_rref {N : Nat} (U : List (Fin N)) (eqs : List (LinLit (3 * N)))
    (hUnd : U.Nodup)
    (hsat : ∃ a : F2Vec (3 * N), ∀ e ∈ eqs, e.eval a = true)
    (hsupp : ∀ e ∈ eqs, ∀ i : Fin (3 * N), i ∉ blockCoords N U → e.vec i = false)
    (hsp : BlockSparse N U (eqs.map LinLit.vec)) :
    ∃ Bpiv : List (Fin (3 * N) × LinLit (3 * N)),
      IsRREF Bpiv ∧
      Bpiv.length = f2Dim (eqs.map LinLit.vec) ∧
      (∀ i ∈ Bpiv.map Prod.fst, i ∈ blockCoords N U) ∧
      ((Bpiv.map Prod.fst).map fun i => i.val / 3).Nodup ∧
      (∀ a : F2Vec (3 * N), (∀ pr ∈ Bpiv, pr.2.eval a = true) ↔ ∀ e ∈ eqs, e.eval a = true) := by
  obtain ⟨pivs, hp_nd, hp_len, hp_sub, hp_blk, hp_rk⟩ :=
    rado_one_pivot_per_block N U.length U (eqs.map LinLit.vec) (Nat.le_refl _) hUnd
      (fun v hv i hi => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact hsupp e he i hi) hsp
  let rest := (List.finRange (3 * N)).filter fun i => decide (i ∉ pivs)
  have hfull : ∀ i : Fin (3 * N), i ∈ pivs ++ rest := fun i => by
    by_cases hc : i ∈ pivs
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
  have hspec := rrefBuild_spec pivs rest hfull eqs
  cases hb : rrefBuild (pivs ++ rest) eqs with
  | none =>
      rw [hb] at hspec
      obtain ⟨a₀, ha₀⟩ := hsat
      exact False.elim (hspec a₀ ha₀)
  | some Bpiv =>
      rw [hb] at hspec
      obtain ⟨hR, heqv, hout⟩ := hspec
      -- First: `Bpiv.length = f2Dim (eqs.map LinLit.vec)` (by comparing shifted solutions with homogeneous kernel!).
      obtain ⟨a₀, ha₀⟩ := hsat
      obtain ⟨hRh, hrh, hkh, _⟩ := homRREF_spec [] (List.finRange (3 * N))
        (fun i => List.mem_finRange i) (eqs.map LinLit.vec)
      have hBlen : Bpiv.length = f2Dim (eqs.map LinLit.vec) := by
        -- Shifting by `a₀` gives an explicit bijection between `sols(Bpiv)` and `ker(eqs.map LinLit.vec)`!
        let solsA := (allF2Vecs (3 * N)).filter fun a => Bpiv.all fun pr => pr.2.eval a
        let solsH := (allF2Vecs (3 * N)).filter fun a =>
          (homRREF [] (List.finRange (3 * N)) (eqs.map LinLit.vec)).all fun pr => pr.2.eval a
        have hinj : Function.Injective (fun a : F2Vec (3 * N) => f2Add a a₀) := by
          intro x y hxy
          have := congrArg (fun z => f2Add z a₀) hxy
          dsimp only at this
          rwa [f2Add_assoc, f2Add_assoc, f2Add_self, f2Add_zero_right, f2Add_zero_right] at this
        have hperm : (solsA.map fun a => f2Add a a₀).Perm solsH := by
          refine (List.perm_ext_iff_of_nodup (((allF2Vecs_nodup _).filter _).map hinj)
            ((allF2Vecs_nodup _).filter _)).mpr fun z => ?_
          constructor
          · intro hz
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
            have ha_eqs : ∀ e ∈ eqs, e.eval a = true :=
              (heqv a).mp (List.all_eq_true.mp (List.mem_filter.mp ha).2)
            refine List.mem_filter.mpr ⟨mem_allF2Vecs _, List.all_eq_true.mpr fun pr hpr => ?_⟩
            dsimp only [LinLit.eval]
            rw [hrh pr hpr]
            have hker_z : ∀ v ∈ eqs.map LinLit.vec, f2Dot v (f2Add a a₀) = false := by
              intro v hv
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
              rw [f2Dot_add_right, eq_of_beq (ha_eqs e he), eq_of_beq (ha₀ e he), Bool.xor_self]
            rw [(hkh (f2Add a a₀)).mpr hker_z pr hpr]; rfl
          · intro hz
            have hzh := List.all_eq_true.mp (List.mem_filter.mp hz).2
            have hker_z : ∀ e ∈ eqs, f2Dot e.vec z = false := fun e he =>
              (hkh z).mp (fun pr hpr => by
                have := hzh pr hpr; dsimp only [LinLit.eval] at this; rw [hrh pr hpr] at this
                exact eq_of_beq this) e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
            refine List.mem_map.mpr ⟨f2Add z a₀, ?_, by rw [f2Add_assoc, f2Add_self, f2Add_zero_right]⟩
            refine List.mem_filter.mpr ⟨mem_allF2Vecs _, List.all_eq_true.mpr ((heqv _).mpr fun e he => ?_)⟩
            dsimp only [LinLit.eval]
            rw [f2Dot_add_right, hker_z e he, Bool.false_xor, eq_of_beq (ha₀ e he)]
            exact beq_self_eq_true _
        have hlen := hperm.length_eq
        rw [List.length_map] at hlen
        dsimp only [solsA, solsH] at hlen
        rw [rref_sols_length hR, rref_sols_length hRh] at hlen
        have hle1 : Bpiv.length ≤ 3 * N := by
          have := list_nodup_len_le_of_sub (Bpiv.map Prod.fst) (List.finRange (3 * N)) hR.1
            (fun i _ => List.mem_finRange i)
          rwa [List.length_map, List.length_finRange] at this
        have hle2 : (homRREF [] (List.finRange (3 * N)) (eqs.map LinLit.vec)).length ≤ 3 * N := by
          have := list_nodup_len_le_of_sub
            ((homRREF [] (List.finRange (3 * N)) (eqs.map LinLit.vec)).map Prod.fst)
            (List.finRange (3 * N)) hRh.1 (fun i _ => List.mem_finRange i)
          rwa [List.length_map, List.length_finRange] at this
        have hdim_eq : f2Dim (eqs.map LinLit.vec) =
            (homRREF [] (List.finRange (3 * N)) (eqs.map LinLit.vec)).length := rfl
        rw [← hdim_eq] at hlen hle2
        by_contra hne
        have hsub : 3 * N - Bpiv.length ≠ 3 * N - f2Dim (eqs.map LinLit.vec) := by omega
        rcases Nat.lt_or_gt_of_ne hsub with hlt | hgt
        · have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt; omega
        · have := Nat.pow_lt_pow_right (a := 2) (by decide) hgt; omega
      -- Second: EVERY pivot of `Bpiv` MUST lie in `pivs` (since `f2SubDim (eqs.map vec) rest = 0` by `hp_rk`!)
      have hpiv_in : ∀ pr ∈ Bpiv, pr.1 ∈ pivs := by
        intro pr hpr
        by_contra hnot
        -- `pr.2.vec` vanishes on ALL of `pivs` (by `hout`) and is nonzero (`pr.2.vec pr.1 = true`),
        -- so `projVec pivs pr.2.vec = 0`, giving a nonzero vector in `ker(projVec pivs)` of `span(eqs.map vec)`!
        have h0_pivs : ∀ q ∈ pivs, pr.2.vec q = false := hout pr hpr hnot
        -- Thus `f2SubDim (eqs.map vec) rest ≥ 1`, contradicting `hp_rk` + `f2_rank_nullity`!
        let compl := (List.finRange (3 * N)).filter fun i => decide (i ∉ rest)
        have hrn := f2_rank_nullity (eqs.map LinLit.vec) rest
        have hproj_eq : (eqs.map LinLit.vec).map (projVec compl) = (eqs.map LinLit.vec).map (projVec pivs) := by
          congr 1; funext v; funext i; dsimp only [projVec, compl, rest]
          by_cases h : i ∈ pivs <;> simp [h]
        have hsub0 : f2SubDim (eqs.map LinLit.vec) rest = 0 := by
          dsimp only [] at hrn
          dsimp only [compl] at hproj_eq; rw [hproj_eq, hp_rk] at hrn; omega
        -- Meanwhile `pr.2.vec` is in `span(eqs.map vec)` (annihilated by `ker(eqs.map vec)`) and supported on `rest`,
        -- so `f2SubDim (eqs.map vec) rest ≥ 1`!
        have hker_pr : ∀ z : F2Vec (3 * N),
            (∀ v ∈ eqs.map LinLit.vec, f2Dot v z = false) → f2Dot pr.2.vec z = false := by
          intro z hz
          have ha_z : ∀ e ∈ eqs, e.eval (f2Add z a₀) = true := fun e he => by
            dsimp only [LinLit.eval]
            rw [f2Dot_add_right, hz e.vec (List.mem_map.mpr ⟨e, he, rfl⟩), Bool.false_xor,
              eq_of_beq (ha₀ e he)]
            exact beq_self_eq_true _
          have h1 := eq_of_beq ((heqv (f2Add z a₀)).mpr ha_z pr hpr)
          have h2 := eq_of_beq ((heqv a₀).mpr ha₀ pr hpr)
          rw [f2Dot_add_right, h2] at h1
          cases hdz : f2Dot pr.2.vec z <;> cases pr.2.rhs <;> simp [hdz] at h1 ⊢
        -- Show `f2SubDim (eqs.map LinLit.vec) rest ≥ 1` by applying `hker_pr` to a witness `z` supported on `rest`:
        -- `homRREF compl rest (eqs.map vec)` has `Bin = []` (by `hsub0`), so EVERY pivot of `homRREF compl rest`
        -- lies in `compl` (= `pivs`), so `rrefSolve (homRREF compl rest ...) (f2Unit (3*N) pr.1)` has `pr.1`-bit `true`
        -- and lies in `ker(eqs.map vec)` -> `f2Dot pr.2.vec z = pr.2.vec pr.1 = true`, contradiction!
        have hfullC : ∀ i : Fin (3 * N), i ∈ compl ++ rest := fun i => by
          by_cases hc : i ∈ rest
          · exact List.mem_append_right _ hc
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
        let BC := homRREF compl rest (eqs.map LinLit.vec)
        obtain ⟨hRBC, hrBC, hkBC, _⟩ := homRREF_spec compl rest hfullC (eqs.map LinLit.vec)
        have hBC_in_nil : (BC.filter fun q => decide (q.1 ∉ compl)) = [] :=
          List.eq_nil_of_length_eq_zero hsub0
        have hBC_pivs : ∀ q ∈ BC, q.1 ∈ pivs := by
          intro q hq
          by_contra hqnot
          have hqnotC : q.1 ∉ compl := fun hm =>
            of_decide_eq_true (List.mem_filter.mp hm).2
              (List.mem_filter.mpr ⟨List.mem_finRange q.1, decide_eq_true hqnot⟩)
          have hmem : q ∈ BC.filter fun r => decide (r.1 ∉ compl) :=
            List.mem_filter.mpr ⟨hq, decide_eq_true hqnotC⟩
          rw [hBC_in_nil] at hmem; cases hmem
        let z := rrefSolve BC (f2Unit (3 * N) pr.1)
        have hz_ker : ∀ v ∈ eqs.map LinLit.vec, f2Dot v z = false :=
          (hkBC z).mp fun q hq => by
            have := rrefSolve_sat hRBC (f2Unit (3 * N) pr.1) q hq
            dsimp only [LinLit.eval] at this; rw [hrBC q hq] at this; exact eq_of_beq this
        have hz_rest : ∀ i : Fin (3 * N), i ∉ pivs → z i = f2Unit (3 * N) pr.1 i := fun i hi =>
          rrefSolve_nonpivot BC _ fun hm => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact hi (hBC_pivs q hq)
        have hdot_true : f2Dot pr.2.vec z = true := by
          have hcongr : f2Dot pr.2.vec z = f2Dot pr.2.vec (f2Unit (3 * N) pr.1) :=
            f2Dot_congr_on_supp fun i hi => by
              have hinot : i ∉ pivs := fun hm => by rw [h0_pivs i hm] at hi; cases hi
              exact hz_rest i hinot
          rw [hcongr, f2Dot_unit_right, hR.2.1 pr hpr]
        have hdot_false := hker_pr z hz_ker
        rw [hdot_true] at hdot_false; cases hdot_false
      have hperm_pivs : (Bpiv.map Prod.fst).Perm pivs := by
        -- `Bpiv.map Prod.fst ⊆ pivs`, both `Nodup`, and same length!
        have hsub_p : ∀ i ∈ Bpiv.map Prod.fst, i ∈ pivs := fun i hi => by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hi; exact hpiv_in pr hpr
        have hlen_p : (Bpiv.map Prod.fst).length = pivs.length := by
          rw [List.length_map, hBlen, hp_len]
        -- Any `Nodup` sublist of `pivs` with equal length is a permutation of `pivs`!
        have haux : ∀ (A B : List (Fin (3 * N))), A.Nodup → B.Nodup →
            (∀ x ∈ A, x ∈ B) → A.length = B.length → A.Perm B := by
          intro A
          induction A with
          | nil =>
              intro B _ _ _ hl
              have hBnil : B = [] := List.eq_nil_of_length_eq_zero hl.symm
              subst hBnil; exact List.Perm.nil
          | cons a as iha =>
              intro B hAnd hBnd hsub hl
              obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hAnd
              have haB : a ∈ B := hsub a List.mem_cons_self
              have hpermB : (a :: B.erase a).Perm B := (List.perm_cons_erase haB).symm
              have hB'_nd : (B.erase a).Nodup := (List.nodup_cons.mp (hpermB.nodup_iff.mpr hBnd)).2
              have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
                (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
                  (hsub x (List.mem_cons_of_mem a hx))
              have hlen' : as.length = (B.erase a).length := by
                have := hpermB.length_eq; simp at hl this; omega
              exact (List.Perm.cons a (iha (B.erase a) has_nd hB'_nd hsub' hlen')).trans hpermB
        exact haux (Bpiv.map Prod.fst) pivs hR.1 hp_nd hsub_p hlen_p
      refine ⟨Bpiv, hR, hBlen, fun i hi => hp_sub i (hperm_pivs.subset hi),
        (hperm_pivs.map (fun i => i.val / 3)).nodup_iff.mpr hp_blk, heqv⟩

end PNP.ResXorLinearAlgebraCore
