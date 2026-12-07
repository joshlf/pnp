/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AsymmetricProverDelayerCore
import PNP.LeastNumberPrincipleSeparations

/-!
# Riis Combinatorial Gap Theorem for Pure Relational First-Order Tree-Resolution

Formalizes Søren Riis (*Ann. Pure Appl. Logic* 110(1–3):3–47, 2001, *"A complexity gap for
tree-resolution"*) and Stefan S. Dantchev & Søren Riis (*FOCS* 2001 / *J. Comput. System Sci.*
67(4):691–712, 2003) for propositional translations `relAECNF Ψ n` of pure relational `∀^a ∃^b`
first-order sentences `Ψ : RelAEPrinciple` without constants or function symbols.

Prior-art acknowledgement: builds on `PNP.AsymmetricProverDelayerCore`,
`PNP.LeastNumberPrincipleSeparations`, `PNP.PigeonholeTreeResolution`, and
`PNP.DAGResolutionWidthSize`; complements `cslib-frontier` (`Logics/Propositional/Resolution/*`),
`open-goat/pequalnp-proofs` (`PEqualNP/Search/Helpers/Tree/*`),
`FormalizedFormalLogic/Foundation` (`FirstOrder/*`), and Søren Riis's Lean 4 formalization
`SR123/degree-profiles-linear-bounds` (`arXiv:2611.07280`, degree-profile linear bounds on
padded/restricted PHP), distinct from the Riis (*APAL* 2001) / Dantchev–Riis (*FOCS* 2001 /
*JCSS* 2003) `O(1)`/`poly(n)`-vs-`2^{Ω(n)}` combinatorial complexity gap dichotomy formalized here.

## Main Components

1. **Pure Relational `∀^a ∃^b` Sentences (`RelSignature`, `RelAEPrinciple`, `relAECNF`):**
   - Signatures with finitely many relation symbols of arbitrary finite arities and zero constants
     or function symbols, universal clauses over relation and equality literals, and existential
     axioms `∀ x_0..x_{a-1} ∃ y_0..y_{b-1}, R_r(args) = sign`.
   - Reversible base-`n` tuple encoding (`encodeTuple`, `decodeTuple`, `relVar`, `decodeRelVar`)
     and canonical propositional translation `relAECNF Ψ n hn`.

2. **Infinite-Model Exponential Lower Bound (`infinite_model_implies_exp_treeRes`):**
   - Whenever `M : InfiniteModelOf Ψ` satisfies `Ψ` on `ℕ`, constructs a `NatMassDelayer`
     over lazy partial injective embeddings `s.dom ↪ ℕ` satisfying universal agreement over all
     injective extensions, proving `2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.size`
     for every `TreeResProof (relAECNF Ψ n hn)`.

3. **Bounded Herbrand Refutation & Constant/Polynomial Upper Bound:**
   - Defines Skolem-Herbrand terms `SkTerm Ψ`, ground theory levels `skTheoryAt Ψ K`, and
     `HerbrandInstUnsat Ψ K`. Proves `herbrand_depth_implies_poly_treeRes` (size
     `≤ C * (n ^ d + 1)`) and `herbrand_depth_implies_const_treeRes` (`O(1)` independent of `n`
     whenever every existential block has `b = 0`).

4. **Complete Riis Combinatorial Gap Dichotomy (`riis_combinatorial_gap_dichotomy`):**
   - Via propositional compactness (`sk_compactness`), every `RelAEPrinciple Ψ` either admits an
     `InfiniteModelOf Ψ` (forcing `2^{Ω(n)}` `TreeRes` size) or has a `HerbrandInstUnsat Ψ K`
     refutation (yielding `poly(n)` `TreeRes`, and `O(1)` when `b = 0`), plus `lnpRelPrinciple`
     and `lnp_infinite_model` instantiated on `(ℕ, >)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PNP.RiisCombinatorialGapTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AsymmetricProverDelayerCore
open PNP.LeastNumberPrincipleSeparations

/-! ## Section 1: Pure Relational `∀^a ∃^b` First-Order Signatures & `relAECNF` -/

/-- Pure relational first-order signature with `numRels` relation symbols and zero function
symbols or constants. -/
structure RelSignature where
  numRels : Nat
  arity : Fin numRels → Nat

/-- Quantifier-free first-order literal over relational signature `sig` and `d` variables:
either a relational atom `± R_r(x_{args 0}, ..., x_{args (ar-1)})` or an equality literal
`(x_i = x_j)` / `(x_i ≠ x_j)`. -/
inductive FOLit (sig : RelSignature) (d : Nat) where
  | rel (r : Fin sig.numRels) (args : Fin (sig.arity r) → Fin d) (sign : Bool)
  | eq (i j : Fin d) (sign : Bool)

/-- Universal relational clause `∀ x_0 ... x_{d-1}, ⋁ lits`. -/
structure UnivClause (sig : RelSignature) where
  d : Nat
  lits : List (FOLit sig d)

/-- Existential relational axiom `∀ x_0 ... x_{a-1}, ∃ y_0 ... y_{b-1}, R_r(args) = sign`. -/
structure ExAxiom (sig : RelSignature) where
  a : Nat
  b : Nat
  r : Fin sig.numRels
  args : Fin (sig.arity r) → Fin (a + b)
  sign : Bool

/-- Pure relational `∀^a ∃^b` first-order sentence over `sig`. -/
structure RelAEPrinciple where
  sig : RelSignature
  univClauses : List (UnivClause sig)
  exAxioms : List (ExAxiom sig)

/-- Maximum relation arity across `sig` (`0` if `sig.numRels = 0`). -/
def maxArity (sig : RelSignature) : Nat :=
  (List.finRange sig.numRels).foldl (fun m r => max m (sig.arity r)) 0

private theorem riis_arity_le_foldl (sig : RelSignature) :
    ∀ (rs : List (Fin sig.numRels)) (init : Nat),
      (∀ r ∈ rs, sig.arity r ≤ rs.foldl (fun m x => max m (sig.arity x)) init) ∧
      init ≤ rs.foldl (fun m x => max m (sig.arity x)) init := by
  intro rs
  induction rs with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons x xs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (sig.arity x))
      refine ⟨fun r hr => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 r hmem

/-- Every relation symbol in `sig` has `sig.arity r ≤ maxArity sig`. -/
theorem arity_le_maxArity (sig : RelSignature) (r : Fin sig.numRels) :
    sig.arity r ≤ maxArity sig :=
  (riis_arity_le_foldl sig (List.finRange sig.numRels) 0).1 r (List.mem_finRange r)

/-- Encode a `k`-tuple `f : Fin k → Fin n` in base `n`. -/
def encodeTuple (n : Nat) : ∀ k : Nat, (Fin k → Fin n) → Nat
  | 0, _ => 0
  | k + 1, f => (f 0).val + n * encodeTuple n k (fun i => f i.succ)

/-- Base-`n` encoding of any `k`-tuple over `Fin n` is strictly below `n ^ k` when `1 ≤ n`. -/
theorem encodeTuple_lt (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat) (f : Fin k → Fin n), encodeTuple n k f < n ^ k
  | 0, _ => by simp only [encodeTuple, Nat.pow_zero]; exact Nat.zero_lt_one
  | k + 1, f => by
      have ih := encodeTuple_lt n hn k (fun i => f i.succ)
      have hf0 : (f 0).val < n := (f 0).isLt
      have hmul : (f 0).val + n * encodeTuple n k (fun i => f i.succ) < n * (n ^ k) := by
        have h1 : n * encodeTuple n k (fun i => f i.succ) + n ≤ n * (n ^ k) := by
          have : encodeTuple n k (fun i => f i.succ) + 1 ≤ n ^ k := ih
          calc n * encodeTuple n k (fun i => f i.succ) + n
              = n * (encodeTuple n k (fun i => f i.succ) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ n * (n ^ k) := Nat.mul_le_mul_left n this
        omega
      dsimp only [encodeTuple]
      rw [Nat.pow_succ, Nat.mul_comm (n ^ k) n]
      exact hmul

/-- Decode a natural number `c` into a `k`-tuple `Fin k → Fin n` in base `n` (`1 ≤ n`). -/
def decodeTuple (n : Nat) (hn : 1 ≤ n) : ∀ k : Nat, Nat → (Fin k → Fin n)
  | 0, _ => Fin.elim0
  | k + 1, c => Fin.cases ⟨c % n, Nat.mod_lt c hn⟩ (decodeTuple n hn k (c / n))

/-- Decoding `encodeTuple n k f` recovers `f` pointwise. -/
theorem decodeTuple_encodeTuple (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat) (f : Fin k → Fin n), decodeTuple n hn k (encodeTuple n k f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | k + 1, f => by
      funext i
      refine Fin.cases ?_ ?_ i
      · dsimp only [decodeTuple, encodeTuple, Fin.cases_zero]
        ext
        dsimp only
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f 0).isLt]
      · intro j
        dsimp only [decodeTuple, encodeTuple, Fin.cases_succ]
        have hdiv : ((f 0).val + n * encodeTuple n k (fun p => f p.succ)) / n =
            encodeTuple n k (fun p => f p.succ) := by
          rw [Nat.add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (f 0).isLt, Nat.add_zero]
        rw [hdiv, decodeTuple_encodeTuple n hn k (fun p => f p.succ)]

/-- Re-encoding `decodeTuple n hn k c` recovers `c` whenever `c < n ^ k`. -/
theorem encodeTuple_decodeTuple (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat) (c : Nat), c < n ^ k → encodeTuple n k (decodeTuple n hn k c) = c
  | 0, c, hc => by simp only [Nat.pow_zero] at hc; simp only [encodeTuple]; omega
  | k + 1, c, hc => by
      have hdiv : c / n < n ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (n ^ k) n] at hc
        by_contra hge
        have h1 : n * (n ^ k) ≤ n * (c / n) := Nat.mul_le_mul_left n (Nat.le_of_not_lt hge)
        have hdm := Nat.div_add_mod c n
        omega
      have ih := encodeTuple_decodeTuple n hn k (c / n) hdiv
      dsimp only [encodeTuple, decodeTuple, Fin.cases_zero]
      have hsucc : (fun i : Fin k =>
          Fin.cases (⟨c % n, Nat.mod_lt c hn⟩ : Fin n) (decodeTuple n hn k (c / n)) i.succ) =
          decodeTuple n hn k (c / n) := by
        funext i; simp only [Fin.cases_succ]
      rw [hsucc, ih]
      exact Nat.mod_add_div c n

/-- Enumerate all `k`-tuples `Fin k → Fin n` (`1 ≤ n`). -/
def allTuples (n : Nat) (hn : 1 ≤ n) (k : Nat) : List (Fin k → Fin n) :=
  (List.finRange (n ^ k)).map (fun c => decodeTuple n hn k c.val)

/-- Every function `f : Fin k → Fin n` appears in `allTuples n hn k`. -/
theorem mem_allTuples (n : Nat) (hn : 1 ≤ n) (k : Nat) (f : Fin k → Fin n) :
    f ∈ allTuples n hn k := by
  refine List.mem_map.mpr ⟨⟨encodeTuple n k f, encodeTuple_lt n hn k f⟩,
    List.mem_finRange _, decodeTuple_encodeTuple n hn k f⟩

/-- Uniform propositional variable budget `sig.numRels * n ^ (maxArity sig)` for signature `sig`
over domain `Fin n`. -/
def relVarCount (sig : RelSignature) (n : Nat) : Nat :=
  sig.numRels * (n ^ maxArity sig)

/-- Encode a ground relational atom `(r, tuple)` into `Fin (relVarCount sig n)` (`1 ≤ n`). -/
def relVar (sig : RelSignature) (n : Nat) (hn : 1 ≤ n)
    (r : Fin sig.numRels) (tuple : Fin (sig.arity r) → Fin n) : Fin (relVarCount sig n) :=
  ⟨r.val * (n ^ maxArity sig) + encodeTuple n (sig.arity r) tuple, by
    have hpow_le : n ^ (sig.arity r) ≤ n ^ maxArity sig :=
      Nat.pow_le_pow_right hn (arity_le_maxArity sig r)
    have hcode : encodeTuple n (sig.arity r) tuple < n ^ maxArity sig :=
      Nat.lt_of_lt_of_le (encodeTuple_lt n hn (sig.arity r) tuple) hpow_le
    have hr : r.val + 1 ≤ sig.numRels := r.isLt
    have hmul : (r.val + 1) * (n ^ maxArity sig) ≤ sig.numRels * (n ^ maxArity sig) :=
      Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [relVarCount]
    omega⟩

/-- Decode a propositional variable `v : Fin (relVarCount sig n)` into its relation symbol and
argument tuple, or `none` if `v` lies in unused padding beyond `n ^ sig.arity r`. -/
def decodeRelVar (sig : RelSignature) (n : Nat) (hn : 1 ≤ n)
    (v : Fin (relVarCount sig n)) : Option (Σ r : Fin sig.numRels, Fin (sig.arity r) → Fin n) :=
  let block := n ^ maxArity sig
  let rIdx := v.val / block
  let rem := v.val % block
  if hr : rIdx < sig.numRels then
    let r : Fin sig.numRels := ⟨rIdx, hr⟩
    if _hrem : rem < n ^ sig.arity r then
      some ⟨r, decodeTuple n hn (sig.arity r) rem⟩
    else none
  else none

/-- Decoding `relVar sig n hn r tuple` recovers `some ⟨r, tuple⟩`. -/
theorem decodeRelVar_relVar (sig : RelSignature) (n : Nat) (hn : 1 ≤ n)
    (r : Fin sig.numRels) (tuple : Fin (sig.arity r) → Fin n) :
    decodeRelVar sig n hn (relVar sig n hn r tuple) = some ⟨r, tuple⟩ := by
  let block := n ^ maxArity sig
  have hb : 0 < block := Nat.pow_pos hn
  have hcode : encodeTuple n (sig.arity r) tuple < n ^ sig.arity r :=
    encodeTuple_lt n hn (sig.arity r) tuple
  have hpow : n ^ sig.arity r ≤ block := Nat.pow_le_pow_right hn (arity_le_maxArity sig r)
  have hltB : encodeTuple n (sig.arity r) tuple < block := Nat.lt_of_lt_of_le hcode hpow
  have hdiv : (r.val * block + encodeTuple n (sig.arity r) tuple) / block = r.val := by
    rw [Nat.mul_comm r.val block, Nat.mul_add_div hb, Nat.div_eq_of_lt hltB,
      Nat.add_zero]
  have hmod : (r.val * block + encodeTuple n (sig.arity r) tuple) % block =
      encodeTuple n (sig.arity r) tuple := by
    rw [Nat.mul_comm r.val block, Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
  change (if hr : (r.val * block + encodeTuple n (sig.arity r) tuple) / block < sig.numRels then
    let r' : Fin sig.numRels := ⟨(r.val * block + encodeTuple n (sig.arity r) tuple) / block, hr⟩
    if _hrem : (r.val * block + encodeTuple n (sig.arity r) tuple) % block < n ^ sig.arity r' then
      some (⟨r', decodeTuple n hn (sig.arity r')
        ((r.val * block + encodeTuple n (sig.arity r) tuple) % block)⟩ :
          Σ r : Fin sig.numRels, Fin (sig.arity r) → Fin n)
    else none else none) = some ⟨r, tuple⟩
  have hr_lt : (r.val * block + encodeTuple n (sig.arity r) tuple) / block < sig.numRels := by
    rw [hdiv]; exact r.isLt
  simp only [hr_lt, ↓reduceDIte]
  have hr_eq : (⟨(r.val * block + encodeTuple n (sig.arity r) tuple) / block, hr_lt⟩ :
      Fin sig.numRels) = r := Fin.ext hdiv
  generalize hr' : (⟨(r.val * block + encodeTuple n (sig.arity r) tuple) / block, hr_lt⟩ :
      Fin sig.numRels) = r'
  have hrr : r' = r := hr'.symm.trans hr_eq
  subst hrr
  simp only [hmod, hcode, ↓reduceDIte]
  exact congrArg (fun t => some (⟨r', t⟩ : Σ r, Fin (sig.arity r) → Fin n))
    (decodeTuple_encodeTuple n hn _ tuple)

/-- Injectivity of `relVar sig n hn`: equal codes imply identical relation symbol and tuple. -/
theorem relVar_inj {sig : RelSignature} {n : Nat} {hn : 1 ≤ n}
    {r₁ r₂ : Fin sig.numRels} {t₁ : Fin (sig.arity r₁) → Fin n} {t₂ : Fin (sig.arity r₂) → Fin n}
    (h : relVar sig n hn r₁ t₁ = relVar sig n hn r₂ t₂) :
    (⟨r₁, t₁⟩ : Σ r : Fin sig.numRels, Fin (sig.arity r) → Fin n) = ⟨r₂, t₂⟩ := by
  have hd := congrArg (decodeRelVar sig n hn) h
  rw [decodeRelVar_relVar, decodeRelVar_relVar] at hd
  exact Option.some.inj hd

/-- Index combined `(x, y)` argument tuple inside `Fin (a + b)` into domain `D`. -/
def evalExArg {D : Type} {a b : Nat} (x : Fin a → D) (y : Fin b → D) (i : Fin (a + b)) : D :=
  if h : i.val < a then x ⟨i.val, h⟩ else y ⟨i.val - a, by omega⟩

/-- Instantiate a universal clause `uc` at domain tuple `ρ : Fin uc.d → Fin n`, returning `none`
when an equality literal is already true (tautology) and dropping false equality literals. -/
def instUnivClause (sig : RelSignature) (n : Nat) (hn : 1 ≤ n)
    (uc : UnivClause sig) (ρ : Fin uc.d → Fin n) : Option (Clause (relVarCount sig n)) :=
  let hasTrueEq := uc.lits.any fun
    | .eq i j sign => decide (ρ i = ρ j) == sign
    | .rel _ _ _ => false
  if hasTrueEq then none
  else
    some (uc.lits.filterMap fun
      | .eq _ _ _ => none
      | .rel r args sign => some ⟨relVar sig n hn r (fun t => ρ (args t)), sign⟩)

/-- Instantiate an existential axiom `ax` at input tuple `x : Fin ax.a → Fin n` as the wide
clause `⋁_{y : Fin ax.b → Fin n} L(x, y)`. -/
def instExClause (sig : RelSignature) (n : Nat) (hn : 1 ≤ n)
    (ax : ExAxiom sig) (x : Fin ax.a → Fin n) : Clause (relVarCount sig n) :=
  (allTuples n hn ax.b).map fun y =>
    ⟨relVar sig n hn ax.r (fun t => evalExArg x y (ax.args t)), ax.sign⟩

/-- Canonical propositional CNF translation of `Ψ : RelAEPrinciple` over finite domain `Fin n`. -/
def relAECNF (Ψ : RelAEPrinciple) (n : Nat) (hn : 1 ≤ n) : CNF (relVarCount Ψ.sig n) :=
  (Ψ.univClauses.flatMap fun uc =>
    (allTuples n hn uc.d).filterMap (instUnivClause Ψ.sig n hn uc)) ++
  (Ψ.exAxioms.flatMap fun ax =>
    (allTuples n hn ax.a).map (instExClause Ψ.sig n hn ax))

/-- Membership of an instantiated universal clause in `relAECNF Ψ n hn`. -/
theorem instUnivClause_mem_relAECNF {Ψ : RelAEPrinciple} {n : Nat} {hn : 1 ≤ n}
    {uc : UnivClause Ψ.sig} (huc : uc ∈ Ψ.univClauses) (ρ : Fin uc.d → Fin n)
    {c : Clause (relVarCount Ψ.sig n)}
    (hc : instUnivClause Ψ.sig n hn uc ρ = some c) :
    c ∈ relAECNF Ψ n hn := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨uc, huc, ?_⟩)
  exact List.mem_filterMap.mpr ⟨ρ, mem_allTuples n hn uc.d ρ, hc⟩

/-- Membership of an instantiated existential clause in `relAECNF Ψ n hn`. -/
theorem instExClause_mem_relAECNF {Ψ : RelAEPrinciple} {n : Nat} {hn : 1 ≤ n}
    {ax : ExAxiom Ψ.sig} (hax : ax ∈ Ψ.exAxioms) (x : Fin ax.a → Fin n) :
    instExClause Ψ.sig n hn ax x ∈ relAECNF Ψ n hn := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ax, hax, ?_⟩)
  exact List.mem_map.mpr ⟨x, mem_allTuples n hn ax.a x, rfl⟩

/-! ## Section 2: Infinite Models and Riis's Exponential Tree-Resolution Lower Bound -/

/-- Evaluate a first-order literal `l` over domain `D` with relation interpretation `interp`. -/
def evalFOLit {D : Type} [DecidableEq D] {sig : RelSignature} {d : Nat}
    (interp : (r : Fin sig.numRels) → (Fin (sig.arity r) → D) → Bool)
    (ρ : Fin d → D) : FOLit sig d → Bool
  | .rel r args sign => interp r (fun t => ρ (args t)) == sign
  | .eq i j sign => decide (ρ i = ρ j) == sign

/-- Countable infinite model of `Ψ : RelAEPrinciple` realized over `ℕ`. -/
structure InfiniteModelOf (Ψ : RelAEPrinciple) where
  interp : (r : Fin Ψ.sig.numRels) → (Fin (Ψ.sig.arity r) → Nat) → Bool
  univ_ok : ∀ uc ∈ Ψ.univClauses, ∀ ρ : Fin uc.d → Nat,
    ∃ l ∈ uc.lits, evalFOLit interp ρ l = true
  ex_ok : ∀ ax ∈ Ψ.exAxioms, ∀ x : Fin ax.a → Nat,
    ∃ y : Fin ax.b → Nat,
      interp ax.r (fun t => evalExArg x y (ax.args t)) = ax.sign

/-- Maximum number of domain elements touched by any single axiom of `Ψ` (guard margin). -/
def guardMargin (Ψ : RelAEPrinciple) : Nat :=
  max
    (Ψ.univClauses.foldl (fun m uc => max m uc.d) 0)
    (Ψ.exAxioms.foldl (fun m ax => max m (ax.a + ax.b)) 0)

private theorem riis_univ_d_le (Ψ : RelAEPrinciple) :
    ∀ (ucs : List (UnivClause Ψ.sig)) (init : Nat),
      (∀ uc ∈ ucs, uc.d ≤ ucs.foldl (fun m x => max m x.d) init) ∧
      init ≤ ucs.foldl (fun m x => max m x.d) init := by
  intro ucs
  induction ucs with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons x xs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init x.d)
      refine ⟨fun uc huc => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp huc with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 uc hmem

private theorem riis_ex_ab_le (Ψ : RelAEPrinciple) :
    ∀ (axs : List (ExAxiom Ψ.sig)) (init : Nat),
      (∀ ax ∈ axs, ax.a + ax.b ≤ axs.foldl (fun m x => max m (x.a + x.b)) init) ∧
      init ≤ axs.foldl (fun m x => max m (x.a + x.b)) init := by
  intro axs
  induction axs with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons x xs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (x.a + x.b))
      refine ⟨fun ax hax => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hax with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 ax hmem

private theorem univ_d_le_guardMargin {Ψ : RelAEPrinciple} {uc : UnivClause Ψ.sig}
    (huc : uc ∈ Ψ.univClauses) : uc.d ≤ guardMargin Ψ :=
  Nat.le_trans ((riis_univ_d_le Ψ Ψ.univClauses 0).1 uc huc) (Nat.le_max_left _ _)

private theorem ex_ab_le_guardMargin {Ψ : RelAEPrinciple} {ax : ExAxiom Ψ.sig}
    (hax : ax ∈ Ψ.exAxioms) : ax.a + ax.b ≤ guardMargin Ψ :=
  Nat.le_trans ((riis_ex_ab_le Ψ Ψ.exAxioms 0).1 ax hax) (Nat.le_max_right _ _)

private structure RiisDelayerState (Ψ : RelAEPrinciple) (n : Nat) where
  assign : PartialAssign (relVarCount Ψ.sig n)
  dom : List (Fin n)
  emb : Fin n → Nat

private def riisInjOn {n : Nat} (S : List (Fin n)) (f : Fin n → Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y

private def riisDelayerInv (Ψ : RelAEPrinciple) (M : InfiniteModelOf Ψ)
    (n : Nat) (hn : 1 ≤ n) (s : RiisDelayerState Ψ n) : Prop :=
  s.dom.Nodup ∧
  riisInjOn s.dom s.emb ∧
  ∀ (v : Fin (relVarCount Ψ.sig n)) (val : Bool), s.assign v = some val →
    match decodeRelVar Ψ.sig n hn v with
    | none => val = false
    | some ⟨r, tuple⟩ =>
        ∀ f : Fin n → Nat,
          (∀ x ∈ s.dom, f x = s.emb x) →
          riisInjOn (s.dom ++ (List.finRange (Ψ.sig.arity r)).map tuple) f →
          M.interp r (fun t => f (tuple t)) = val

private theorem riis_exists_global_inj_ext {n : Nat} (dom : List (Fin n)) (emb : Fin n → Nat)
    (hinj : riisInjOn dom emb) :
    ∃ f : Fin n → Nat, (∀ x ∈ dom, f x = emb x) ∧ Function.Injective f := by
  let B := 1 + ((List.finRange n).map emb).foldl max 0
  have hltB : ∀ x : Fin n, emb x < B := fun x => by
    have hfold : ∀ (xs : List Nat) (init : Nat),
        (∀ y ∈ xs, y ≤ xs.foldl max init) ∧ init ≤ xs.foldl max init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
      | cons z zs ih =>
          intro init
          obtain ⟨ih1, ih2⟩ := ih (max init z)
          refine ⟨fun y hy => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact Nat.le_trans (Nat.le_max_right _ _) ih2
          · exact ih1 y hmem
    have hle := (hfold ((List.finRange n).map emb) 0).1 (emb x)
      (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
    dsimp only [B]; omega
  let f : Fin n → Nat := fun x => if memBool x dom then emb x else B + x.val
  refine ⟨f, fun x hx => ?_, fun x y hxy => ?_⟩
  · dsimp only [f]
    rw [memBool_eq_true_iff.mpr hx]; rfl
  · dsimp only [f] at hxy
    cases hx : memBool x dom <;> cases hy : memBool y dom
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hxy
      exact Fin.ext (by omega)
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hxy
      have h1 := hltB y; omega
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hxy
      have h1 := hltB x; omega
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact hinj x (memBool_eq_true_iff.mp hx) y (memBool_eq_true_iff.mp hy) hxy

private theorem riis_exists_witness_fin {n : Nat} (U : List (Fin n)) (fU : Fin n → Nat)
    (hinjU : riisInjOn U fU) :
    ∀ (b : Nat) (yNat : Fin b → Nat), (dedupLits U).length + b ≤ n →
      ∃ (yFin : Fin b → Fin n) (g : Fin n → Nat),
        (∀ u ∈ U, g u = fU u) ∧
        (∀ j : Fin b, g (yFin j) = yNat j) ∧
        riisInjOn (U ++ (List.finRange b).map yFin) g
  | 0, _, _ => ⟨Fin.elim0, fU, fun _ _ => rfl, fun j => Fin.elim0 j, by
      intro x hx y hy hxy
      simp only [List.finRange_zero, List.map_nil, List.append_nil] at hx hy
      exact hinjU x hx y hy hxy⟩
  | b + 1, yNat, hlen => by
      let yInit : Fin b → Nat := fun j => yNat j.castSucc
      obtain ⟨yFin0, g0, hg0_U, hg0_y, hg0_inj⟩ :=
        riis_exists_witness_fin U fU hinjU b yInit (by omega)
      let curDom := U ++ (List.finRange b).map yFin0
      by_cases hex : ∃ u ∈ curDom, g0 u = yNat (Fin.last b)
      · obtain ⟨u, _, hu_eq⟩ := hex
        let yFin : Fin (b + 1) → Fin n := Fin.lastCases u yFin0
        refine ⟨yFin, g0, hg0_U, fun j => ?_, fun x hx y hy hxy => ?_⟩
        · refine Fin.lastCases ?_ ?_ j
          · simp only [yFin, Fin.lastCases_last]; exact hu_eq
          · intro j0
            simp only [yFin, Fin.lastCases_castSucc]
            exact hg0_y j0
        · have hsub : ∀ z ∈ U ++ (List.finRange (b + 1)).map yFin, z ∈ curDom := by
            intro z hz
            rcases List.mem_append.mp hz with hzU | hzM
            · exact List.mem_append_left _ hzU
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hzM
              refine Fin.lastCases ?_ ?_ j
              · simp only [yFin, Fin.lastCases_last]; exact ‹u ∈ curDom›
              · intro j0
                simp only [yFin, Fin.lastCases_castSucc]
                exact List.mem_append_right _ (List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩)
          exact hg0_inj x (hsub x hx) y (hsub y hy) hxy
      · have hcur_len : (dedupLits curDom).length ≤ (dedupLits U).length + b := by
          have hsub : ∀ z ∈ dedupLits curDom, z ∈ dedupLits U ++ (List.finRange b).map yFin0 := by
            intro z hz
            rcases List.mem_append.mp (mem_dedupLits.mp hz) with hzU | hzM
            · exact List.mem_append_left _ (mem_dedupLits.mpr hzU)
            · exact List.mem_append_right _ hzM
          have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
            (dedupLits curDom) (dedupLits U ++ (List.finRange b).map yFin0) (nodup_dedupLits _) hsub
          simp only [List.length_append, List.length_map, List.length_finRange] at hle
          exact hle
        have hlt_n : (dedupLits curDom).length < n := by omega
        have hex_fresh : ∃ w : Fin n, w ∉ curDom := by
          by_contra hall
          have hsub : ∀ w ∈ List.finRange n, w ∈ dedupLits curDom := fun w _ =>
            mem_dedupLits.mpr (by by_contra hnw; exact hall ⟨w, hnw⟩)
          have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
            (List.finRange n) (dedupLits curDom) (List.nodup_finRange n) hsub
          simp only [List.length_finRange] at hle
          omega
        obtain ⟨w, hwnin⟩ := hex_fresh
        let g : Fin n → Nat := fun z => if z = w then yNat (Fin.last b) else g0 z
        let yFin : Fin (b + 1) → Fin n := Fin.lastCases w yFin0
        have hg_old : ∀ z ∈ curDom, g z = g0 z := fun z hz => by
          have hne : z ≠ w := fun heq => hwnin (heq ▸ hz)
          dsimp only [g]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hne]
        refine ⟨yFin, g, fun u hu => ?_, fun j => ?_, fun x hx y hy hxy => ?_⟩
        · rw [hg_old u (List.mem_append_left _ hu)]; exact hg0_U u hu
        · refine Fin.lastCases ?_ ?_ j
          · simp only [yFin, Fin.lastCases_last, g, ↓reduceIte]
          · intro j0
            simp only [yFin, Fin.lastCases_castSucc]
            rw [hg_old (yFin0 j0) (List.mem_append_right _
              (List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩))]
            exact hg0_y j0
        · have hmem_split : ∀ z ∈ U ++ (List.finRange (b + 1)).map yFin, z = w ∨ z ∈ curDom := by
            intro z hz
            rcases List.mem_append.mp hz with hzU | hzM
            · exact Or.inr (List.mem_append_left _ hzU)
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hzM
              refine Fin.lastCases ?_ ?_ j
              · simp only [yFin, Fin.lastCases_last, true_or]
              · intro j0
                simp only [yFin, Fin.lastCases_castSucc]
                exact Or.inr (List.mem_append_right _
                  (List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩))
          rcases hmem_split x hx with rfl | hxC <;> rcases hmem_split y hy with rfl | hyC
          · rfl
          · exfalso
            have hx_val : g x = yNat (Fin.last b) := by dsimp only [g]; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]
            rw [hx_val, hg_old y hyC] at hxy
            exact hex ⟨y, hyC, hxy.symm⟩
          · exfalso
            have hy_val : g y = yNat (Fin.last b) := by dsimp only [g]; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]
            rw [hy_val, hg_old x hxC] at hxy
            exact hex ⟨x, hxC, hxy⟩
          · rw [hg_old x hxC, hg_old y hyC] at hxy
            exact hg0_inj x hxC y hyC hxy

private theorem riis_no_falsified (Ψ : RelAEPrinciple) (M : InfiniteModelOf Ψ)
    (n : Nat) (hn : 1 ≤ n) (s : RiisDelayerState Ψ n)
    (hs : riisDelayerInv Ψ M n hn s) (hlen : s.dom.length + guardMargin Ψ ≤ n) :
    (relAECNF Ψ n hn).hasFalsifiedClause s.assign = false := by
  obtain ⟨hnd, hinj, hagree⟩ := hs
  cases hhas : (relAECNF Ψ n hn).hasFalsifiedClause s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [relAECNF, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        List.mem_map] at hc_mem
      rcases hc_mem with ⟨uc, huc, ρ, _, hinst⟩ | ⟨ax, hax, x, _, rfl⟩
      · obtain ⟨f, hf_dom, hf_inj⟩ := riis_exists_global_inj_ext s.dom s.emb hinj
        obtain ⟨l, hl_mem, hl_ok⟩ := M.univ_ok uc huc (fun i => f (ρ i))
        dsimp only [instUnivClause] at hinst
        split_ifs at hinst with hteq
        cases l with
        | eq i j sign =>
            have hlt_f : ¬(decide (ρ i = ρ j) == sign) = true :=
              fun htrue => hteq (List.any_eq_true.mpr ⟨.eq i j sign, hl_mem, htrue⟩)
            dsimp only [evalFOLit] at hl_ok
            have hdec : decide (f (ρ i) = f (ρ j)) = decide (ρ i = ρ j) := by
              by_cases h : ρ i = ρ j
              · simp [h]
              · have hne : f (ρ i) ≠ f (ρ j) := fun heq => h (hf_inj heq)
                simp [h, hne]
            rw [hdec] at hl_ok
            rw [hl_ok] at hlt_f
            exact hlt_f rfl
        | rel r args sign =>
            have hlit_in : (⟨relVar Ψ.sig n hn r (fun t => ρ (args t)), sign⟩ :
                Lit (relVarCount Ψ.sig n)) ∈ c := by
              have hc' := Option.some.inj hinst
              rw [← hc']
              exact List.mem_filterMap.mpr ⟨.rel r args sign, hl_mem, rfl⟩
            have hfal := (Clause.falsifiedBy_iff s.assign c).mp hc_fal _ hlit_in
            have hspec := hagree _ (!sign) hfal
            rw [decodeRelVar_relVar] at hspec
            have hval := hspec f hf_dom (fun x _ y _ hxy => hf_inj hxy)
            dsimp only [evalFOLit] at hl_ok
            rw [hval] at hl_ok
            cases sign <;> simp at hl_ok
      · let U := s.dom ++ (List.finRange ax.a).map x
        have hU_len : (dedupLits U).length ≤ s.dom.length + ax.a := by
          have hsub : ∀ z ∈ dedupLits U, z ∈ s.dom ++ (List.finRange ax.a).map x :=
            fun z hz => mem_dedupLits.mp hz
          have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
            (dedupLits U) (s.dom ++ (List.finRange ax.a).map x) (nodup_dedupLits _) hsub
          simp only [List.length_append, List.length_map, List.length_finRange] at hle
          exact hle
        obtain ⟨f_all, hf_dom, hf_inj⟩ := riis_exists_global_inj_ext s.dom s.emb hinj
        obtain ⟨yNat, hyNat⟩ := M.ex_ok ax hax (fun i => f_all (x i))
        have hab_le : ax.a + ax.b ≤ guardMargin Ψ := ex_ab_le_guardMargin hax
        obtain ⟨yFin, g, hg_U, hg_y, hg_inj⟩ :=
          riis_exists_witness_fin U f_all (fun a _ b _ hab => hf_inj hab) ax.b yNat (by omega)
        have hlit_in : (⟨relVar Ψ.sig n hn ax.r (fun t => evalExArg x yFin (ax.args t)), ax.sign⟩ :
            Lit (relVarCount Ψ.sig n)) ∈ instExClause Ψ.sig n hn ax x :=
          List.mem_map.mpr ⟨yFin, mem_allTuples n hn ax.b yFin, rfl⟩
        have hfal := (Clause.falsifiedBy_iff s.assign _).mp hc_fal _ hlit_in
        have hspec := hagree _ (!ax.sign) hfal
        rw [decodeRelVar_relVar] at hspec
        have hg_dom : ∀ z ∈ s.dom, g z = s.emb z := fun z hz => by
          rw [hg_U z (List.mem_append_left _ hz), hf_dom z hz]
        have hg_supp_inj : riisInjOn
            (s.dom ++ (List.finRange (Ψ.sig.arity ax.r)).map (fun t => evalExArg x yFin (ax.args t))) g := by
          intro p hp q hq hpq
          have hmem_U : ∀ z ∈ s.dom ++ (List.finRange (Ψ.sig.arity ax.r)).map
              (fun t => evalExArg x yFin (ax.args t)), z ∈ U ++ (List.finRange ax.b).map yFin := by
            intro z hz
            rcases List.mem_append.mp hz with hzD | hzM
            · exact List.mem_append_left _ (List.mem_append_left _ hzD)
            · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hzM
              dsimp only [evalExArg]
              split_ifs
              · exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
              · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
          exact hg_inj p (hmem_U p hp) q (hmem_U q hq) hpq
        have hval := hspec g hg_dom hg_supp_inj
        have hargs_eq : (fun t => g (evalExArg x yFin (ax.args t))) =
            (fun t => evalExArg (fun i => f_all (x i)) yNat (ax.args t)) := by
          funext t
          dsimp only [evalExArg]
          split_ifs
          · exact hg_U _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
          · exact hg_y _
        rw [hargs_eq, hyNat] at hval
        cases hsgn : ax.sign <;> simp [hsgn] at hval

/-- Concrete `NatMassDelayer` constructed from any `M : InfiniteModelOf Ψ`, yielding an
exponential `2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig))` lower bound on
`relAECNF Ψ n hn`. -/
noncomputable def riisInfiniteModelDelayer (Ψ : RelAEPrinciple) (M : InfiniteModelOf Ψ)
    (n : Nat) (hn : 1 ≤ n) : NatMassDelayer (relAECNF Ψ n hn) 1 where
  State := RiisDelayerState Ψ n
  assignOf := RiisDelayerState.assign
  mass s := 2 ^ (((n - guardMargin Ψ) - s.dom.length) / max 1 (maxArity Ψ.sig))
  Inv := riisDelayerInv Ψ M n hn
  scale_pos := Nat.zero_lt_one
  no_falsified s hs hgt := by
    let step := max 1 (maxArity Ψ.sig)
    have hstep : 0 < step := by dsimp only [step]; omega
    have hpos : 0 < ((n - guardMargin Ψ) - s.dom.length) / step := by
      cases hp : ((n - guardMargin Ψ) - s.dom.length) / step with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    have hle_step : step ≤ (n - guardMargin Ψ) - s.dom.length := by
      by_contra hlt
      have : ((n - guardMargin Ψ) - s.dom.length) / step = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
      omega
    exact riis_no_falsified Ψ M n hn s hs (by omega)
  move s hs hgt v hv := by
    classical
    let step := max 1 (maxArity Ψ.sig)
    have hstep : 0 < step := by dsimp only [step]; omega
    have hpos : 0 < ((n - guardMargin Ψ) - s.dom.length) / step := by
      cases hp : ((n - guardMargin Ψ) - s.dom.length) / step with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    have hle_step : step ≤ (n - guardMargin Ψ) - s.dom.length := by
      by_contra hlt
      have : ((n - guardMargin Ψ) - s.dom.length) / step = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
      omega
    obtain ⟨hnd, hinj, hagree⟩ := hs
    cases hdec : decodeRelVar Ψ.sig n hn v with
    | none =>
        left
        refine ⟨⟨assignSet s.assign v false, s.dom, s.emb⟩, ⟨hnd, hinj, ?_⟩, rfl, Nat.le_refl _⟩
        intro u val huv
        dsimp only at huv
        by_cases huv_eq : u = v
        · subst huv_eq; rw [assignSet_self] at huv
          have hb : val = false := (Option.some.inj huv).symm
          rw [hdec]; exact hb
        · rw [assignSet_ne _ huv_eq] at huv
          exact hagree u val huv
    | some rt =>
        rcases rt with ⟨r, tuple⟩
        let supp := (List.finRange (Ψ.sig.arity r)).map tuple
        let ExtOk (f : Fin n → Nat) : Prop :=
          (∀ x ∈ s.dom, f x = s.emb x) ∧ riisInjOn (s.dom ++ supp) f
        have hforce_inv : ∀ b : Bool,
            (∀ f : Fin n → Nat, ExtOk f → M.interp r (fun t => f (tuple t)) = b) →
            riisDelayerInv Ψ M n hn ⟨assignSet s.assign v b, s.dom, s.emb⟩ := by
          intro b hb
          refine ⟨hnd, hinj, ?_⟩
          intro u val huv
          dsimp only at huv
          by_cases huv_eq : u = v
          · subst huv_eq; rw [assignSet_self] at huv
            obtain rfl := Option.some.inj huv
            rw [hdec]
            intro f hf_dom hf_inj
            exact hb f ⟨hf_dom, hf_inj⟩
          · rw [assignSet_ne _ huv_eq] at huv
            exact hagree u val huv
        by_cases hT : ∀ f : Fin n → Nat, ExtOk f → M.interp r (fun t => f (tuple t)) = true
        · right; left
          exact ⟨⟨assignSet s.assign v true, s.dom, s.emb⟩, hforce_inv true hT, rfl, Nat.le_refl _⟩
        · by_cases hF : ∀ f : Fin n → Nat, ExtOk f → M.interp r (fun t => f (tuple t)) = false
          · left
            exact ⟨⟨assignSet s.assign v false, s.dom, s.emb⟩, hforce_inv false hF, rfl, Nat.le_refl _⟩
          · right; right
            have hf0_ex : ∃ f : Fin n → Nat, ExtOk f ∧ M.interp r (fun t => f (tuple t)) = false := by
              by_contra hnone
              apply hT
              intro f hf
              cases hm : M.interp r (fun t => f (tuple t))
              · exact False.elim (hnone ⟨f, hf, hm⟩)
              · rfl
            have hf1_ex : ∃ f : Fin n → Nat, ExtOk f ∧ M.interp r (fun t => f (tuple t)) = true := by
              by_contra hnone
              apply hF
              intro f hf
              cases hm : M.interp r (fun t => f (tuple t))
              · rfl
              · exact False.elim (hnone ⟨f, hf, hm⟩)
            obtain ⟨f₀, hf₀_ok, hf₀_val⟩ := hf0_ex
            obtain ⟨f₁, hf₁_ok, hf₁_val⟩ := hf1_ex
            let dom' := dedupLits (s.dom ++ supp)
            have hdom'_nd : dom'.Nodup := nodup_dedupLits _
            have hdom'_sub : ∀ z ∈ dom', z ∈ s.dom ++ supp := fun z hz => mem_dedupLits.mp hz
            have hsupp_sub : ∀ z ∈ s.dom ++ supp, z ∈ dom' := fun z hz => mem_dedupLits.mpr hz
            have hsplit_inv : ∀ (b : Bool) (fb : Fin n → Nat), ExtOk fb →
                M.interp r (fun t => fb (tuple t)) = b →
                riisDelayerInv Ψ M n hn ⟨assignSet s.assign v b, dom', fb⟩ := by
              intro b fb hfb_ok hfb_val
              refine ⟨hdom'_nd, fun x hx y hy hxy => hfb_ok.2 x (hdom'_sub x hx) y (hdom'_sub y hy) hxy, ?_⟩
              intro u val huv
              dsimp only at huv
              by_cases huv_eq : u = v
              · subst huv_eq; rw [assignSet_self] at huv
                obtain rfl := Option.some.inj huv
                rw [hdec]
                intro g hg_dom _
                have hargs : (fun t => g (tuple t)) = (fun t => fb (tuple t)) := by
                  funext t
                  exact hg_dom (tuple t) (hsupp_sub _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)))
                rw [hargs]; exact hfb_val
              · rw [assignSet_ne _ huv_eq] at huv
                have hold := hagree u val huv
                cases hdecu : decodeRelVar Ψ.sig n hn u with
                | none => rw [hdecu] at hold; exact hold
                | some rt' =>
                    rw [hdecu] at hold
                    rcases rt' with ⟨r', tuple'⟩
                    intro g hg_dom hg_inj
                    refine hold g (fun z hz => by
                      rw [hg_dom z (hsupp_sub z (List.mem_append_left _ hz))]
                      exact hfb_ok.1 z hz) (fun x hx y hy hxy => ?_)
                    have hmem_new : ∀ z ∈ s.dom ++ (List.finRange (Ψ.sig.arity r')).map tuple',
                        z ∈ dom' ++ (List.finRange (Ψ.sig.arity r')).map tuple' := fun z hz => by
                      rcases List.mem_append.mp hz with hzD | hzM
                      · exact List.mem_append_left _ (hsupp_sub z (List.mem_append_left _ hzD))
                      · exact List.mem_append_right _ hzM
                    exact hg_inj x (hmem_new x hx) y (hmem_new y hy) hxy
            let s₀ : RiisDelayerState Ψ n := ⟨assignSet s.assign v false, dom', f₀⟩
            let s₁ : RiisDelayerState Ψ n := ⟨assignSet s.assign v true, dom', f₁⟩
            have hdom'_len : dom'.length ≤ s.dom.length + step := by
              have hle1 : dom'.length ≤ (s.dom ++ supp).length := length_dedupLits_le _
              have hsupp_len : supp.length ≤ step := by
                dsimp only [supp, step]
                rw [List.length_map, List.length_finRange]
                exact Nat.le_trans (arity_le_maxArity Ψ.sig r) (Nat.le_max_right _ _)
              rw [List.length_append] at hle1
              omega
            have hdiv_step : ((n - guardMargin Ψ) - s.dom.length) / step - 1 ≤
                ((n - guardMargin Ψ) - dom'.length) / step := by
              have hsub_ge : ((n - guardMargin Ψ) - s.dom.length) - step ≤
                  (n - guardMargin Ψ) - dom'.length := by omega
              have hdiv_ge := Nat.div_le_div_right (c := step) hsub_ge
              have hdiv_eq : ((n - guardMargin Ψ) - s.dom.length) / step =
                  (((n - guardMargin Ψ) - s.dom.length) - step) / step + 1 := by
                have hadd : ((n - guardMargin Ψ) - s.dom.length) - step + step =
                    (n - guardMargin Ψ) - s.dom.length := Nat.sub_add_cancel hle_step
                calc ((n - guardMargin Ψ) - s.dom.length) / step
                    = ((((n - guardMargin Ψ) - s.dom.length) - step) + step) / step :=
                        congrArg (· / step) hadd.symm
                  _ = (((n - guardMargin Ψ) - s.dom.length) - step) / step + 1 :=
                        Nat.add_div_right _ hstep
              rw [hdiv_eq, Nat.add_sub_cancel]
              exact hdiv_ge
            have hpow_le : 2 ^ (((n - guardMargin Ψ) - s.dom.length) / step - 1) ≤
                2 ^ (((n - guardMargin Ψ) - dom'.length) / step) :=
              Nat.pow_le_pow_right Nat.zero_lt_two hdiv_step
            have hpow_split : 2 ^ (((n - guardMargin Ψ) - s.dom.length) / step) =
                2 ^ (((n - guardMargin Ψ) - s.dom.length) / step - 1) +
                2 ^ (((n - guardMargin Ψ) - s.dom.length) / step - 1) := by
              have hp : ((n - guardMargin Ψ) - s.dom.length) / step =
                  (((n - guardMargin Ψ) - s.dom.length) / step - 1) + 1 := by omega
              conv_lhs => rw [hp, Nat.pow_succ]
              omega
            refine ⟨s₀, s₁, hsplit_inv false f₀ hf₀_ok hf₀_val, hsplit_inv true f₁ hf₁_ok hf₁_val,
              rfl, rfl, ?_⟩
            change 2 ^ (((n - guardMargin Ψ) - s.dom.length) / step) ≤
              2 ^ (((n - guardMargin Ψ) - dom'.length) / step) +
              2 ^ (((n - guardMargin Ψ) - dom'.length) / step)
            omega

/-- **Riis (2001) Infinite-Model Exponential `TreeRes` Lower Bound:**
Whenever `Ψ : RelAEPrinciple` admits an infinite model `M : InfiniteModelOf Ψ` over `ℕ`,
every `TreeResProof (relAECNF Ψ n hn)` (`1 ≤ n`) has at least
`2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig))` leaves and size (`2^{Ω(n)}`). -/
theorem infinite_model_implies_exp_treeRes (Ψ : RelAEPrinciple) (M : InfiniteModelOf Ψ)
    (n : Nat) (hn : 1 ≤ n) (t : TreeResProof (relAECNF Ψ n hn)) :
    2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.leaves ∧
    2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.size := by
  let s₀ : RiisDelayerState Ψ n := ⟨emptyAssign (relVarCount Ψ.sig n), [], fun _ => 0⟩
  have hs₀ : (riisInfiniteModelDelayer Ψ M n hn).Inv s₀ :=
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hmass : 2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) * 1 ≤
      (riisInfiniteModelDelayer Ψ M n hn).mass s₀ := by
    dsimp only [riisInfiniteModelDelayer, s₀, List.length_nil]
    rw [Nat.sub_zero, Nat.mul_one]
  exact natMassDelayer_treeRes_lower_bound (riisInfiniteModelDelayer Ψ M n hn) t s₀
    (2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig))) hs₀ rfl hmass

/-! ## Section 3: Skolem–Herbrand Term Universe, Compactness, and Polynomial/Constant `TreeRes` -/

/-- Ground Skolem–Herbrand terms over constants `const k` and Skolem functions `sk idx args j`. -/
inductive SkTerm where
  | const (k : Nat)
  | sk (idx : Nat) (args : List SkTerm) (j : Nat)
  deriving Repr

mutual
  /-- Explicit decidable equality on nested inductive `SkTerm`. -/
  def SkTerm.decEq : (t₁ t₂ : SkTerm) → Decidable (t₁ = t₂)
    | .const k₁, .const k₂ =>
        if h : k₁ = k₂ then isTrue (by subst h; rfl)
        else isFalse (by intro heq; cases heq; exact h rfl)
    | .const _, .sk _ _ _ => isFalse (by intro h; cases h)
    | .sk _ _ _, .const _ => isFalse (by intro h; cases h)
    | .sk i₁ a₁ j₁, .sk i₂ a₂ j₂ =>
        if hi : i₁ = i₂ then
          if hj : j₁ = j₂ then
            match SkTerm.listDecEq a₁ a₂ with
            | isTrue ha => isTrue (by subst hi hj ha; rfl)
            | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
          else isFalse (by intro h; cases h; exact hj rfl)
        else isFalse (by intro h; cases h; exact hi rfl)

  /-- Explicit decidable equality on lists of `SkTerm`. -/
  def SkTerm.listDecEq : (l₁ l₂ : List SkTerm) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match SkTerm.decEq x y, SkTerm.listDecEq xs ys with
        | isTrue hx, isTrue hxs => isTrue (by subst hx hxs; rfl)
        | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
end

/-- Decidable equality instance for `SkTerm`. -/
instance : DecidableEq SkTerm := SkTerm.decEq

/-- Ground Skolem–Herbrand atom: either relational `rel r args` or equality `eq t₁ t₂`. -/
inductive SkAtom (Ψ : RelAEPrinciple) where
  | rel (r : Fin Ψ.sig.numRels) (args : List SkTerm)
  | eq (t₁ t₂ : SkTerm)
  deriving DecidableEq

/-- Signed ground Skolem–Herbrand literal. -/
structure SkLit (Ψ : RelAEPrinciple) where
  atom : SkAtom Ψ
  sign : Bool
  deriving DecidableEq

/-- Ground Skolem–Herbrand clause. -/
abbrev SkClause (Ψ : RelAEPrinciple) := List (SkLit Ψ)

private def evalSkLit {Ψ : RelAEPrinciple} (v : SkAtom Ψ → Bool) (l : SkLit Ψ) : Bool :=
  v l.atom == l.sign

private def evalSkClause {Ψ : RelAEPrinciple} (v : SkAtom Ψ → Bool) (c : SkClause Ψ) : Bool :=
  c.any (evalSkLit v)

private def listProdTuples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun a => (listProdTuples xs k).map (a :: ·)

private theorem mem_listProdTuples_iff {α : Type} {xs : List α} :
    ∀ {k : Nat} {ys : List α}, ys ∈ listProdTuples xs k ↔ ys.length = k ∧ ∀ y ∈ ys, y ∈ xs
  | 0, [] => by simp [listProdTuples]
  | 0, _ :: _ => by simp [listProdTuples]
  | k + 1, [] => by simp [listProdTuples]
  | k + 1, y :: ys => by
      simp only [listProdTuples, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨a, ha, zs, hzs, rfl, rfl⟩
        obtain ⟨hlen, hmem⟩ := (mem_listProdTuples_iff (k := k)).mp hzs
        refine ⟨by simp [hlen], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha
        · exact hmem z hz'
      · intro ⟨hlen, hmem⟩
        refine ⟨y, hmem y List.mem_cons_self, ys, (mem_listProdTuples_iff (k := k)).mpr ?_, rfl, rfl⟩
        exact ⟨by simp only [List.length_cons] at hlen; omega,
          fun z hz => hmem z (List.mem_cons_of_mem y hz)⟩

private def skAppsFromTerms (Ψ : RelAEPrinciple) (prev : List SkTerm) :
    List (Nat × List SkTerm) :=
  Ψ.exAxioms.zipIdx.flatMap fun ⟨ax, idx⟩ =>
    (listProdTuples prev ax.a).map fun args => (idx, args)

private def skTermsLayer (Ψ : RelAEPrinciple) (m : Nat) : Nat → List SkTerm
  | 0 => (List.range m).map SkTerm.const
  | d + 1 =>
      let prev := skTermsLayer Ψ m d
      prev ++ (skAppsFromTerms Ψ prev).flatMap fun ⟨idx, args⟩ =>
        let b := match Ψ.exAxioms[idx]? with | some ax => ax.b | none => 0
        (List.range b).map fun j => SkTerm.sk idx args j

private def skAppsUpTo (Ψ : RelAEPrinciple) (m : Nat) : Nat → List (Nat × List SkTerm)
  | 0 => []
  | d + 1 => skAppsUpTo Ψ m d ++ skAppsFromTerms Ψ (skTermsLayer Ψ m d)

private theorem skTermsLayer_mono_d (Ψ : RelAEPrinciple) (m : Nat) :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → ∀ t ∈ skTermsLayer Ψ m d₁, t ∈ skTermsLayer Ψ m d₂ := by
  intro d₁ d₂ hle t ht
  induction hle with
  | refl => exact ht
  | step _ ih => exact List.mem_append_left _ ih

private theorem skTermsLayer_mono_m (Ψ : RelAEPrinciple) :
    ∀ (d : Nat) {m₁ m₂ : Nat}, m₁ ≤ m₂ → ∀ t ∈ skTermsLayer Ψ m₁ d, t ∈ skTermsLayer Ψ m₂ d
  | 0, m₁, m₂, hm, t, ht => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hi
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  | d + 1, m₁, m₂, hm, t, ht => by
      rcases List.mem_append.mp ht with ht' | ht'
      · exact List.mem_append_left _ (skTermsLayer_mono_m Ψ d hm t ht')
      · refine List.mem_append_right _ ?_
        obtain ⟨⟨idx, args⟩, happ, hj⟩ := List.mem_flatMap.mp ht'
        refine List.mem_flatMap.mpr ⟨⟨idx, args⟩, ?_, hj⟩
        obtain ⟨⟨ax, idx'⟩, hax, hargs⟩ := List.mem_flatMap.mp happ
        obtain ⟨args', hargs', heq⟩ := List.mem_map.mp hargs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine List.mem_flatMap.mpr ⟨⟨ax, idx'⟩, hax, List.mem_map.mpr ⟨args', ?_, rfl⟩⟩
        obtain ⟨hlen, hmem⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs'
        exact (mem_listProdTuples_iff (k := ax.a)).mpr
          ⟨hlen, fun z hz => skTermsLayer_mono_m Ψ d hm z (hmem z hz)⟩

private def skTermDepth : SkTerm → Nat
  | .const _ => 0
  | .sk _ args _ => 1 + (args.map skTermDepth).foldl max 0

private def skTermMaxConst : SkTerm → Nat
  | .const k => k + 1
  | .sk _ args _ => (args.map skTermMaxConst).foldl max 0

private def skUnivClause (Ψ : RelAEPrinciple) (uc : UnivClause Ψ.sig)
    (ρ : List SkTerm) : SkClause Ψ :=
  uc.lits.map fun
    | .rel r args sign =>
        ⟨.rel r (List.ofFn fun t => ρ.getD (args t).val (.const 0)), sign⟩
    | .eq i j sign =>
        ⟨.eq (ρ.getD i.val (.const 0)) (ρ.getD j.val (.const 0)), sign⟩

private def skExClause (Ψ : RelAEPrinciple) (ax : ExAxiom Ψ.sig) (idx : Nat)
    (x : List SkTerm) : SkClause Ψ :=
  [⟨.rel ax.r (List.ofFn fun t =>
      if (ax.args t).val < ax.a then x.getD (ax.args t).val (.const 0)
      else .sk idx x ((ax.args t).val - ax.a)), ax.sign⟩]

private def skCongrClause (Ψ : RelAEPrinciple) (r : Fin Ψ.sig.numRels)
    (ts ss : List SkTerm) : SkClause Ψ :=
  (List.finRange (Ψ.sig.arity r)).map (fun i =>
    ⟨.eq (ts.getD i.val (.const 0)) (ss.getD i.val (.const 0)), false⟩) ++
  [⟨.rel r ts, false⟩, ⟨.rel r ss, true⟩]

private def skTheoryOver (Ψ : RelAEPrinciple) (m : Nat) (termsBase termsAll : List SkTerm) :
    List (SkClause Ψ) :=
  -- Universal axiom ground instances
  (Ψ.univClauses.flatMap fun uc =>
    (listProdTuples termsAll uc.d).map (skUnivClause Ψ uc)) ++
  -- Skolem existential witness clauses (over `termsBase`, producing witnesses in `termsAll`)
  (Ψ.exAxioms.zipIdx.flatMap fun ⟨ax, idx⟩ =>
    (listProdTuples termsBase ax.a).map fun x => skExClause Ψ ax idx x) ++
  -- Equality reflexivity, symmetry, transitivity
  (termsAll.map fun t => [⟨.eq t t, true⟩]) ++
  (termsAll.flatMap fun t => termsAll.map fun s => [⟨.eq t s, false⟩, ⟨.eq s t, true⟩]) ++
  (termsAll.flatMap fun t => termsAll.flatMap fun s => termsAll.map fun u =>
    [⟨.eq t s, false⟩, ⟨.eq s u, false⟩, ⟨.eq t u, true⟩]) ++
  -- Relation congruence
  ((List.finRange Ψ.sig.numRels).flatMap fun r =>
    (listProdTuples termsAll (Ψ.sig.arity r)).flatMap fun ts =>
      (listProdTuples termsAll (Ψ.sig.arity r)).map fun ss => skCongrClause Ψ r ts ss) ++
  -- Constant distinctness `c_i ≠ c_j` for `i < j < m`
  ((List.range m).flatMap fun i =>
    ((List.range m).filter (fun j => decide (i < j))).map fun j =>
      [⟨.eq (.const i) (.const j), false⟩])

/-- Ground Skolem–Herbrand clause set at stage `K`: constants `c_0..c_{K-1}`, Skolem witness
axioms over depth `≤ K`, and universal/equality/congruence instances over depth `≤ K + 1`. -/
def skTheoryAt (Ψ : RelAEPrinciple) (K : Nat) : List (SkClause Ψ) :=
  skTheoryOver Ψ K (skTermsLayer Ψ K K) (skTermsLayer Ψ K (K + 1))

/-- Bounded-depth Herbrand / Skolem-instantiation unsatisfiability at stage `K`:
every ground Boolean valuation falsifies at least one clause in `skTheoryAt Ψ K`. -/
def HerbrandInstUnsat (Ψ : RelAEPrinciple) (K : Nat) : Prop :=
  ∀ v : SkAtom Ψ → Bool, ∃ c ∈ skTheoryAt Ψ K, evalSkClause v c = false

private theorem skTheoryAt_mono (Ψ : RelAEPrinciple) :
    ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → ∀ c ∈ skTheoryAt Ψ K₁, c ∈ skTheoryAt Ψ K₂ := by
  intro K₁ K₂ hK c hc
  let B₁ := skTermsLayer Ψ K₁ K₁
  let B₂ := skTermsLayer Ψ K₂ K₂
  let A₁ := skTermsLayer Ψ K₁ (K₁ + 1)
  let A₂ := skTermsLayer Ψ K₂ (K₂ + 1)
  have hB : ∀ t ∈ B₁, t ∈ B₂ := fun t ht =>
    skTermsLayer_mono_d Ψ K₂ hK t (skTermsLayer_mono_m Ψ K₁ hK t ht)
  have hA : ∀ t ∈ A₁, t ∈ A₂ := fun t ht =>
    skTermsLayer_mono_d Ψ K₂ (Nat.add_le_add_right hK 1) t
      (skTermsLayer_mono_m Ψ (K₁ + 1) hK t ht)
  have hprodB : ∀ k xs, xs ∈ listProdTuples B₁ k → xs ∈ listProdTuples B₂ k := by
    intro k xs hxs
    obtain ⟨hlen, hmem⟩ := (mem_listProdTuples_iff (k := k)).mp hxs
    exact (mem_listProdTuples_iff (k := k)).mpr ⟨hlen, fun y hy => hB y (hmem y hy)⟩
  have hprodA : ∀ k xs, xs ∈ listProdTuples A₁ k → xs ∈ listProdTuples A₂ k := by
    intro k xs hxs
    obtain ⟨hlen, hmem⟩ := (mem_listProdTuples_iff (k := k)).mp hxs
    exact (mem_listProdTuples_iff (k := k)).mpr ⟨hlen, fun y hy => hA y (hmem y hy)⟩
  dsimp only [skTheoryAt, skTheoryOver] at hc ⊢
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq] at hc ⊢
  rcases hc with ((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hc7)
  · left; left; left; left; left; left
    obtain ⟨uc, huc, ρ, hρ, rfl⟩ := hc1
    exact ⟨uc, huc, ρ, hprodA _ _ hρ, rfl⟩
  · left; left; left; left; left; right
    obtain ⟨⟨ax, idx⟩, hax, x, hx, rfl⟩ := hc2
    exact ⟨⟨ax, idx⟩, hax, x, hprodB _ _ hx, rfl⟩
  · left; left; left; left; right
    obtain ⟨t, ht, rfl⟩ := hc3
    exact ⟨t, hA t ht, rfl⟩
  · left; left; left; right
    obtain ⟨t, ht, s, hs, rfl⟩ := hc4
    exact ⟨t, hA t ht, s, hA s hs, rfl⟩
  · left; left; right
    obtain ⟨t, ht, s, hs, u, hu, rfl⟩ := hc5
    exact ⟨t, hA t ht, s, hA s hs, u, hA u hu, rfl⟩
  · left; right
    obtain ⟨r, hr, ts, hts, ss, hss, rfl⟩ := hc6
    exact ⟨r, hr, ts, hprodA _ _ hts, ss, hprodA _ _ hss, rfl⟩
  · right
    obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := hc7
    exact ⟨i, by omega, j, ⟨by omega, hij⟩, rfl⟩

private def atomsOfClauses {Ψ : RelAEPrinciple} (cs : List (SkClause Ψ)) : List (SkAtom Ψ) :=
  dedupLits (cs.flatMap fun c => c.map SkLit.atom)

private def atomLayer (Ψ : RelAEPrinciple) : Nat → List (SkAtom Ψ)
  | 0 => atomsOfClauses (skTheoryAt Ψ 0)
  | K + 1 =>
      let prev := atomLayer Ψ K
      prev ++ (atomsOfClauses (skTheoryAt Ψ (K + 1))).filter (fun a => !memBool a prev)

private theorem mem_atomLayer_of_mem_theory (Ψ : RelAEPrinciple) :
    ∀ (K : Nat) {c : SkClause Ψ} {l : SkLit Ψ},
      c ∈ skTheoryAt Ψ K → l ∈ c → l.atom ∈ atomLayer Ψ K
  | 0, c, l, hc, hl => by
      dsimp only [atomLayer, atomsOfClauses]
      exact mem_dedupLits.mpr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
  | K + 1, c, l, hc, hl => by
      dsimp only [atomLayer]
      by_cases hp : l.atom ∈ atomLayer Ψ K
      · exact List.mem_append_left _ hp
      · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
        · exact mem_dedupLits.mpr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
        · cases hm : memBool l.atom (atomLayer Ψ K) with
          | false => rfl
          | true => exact False.elim (hp (memBool_eq_true_iff.mp hm))

private theorem atomLayer_prefix_succ (Ψ : RelAEPrinciple) (K : Nat) :
    ∃ suf : List (SkAtom Ψ), atomLayer Ψ (K + 1) = atomLayer Ψ K ++ suf :=
  ⟨_, rfl⟩

private theorem atomLayer_length_mono (Ψ : RelAEPrinciple) :
    ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → (atomLayer Ψ K₁).length ≤ (atomLayer Ψ K₂).length := by
  intro K₁ K₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step M _ ih =>
      have hleM : (atomLayer Ψ M).length ≤ (atomLayer Ψ (M + 1)).length := by
        dsimp only [atomLayer]; rw [List.length_append]; omega
      exact Nat.le_trans ih hleM

private theorem atomLayer_getElem_mono (Ψ : RelAEPrinciple) :
    ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → ∀ i : Nat, i < (atomLayer Ψ K₁).length →
      let l₁ := atomLayer Ψ K₁
      let l₂ := atomLayer Ψ K₂
      l₁[i]? = l₂[i]? := by
  intro K₁ K₂ hle
  induction hle with
  | refl => intro _ _; rfl
  | @step K' h ih =>
      intro i hi
      have hlen : (atomLayer Ψ K₁).length ≤ (atomLayer Ψ K').length :=
        atomLayer_length_mono Ψ h
      have hi' : i < (atomLayer Ψ K').length := Nat.lt_of_lt_of_le hi hlen
      dsimp only at ih ⊢
      rw [ih i hi]
      dsimp only [atomLayer]
      exact (List.getElem?_append_left hi').symm

private theorem riis_nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have ih := riis_nodup_filter p xs hxs
      dsimp only [List.filter]
      cases hp : p x with
      | false => exact ih
      | true =>
          refine List.nodup_cons.mpr ⟨?_, ih⟩
          intro hmem
          exact hx (List.mem_filter.mp hmem).1

private theorem riis_nodup_append {α : Type} :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ a ∈ l₁, a ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], l₂, _, h₂, _ => h₂
  | x :: xs, l₂, h₁, h₂, hdisj => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h₁
      have hx2 : x ∉ l₂ := hdisj x List.mem_cons_self
      have hdisj' : ∀ a ∈ xs, a ∉ l₂ := fun a ha => hdisj a (List.mem_cons_of_mem x ha)
      refine List.nodup_cons.mpr ⟨?_, riis_nodup_append xs l₂ hxs h₂ hdisj'⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hx h1
      · exact hx2 h2

private theorem atomsOfClauses_nodup {Ψ : RelAEPrinciple} (cs : List (SkClause Ψ)) :
    (atomsOfClauses cs).Nodup := by
  dsimp only [atomsOfClauses]
  exact nodup_dedupLits _

private theorem atomLayer_nodup (Ψ : RelAEPrinciple) :
    ∀ K : Nat, (atomLayer Ψ K).Nodup
  | 0 => atomsOfClauses_nodup (skTheoryAt Ψ 0)
  | K + 1 => by
      have ih := atomLayer_nodup Ψ K
      have hf := riis_nodup_filter (fun a => !memBool a (atomLayer Ψ K))
        (atomsOfClauses (skTheoryAt Ψ (K + 1))) (atomsOfClauses_nodup (skTheoryAt Ψ (K + 1)))
      refine riis_nodup_append _ _ ih hf ?_
      intro a ha_prev ha_fil
      have hnb := (List.mem_filter.mp ha_fil).2
      have hm : memBool a (atomLayer Ψ K) = true := memBool_eq_true_iff.mpr ha_prev
      rw [hm] at hnb
      cases hnb

private theorem riis_nodup_getElem?_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ {i j : Nat} {x : α},
      l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | y :: ys, hnd, 0, 0, _, _, _ => rfl
  | y :: ys, hnd, 0, j + 1, _, hi, hj => by
      obtain ⟨hy, _⟩ := List.nodup_cons.mp hnd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hx_in : y ∈ ys := List.mem_of_getElem? hj
      exact False.elim (hy hx_in)
  | y :: ys, hnd, i + 1, 0, _, hi, hj => by
      obtain ⟨hy, _⟩ := List.nodup_cons.mp hnd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      have hx_in : y ∈ ys := List.mem_of_getElem? hi
      exact False.elim (hy hx_in)
  | y :: ys, hnd, i + 1, j + 1, _, hi, hj => by
      obtain ⟨_, hys⟩ := List.nodup_cons.mp hnd
      simp only [List.getElem?_cons_succ] at hi hj
      exact congrArg Nat.succ (riis_nodup_getElem?_inj ys hys hi hj)

private def RiisAgreeAt (Ψ : RelAEPrinciple) (K m : Nat) (p : List Bool)
    (v : SkAtom Ψ → Bool) : Prop :=
  (∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true) ∧
  let al := atomLayer Ψ K
  ∀ (i : Nat) (_hi : i < m) (_hK : i < al.length),
    v (al[i]) = p.getD i false

private def RiisExtendable (Ψ : RelAEPrinciple) (m : Nat) (p : List Bool) : Prop :=
  p.length = m ∧ ∀ K : Nat, ∃ v : SkAtom Ψ → Bool, RiisAgreeAt Ψ K m p v

private theorem riis_extendable_zero (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) :
    RiisExtendable Ψ 0 [] := by
  refine ⟨rfl, fun K => ?_⟩
  have hK := hnot K
  by_contra hnone
  apply hK
  intro v
  by_contra hsat
  apply hnone
  refine ⟨v, fun c hc => ?_, fun _ hi => by omega⟩
  cases hev : evalSkClause v c with
  | true => rfl
  | false => exact False.elim (hsat ⟨c, hc, hev⟩)

private theorem riis_extendable_step (Ψ : RelAEPrinciple) (m : Nat) (p : List Bool)
    (hex : RiisExtendable Ψ m p) :
    RiisExtendable Ψ (m + 1) (p ++ [false]) ∨ RiisExtendable Ψ (m + 1) (p ++ [true]) := by
  obtain ⟨hlen, hall⟩ := hex
  by_contra hboth
  have h0 : ¬ RiisExtendable Ψ (m + 1) (p ++ [false]) := fun h => hboth (Or.inl h)
  have h1 : ¬ RiisExtendable Ψ (m + 1) (p ++ [true]) := fun h => hboth (Or.inr h)
  have hlen0 : (p ++ [false]).length = m + 1 := by simp [hlen]
  have hlen1 : (p ++ [true]).length = m + 1 := by simp [hlen]
  have ⟨K₀, hK₀⟩ : ∃ K₀ : Nat, ¬ ∃ v, RiisAgreeAt Ψ K₀ (m + 1) (p ++ [false]) v := by
    by_contra hne
    apply h0
    refine ⟨hlen0, fun K => ?_⟩
    by_contra hnone
    exact hne ⟨K, hnone⟩
  have ⟨K₁, hK₁⟩ : ∃ K₁ : Nat, ¬ ∃ v, RiisAgreeAt Ψ K₁ (m + 1) (p ++ [true]) v := by
    by_contra hne
    apply h1
    refine ⟨hlen1, fun K => ?_⟩
    by_contra hnone
    exact hne ⟨K, hnone⟩
  let K := max K₀ K₁
  obtain ⟨v, hvsat, hvag⟩ := hall K
  let alK := atomLayer Ψ K
  let b : Bool := if hm : m < alK.length then v (alK[m]) else false
  have hagree_sub : ∀ (r : Nat) (hr : r ≤ K),
      RiisAgreeAt Ψ r (m + 1) (p ++ [b]) v := by
    intro r hr
    refine ⟨fun c hc => hvsat c (skTheoryAt_mono Ψ hr c hc), fun i him hir => ?_⟩
    let alr := atomLayer Ψ r
    have hiK : i < alK.length :=
      Nat.lt_of_lt_of_le hir (atomLayer_length_mono Ψ hr)
    have hget : alr[i]? = alK[i]? := atomLayer_getElem_mono Ψ hr i hir
    have hget_r : alr[i]? = some (alr[i]) := List.getElem?_eq_getElem hir
    have hget_K : alK[i]? = some (alK[i]) := List.getElem?_eq_getElem hiK
    have hatom_eq : alr[i] = alK[i] := by
      have hsome : some (alr[i]) = some (alK[i]) := by
        rw [← hget_r, ← hget_K]; exact hget
      exact Option.some.inj hsome
    change v (alr[i]) = (p ++ [b]).getD i false
    rw [hatom_eq]
    by_cases him' : i < m
    · rw [hvag i him' hiK]
      have hip : i < p.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hip]
    · have him_eq : i = m := by omega
      subst him_eq
      have hbm : b = v (alK[i]) := by
        dsimp only [b]; split_ifs; rfl
      rw [← hbm]
      have hip : p.length ≤ i := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hip, hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
  cases hb : b with
  | false =>
      have hag := hagree_sub K₀ (Nat.le_max_left K₀ K₁)
      rw [hb] at hag
      exact hK₀ ⟨v, hag⟩
  | true =>
      have hag := hagree_sub K₁ (Nat.le_max_right K₀ K₁)
      rw [hb] at hag
      exact hK₁ ⟨v, hag⟩

private noncomputable def riisPrefSeq (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) :
    (m : Nat) → { p : List Bool // RiisExtendable Ψ m p }
  | 0 => ⟨[], riis_extendable_zero Ψ hnot⟩
  | m + 1 =>
      let prev := riisPrefSeq Ψ hnot m
      letI : Decidable (RiisExtendable Ψ (m + 1) (prev.1 ++ [false])) :=
        Classical.propDecidable _
      if h : RiisExtendable Ψ (m + 1) (prev.1 ++ [false]) then
        ⟨prev.1 ++ [false], h⟩
      else
        ⟨prev.1 ++ [true], (riis_extendable_step Ψ m prev.1 prev.2).resolve_left h⟩

private theorem riisPrefSeq_succ_eq (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) (m : Nat) :
    ∃ b : Bool, (riisPrefSeq Ψ hnot (m + 1)).1 = (riisPrefSeq Ψ hnot m).1 ++ [b] := by
  dsimp only [riisPrefSeq]
  split_ifs
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem riisPrefSeq_getD_mono (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) :
    ∀ {m₁ m₂ i : Nat}, m₁ ≤ m₂ → i < m₁ →
      (riisPrefSeq Ψ hnot m₁).1.getD i false = (riisPrefSeq Ψ hnot m₂).1.getD i false := by
  intro m₁ m₂ i hle hi
  induction hle with
  | refl => rfl
  | @step m' h ih =>
      obtain ⟨b, hb⟩ := riisPrefSeq_succ_eq Ψ hnot m'
      rw [hb]
      have hlen : (riisPrefSeq Ψ hnot m').1.length = m' := (riisPrefSeq Ψ hnot m').2.1
      have him : i < (riisPrefSeq Ψ hnot m').1.length := by
        rw [hlen]; exact Nat.lt_of_lt_of_le hi h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left him] at ih ⊢
      exact ih

private noncomputable def riisInfVal (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) (a : SkAtom Ψ) : Bool :=
  letI : Decidable (∃ p : Nat × Nat,
      let al := atomLayer Ψ p.1
      p.2 < al.length ∧ al[p.2]? = some a) := Classical.propDecidable _
  if h : ∃ p : Nat × Nat,
      let al := atomLayer Ψ p.1
      p.2 < al.length ∧ al[p.2]? = some a then
    let p := Classical.choose h
    (riisPrefSeq Ψ hnot (p.2 + 1)).1.getD p.2 false
  else false

private theorem riisInfVal_sat (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) :
    ∀ (K : Nat), ∀ c ∈ skTheoryAt Ψ K, evalSkClause (riisInfVal Ψ hnot) c = true := by
  intro K c hc
  let alK := atomLayer Ψ K
  let M := alK.length
  obtain ⟨v, hvsat, hvag⟩ := (riisPrefSeq Ψ hnot M).2.2 K
  have hagree_lit : ∀ l ∈ c, riisInfVal Ψ hnot l.atom = v l.atom := by
    intro l hl
    have hin : l.atom ∈ alK := mem_atomLayer_of_mem_theory Ψ K hc hl
    obtain ⟨i₀, hi₀, heq₀⟩ := List.mem_iff_getElem.mp hin
    have hget₀ : alK[i₀]? = some l.atom :=
      (List.getElem?_eq_getElem hi₀).trans (congrArg some heq₀)
    have hex : ∃ p : Nat × Nat,
        let alp := atomLayer Ψ p.1
        p.2 < alp.length ∧ alp[p.2]? = some l.atom := ⟨⟨K, i₀⟩, hi₀, hget₀⟩
    dsimp only [riisInfVal]
    simp only [hex, ↓reduceDIte]
    let p := Classical.choose hex
    have hp : let alp := atomLayer Ψ p.1; p.2 < alp.length ∧ alp[p.2]? = some l.atom :=
      Classical.choose_spec hex
    let Kmax := max K p.1
    let alMax := atomLayer Ψ Kmax
    have h0max : alMax[i₀]? = some l.atom := by
      have hm := atomLayer_getElem_mono Ψ (Nat.le_max_left K p.1) i₀ hi₀
      dsimp only at hm
      exact hm.symm.trans hget₀
    have hpmax : alMax[p.2]? = some l.atom := by
      have hm := atomLayer_getElem_mono Ψ (Nat.le_max_right K p.1) p.2 hp.1
      dsimp only at hm
      exact hm.symm.trans hp.2
    have hidx : p.2 = i₀ :=
      riis_nodup_getElem?_inj alMax (atomLayer_nodup Ψ Kmax) hpmax h0max
    have hi₀M : i₀ < M := hi₀
    have hpre := riisPrefSeq_getD_mono Ψ hnot (m₁ := i₀ + 1) (m₂ := M) (i := i₀) hi₀M (Nat.lt_succ_self i₀)
    change (riisPrefSeq Ψ hnot (p.2 + 1)).1.getD p.2 false = v l.atom
    rw [hidx, hpre, ← heq₀]
    exact (hvag i₀ hi₀M hi₀).symm
  have hcl : evalSkClause v c = true := hvsat c hc
  obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hcl
  refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
  dsimp only [evalSkLit] at hlev ⊢
  rw [hagree_lit l hl]
  exact hlev

private def cumTerms (Ψ : RelAEPrinciple) : Nat → List SkTerm
  | 0 => [.const 0]
  | K + 1 => cumTerms Ψ K ++ skTermsLayer Ψ (K + 1) (K + 1)

private theorem const_zero_mem_skTermsLayer (Ψ : RelAEPrinciple) (m d : Nat) (hm : 1 ≤ m) :
    SkTerm.const 0 ∈ skTermsLayer Ψ m d := by
  have h0 : SkTerm.const 0 ∈ skTermsLayer Ψ m 0 := by
    dsimp only [skTermsLayer]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hm, rfl⟩
  exact skTermsLayer_mono_d Ψ m (Nat.zero_le d) _ h0

private theorem const_mem_skTermsLayer (Ψ : RelAEPrinciple) (m k : Nat) (hk : k < m) :
    SkTerm.const k ∈ skTermsLayer Ψ m m := by
  have h0 : SkTerm.const k ∈ skTermsLayer Ψ m 0 := by
    dsimp only [skTermsLayer]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  exact skTermsLayer_mono_d Ψ m (Nat.zero_le m) _ h0

private theorem cumTerms_length_gt (Ψ : RelAEPrinciple) :
    ∀ K : Nat, K < (cumTerms Ψ K).length
  | 0 => by dsimp only [cumTerms]; simp
  | K + 1 => by
      have ih := cumTerms_length_gt Ψ K
      have hne : (skTermsLayer Ψ (K + 1) (K + 1)).length ≥ 1 := by
        have hmem := const_zero_mem_skTermsLayer Ψ (K + 1) (K + 1) (by omega)
        cases hL : skTermsLayer Ψ (K + 1) (K + 1) with
        | nil => rw [hL] at hmem; cases hmem
        | cons _ _ => simp
      dsimp only [cumTerms]
      rw [List.length_append]
      omega

private theorem cumTerms_length_mono (Ψ : RelAEPrinciple) :
    ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → (cumTerms Ψ K₁).length ≤ (cumTerms Ψ K₂).length := by
  intro K₁ K₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step M _ ih =>
      have : (cumTerms Ψ M).length ≤ (cumTerms Ψ (M + 1)).length := by
        dsimp only [cumTerms]; rw [List.length_append]; omega
      exact Nat.le_trans ih this

private theorem cumTerms_getElem?_mono (Ψ : RelAEPrinciple) :
    ∀ {K₁ K₂ : Nat}, K₁ ≤ K₂ → ∀ i : Nat, i < (cumTerms Ψ K₁).length →
      let c₁ := cumTerms Ψ K₁
      let c₂ := cumTerms Ψ K₂
      c₁[i]? = c₂[i]? := by
  intro K₁ K₂ hle
  induction hle with
  | refl => intro _ _; rfl
  | @step M h ih =>
      intro i hi
      have hlen : (cumTerms Ψ K₁).length ≤ (cumTerms Ψ M).length := cumTerms_length_mono Ψ h
      have hiM : i < (cumTerms Ψ M).length := Nat.lt_of_lt_of_le hi hlen
      dsimp only at ih ⊢
      rw [ih i hi]
      dsimp only [cumTerms]
      exact (List.getElem?_append_left hiM).symm

private theorem cumTerms_mem_layer (Ψ : RelAEPrinciple) :
    ∀ (K : Nat) (t : SkTerm), t ∈ cumTerms Ψ K →
      t ∈ skTermsLayer Ψ (max K 1) (max K 1)
  | 0, t, ht => by
      dsimp only [cumTerms] at ht
      rcases List.mem_singleton.mp ht with rfl
      exact const_zero_mem_skTermsLayer Ψ 1 1 (Nat.le_refl 1)
  | K + 1, t, ht => by
      dsimp only [cumTerms] at ht
      have hmax : max (K + 1) 1 = K + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le K))
      rw [hmax]
      rcases List.mem_append.mp ht with hprev | hcur
      · have ih := cumTerms_mem_layer Ψ K t hprev
        have hm1 : max K 1 ≤ K + 1 := by omega
        exact skTermsLayer_mono_d Ψ (K + 1) hm1 t (skTermsLayer_mono_m Ψ (max K 1) hm1 t ih)
      · exact hcur

private def enumTerm (Ψ : RelAEPrinciple) (n : Nat) : SkTerm :=
  (cumTerms Ψ n).getD n (.const 0)

private theorem enumTerm_mem_layer (Ψ : RelAEPrinciple) (n : Nat) :
    enumTerm Ψ n ∈ skTermsLayer Ψ (max n 1) (max n 1) := by
  let ctn := cumTerms Ψ n
  have hn : n < ctn.length := cumTerms_length_gt Ψ n
  have hmem : ctn[n] ∈ ctn := List.getElem_mem hn
  have heq : enumTerm Ψ n = ctn[n] := by
    dsimp only [enumTerm, ctn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  rw [heq]
  exact cumTerms_mem_layer Ψ n _ hmem

private theorem exists_enumTerm_of_mem_layer (Ψ : RelAEPrinciple) (K : Nat) (hK : 1 ≤ K)
    (t : SkTerm) (ht : t ∈ skTermsLayer Ψ K K) :
    ∃ n : Nat, enumTerm Ψ n = t := by
  have hmem : t ∈ cumTerms Ψ K := by
    cases K with
    | zero => omega
    | succ k => exact List.mem_append_right _ ht
  let ctK := cumTerms Ψ K
  obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.mp hmem
  have hget : ctK[n]? = some t := (List.getElem?_eq_getElem hn).trans (congrArg some heq)
  refine ⟨n, ?_⟩
  let M := max n K
  let ctn := cumTerms Ψ n
  let ctM := cumTerms Ψ M
  have hgetM₁ : ctn[n]? = ctM[n]? :=
    cumTerms_getElem?_mono Ψ (Nat.le_max_left n K) n (cumTerms_length_gt Ψ n)
  have hgetM₂ : ctK[n]? = ctM[n]? :=
    cumTerms_getElem?_mono Ψ (Nat.le_max_right n K) n hn
  have hget_n : ctn[n]? = some t := hgetM₁.trans (hgetM₂.symm.trans hget)
  dsimp only [enumTerm]
  change ctn.getD n (.const 0) = t
  rw [List.getD_eq_getElem?_getD, hget_n, Option.getD_some]

private theorem vEq_refl {Ψ : RelAEPrinciple} {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    {K : Nat} {t : SkTerm} (ht : t ∈ skTermsLayer Ψ K (K + 1)) :
    v (.eq t t) = true := by
  have hcl : [⟨.eq t t, true⟩] ∈ skTheoryAt Ψ K := by
    dsimp only [skTheoryAt, skTheoryOver]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hsat := hv K [⟨.eq t t, true⟩] hcl
  simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit] at hsat
  exact beq_iff_eq.mp hsat

private theorem vEq_symm {Ψ : RelAEPrinciple} {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    {K : Nat} {t s : SkTerm} (ht : t ∈ skTermsLayer Ψ K (K + 1))
    (hs : s ∈ skTermsLayer Ψ K (K + 1)) (hts : v (.eq t s) = true) :
    v (.eq s t) = true := by
  have hcl : [⟨.eq t s, false⟩, ⟨.eq s t, true⟩] ∈ skTheoryAt Ψ K := by
    dsimp only [skTheoryAt, skTheoryOver]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨s, hs, rfl⟩⟩
  have hsat := hv K _ hcl
  simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit, hts] at hsat
  have hbeq : (true == false) = false := rfl
  rw [hbeq, Bool.false_or] at hsat
  exact beq_iff_eq.mp hsat

private theorem vEq_trans {Ψ : RelAEPrinciple} {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    {K : Nat} {t s u : SkTerm} (ht : t ∈ skTermsLayer Ψ K (K + 1))
    (hs : s ∈ skTermsLayer Ψ K (K + 1)) (hu : u ∈ skTermsLayer Ψ K (K + 1))
    (hts : v (.eq t s) = true) (hsu : v (.eq s u) = true) :
    v (.eq t u) = true := by
  have hcl : [⟨.eq t s, false⟩, ⟨.eq s u, false⟩, ⟨.eq t u, true⟩] ∈ skTheoryAt Ψ K := by
    dsimp only [skTheoryAt, skTheoryOver]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨u, hu, rfl⟩⟩⟩
  have hsat := hv K _ hcl
  simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit, hts, hsu] at hsat
  have hbeq : (true == false) = false := rfl
  rw [hbeq, Bool.false_or, Bool.false_or] at hsat
  exact beq_iff_eq.mp hsat

private theorem vEq_const_ne {Ψ : RelAEPrinciple} {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    {i j : Nat} (hne : i ≠ j) :
    v (.eq (.const i) (.const j)) = false := by
  have hlt : ∀ a b : Nat, a < b → v (.eq (.const a) (.const b)) = false := by
    intro a b hab
    let K := b + 1
    have hcl : [⟨.eq (.const a) (.const b), false⟩] ∈ skTheoryAt Ψ K := by
      dsimp only [skTheoryAt, skTheoryOver]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩)
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        decide_eq_true hab⟩, rfl⟩
    have hsat := hv K _ hcl
    simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit] at hsat
    cases hval : v (.eq (.const a) (.const b)) with
    | false => rfl
    | true => rw [hval] at hsat; cases hsat
  cases Nat.lt_or_gt_of_ne hne with
  | inl hab => exact hlt i j hab
  | inr hba =>
      cases hval : v (.eq (.const i) (.const j)) with
      | false => rfl
      | true =>
          let K := max i j + 1
          have hi : SkTerm.const i ∈ skTermsLayer Ψ K (K + 1) :=
            skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ (const_mem_skTermsLayer Ψ K i (by omega))
          have hj : SkTerm.const j ∈ skTermsLayer Ψ K (K + 1) :=
            skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ (const_mem_skTermsLayer Ψ K j (by omega))
          have hsym := vEq_symm hv hi hj hval
          rw [hlt j i hba] at hsym
          cases hsym

private theorem v_congr {Ψ : RelAEPrinciple} {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    {K : Nat} (r : Fin Ψ.sig.numRels) (ts ss : List SkTerm)
    (hts : ts ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r))
    (hss : ss ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r))
    (heq : ∀ i : Fin (Ψ.sig.arity r),
      v (.eq (ts.getD i.val (.const 0)) (ss.getD i.val (.const 0))) = true) :
    v (.rel r ts) = v (.rel r ss) := by
  have h1 : ∀ a b : List SkTerm,
      a ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r) →
      b ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r) →
      (∀ i : Fin (Ψ.sig.arity r),
        v (.eq (a.getD i.val (.const 0)) (b.getD i.val (.const 0))) = true) →
      v (.rel r a) = true → v (.rel r b) = true := by
    intro a b ha hb heqab hva
    have hcl : skCongrClause Ψ r a b ∈ skTheoryAt Ψ K := by
      dsimp only [skTheoryAt, skTheoryOver]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
        List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩
    have hsat := hv K _ hcl
    obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hsat
    dsimp only [skCongrClause] at hl
    rcases List.mem_append.mp hl with hl1 | hl2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl1
      dsimp only [evalSkLit] at hlev
      rw [heqab i] at hlev
      cases hlev
    · rcases List.mem_cons.mp hl2 with rfl | hl3
      · dsimp only [evalSkLit] at hlev
        rw [hva] at hlev
        cases hlev
      · obtain rfl := List.mem_singleton.mp hl3
        dsimp only [evalSkLit] at hlev
        exact beq_iff_eq.mp hlev
  have heq_sym : ∀ i : Fin (Ψ.sig.arity r),
      v (.eq (ss.getD i.val (.const 0)) (ts.getD i.val (.const 0))) = true := by
    intro i
    obtain ⟨hlen_t, hmem_t⟩ := (mem_listProdTuples_iff (k := Ψ.sig.arity r)).mp hts
    obtain ⟨hlen_s, hmem_s⟩ := (mem_listProdTuples_iff (k := Ψ.sig.arity r)).mp hss
    have hit : ts.getD i.val (.const 0) ∈ skTermsLayer Ψ K (K + 1) := by
      have hi : i.val < ts.length := by omega
      have hget : ts.getD i.val (.const 0) = ts[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget]; exact hmem_t _ (List.getElem_mem hi)
    have his : ss.getD i.val (.const 0) ∈ skTermsLayer Ψ K (K + 1) := by
      have hi : i.val < ss.length := by omega
      have hget : ss.getD i.val (.const 0) = ss[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget]; exact hmem_s _ (List.getElem_mem hi)
    exact vEq_symm hv hit his (heq i)
  cases hvt : v (.rel r ts) with
  | true => exact (h1 ts ss hts hss heq hvt).symm
  | false =>
      cases hvs : v (.rel r ss) with
      | false => rfl
      | true => rw [h1 ss ts hss hts heq_sym hvs] at hvt; cases hvt

private def findMinSat (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then some 0 else none
  | n + 1 =>
      match findMinSat p n with
      | some j => some j
      | none => if p (n + 1) then some (n + 1) else none

private theorem findMinSat_le (p : Nat → Bool) :
    ∀ {n j : Nat}, findMinSat p n = some j → j ≤ n
  | 0, j, h => by
      dsimp only [findMinSat] at h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      exact Nat.le_refl 0
  | n + 1, j, h => by
      dsimp only [findMinSat] at h
      cases hm : findMinSat p n with
      | some j' =>
          rw [hm] at h
          obtain rfl := Option.some.inj h
          exact Nat.le_trans (findMinSat_le p hm) (Nat.le_succ n)
      | none =>
          rw [hm] at h
          split_ifs at h with hp
          obtain rfl := Option.some.inj h
          exact Nat.le_refl (n + 1)

private theorem findMinSat_sat (p : Nat → Bool) :
    ∀ {n j : Nat}, findMinSat p n = some j → p j = true
  | 0, j, h => by
      dsimp only [findMinSat] at h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      exact hp
  | n + 1, j, h => by
      dsimp only [findMinSat] at h
      cases hm : findMinSat p n with
      | some j' =>
          rw [hm] at h
          obtain rfl := Option.some.inj h
          exact findMinSat_sat p hm
      | none =>
          rw [hm] at h
          split_ifs at h with hp
          obtain rfl := Option.some.inj h
          exact hp

private theorem findMinSat_of_sat (p : Nat → Bool) :
    ∀ {n k : Nat}, k ≤ n → p k = true → ∃ j, findMinSat p n = some j
  | 0, k, hk, hp => by
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only [findMinSat]
      simp only [hp, ↓reduceIte]
      exact ⟨0, rfl⟩
  | n + 1, k, hk, hp => by
      dsimp only [findMinSat]
      cases hm : findMinSat p n with
      | some j => exact ⟨j, rfl⟩
      | none =>
          by_cases hkn : k ≤ n
          · obtain ⟨j, hj⟩ := findMinSat_of_sat p hkn hp
            rw [hj] at hm; cases hm
          · have hkeq : k = n + 1 := by omega
            subst hkeq
            simp only [hp, ↓reduceIte]
            exact ⟨n + 1, rfl⟩

private theorem findMinSat_min (p : Nat → Bool) :
    ∀ {n j : Nat}, findMinSat p n = some j → ∀ k : Nat, k < j → p k = false
  | 0, j, h, k, hk => by
      have hj0 := findMinSat_le p h
      omega
  | n + 1, j, h, k, hk => by
      dsimp only [findMinSat] at h
      cases hm : findMinSat p n with
      | some j' =>
          rw [hm] at h
          obtain rfl := Option.some.inj h
          exact findMinSat_min p hm k hk
      | none =>
          rw [hm] at h
          split_ifs at h with hp
          obtain rfl := Option.some.inj h
          have hkn : k ≤ n := by omega
          cases hpk : p k with
          | false => rfl
          | true =>
              obtain ⟨j', hj'⟩ := findMinSat_of_sat p hkn hpk
              rw [hj'] at hm; cases hm

private def isCanon (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool) (n : Nat) : Bool :=
  !(List.range n).any (fun j => v (.eq (enumTerm Ψ j) (enumTerm Ψ n)))

private theorem enumTerm_mem_layer_ge (Ψ : RelAEPrinciple) (k K : Nat) (hk : k + 1 ≤ K) :
    enumTerm Ψ k ∈ skTermsLayer Ψ K (K + 1) := by
  have hmax : max k 1 ≤ K := by omega
  exact skTermsLayer_mono_d Ψ K (Nat.le_succ K) _
    (skTermsLayer_mono_d Ψ K hmax _
      (skTermsLayer_mono_m Ψ (max k 1) hmax _ (enumTerm_mem_layer Ψ k)))

private theorem riis_find_min_canon (Ψ : RelAEPrinciple) {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true) (n : Nat) :
    ∃ j : Nat, j ≤ n ∧ v (.eq (enumTerm Ψ j) (enumTerm Ψ n)) = true ∧
      isCanon Ψ v j = true := by
  let p : Nat → Bool := fun j => v (.eq (enumTerm Ψ j) (enumTerm Ψ n))
  have hn_refl : p n = true :=
    vEq_refl hv (enumTerm_mem_layer_ge Ψ n (n + 1) (Nat.le_refl (n + 1)))
  obtain ⟨j, hj⟩ := findMinSat_of_sat p (Nat.le_refl n) hn_refl
  have hj_le : j ≤ n := findMinSat_le p hj
  have hj_sat : v (.eq (enumTerm Ψ j) (enumTerm Ψ n)) = true := findMinSat_sat p hj
  refine ⟨j, hj_le, hj_sat, ?_⟩
  dsimp only [isCanon]
  cases hcan : (List.range j).any (fun k => v (.eq (enumTerm Ψ k) (enumTerm Ψ j))) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨k, hk_range, hk_sat⟩ := List.any_eq_true.mp hcan
      have hk_lt : k < j := List.mem_range.mp hk_range
      have hkf : p k = false := findMinSat_min p hj k hk_lt
      let K := max (max k j) n + 1
      have htrans := vEq_trans hv
        (enumTerm_mem_layer_ge Ψ k K (by omega))
        (enumTerm_mem_layer_ge Ψ j K (by omega))
        (enumTerm_mem_layer_ge Ψ n K (by omega)) hk_sat hj_sat
      change v (.eq (enumTerm Ψ k) (enumTerm Ψ n)) = false at hkf
      rw [htrans] at hkf
      cases hkf

private theorem riis_exists_canon_ge (Ψ : RelAEPrinciple) {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true) :
    ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true := by
  classical
  intro M
  by_contra hnone
  have hltM : ∀ n : Nat, isCanon Ψ v n = true → n < M := by
    intro n hn
    by_contra hge
    exact hnone ⟨n, by omega, hn⟩
  let S := M + 1
  have hconst_rep : ∀ i : Nat, ∃ j : Nat,
      v (.eq (enumTerm Ψ j) (.const i)) = true ∧ isCanon Ψ v j = true := by
    intro i
    obtain ⟨n, hn⟩ := exists_enumTerm_of_mem_layer Ψ (i + 1) (by omega) (.const i)
      (const_mem_skTermsLayer Ψ (i + 1) i (Nat.lt_succ_self i))
    obtain ⟨j, _, hj_sat, hj_can⟩ := riis_find_min_canon Ψ hv n
    rw [hn] at hj_sat
    exact ⟨j, hj_sat, hj_can⟩
  let repOf : Nat → Nat := fun i => Classical.choose (hconst_rep i)
  have hrep_sat : ∀ i, v (.eq (enumTerm Ψ (repOf i)) (.const i)) = true :=
    fun i => (Classical.choose_spec (hconst_rep i)).1
  have hrep_can : ∀ i, isCanon Ψ v (repOf i) = true :=
    fun i => (Classical.choose_spec (hconst_rep i)).2
  have hrep_inj : ∀ i₁ i₂ : Nat, repOf i₁ = repOf i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_contra hne
    let K := max (max (repOf i₁) i₁) i₂ + 1
    have h₁ : v (.eq (.const i₁) (enumTerm Ψ (repOf i₁))) = true :=
      vEq_symm hv (enumTerm_mem_layer_ge Ψ (repOf i₁) K (by omega))
        (skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ (const_mem_skTermsLayer Ψ K i₁ (by omega)))
        (hrep_sat i₁)
    have h₂ : v (.eq (enumTerm Ψ (repOf i₁)) (.const i₂)) = true := by
      rw [heq]; exact hrep_sat i₂
    have hc : v (.eq (.const i₁) (.const i₂)) = true :=
      vEq_trans hv
        (skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ (const_mem_skTermsLayer Ψ K i₁ (by omega)))
        (enumTerm_mem_layer_ge Ψ (repOf i₁) K (by omega))
        (skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ (const_mem_skTermsLayer Ψ K i₂ (by omega)))
        h₁ h₂
    rw [vEq_const_ne hv hne] at hc
    cases hc
  let reps := (List.range S).map repOf
  have hnd_range : ∀ m : Nat, (List.range m).Nodup := by
    intro m
    induction m with
    | zero => exact List.nodup_nil
    | succ m ih =>
        rw [List.range_succ]
        refine riis_nodup_append _ _ ih (List.nodup_singleton m) ?_
        intro a ha hm
        rw [List.mem_singleton] at hm
        subst hm
        exact Nat.lt_irrefl a (List.mem_range.mp ha)
  have hreps_nd : reps.Nodup := by
    have hmap : ∀ (l : List Nat), l.Nodup → (l.map repOf).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
          obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
          refine List.nodup_cons.mpr ⟨?_, ih has⟩
          intro hmem
          obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
          have heq := hrep_inj _ _ hba
          subst heq
          exact ha hb
    exact hmap (List.range S) (hnd_range S)
  have hreps_sub : ∀ x ∈ reps, x ∈ List.range M := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hltM (repOf i) (hrep_can i))
  have hlen := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset reps (List.range M)
    hreps_nd hreps_sub
  simp only [reps, List.length_map, List.length_range, S] at hlen
  omega

private noncomputable def nextCanon (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) (lo : Nat) : Nat :=
  let N := Classical.choose (hinf lo)
  (findMinSat (fun j => decide (lo ≤ j) && isCanon Ψ v j) N).getD lo

private theorem nextCanon_spec (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) (lo : Nat) :
    lo ≤ nextCanon Ψ v hinf lo ∧
    isCanon Ψ v (nextCanon Ψ v hinf lo) = true ∧
    ∀ k : Nat, lo ≤ k → k < nextCanon Ψ v hinf lo → isCanon Ψ v k = false := by
  let N := Classical.choose (hinf lo)
  have hN := Classical.choose_spec (hinf lo)
  let p : Nat → Bool := fun j => decide (lo ≤ j) && isCanon Ψ v j
  have hpN : p N = true := by
    simp only [p, Bool.and_eq_true, decide_eq_true_eq]
    exact hN
  obtain ⟨j, hj⟩ := findMinSat_of_sat p (Nat.le_refl N) hpN
  have hnc : nextCanon Ψ v hinf lo = j := by
    dsimp only [nextCanon]
    change (findMinSat p N).getD lo = j
    rw [hj]; rfl
  rw [hnc]
  have hpj := findMinSat_sat p hj
  simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hpj
  refine ⟨hpj.1, hpj.2, fun k hlo hk => ?_⟩
  have hkf := findMinSat_min p hj k hk
  have hdec : decide (lo ≤ k) = true := decide_eq_true hlo
  dsimp only [p] at hkf
  rw [hdec, Bool.true_and] at hkf
  exact hkf

private noncomputable def nthCanon (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) : Nat → Nat
  | 0 => nextCanon Ψ v hinf 0
  | k + 1 => nextCanon Ψ v hinf (nthCanon Ψ v hinf k + 1)

private theorem nthCanon_canon (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) :
    ∀ k : Nat, isCanon Ψ v (nthCanon Ψ v hinf k) = true
  | 0 => (nextCanon_spec Ψ v hinf 0).2.1
  | k + 1 => (nextCanon_spec Ψ v hinf (nthCanon Ψ v hinf k + 1)).2.1

private theorem nthCanon_strict_mono (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) :
    ∀ {k₁ k₂ : Nat}, k₁ < k₂ → nthCanon Ψ v hinf k₁ < nthCanon Ψ v hinf k₂ := by
  intro k₁ k₂ hlt
  induction hlt with
  | refl =>
      have hge := (nextCanon_spec Ψ v hinf (nthCanon Ψ v hinf k₁ + 1)).1
      exact hge
  | @step m _ ih =>
      have hge := (nextCanon_spec Ψ v hinf (nthCanon Ψ v hinf m + 1)).1
      exact Nat.lt_of_lt_of_le ih (Nat.le_trans (Nat.le_succ _) hge)

private theorem nthCanon_le_self (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) :
    ∀ k : Nat, k ≤ nthCanon Ψ v hinf k
  | 0 => Nat.zero_le _
  | k + 1 => by
      have ih := nthCanon_le_self Ψ v hinf k
      have hstep := (nextCanon_spec Ψ v hinf (nthCanon Ψ v hinf k + 1)).1
      change nthCanon Ψ v hinf k + 1 ≤ nthCanon Ψ v hinf (k + 1) at hstep
      omega

private theorem nthCanon_surj (Ψ : RelAEPrinciple) (v : SkAtom Ψ → Bool)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true) :
    ∀ n : Nat, isCanon Ψ v n = true → ∃ k : Nat, nthCanon Ψ v hinf k = n := by
  have hbound : ∀ k n : Nat, n ≤ nthCanon Ψ v hinf k → isCanon Ψ v n = true →
      ∃ k' ≤ k, nthCanon Ψ v hinf k' = n := by
    intro k
    induction k with
    | zero =>
        intro n hle hcan
        refine ⟨0, Nat.le_refl 0, ?_⟩
        by_contra hne
        have hlt : n < nthCanon Ψ v hinf 0 := by omega
        have hf := (nextCanon_spec Ψ v hinf 0).2.2 n (Nat.zero_le n) hlt
        rw [hcan] at hf; cases hf
    | succ k ih =>
        intro n hle hcan
        by_cases hk : n ≤ nthCanon Ψ v hinf k
        · obtain ⟨k', hk'le, hk'eq⟩ := ih n hk hcan
          exact ⟨k', Nat.le_trans hk'le (Nat.le_succ k), hk'eq⟩
        · refine ⟨k + 1, Nat.le_refl (k + 1), ?_⟩
          by_contra hne
          have hlo : nthCanon Ψ v hinf k + 1 ≤ n := by omega
          have hlt : n < nthCanon Ψ v hinf (k + 1) := by omega
          have hf := (nextCanon_spec Ψ v hinf (nthCanon Ψ v hinf k + 1)).2.2 n hlo hlt
          rw [hcan] at hf; cases hf
  intro n hcan
  obtain ⟨k, _, hk⟩ := hbound n n (nthCanon_le_self Ψ v hinf n) hcan
  exact ⟨k, hk⟩

private theorem nthCanon_eq_iff (Ψ : RelAEPrinciple) {v : SkAtom Ψ → Bool}
    (hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true)
    (hinf : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ isCanon Ψ v n = true)
    (k₁ k₂ : Nat) :
    v (.eq (enumTerm Ψ (nthCanon Ψ v hinf k₁)) (enumTerm Ψ (nthCanon Ψ v hinf k₂))) = true ↔
      k₁ = k₂ := by
  constructor
  · intro heq
    by_contra hne
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
        have hmlt := nthCanon_strict_mono Ψ v hinf hlt
        have hcan := nthCanon_canon Ψ v hinf k₂
        dsimp only [isCanon] at hcan
        have hany : (List.range (nthCanon Ψ v hinf k₂)).any
            (fun j => v (.eq (enumTerm Ψ j) (enumTerm Ψ (nthCanon Ψ v hinf k₂)))) = true :=
          List.any_eq_true.mpr ⟨nthCanon Ψ v hinf k₁, List.mem_range.mpr hmlt, heq⟩
        rw [hany] at hcan; cases hcan
    | inr hgt =>
        have hmlt := nthCanon_strict_mono Ψ v hinf hgt
        let K := max (nthCanon Ψ v hinf k₁) (nthCanon Ψ v hinf k₂) + 1
        have hsym := vEq_symm hv
          (enumTerm_mem_layer_ge Ψ (nthCanon Ψ v hinf k₁) K (by omega))
          (enumTerm_mem_layer_ge Ψ (nthCanon Ψ v hinf k₂) K (by omega)) heq
        have hcan := nthCanon_canon Ψ v hinf k₁
        dsimp only [isCanon] at hcan
        have hany : (List.range (nthCanon Ψ v hinf k₁)).any
            (fun j => v (.eq (enumTerm Ψ j) (enumTerm Ψ (nthCanon Ψ v hinf k₁)))) = true :=
          List.any_eq_true.mpr ⟨nthCanon Ψ v hinf k₂, List.mem_range.mpr hmlt, hsym⟩
        rw [hany] at hcan; cases hcan
  · rintro rfl
    let K := nthCanon Ψ v hinf k₁ + 1
    exact vEq_refl hv (enumTerm_mem_layer_ge Ψ (nthCanon Ψ v hinf k₁) K (by omega))

private theorem riis_getD_ofFn {α : Type} {k : Nat} (f : Fin k → α) (d : α) (i : Fin k) :
    (List.ofFn f).getD i.val d = f i := by
  have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.getD_some]

private theorem riis_foldl_max_le {m : Nat} (f : Fin m → Nat) :
    ∀ (is : List (Fin m)) (init : Nat),
      (∀ i ∈ is, f i ≤ is.foldl (fun acc i => max acc (f i)) init) ∧
      init ≤ is.foldl (fun acc i => max acc (f i)) init := by
  intro is
  induction is with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons x xs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (f x))
      refine ⟨fun i hi => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 i hmem

private theorem riis_mem_zipIdx_aux {α : Type} :
    ∀ (l : List α) (n : Nat) {a : α}, a ∈ l → ∃ idx : Nat, (a, idx) ∈ l.zipIdx n
  | [], _, _, h => by cases h
  | x :: xs, n, a, h => by
      rcases List.mem_cons.mp h with rfl | hxs
      · exact ⟨n, List.mem_cons_self⟩
      · obtain ⟨idx, hidx⟩ := riis_mem_zipIdx_aux xs (n + 1) hxs
        exact ⟨idx, List.mem_cons_of_mem _ hidx⟩

private theorem riis_mem_zipIdx_getElem? {α : Type} :
    ∀ (l : List α) (base : Nat) {a : α} {idx : Nat},
      (a, idx) ∈ l.zipIdx base → base ≤ idx ∧ l[idx - base]? = some a
  | [], _, _, _, h => by cases h
  | x :: xs, base, a, idx, h => by
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hge, hget⟩ := riis_mem_zipIdx_getElem? xs (base + 1) hmem
        refine ⟨by omega, ?_⟩
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]; exact hget

/-- **Herbrand–Skolem Compactness Theorem (`sk_compactness`):**
If every bounded ground stage `skTheoryAt Ψ K` is satisfiable (`¬ HerbrandInstUnsat Ψ K`),
propositional compactness produces a countable `InfiniteModelOf Ψ` realized over `ℕ`. -/
theorem sk_compactness (Ψ : RelAEPrinciple)
    (hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K) :
    Nonempty (InfiniteModelOf Ψ) := by
  classical
  let v := riisInfVal Ψ hnot
  have hv : ∀ K : Nat, ∀ c ∈ skTheoryAt Ψ K, evalSkClause v c = true := riisInfVal_sat Ψ hnot
  let hinf := riis_exists_canon_ge Ψ hv
  let cIdx : Nat → Nat := nthCanon Ψ v hinf
  let interp : (r : Fin Ψ.sig.numRels) → (Fin (Ψ.sig.arity r) → Nat) → Bool :=
    fun r tuple => v (.rel r (List.ofFn fun i => enumTerm Ψ (cIdx (tuple i))))
  refine ⟨⟨interp, ?_, ?_⟩⟩
  · intro uc huc ρ
    let K := max 1 ((List.finRange uc.d).foldl (fun m i => max m (cIdx (ρ i))) 0 + 1)
    let τ : List SkTerm := List.ofFn fun i => enumTerm Ψ (cIdx (ρ i))
    have hτ_mem : τ ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) uc.d := by
      refine (mem_listProdTuples_iff (k := uc.d)).mpr ⟨List.length_ofFn, fun y hy => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      have hi_le : cIdx (ρ i) + 1 ≤ K := by
        have hfl := (riis_foldl_max_le (fun i => cIdx (ρ i)) (List.finRange uc.d) 0).1
          i (List.mem_finRange i)
        omega
      exact enumTerm_mem_layer_ge Ψ (cIdx (ρ i)) K hi_le
    have hcl : skUnivClause Ψ uc τ ∈ skTheoryAt Ψ K := by
      dsimp only [skTheoryAt, skTheoryOver]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))))
      exact List.mem_flatMap.mpr ⟨uc, huc, List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩⟩
    obtain ⟨sl, hsl, hsev⟩ := List.any_eq_true.mp (hv K _ hcl)
    dsimp only [skUnivClause] at hsl
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsl
    refine ⟨l, hl, ?_⟩
    cases l with
    | rel r args sign =>
        dsimp only [evalSkLit, evalFOLit, interp] at hsev ⊢
        have hargs : (List.ofFn fun t => τ.getD (args t).val (SkTerm.const 0)) =
            List.ofFn (fun t => enumTerm Ψ (cIdx (ρ (args t)))) := by
          congr 1; funext t
          dsimp only [τ]; exact riis_getD_ofFn _ (SkTerm.const 0) (args t)
        rw [hargs] at hsev
        exact hsev
    | eq i j sign =>
        dsimp only [evalSkLit, evalFOLit] at hsev ⊢
        have hi_eq : τ.getD i.val (SkTerm.const 0) = enumTerm Ψ (cIdx (ρ i)) :=
          riis_getD_ofFn _ (SkTerm.const 0) i
        have hj_eq : τ.getD j.val (SkTerm.const 0) = enumTerm Ψ (cIdx (ρ j)) :=
          riis_getD_ofFn _ (SkTerm.const 0) j
        rw [hi_eq, hj_eq] at hsev
        have heq_dec : v (.eq (enumTerm Ψ (cIdx (ρ i))) (enumTerm Ψ (cIdx (ρ j)))) =
            decide (ρ i = ρ j) := by
          by_cases h : ρ i = ρ j
          · simp only [h, decide_true]
            exact (nthCanon_eq_iff Ψ hv hinf (ρ j) (ρ j)).mpr rfl
          · simp only [h, decide_false]
            cases hval : v (.eq (enumTerm Ψ (cIdx (ρ i))) (enumTerm Ψ (cIdx (ρ j)))) with
            | false => rfl
            | true => exact False.elim (h ((nthCanon_eq_iff Ψ hv hinf (ρ i) (ρ j)).mp hval))
        rw [heq_dec] at hsev
        exact hsev
  · intro ax hax x
    obtain ⟨idx, hidx⟩ := riis_mem_zipIdx_aux Ψ.exAxioms 0 hax
    let K := max 1 ((List.finRange ax.a).foldl (fun m i => max m (cIdx (x i))) 0 + 1)
    let xs : List SkTerm := List.ofFn fun i => enumTerm Ψ (cIdx (x i))
    have hxs_mem : xs ∈ listProdTuples (skTermsLayer Ψ K K) ax.a := by
      refine (mem_listProdTuples_iff (k := ax.a)).mpr ⟨List.length_ofFn, fun y hy => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      have hi_le : cIdx (x i) + 1 ≤ K := by
        have hfl := (riis_foldl_max_le (fun i => cIdx (x i)) (List.finRange ax.a) 0).1
          i (List.mem_finRange i)
        omega
      have hmax : max (cIdx (x i)) 1 ≤ K := by omega
      exact skTermsLayer_mono_d Ψ K hmax _
        (skTermsLayer_mono_m Ψ (max (cIdx (x i)) 1) hmax _ (enumTerm_mem_layer Ψ (cIdx (x i))))
    have hex_cl : skExClause Ψ ax idx xs ∈ skTheoryAt Ψ K := by
      dsimp only [skTheoryAt, skTheoryOver]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
      exact List.mem_flatMap.mpr ⟨(ax, idx), hidx, List.mem_map.mpr ⟨xs, hxs_mem, rfl⟩⟩
    have hex_sat := hv K _ hex_cl
    simp only [skExClause, evalSkClause, List.any_cons, List.any_nil, Bool.or_false,
      evalSkLit] at hex_sat
    let ss : List SkTerm := List.ofFn fun t =>
      if (ax.args t).val < ax.a then xs.getD (ax.args t).val (.const 0)
      else .sk idx xs ((ax.args t).val - ax.a)
    have hss_sign : v (.rel ax.r ss) = ax.sign := beq_iff_eq.mp hex_sat
    have hss_layer : ∀ t : Fin (Ψ.sig.arity ax.r),
        (if (ax.args t).val < ax.a then xs.getD (ax.args t).val (.const 0)
         else .sk idx xs ((ax.args t).val - ax.a)) ∈ skTermsLayer Ψ K (K + 1) := by
      intro t
      split_ifs with hlt
      · have hmem_xs : xs.getD (ax.args t).val (.const 0) ∈ xs := by
          have hi : (ax.args t).val < xs.length := by dsimp only [xs]; rw [List.length_ofFn]; exact hlt
          have hget : xs.getD (ax.args t).val (.const 0) = xs[(ax.args t).val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          rw [hget]; exact List.getElem_mem hi
        have hin := (mem_listProdTuples_iff (k := ax.a)).mp hxs_mem |>.2 _ hmem_xs
        exact skTermsLayer_mono_d Ψ K (Nat.le_succ K) _ hin
      · dsimp only [skTermsLayer]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(idx, xs), ?_, ?_⟩)
        · exact List.mem_flatMap.mpr ⟨(ax, idx), hidx, List.mem_map.mpr ⟨xs, hxs_mem, rfl⟩⟩
        · have hmatch : (match Ψ.exAxioms[idx]? with | some ax => ax.b | none => 0) = ax.b := by
            have ⟨_, hget⟩ := riis_mem_zipIdx_getElem? Ψ.exAxioms 0 hidx
            rw [Nat.sub_zero] at hget
            rw [hget]
          rw [hmatch]
          refine List.mem_map.mpr ⟨(ax.args t).val - ax.a, List.mem_range.mpr ?_, rfl⟩
          have hltb := (ax.args t).isLt
          omega
    have hy_ex : ∀ j : Fin ax.b, ∃ ky : Nat,
        v (.eq (enumTerm Ψ (cIdx ky)) (.sk idx xs j.val)) = true := by
      intro j
      have hj_layer : SkTerm.sk idx xs j.val ∈ skTermsLayer Ψ (K + 1) (K + 1) := by
        have hin_succ : SkTerm.sk idx xs j.val ∈ skTermsLayer Ψ K (K + 1) := by
          dsimp only [skTermsLayer]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(idx, xs), ?_, ?_⟩)
          · exact List.mem_flatMap.mpr ⟨(ax, idx), hidx, List.mem_map.mpr ⟨xs, hxs_mem, rfl⟩⟩
          · have hmatch : (match Ψ.exAxioms[idx]? with | some ax => ax.b | none => 0) = ax.b := by
              have ⟨_, hget⟩ := riis_mem_zipIdx_getElem? Ψ.exAxioms 0 hidx
              rw [Nat.sub_zero] at hget
              rw [hget]
            rw [hmatch]
            exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
        exact skTermsLayer_mono_m Ψ (K + 1) (Nat.le_succ K) _ hin_succ
      obtain ⟨n, hn⟩ := exists_enumTerm_of_mem_layer Ψ (K + 1) (by omega) _ hj_layer
      obtain ⟨m, _, hm_sat, hm_can⟩ := riis_find_min_canon Ψ hv n
      rw [hn] at hm_sat
      obtain ⟨ky, hky⟩ := nthCanon_surj Ψ v hinf m hm_can
      refine ⟨ky, ?_⟩
      dsimp only [cIdx]
      rw [hky]; exact hm_sat
    let y : Fin ax.b → Nat := fun j => Classical.choose (hy_ex j)
    refine ⟨y, ?_⟩
    let K' := max (K + 1) ((List.finRange ax.b).foldl (fun m j => max m (cIdx (y j))) 0 + 1)
    let ts : List SkTerm := List.ofFn fun t => enumTerm Ψ (cIdx (evalExArg x y (ax.args t)))
    have hts_mem : ts ∈ listProdTuples (skTermsLayer Ψ K' (K' + 1)) (Ψ.sig.arity ax.r) := by
      refine (mem_listProdTuples_iff (k := Ψ.sig.arity ax.r)).mpr ⟨List.length_ofFn, fun z hz => ?_⟩
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
      dsimp only [evalExArg]
      split_ifs with hlt
      · have hfl := (riis_foldl_max_le (fun i => cIdx (x i)) (List.finRange ax.a) 0).1
          ⟨(ax.args t).val, hlt⟩ (List.mem_finRange _)
        exact enumTerm_mem_layer_ge Ψ _ K' (by omega)
      · have hfl := (riis_foldl_max_le (fun j => cIdx (y j)) (List.finRange ax.b) 0).1
          ⟨(ax.args t).val - ax.a, by have := (ax.args t).isLt; omega⟩ (List.mem_finRange _)
        exact enumTerm_mem_layer_ge Ψ _ K' (by omega)
    have hss_mem' : ss ∈ listProdTuples (skTermsLayer Ψ K' (K' + 1)) (Ψ.sig.arity ax.r) := by
      refine (mem_listProdTuples_iff (k := Ψ.sig.arity ax.r)).mpr ⟨List.length_ofFn, fun z hz => ?_⟩
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
      exact skTermsLayer_mono_d Ψ K' (by omega) _
        (skTermsLayer_mono_m Ψ (K + 1) (by omega) _ (hss_layer t))
    have hcongr_eq : ∀ t : Fin (Ψ.sig.arity ax.r),
        v (.eq (ts.getD t.val (.const 0)) (ss.getD t.val (.const 0))) = true := by
      intro t
      have hts_t : ts.getD t.val (SkTerm.const 0) =
          enumTerm Ψ (cIdx (evalExArg x y (ax.args t))) :=
        riis_getD_ofFn _ (SkTerm.const 0) t
      have hss_t : ss.getD t.val (SkTerm.const 0) =
          if (ax.args t).val < ax.a then xs.getD (ax.args t).val (SkTerm.const 0)
          else .sk idx xs ((ax.args t).val - ax.a) :=
        riis_getD_ofFn _ (SkTerm.const 0) t
      rw [hts_t, hss_t]
      dsimp only [evalExArg]
      split_ifs with hlt
      · have hxs_i : xs.getD (ax.args t).val (.const 0) =
            enumTerm Ψ (cIdx (x ⟨(ax.args t).val, hlt⟩)) :=
          riis_getD_ofFn (fun i : Fin ax.a => enumTerm Ψ (cIdx (x i))) (.const 0) ⟨(ax.args t).val, hlt⟩
        rw [hxs_i]
        have hfl := (riis_foldl_max_le (fun i => cIdx (x i)) (List.finRange ax.a) 0).1
          ⟨(ax.args t).val, hlt⟩ (List.mem_finRange _)
        exact vEq_refl hv (enumTerm_mem_layer_ge Ψ _ K' (by omega))
      · exact Classical.choose_spec (hy_ex ⟨(ax.args t).val - ax.a, by have := (ax.args t).isLt; omega⟩)
    have heq_rel := v_congr hv ax.r ts ss hts_mem hss_mem' hcongr_eq
    dsimp only [interp]
    rw [heq_rel, hss_sign]

private def fifoDedupAux {α : Type} [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
      if memBool x seen then fifoDedupAux seen xs else x :: fifoDedupAux (x :: seen) xs

private theorem fifoDedupAux_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ (seen xs : List α), a ∈ fifoDedupAux seen xs ↔ a ∈ xs ∧ a ∉ seen
  | seen, [] => by simp [fifoDedupAux]
  | seen, x :: xs => by
      dsimp only [fifoDedupAux]
      by_cases hmem : x ∈ seen
      · have hmb : memBool x seen = true := memBool_eq_true_iff.mpr hmem
        simp only [hmb, ↓reduceIte, fifoDedupAux_mem seen xs, List.mem_cons]
        constructor
        · rintro ⟨hx, hns⟩; exact ⟨Or.inr hx, hns⟩
        · rintro ⟨rfl | hx, hns⟩
          · exact False.elim (hns hmem)
          · exact ⟨hx, hns⟩
      · have hmb : memBool x seen = false := by
          cases h : memBool x seen with
          | false => rfl
          | true => exact False.elim (hmem (memBool_eq_true_iff.mp h))
        simp only [hmb, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          fifoDedupAux_mem (x :: seen) xs]
        constructor
        · rintro (rfl | ⟨hxs, hns⟩)
          · exact ⟨Or.inl rfl, hmem⟩
          · exact ⟨Or.inr hxs, fun hs => hns (Or.inr hs)⟩
        · intro ⟨hmem_c, hns⟩
          by_cases hax : a = x
          · exact Or.inl hax
          · right
            rcases hmem_c with rfl | hxs
            · exact False.elim (hax rfl)
            · refine ⟨hxs, fun hs => ?_⟩
              rcases hs with rfl | hs'
              · exact hax rfl
              · exact hns hs'

private theorem fifoDedupAux_nodup {α : Type} [DecidableEq α] :
    ∀ (seen xs : List α), (fifoDedupAux seen xs).Nodup
  | _, [] => List.nodup_nil
  | seen, x :: xs => by
      dsimp only [fifoDedupAux]
      split_ifs with h
      · exact fifoDedupAux_nodup seen xs
      · refine List.nodup_cons.mpr ⟨?_, fifoDedupAux_nodup (x :: seen) xs⟩
        intro hmem
        have h' := (fifoDedupAux_mem (x :: seen) xs).mp hmem
        exact h'.2 List.mem_cons_self

private theorem fifoDedupAux_seen_ext {α : Type} [DecidableEq α] :
    ∀ (xs s₁ s₂ : List α), (∀ a : α, a ∈ s₁ ↔ a ∈ s₂) →
      fifoDedupAux s₁ xs = fifoDedupAux s₂ xs
  | [], _, _, _ => rfl
  | x :: xs, s₁, s₂, hext => by
      dsimp only [fifoDedupAux]
      have hmb : memBool x s₁ = memBool x s₂ := by
        cases h1 : memBool x s₁ <;> cases h2 : memBool x s₂
        · rfl
        · exact False.elim (by
            have hm2 := memBool_eq_true_iff.mp h2
            have hm1 := (hext x).mpr hm2
            have := memBool_eq_true_iff.mpr hm1; rw [h1] at this; cases this)
        · exact False.elim (by
            have hm1 := memBool_eq_true_iff.mp h1
            have hm2 := (hext x).mp hm1
            have := memBool_eq_true_iff.mpr hm2; rw [h2] at this; cases this)
        · rfl
      rw [hmb]
      split_ifs
      · exact fifoDedupAux_seen_ext xs s₁ s₂ hext
      · refine congrArg (x :: ·) (fifoDedupAux_seen_ext xs (x :: s₁) (x :: s₂) fun a => ?_)
        simp only [List.mem_cons, hext a]

private theorem fifoDedupAux_append {α : Type} [DecidableEq α] :
    ∀ (xs ys seen : List α),
      fifoDedupAux seen (xs ++ ys) = fifoDedupAux seen xs ++ fifoDedupAux (xs ++ seen) ys
  | [], ys, seen => rfl
  | x :: xs, ys, seen => by
      dsimp only [List.cons_append, fifoDedupAux]
      split_ifs with h
      · rw [fifoDedupAux_append xs ys seen]
        congr 1
        refine fifoDedupAux_seen_ext ys (xs ++ seen) ((x :: xs) ++ seen) fun a => ?_
        have hx : x ∈ seen := memBool_eq_true_iff.mp h
        simp only [List.mem_append, List.mem_cons]
        constructor
        · intro h1; rcases h1 with ha | ha <;> [exact Or.inl (Or.inr ha); exact Or.inr ha]
        · rintro ((rfl | ha) | ha)
          · exact Or.inr hx
          · exact Or.inl ha
          · exact Or.inr ha
      · rw [fifoDedupAux_append xs ys (x :: seen), List.cons_append]
        congr 2
        refine fifoDedupAux_seen_ext ys (xs ++ (x :: seen)) ((x :: xs) ++ seen) fun a => ?_
        simp only [List.mem_append, List.mem_cons]
        tauto

mutual
  private def skTermClosed (done : List (Nat × List SkTerm)) : SkTerm → Bool
    | .const _ => true
    | .sk idx args _ => memBool (idx, args) done && skTermListClosed done args

  private def skTermListClosed (done : List (Nat × List SkTerm)) : List SkTerm → Bool
    | [] => true
    | t :: ts => skTermClosed done t && skTermListClosed done ts
end

private theorem skTermListClosed_iff (done : List (Nat × List SkTerm)) :
    ∀ ts : List SkTerm, skTermListClosed done ts = true ↔ ∀ t ∈ ts, skTermClosed done t = true
  | [] => by simp [skTermListClosed]
  | t :: ts => by
      dsimp only [skTermListClosed]
      rw [Bool.and_eq_true, skTermListClosed_iff done ts]
      constructor
      · rintro ⟨ht, hts⟩ u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ht
        · exact hts u hu'
      · intro hall
        exact ⟨hall t List.mem_cons_self, fun u hu => hall u (List.mem_cons_of_mem t hu)⟩

mutual
  private theorem skTermClosed_mono {d₁ d₂ : List (Nat × List SkTerm)}
      (hsub : ∀ p ∈ d₁, p ∈ d₂) : ∀ t : SkTerm, skTermClosed d₁ t = true → skTermClosed d₂ t = true
    | .const _, _ => rfl
    | .sk idx args j, h => by
        dsimp only [skTermClosed] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        refine ⟨memBool_eq_true_iff.mpr (hsub _ (memBool_eq_true_iff.mp h.1)),
          skTermListClosed_mono hsub args h.2⟩

  private theorem skTermListClosed_mono {d₁ d₂ : List (Nat × List SkTerm)}
      (hsub : ∀ p ∈ d₁, p ∈ d₂) :
      ∀ ts : List SkTerm, skTermListClosed d₁ ts = true → skTermListClosed d₂ ts = true
    | [], _ => rfl
    | t :: ts, h => by
        dsimp only [skTermListClosed] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        exact ⟨skTermClosed_mono hsub t h.1, skTermListClosed_mono hsub ts h.2⟩
end

private theorem skTermsLayer_closed (Ψ : RelAEPrinciple) (K : Nat) :
    ∀ (d : Nat) (t : SkTerm), t ∈ skTermsLayer Ψ K d →
      skTermClosed (skAppsUpTo Ψ K d) t = true
  | 0, t, ht => by
      dsimp only [skTermsLayer] at ht
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      rfl
  | d + 1, t, ht => by
      dsimp only [skTermsLayer] at ht
      rcases List.mem_append.mp ht with hprev | hnew
      · exact skTermClosed_mono (fun p hp => List.mem_append_left _ hp) t
          (skTermsLayer_closed Ψ K d t hprev)
      · obtain ⟨⟨idx, args⟩, happ, hj⟩ := List.mem_flatMap.mp hnew
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj
        dsimp only [skTermClosed]
        rw [Bool.and_eq_true]
        refine ⟨memBool_eq_true_iff.mpr (List.mem_append_right _ happ), ?_⟩
        refine (skTermListClosed_iff _ args).mpr fun u hu => ?_
        obtain ⟨⟨ax, idx'⟩, _, hargs⟩ := List.mem_flatMap.mp happ
        obtain ⟨args', hargs', heq⟩ := List.mem_map.mp hargs
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        obtain ⟨_, hmem⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs'
        exact skTermClosed_mono (fun p hp => List.mem_append_left _ hp) u
          (skTermsLayer_closed Ψ K d u (hmem u hu))

private theorem riis_env_eq_of_closed {n : Nat} {done : List (Nat × List SkTerm)}
    {idx : Nat} {args : List SkTerm} (hnin : (idx, args) ∉ done)
    {env env' : SkTerm → Fin n}
    (hconst : ∀ k : Nat, env' (.const k) = env (.const k))
    (hsk : ∀ (i : Nat) (a : List SkTerm) (j : Nat), (i, a) ≠ (idx, args) →
      env' (.sk i a j) = env (.sk i a j)) :
    ∀ t : SkTerm, skTermClosed done t = true → env' t = env t
  | .const k, _ => hconst k
  | .sk i a j, hc => by
      dsimp only [skTermClosed] at hc
      rw [Bool.and_eq_true] at hc
      have hin := memBool_eq_true_iff.mp hc.1
      have hne : (i, a) ≠ (idx, args) := fun heq => hnin (heq ▸ hin)
      exact hsk i a j hne

private def skAppsOrdered (Ψ : RelAEPrinciple) (K : Nat) : List (Nat × List SkTerm) :=
  fifoDedupAux [] (skAppsUpTo Ψ K (K + 1))

private theorem skAppsUpTo_mono (Ψ : RelAEPrinciple) (K : Nat) :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ →
      ∃ suf : List (Nat × List SkTerm), skAppsUpTo Ψ K d₂ = skAppsUpTo Ψ K d₁ ++ suf := by
  intro d₁ d₂ hle
  induction hle with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step m _ ih =>
      obtain ⟨suf, hsuf⟩ := ih
      refine ⟨suf ++ skAppsFromTerms Ψ (skTermsLayer Ψ K m), ?_⟩
      dsimp only [skAppsUpTo]
      rw [hsuf, List.append_assoc]

private theorem riis_list_append_prefix_sub {α : Type} :
    ∀ (A B done : List α) {x : α} {rest : List α},
      A ++ B = done ++ x :: rest → x ∉ A → ∀ q ∈ A, q ∈ done
  | [], _, _, _, _, _, _, q, hq => by cases hq
  | a :: as, B, [], x, rest, heq, hnin, q, hq => by
      dsimp only [List.nil_append, List.cons_append] at heq
      obtain ⟨rfl, _⟩ := List.cons.inj heq
      exact False.elim (hnin List.mem_cons_self)
  | a :: as, B, d :: ds, x, rest, heq, hnin, q, hq => by
      dsimp only [List.cons_append] at heq
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a
          (riis_list_append_prefix_sub as B ds htail (fun hx => hnin (List.mem_cons_of_mem a hx)) q hqs)

private theorem skAppsOrdered_args_closed (Ψ : RelAEPrinciple) (K : Nat) :
    ∀ (done : List (Nat × List SkTerm)) (idx : Nat) (args : List SkTerm)
      (rest : List (Nat × List SkTerm)),
      skAppsOrdered Ψ K = done ++ (idx, args) :: rest →
      (∀ u ∈ args, skTermClosed done u = true) ∧
      (∀ (i' : Nat) (a' : List SkTerm), (i', a') ∈ done →
        ∀ u ∈ a', skTermClosed done u = true) := by
  have hex_stage : ∀ (d : Nat) (done : List (Nat × List SkTerm))
      (idx : Nat) (args : List SkTerm) (rest : List (Nat × List SkTerm)),
      skAppsOrdered Ψ K = done ++ (idx, args) :: rest →
      (idx, args) ∈ skAppsUpTo Ψ K d →
      ∀ u ∈ args, skTermClosed done u = true := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ hin; cases hin
    | succ d ih =>
        intro done idx args rest hsplit hin u hu
        rcases List.mem_append.mp hin with hprev | hcur
        · exact ih done idx args rest hsplit hprev u hu
        · by_cases halready : (idx, args) ∈ skAppsUpTo Ψ K d
          · exact ih done idx args rest hsplit halready u hu
          · obtain ⟨suf, hsuf⟩ := skAppsUpTo_mono Ψ K (d₁ := d) (d₂ := K + 1) (by
              have hm : (idx, args) ∈ skAppsOrdered Ψ K := by
                rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
              have hup := ((fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mp hm).1
              clear ih hsplit hcur
              by_contra hlt
              have hle : K + 1 ≤ d := by omega
              obtain ⟨suf', hsuf'⟩ := skAppsUpTo_mono Ψ K hle
              rw [hsuf'] at halready
              exact halready (List.mem_append_left _ hup))
            have hord : skAppsOrdered Ψ K =
                fifoDedupAux [] (skAppsUpTo Ψ K d) ++
                fifoDedupAux (skAppsUpTo Ψ K d) suf := by
              dsimp only [skAppsOrdered]
              rw [hsuf, fifoDedupAux_append]
              congr 1
              rw [List.append_nil]
            have heq_app := hord.symm.trans hsplit
            have hnin_pre : (idx, args) ∉ fifoDedupAux [] (skAppsUpTo Ψ K d) := fun hm =>
              halready ((fifoDedupAux_mem [] (skAppsUpTo Ψ K d)).mp hm).1
            have hsub_pre : ∀ q ∈ skAppsUpTo Ψ K d, q ∈ done := by
              intro q hq
              have hqp : q ∈ fifoDedupAux [] (skAppsUpTo Ψ K d) :=
                (fifoDedupAux_mem [] (skAppsUpTo Ψ K d)).mpr ⟨hq, fun hf => by cases hf⟩
              exact riis_list_append_prefix_sub _ _ done heq_app hnin_pre q hqp
            obtain ⟨⟨ax, idx'⟩, _, hargs⟩ := List.mem_flatMap.mp hcur
            obtain ⟨args', hargs', heq⟩ := List.mem_map.mp hargs
            obtain ⟨_, rfl⟩ := Prod.mk.inj heq
            obtain ⟨_, hmem⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs'
            exact skTermClosed_mono hsub_pre u (skTermsLayer_closed Ψ K d u (hmem u hu))
  intro done idx args rest hsplit
  refine ⟨fun u hu => ?_, fun i' a' hmem u hu => ?_⟩
  · have hm : (idx, args) ∈ skAppsOrdered Ψ K := by
      rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
    have hup := ((fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mp hm).1
    exact hex_stage (K + 1) done idx args rest hsplit hup u hu
  · obtain ⟨d_pre, r_pre, hdr⟩ := List.mem_iff_append.mp hmem
    have hsplit2 : skAppsOrdered Ψ K = d_pre ++ (i', a') :: (r_pre ++ (idx, args) :: rest) := by
      rw [hsplit, hdr, List.append_assoc]; rfl
    have hm : (i', a') ∈ skAppsOrdered Ψ K := by
      rw [hsplit2]; exact List.mem_append_right _ List.mem_cons_self
    have hup := ((fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mp hm).1
    have hcl := hex_stage (K + 1) d_pre i' a' (r_pre ++ (idx, args) :: rest) hsplit2 hup u hu
    refine skTermClosed_mono (fun q hq => ?_) u hcl
    rw [hdr]; exact List.mem_append_left _ hq

private theorem skAppsUpTo_valid_elem (Ψ : RelAEPrinciple) (K : Nat) :
    ∀ {d : Nat} {idx : Nat} {args : List SkTerm},
      (idx, args) ∈ skAppsUpTo Ψ K d →
      ∃ ax : ExAxiom Ψ.sig, Ψ.exAxioms[idx]? = some ax ∧ ax ∈ Ψ.exAxioms ∧
        args ∈ listProdTuples (skTermsLayer Ψ K d) ax.a
  | 0, _, _, h => by cases h
  | d + 1, idx, args, h => by
      dsimp only [skAppsUpTo] at h
      rcases List.mem_append.mp h with hp | hc
      · obtain ⟨ax, hget, hmem, hargs⟩ := skAppsUpTo_valid_elem Ψ K hp
        obtain ⟨hlen, hmem_a⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs
        exact ⟨ax, hget, hmem, (mem_listProdTuples_iff (k := ax.a)).mpr
          ⟨hlen, fun u hu => skTermsLayer_mono_d Ψ K (Nat.le_succ d) u (hmem_a u hu)⟩⟩
      · obtain ⟨⟨ax, idx'⟩, hzip, hargs⟩ := List.mem_flatMap.mp hc
        obtain ⟨args', hargs', heq⟩ := List.mem_map.mp hargs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have ⟨_, hget⟩ := riis_mem_zipIdx_getElem? Ψ.exAxioms 0 hzip
        rw [Nat.sub_zero] at hget
        have hmem_ax : ax ∈ Ψ.exAxioms := List.mem_of_getElem? hget
        obtain ⟨hlen, hmem_a⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs'
        exact ⟨ax, hget, hmem_ax, (mem_listProdTuples_iff (k := ax.a)).mpr
          ⟨hlen, fun u hu => skTermsLayer_mono_d Ψ K (Nat.le_succ d) u (hmem_a u hu)⟩⟩

private def findFalsifiedClause? {N : Nat} (ρ : PartialAssign N) : CNF N → Option (Clause N)
  | [] => none
  | c :: cs => if c.falsifiedBy ρ then some c else findFalsifiedClause? ρ cs

private theorem findFalsifiedClause?_some {N : Nat} (ρ : PartialAssign N) :
    ∀ {cnf : CNF N} {c : Clause N},
      findFalsifiedClause? ρ cnf = some c → c ∈ cnf ∧ c.falsifiedBy ρ = true
  | [], _, h => by cases h
  | x :: xs, c, h => by
      dsimp only [findFalsifiedClause?] at h
      split_ifs at h with hf
      · obtain rfl := Option.some.inj h
        exact ⟨List.mem_cons_self, hf⟩
      · obtain ⟨hm, hfal⟩ := findFalsifiedClause?_some ρ h
        exact ⟨List.mem_cons_of_mem x hm, hfal⟩

private theorem findFalsifiedClause?_none {N : Nat} (ρ : PartialAssign N) :
    ∀ {cnf : CNF N}, findFalsifiedClause? ρ cnf = none → ∀ c ∈ cnf, c.falsifiedBy ρ = false
  | [], _, _, h => by cases h
  | x :: xs, h, c, hc => by
      dsimp only [findFalsifiedClause?] at h
      split_ifs at h with hf
      rcases List.mem_cons.mp hc with rfl | hmem
      · cases hfx : c.falsifiedBy ρ with
        | false => rfl
        | true => exact False.elim (hf hfx)
      · exact findFalsifiedClause?_none ρ h c hmem

private def branchOnVars {N : Nat} (cnf : CNF N) (vars : List (Fin N))
    (ρ : PartialAssign N) : DPLLTree N :=
  match vars with
  | [] =>
      match findFalsifiedClause? ρ cnf with
      | some c => .falsified c
      | none => .falsified []
  | v :: vs =>
      match ρ v with
      | some _ => branchOnVars cnf vs ρ
      | none =>
          .branch v (branchOnVars cnf vs (assignSet ρ v false))
                    (branchOnVars cnf vs (assignSet ρ v true))

private theorem branchOnVars_leaves_le {N : Nat} (cnf : CNF N) :
    ∀ (vars : List (Fin N)) (ρ : PartialAssign N),
      (branchOnVars cnf vars ρ).leaves ≤ 2 ^ vars.length
  | [], ρ => by
      dsimp only [branchOnVars, List.length_nil, Nat.pow_zero]
      cases findFalsifiedClause? ρ cnf <;> exact Nat.le_refl 1
  | v :: vs, ρ => by
      dsimp only [branchOnVars, List.length_cons]
      rw [Nat.pow_succ]
      cases hv : ρ v with
      | some _ =>
          dsimp only
          have ih := branchOnVars_leaves_le cnf vs ρ
          have hpos : 0 < 2 ^ vs.length := Nat.pow_pos Nat.zero_lt_two
          omega
      | none =>
          dsimp only [DPLLTree.leaves]
          have ih0 := branchOnVars_leaves_le cnf vs (assignSet ρ v false)
          have ih1 := branchOnVars_leaves_le cnf vs (assignSet ρ v true)
          omega

private theorem branchOnVars_valid {N : Nat} (cnf : CNF N) :
    ∀ (vars : List (Fin N)) (ρ : PartialAssign N),
      (∀ ρ' : PartialAssign N,
        (∀ u b, ρ u = some b → ρ' u = some b) →
        (∀ v ∈ vars, ∃ b, ρ' v = some b) →
        ∃ c ∈ cnf, Clause.falsifiedBy ρ' c = true) →
      (branchOnVars cnf vars ρ).isValid cnf ρ = true
  | [], ρ, hleaf => by
      obtain ⟨c, hc, hfal⟩ := hleaf ρ (fun _ _ h => h) (fun _ h => by cases h)
      dsimp only [branchOnVars]
      cases hf : findFalsifiedClause? ρ cnf with
      | none =>
          have hne := findFalsifiedClause?_none ρ hf c hc
          rw [hne] at hfal; cases hfal
      | some c' =>
          obtain ⟨hc'_mem, hc'_fal⟩ := findFalsifiedClause?_some ρ hf
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hc'_mem, hc'_fal⟩
  | v :: vs, ρ, hleaf => by
      dsimp only [branchOnVars]
      cases hrv : ρ v with
      | some b =>
          refine branchOnVars_valid cnf vs ρ fun ρ' hsub hvars => ?_
          apply hleaf ρ' hsub
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact ⟨b, hsub u b hrv⟩
          · exact hvars u hus
      | none =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          refine ⟨⟨hrv, ?_⟩, ?_⟩
          · refine branchOnVars_valid cnf vs (assignSet ρ v false) fun ρ' hsub hvars => ?_
            apply hleaf ρ' (fun u b hu => hsub u b (by
              by_cases huv : u = v
              · subst huv; rw [hu] at hrv; cases hrv
              · rw [assignSet_ne ρ huv]; exact hu))
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hus
            · exact ⟨false, hsub u false (assignSet_self ρ u false)⟩
            · exact hvars u hus
          · refine branchOnVars_valid cnf vs (assignSet ρ v true) fun ρ' hsub hvars => ?_
            apply hleaf ρ' (fun u b hu => hsub u b (by
              by_cases huv : u = v
              · subst huv; rw [hu] at hrv; cases hrv
              · rw [assignSet_ne ρ huv]; exact hu))
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hus
            · exact ⟨true, hsub u true (assignSet_self ρ u true)⟩
            · exact hvars u hus

private def branchExTuples {N : Nat} {α : Type} (origC : Clause N) (litOf : α → Lit N)
    (ys : List α) (ρ : PartialAssign N) (cont : α → PartialAssign N → DPLLTree N) :
    DPLLTree N :=
  match ys with
  | [] => .falsified origC
  | y :: ys' =>
      let lt := litOf y
      match ρ lt.var with
      | some b =>
          if b == lt.sign then cont y ρ
          else branchExTuples origC litOf ys' ρ cont
      | none =>
          let dSat := cont y (assignSet ρ lt.var lt.sign)
          let dFal := branchExTuples origC litOf ys' (assignSet ρ lt.var (!lt.sign)) cont
          if lt.sign then .branch lt.var dFal dSat
          else .branch lt.var dSat dFal

private theorem branchExTuples_leaves_le {N : Nat} {α : Type} (origC : Clause N)
    (litOf : α → Lit N) (B : Nat) (hB : 1 ≤ B) :
    ∀ (ys : List α) (ρ : PartialAssign N) (cont : α → PartialAssign N → DPLLTree N),
      (∀ y ρ', (cont y ρ').leaves ≤ B) →
      (branchExTuples origC litOf ys ρ cont).leaves ≤ (ys.length + 1) * B
  | [], _, _, _ => by dsimp only [branchExTuples, DPLLTree.leaves, List.length_nil]; omega
  | y :: ys', ρ, cont, hcont => by
      dsimp only [branchExTuples, List.length_cons]
      cases hrv : ρ (litOf y).var with
      | some b =>
          by_cases hsign : b == (litOf y).sign
          · simp only [hsign, ↓reduceIte]
            have h1 := hcont y ρ
            have h2 : B ≤ (ys'.length + 1 + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
            exact Nat.le_trans h1 h2
          · have hbf : (b == (litOf y).sign) = false := Bool.eq_false_iff.mpr hsign
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have ih := branchExTuples_leaves_le origC litOf B hB ys' ρ cont hcont
            have hle : (ys'.length + 1) * B ≤ (ys'.length + 1 + 1) * B :=
              Nat.mul_le_mul_right B (Nat.le_succ _)
            exact Nat.le_trans ih hle
      | none =>
          have h1 := hcont y (assignSet ρ (litOf y).var (litOf y).sign)
          have h2 := branchExTuples_leaves_le origC litOf B hB ys'
            (assignSet ρ (litOf y).var (!(litOf y).sign)) cont hcont
          have hmul : (ys'.length + 1 + 1) * B = (ys'.length + 1) * B + B := by
            rw [Nat.add_mul, Nat.one_mul]
          cases hs : (litOf y).sign
          · rw [hs] at h1 h2
            simp only [hs, Bool.false_eq_true, ↓reduceIte, DPLLTree.leaves] at h1 h2 ⊢
            omega
          · rw [hs] at h1 h2
            simp only [hs, ↓reduceIte, DPLLTree.leaves] at h1 h2 ⊢
            omega

private theorem branchExTuples_valid {N : Nat} {α : Type} (cnf : CNF N)
    (origC : Clause N) (horig : origC ∈ cnf) (litOf : α → Lit N) :
    ∀ (ys : List α) (ρ : PartialAssign N) (cont : α → PartialAssign N → DPLLTree N),
      (∀ lt ∈ origC, ρ lt.var = some (!lt.sign) ∨ ∃ y ∈ ys, litOf y = lt) →
      (∀ y ∈ ys, litOf y ∈ origC) →
      (∀ y ρ', y ∈ ys →
        (∀ u b, ρ u = some b → ρ' u = some b) →
        ρ' (litOf y).var = some (litOf y).sign →
        (cont y ρ').isValid cnf ρ' = true) →
      (branchExTuples origC litOf ys ρ cont).isValid cnf ρ = true
  | [], ρ, _, hcov, _, _ => by
      dsimp only [branchExTuples, DPLLTree.isValid]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨horig, (Clause.falsifiedBy_iff ρ origC).mpr fun lt hlt => ?_⟩
      rcases hcov lt hlt with hfal | ⟨_, hy, _⟩
      · exact hfal
      · cases hy
  | y :: ys', ρ, cont, hcov, hmem, hcont => by
      dsimp only [branchExTuples]
      cases hrv : ρ (litOf y).var with
      | some b =>
          by_cases hsign : b == (litOf y).sign
          · simp only [hsign, ↓reduceIte]
            have hb : b = (litOf y).sign := beq_iff_eq.mp hsign
            subst hb
            exact hcont y ρ List.mem_cons_self (fun _ _ h => h) hrv
          · have hbf : (b == (litOf y).sign) = false := Bool.eq_false_iff.mpr hsign
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have hnb : b = !(litOf y).sign := by
              cases hb : b <;> cases hs : (litOf y).sign <;> simp_all
            refine branchExTuples_valid cnf origC horig litOf ys' ρ cont
              (fun lt hlt => ?_)
              (fun z hz => hmem z (List.mem_cons_of_mem y hz))
              (fun z ρ' hz hsub hsat => hcont z ρ' (List.mem_cons_of_mem y hz) hsub hsat)
            rcases hcov lt hlt with hfal | ⟨z, hz, rfl⟩
            · exact Or.inl hfal
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl (by rw [hrv, hnb])
              · exact Or.inr ⟨z, hz', rfl⟩
      | none =>
          have hsub_ext : ∀ (bval : Bool) (u b : _),
              ρ u = some b → assignSet ρ (litOf y).var bval u = some b := by
            intro bval u b hu
            by_cases huv : u = (litOf y).var
            · subst huv; rw [hu] at hrv; cases hrv
            · rw [assignSet_ne ρ huv]; exact hu
          have hfal_cov : ∀ lt ∈ origC,
              assignSet ρ (litOf y).var (!(litOf y).sign) lt.var = some (!lt.sign) ∨
              ∃ z ∈ ys', litOf z = lt := by
            intro lt hlt
            rcases hcov lt hlt with hfal | ⟨z, hz, rfl⟩
            · exact Or.inl (hsub_ext _ lt.var (!lt.sign) hfal)
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl (assignSet_self ρ (litOf z).var (!(litOf z).sign))
              · exact Or.inr ⟨z, hz', rfl⟩
          have hsat_ok : (cont y (assignSet ρ (litOf y).var (litOf y).sign)).isValid cnf
              (assignSet ρ (litOf y).var (litOf y).sign) = true :=
            hcont y _ List.mem_cons_self (hsub_ext _) (assignSet_self _ _ _)
          have hfal_ok : (branchExTuples origC litOf ys'
              (assignSet ρ (litOf y).var (!(litOf y).sign)) cont).isValid cnf
              (assignSet ρ (litOf y).var (!(litOf y).sign)) = true :=
            branchExTuples_valid cnf origC horig litOf ys' _ cont hfal_cov
              (fun z hz => hmem z (List.mem_cons_of_mem y hz))
              (fun z ρ' hz hsub hsat => hcont z ρ' (List.mem_cons_of_mem y hz)
                (fun u b hu => hsub u b (hsub_ext _ u b hu)) hsat)
          cases hs : (litOf y).sign
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none] at hsat_ok hfal_ok ⊢
            exact ⟨⟨hrv, hsat_ok⟩, hfal_ok⟩
          · simp only [hs, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none] at hsat_ok hfal_ok ⊢
            exact ⟨⟨hrv, hfal_ok⟩, hsat_ok⟩

private def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

private def relQueryBound (Ψ : RelAEPrinciple) (K : Nat) : Nat :=
  listNatSum ((List.finRange Ψ.sig.numRels).map fun r =>
    (listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r)).length)

private def maxExB (Ψ : RelAEPrinciple) : Nat :=
  Ψ.exAxioms.foldl (fun m ax => max m ax.b) 0

private theorem riis_ex_b_le (Ψ : RelAEPrinciple) :
    ∀ (axs : List (ExAxiom Ψ.sig)) (init : Nat),
      (∀ ax ∈ axs, ax.b ≤ axs.foldl (fun m x => max m x.b) init) ∧
      init ≤ axs.foldl (fun m x => max m x.b) init := by
  intro axs
  induction axs with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons x xs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init x.b)
      refine ⟨fun ax hax => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hax with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 ax hmem

private theorem ex_b_le_maxExB (Ψ : RelAEPrinciple) {ax : ExAxiom Ψ.sig}
    (hax : ax ∈ Ψ.exAxioms) : ax.b ≤ maxExB Ψ :=
  (riis_ex_b_le Ψ Ψ.exAxioms 0).1 ax hax

private def riisPhase2Vars (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n)
    (env : SkTerm → Fin n) : List (Fin (relVarCount Ψ.sig n)) :=
  (List.finRange Ψ.sig.numRels).flatMap fun r =>
    (listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r)).map fun ts =>
      relVar Ψ.sig n hn r (fun i => env (ts.getD i.val (SkTerm.const 0)))

private theorem riisPhase2Vars_length (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n)
    (env : SkTerm → Fin n) :
    (riisPhase2Vars Ψ K n hn env).length = relQueryBound Ψ K := by
  dsimp only [riisPhase2Vars, relQueryBound]
  induction List.finRange Ψ.sig.numRels with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons, listNatSum, List.length_append, List.length_map]
      omega

private def buildDPLLApps (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n)
    (apps_rem : List (Nat × List SkTerm)) (env : SkTerm → Fin n)
    (ρ : PartialAssign (relVarCount Ψ.sig n)) : DPLLTree (relVarCount Ψ.sig n) :=
  match apps_rem with
  | [] => branchOnVars (relAECNF Ψ n hn) (riisPhase2Vars Ψ K n hn env) ρ
  | (idx, args) :: rest =>
      match Ψ.exAxioms[idx]? with
      | none => buildDPLLApps Ψ K n hn rest env ρ
      | some ax =>
          let x : Fin ax.a → Fin n := fun i => env (args.getD i.val (SkTerm.const 0))
          let origC := instExClause Ψ.sig n hn ax x
          let litOf : (Fin ax.b → Fin n) → Lit (relVarCount Ψ.sig n) := fun y =>
            ⟨relVar Ψ.sig n hn ax.r (fun t => evalExArg x y (ax.args t)), ax.sign⟩
          branchExTuples origC litOf (allTuples n hn ax.b) ρ fun y ρ' =>
            let env' : SkTerm → Fin n := fun t =>
              match t with
              | .sk idx' args' j' =>
                  if hj : idx' = idx ∧ args' = args ∧ j' < ax.b then y ⟨j', hj.2.2⟩
                  else env t
              | .const _ => env t
            buildDPLLApps Ψ K n hn rest env' ρ'

private theorem buildDPLLApps_leaves_le (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n) :
    ∀ (apps_rem : List (Nat × List SkTerm)) (env : SkTerm → Fin n)
      (ρ : PartialAssign (relVarCount Ψ.sig n)),
      (∀ p ∈ apps_rem, ∀ ax : ExAxiom Ψ.sig, Ψ.exAxioms[p.1]? = some ax → ax ∈ Ψ.exAxioms) →
      (buildDPLLApps Ψ K n hn apps_rem env ρ).leaves ≤
        (n ^ maxExB Ψ + 1) ^ apps_rem.length * 2 ^ relQueryBound Ψ K
  | [], env, ρ, _ => by
      dsimp only [buildDPLLApps, List.length_nil, Nat.pow_zero]
      rw [Nat.one_mul, ← riisPhase2Vars_length Ψ K n hn env]
      exact branchOnVars_leaves_le (relAECNF Ψ n hn) _ ρ
  | (idx, args) :: rest, env, ρ, hax_mem => by
      dsimp only [buildDPLLApps, List.length_cons]
      have hpos_B : 1 ≤ (n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos Nat.zero_lt_two)
      have hrest_mem : ∀ p ∈ rest, ∀ ax : ExAxiom Ψ.sig,
          Ψ.exAxioms[p.1]? = some ax → ax ∈ Ψ.exAxioms :=
        fun p hp => hax_mem p (List.mem_cons_of_mem _ hp)
      cases hget : Ψ.exAxioms[idx]? with
      | none =>
          have ih := buildDPLLApps_leaves_le Ψ K n hn rest env ρ hrest_mem
          rw [Nat.pow_succ, Nat.mul_right_comm]
          have h1 : 1 ≤ n ^ maxExB Ψ + 1 := Nat.succ_le_succ (Nat.zero_le _)
          calc (buildDPLLApps Ψ K n hn rest env ρ).leaves
              ≤ (n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K := ih
            _ = ((n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K) * 1 :=
                (Nat.mul_one _).symm
            _ ≤ ((n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K) * (n ^ maxExB Ψ + 1) :=
                Nat.mul_le_mul_left _ h1
      | some ax =>
          have hmem_ax : ax ∈ Ψ.exAxioms := hax_mem (idx, args) List.mem_cons_self ax hget
          have hb_le : ax.b ≤ maxExB Ψ := ex_b_le_maxExB Ψ hmem_ax
          have htuples_len : (allTuples n hn ax.b).length ≤ n ^ maxExB Ψ := by
            dsimp only [allTuples]
            rw [List.length_map, List.length_finRange]
            exact Nat.pow_le_pow_right hn hb_le
          let x : Fin ax.a → Fin n := fun i => env (args.getD i.val (SkTerm.const 0))
          let origC := instExClause Ψ.sig n hn ax x
          let litOf : (Fin ax.b → Fin n) → Lit (relVarCount Ψ.sig n) := fun y =>
            ⟨relVar Ψ.sig n hn ax.r (fun t => evalExArg x y (ax.args t)), ax.sign⟩
          let cont : (Fin ax.b → Fin n) → PartialAssign (relVarCount Ψ.sig n) →
              DPLLTree (relVarCount Ψ.sig n) := fun y ρ' =>
            let env' : SkTerm → Fin n := fun t =>
              match t with
              | .sk idx' args' j' =>
                  if hj : idx' = idx ∧ args' = args ∧ j' < ax.b then y ⟨j', hj.2.2⟩
                  else env t
              | .const _ => env t
            buildDPLLApps Ψ K n hn rest env' ρ'
          have hbranch := branchExTuples_leaves_le origC litOf
            ((n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K) hpos_B
            (allTuples n hn ax.b) ρ cont (fun y ρ' =>
              buildDPLLApps_leaves_le Ψ K n hn rest _ ρ' hrest_mem)
          have hmul : ((allTuples n hn ax.b).length + 1) *
              ((n ^ maxExB Ψ + 1) ^ rest.length * 2 ^ relQueryBound Ψ K) ≤
              (n ^ maxExB Ψ + 1) ^ (rest.length + 1) * 2 ^ relQueryBound Ψ K := by
            rw [Nat.pow_succ, Nat.mul_comm ((n ^ maxExB Ψ + 1) ^ rest.length) (n ^ maxExB Ψ + 1),
              Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.succ_le_succ htuples_len)
          exact Nat.le_trans hbranch hmul

private def AppsStateInv (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n) (hKn : K ≤ n)
    (done : List (Nat × List SkTerm)) (env : SkTerm → Fin n)
    (ρ : PartialAssign (relVarCount Ψ.sig n)) : Prop :=
  (∀ k : Nat, (hk : k < K) → env (.const k) = ⟨k, Nat.lt_of_lt_of_le hk hKn⟩) ∧
  (∀ (idx : Nat) (args : List SkTerm) (ax : ExAxiom Ψ.sig),
    (idx, args) ∈ done → Ψ.exAxioms[idx]? = some ax →
    args ∈ listProdTuples (skTermsLayer Ψ K K) ax.a →
    ρ (relVar Ψ.sig n hn ax.r (fun t =>
      env (if (ax.args t).val < ax.a then args.getD (ax.args t).val (SkTerm.const 0)
           else .sk idx args ((ax.args t).val - ax.a)))) = some ax.sign)

private theorem buildDPLLApps_valid (Ψ : RelAEPrinciple) (K n : Nat) (hn : 1 ≤ n)
    (hKn : K ≤ n) (hUnsat : HerbrandInstUnsat Ψ K) :
    ∀ (apps_rem done : List (Nat × List SkTerm)) (env : SkTerm → Fin n)
      (ρ : PartialAssign (relVarCount Ψ.sig n)),
      skAppsOrdered Ψ K = done ++ apps_rem →
      AppsStateInv Ψ K n hn hKn done env ρ →
      (buildDPLLApps Ψ K n hn apps_rem env ρ).isValid (relAECNF Ψ n hn) ρ = true
  | [], done, env, ρ, hsplit, ⟨hconsts, hexs⟩ => by
      dsimp only [buildDPLLApps]
      refine branchOnVars_valid (relAECNF Ψ n hn) (riisPhase2Vars Ψ K n hn env) ρ
        fun ρ' hsub hvars => ?_
      let vAtom : SkAtom Ψ → Bool := fun
        | .eq t₁ t₂ => decide (env t₁ = env t₂)
        | .rel r ts =>
            match ρ' (relVar Ψ.sig n hn r (fun i => env (ts.getD i.val (SkTerm.const 0)))) with
            | some b => b
            | none => false
      obtain ⟨c_sk, hc_sk, hfal_sk⟩ := hUnsat vAtom
      dsimp only [skTheoryAt, skTheoryOver] at hc_sk
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq] at hc_sk
      rcases hc_sk with ((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hc7)
      · obtain ⟨uc, huc, τ, hτ, rfl⟩ := hc1
        let ρτ : Fin uc.d → Fin n := fun i => env (τ.getD i.val (SkTerm.const 0))
        cases hc_inst : instUnivClause Ψ.sig n hn uc ρτ with
        | none =>
            exfalso
            dsimp only [instUnivClause] at hc_inst
            split_ifs at hc_inst with hteq
            obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hteq
            cases l with
            | rel _ _ _ => cases hlev
            | eq i j sign =>
                have hsl_in : ⟨.eq (τ.getD i.val (SkTerm.const 0))
                    (τ.getD j.val (SkTerm.const 0)), sign⟩ ∈ skUnivClause Ψ uc τ :=
                  List.mem_map.mpr ⟨.eq i j sign, hl, rfl⟩
                have hbf : evalSkLit vAtom ⟨.eq (τ.getD i.val (SkTerm.const 0))
                    (τ.getD j.val (SkTerm.const 0)), sign⟩ ≠ true :=
                  List.any_eq_false.mp hfal_sk _ hsl_in
                dsimp only [evalSkLit, vAtom, ρτ] at hbf hlev
                exact hbf hlev
        | some c_p =>
            refine ⟨c_p, instUnivClause_mem_relAECNF huc ρτ hc_inst, ?_⟩
            dsimp only [instUnivClause] at hc_inst
            split_ifs at hc_inst
            obtain rfl := Option.some.inj hc_inst
            refine (Clause.falsifiedBy_iff ρ' _).mpr fun lt hlt => ?_
            obtain ⟨fl, hfl_mem, hfl_map⟩ := List.mem_filterMap.mp hlt
            cases fl with
            | eq _ _ _ => cases hfl_map
            | rel r args sign =>
                simp only [Option.some.injEq] at hfl_map
                subst hfl_map
                let ts : List SkTerm := List.ofFn fun t => τ.getD (args t).val (SkTerm.const 0)
                have hts_mem : ts ∈ listProdTuples (skTermsLayer Ψ K (K + 1)) (Ψ.sig.arity r) := by
                  refine (mem_listProdTuples_iff (k := Ψ.sig.arity r)).mpr
                    ⟨List.length_ofFn, fun z hz => ?_⟩
                  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
                  obtain ⟨hτ_len, hτ_sub⟩ := (mem_listProdTuples_iff (k := uc.d)).mp hτ
                  have hi : (args t).val < τ.length := by rw [hτ_len]; exact (args t).isLt
                  have hget : τ.getD (args t).val (SkTerm.const 0) = τ[(args t).val] := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  rw [hget]; exact hτ_sub _ (List.getElem_mem hi)
                let vRel := relVar Ψ.sig n hn r (fun t => env (ts.getD t.val (SkTerm.const 0)))
                have hvRel_eq : vRel = relVar Ψ.sig n hn r (fun t => ρτ (args t)) := by
                  dsimp only [vRel, ρτ]; congr 1; funext t
                  dsimp only [ts]; rw [riis_getD_ofFn]
                have hv_in : vRel ∈ riisPhase2Vars Ψ K n hn env := by
                  dsimp only [riisPhase2Vars]
                  exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
                    List.mem_map.mpr ⟨ts, hts_mem, rfl⟩⟩
                obtain ⟨b, hb⟩ := hvars vRel hv_in
                rw [hvRel_eq] at hb
                have hsl_in : ⟨.rel r ts, sign⟩ ∈ skUnivClause Ψ uc τ :=
                  List.mem_map.mpr ⟨.rel r args sign, hfl_mem, rfl⟩
                have hbf : evalSkLit vAtom ⟨.rel r ts, sign⟩ ≠ true :=
                  List.any_eq_false.mp hfal_sk _ hsl_in
                dsimp only [evalSkLit, vAtom] at hbf
                change ((match ρ' vRel with | some b => b | none => false) == sign) ≠ true at hbf
                rw [hvRel_eq, hb] at hbf
                dsimp only
                rw [hb]
                congr 1
                cases b <;> cases sign <;> first | rfl | exact False.elim (hbf rfl)
      · exfalso
        obtain ⟨⟨ax, idx⟩, hzip, xs, hxs, rfl⟩ := hc2
        have ⟨_, hget⟩ := riis_mem_zipIdx_getElem? Ψ.exAxioms 0 hzip
        rw [Nat.sub_zero] at hget
        have hin_up : (idx, xs) ∈ skAppsUpTo Ψ K (K + 1) := by
          dsimp only [skAppsUpTo]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(ax, idx), hzip,
            List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩)
        have hin_ord : (idx, xs) ∈ skAppsOrdered Ψ K :=
          (fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mpr ⟨hin_up, fun h => by cases h⟩
        rw [hsplit, List.append_nil] at hin_ord
        have hρ_val := hexs idx xs ax hin_ord hget hxs
        have hρ'_val := hsub _ _ hρ_val
        simp only [skExClause, evalSkClause, List.any_cons, List.any_nil, Bool.or_false,
          evalSkLit, vAtom] at hfal_sk
        have hargs_eq : (fun i : Fin (Ψ.sig.arity ax.r) =>
            env ((List.ofFn fun t =>
              if (ax.args t).val < ax.a then xs.getD (ax.args t).val (SkTerm.const 0)
              else SkTerm.sk idx xs ((ax.args t).val - ax.a)).getD i.val (SkTerm.const 0))) =
            (fun t : Fin (Ψ.sig.arity ax.r) =>
              env (if (ax.args t).val < ax.a then xs.getD (ax.args t).val (SkTerm.const 0)
                   else SkTerm.sk idx xs ((ax.args t).val - ax.a))) := by
          funext i; rw [riis_getD_ofFn]
        change ((match ρ' (relVar Ψ.sig n hn ax.r _) with | some b => b | none => false) ==
          ax.sign) = false at hfal_sk
        rw [hargs_eq, hρ'_val] at hfal_sk
        simp only [beq_self_eq_true] at hfal_sk
        cases hfal_sk
      · exfalso
        obtain ⟨t, _, rfl⟩ := hc3
        simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit,
          vAtom, decide_true, beq_self_eq_true] at hfal_sk
        cases hfal_sk
      · exfalso
        obtain ⟨t, _, s, _, rfl⟩ := hc4
        simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit,
          vAtom] at hfal_sk
        by_cases hts : env t = env s
        · simp [hts] at hfal_sk
        · have hst : env s ≠ env t := fun h => hts h.symm
          simp [hts, hst] at hfal_sk
      · exfalso
        obtain ⟨t, _, s, _, u, _, rfl⟩ := hc5
        simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit,
          vAtom] at hfal_sk
        by_cases hts : env t = env s <;> by_cases hsu : env s = env u
        · have htu : env t = env u := hts.trans hsu
          simp [hts, hsu, htu] at hfal_sk
        · simp [hts, hsu] at hfal_sk
        · simp [hts] at hfal_sk
        · simp [hts] at hfal_sk
      · exfalso
        obtain ⟨r, _, ts, hts, ss, hss, rfl⟩ := hc6
        by_cases hcoord : ∀ i : Fin (Ψ.sig.arity r),
            env (ts.getD i.val (SkTerm.const 0)) = env (ss.getD i.val (SkTerm.const 0))
        · have heq_args : (fun i : Fin (Ψ.sig.arity r) => env (ts.getD i.val (SkTerm.const 0))) =
              (fun i : Fin (Ψ.sig.arity r) => env (ss.getD i.val (SkTerm.const 0))) :=
            funext hcoord
          have hrel_t : evalSkLit vAtom ⟨.rel r ts, false⟩ = true ∨
              evalSkLit vAtom ⟨.rel r ss, true⟩ = true := by
            dsimp only [evalSkLit, vAtom]
            rw [heq_args]
            cases ρ' (relVar Ψ.sig n hn r (fun i => env (ss.getD i.val (SkTerm.const 0)))) with
            | none => exact Or.inl rfl
            | some b => cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases hrel_t with hl | hr
          · have hf := List.any_eq_false.mp hfal_sk ⟨.rel r ts, false⟩
              (List.mem_append_right _ List.mem_cons_self)
            exact hf hl
          · have hf := List.any_eq_false.mp hfal_sk ⟨.rel r ss, true⟩
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact hf hr
        · have hex : ∃ i : Fin (Ψ.sig.arity r),
              env (ts.getD i.val (SkTerm.const 0)) ≠ env (ss.getD i.val (SkTerm.const 0)) := by
            by_contra hne; apply hcoord; intro i; by_contra hi; exact hne ⟨i, hi⟩
          obtain ⟨i, hi⟩ := hex
          have hm : ⟨.eq (ts.getD i.val (SkTerm.const 0)) (ss.getD i.val (SkTerm.const 0)), false⟩ ∈
              skCongrClause Ψ r ts ss :=
            List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          have hf := List.any_eq_false.mp hfal_sk _ hm
          dsimp only [evalSkLit, vAtom] at hf
          rw [decide_eq_false hi] at hf
          exact hf rfl
      · exfalso
        obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := hc7
        simp only [evalSkClause, List.any_cons, List.any_nil, Bool.or_false, evalSkLit,
          vAtom] at hfal_sk
        rw [hconsts i hi, hconsts j hj] at hfal_sk
        have hne : (⟨i, Nat.lt_of_lt_of_le hi hKn⟩ : Fin n) ≠
            ⟨j, Nat.lt_of_lt_of_le hj hKn⟩ := by
          intro h; have h' := Fin.mk.inj h; omega
        rw [decide_eq_false hne] at hfal_sk
        cases hfal_sk
  | (idx, args) :: rest, done, env, ρ, hsplit, ⟨hconsts, hexs⟩ => by
      dsimp only [buildDPLLApps]
      have hnd_ord : (skAppsOrdered Ψ K).Nodup := fifoDedupAux_nodup [] (skAppsUpTo Ψ K (K + 1))
      have hin_ord : (idx, args) ∈ skAppsOrdered Ψ K := by
        rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
      have hin_up : (idx, args) ∈ skAppsUpTo Ψ K (K + 1) :=
        ((fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mp hin_ord).1
      obtain ⟨ax, hget, hax_mem, hargs_mem⟩ := skAppsUpTo_valid_elem Ψ K hin_up
      rw [hget]
      dsimp only
      let x : Fin ax.a → Fin n := fun i => env (args.getD i.val (SkTerm.const 0))
      let origC := instExClause Ψ.sig n hn ax x
      let litOf : (Fin ax.b → Fin n) → Lit (relVarCount Ψ.sig n) := fun y =>
        ⟨relVar Ψ.sig n hn ax.r (fun t => evalExArg x y (ax.args t)), ax.sign⟩
      have horig : origC ∈ relAECNF Ψ n hn := instExClause_mem_relAECNF hax_mem x
      refine branchExTuples_valid (relAECNF Ψ n hn) origC horig litOf (allTuples n hn ax.b) ρ _
        (fun lt hlt => ?_)
        (fun y hy => List.mem_map.mpr ⟨y, hy, rfl⟩)
        (fun y ρ' _ hsub hsat => ?_)
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hlt
        exact Or.inr ⟨y, mem_allTuples n hn ax.b y, rfl⟩
      · have hnin : (idx, args) ∉ done := by
          rw [hsplit] at hnd_ord
          intro hm
          obtain ⟨d₁, d₂, hd⟩ := List.mem_iff_append.mp hm
          rw [hd, List.append_assoc, List.cons_append] at hnd_ord
          obtain ⟨hnd1, _⟩ := List.nodup_cons.mp (by
            have : ∀ l₁ l₂ : List (Nat × List SkTerm), (l₁ ++ l₂).Nodup → l₂.Nodup := by
              intro l₁ l₂ h
              induction l₁ with
              | nil => exact h
              | cons _ _ ih => exact ih (List.nodup_cons.mp h).2
            exact this d₁ ((idx, args) :: (d₂ ++ (idx, args) :: rest)) hnd_ord)
          exact hnd1 (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨hcur_closed, hdone_closed⟩ := skAppsOrdered_args_closed Ψ K done idx args rest hsplit
        let env' : SkTerm → Fin n := fun t =>
          match t with
          | .sk idx' args' j' =>
              if hj : idx' = idx ∧ args' = args ∧ j' < ax.b then y ⟨j', hj.2.2⟩
              else env t
          | .const _ => env t
        have hdone_ext : skAppsOrdered Ψ K = (done ++ [(idx, args)]) ++ rest := by
          rw [hsplit, List.append_assoc]; rfl
        refine buildDPLLApps_valid Ψ K n hn hKn hUnsat rest (done ++ [(idx, args)]) env' ρ'
          hdone_ext ⟨fun k hk => hconsts k hk, fun i' a' ax' hi' hget' ha' => ?_⟩
        have henv'_closed : ∀ t : SkTerm, skTermClosed done t = true → env' t = env t :=
          riis_env_eq_of_closed hnin (fun _ => rfl) (fun i' a' j' hne => by
            dsimp only [env']
            split_ifs with hj
            · exact False.elim (hne (Prod.ext hj.1 hj.2.1))
            · rfl)
        rcases List.mem_append.mp hi' with h_old | h_new
        · have h_old_eq := hexs i' a' ax' h_old hget' ha'
          have h_ext := hsub _ _ h_old_eq
          have hin_old : (i', a') ≠ (idx, args) := fun heq => hnin (heq ▸ h_old)
          have ha'_closed := hdone_closed i' a' h_old
          have heq_fn : (fun t : Fin (Ψ.sig.arity ax'.r) =>
              env' (if (ax'.args t).val < ax'.a then a'.getD (ax'.args t).val (SkTerm.const 0)
                   else .sk i' a' ((ax'.args t).val - ax'.a))) =
              (fun t : Fin (Ψ.sig.arity ax'.r) =>
              env (if (ax'.args t).val < ax'.a then a'.getD (ax'.args t).val (SkTerm.const 0)
                   else .sk i' a' ((ax'.args t).val - ax'.a))) := by
            funext t
            split_ifs with hlt
            · refine henv'_closed _ (ha'_closed _ ?_)
              obtain ⟨hlen, _⟩ := (mem_listProdTuples_iff (k := ax'.a)).mp ha'
              have hi_len : (ax'.args t).val < a'.length := by rw [hlen]; exact hlt
              have hget_a : a'.getD (ax'.args t).val (SkTerm.const 0) = a'[(ax'.args t).val] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
              rw [hget_a]; exact List.getElem_mem hi_len
            · dsimp only [env']
              split_ifs with hj
              · exact False.elim (hin_old (Prod.ext hj.1 hj.2.1))
              · rfl
          rw [heq_fn]; exact h_ext
        · obtain ⟨hi'_eq, ha'_eq⟩ := Prod.mk.inj (List.mem_singleton.mp h_new)
          have hget'' : Ψ.exAxioms[idx]? = some ax' := hi'_eq ▸ hget'
          rw [hget] at hget''
          obtain rfl := Option.some.inj hget''
          rw [hi'_eq, ha'_eq]
          have heq_fn : (fun t : Fin (Ψ.sig.arity ax.r) =>
              env' (if (ax.args t).val < ax.a then args.getD (ax.args t).val (SkTerm.const 0)
                   else .sk idx args ((ax.args t).val - ax.a))) =
              (fun t : Fin (Ψ.sig.arity ax.r) => evalExArg x y (ax.args t)) := by
            funext t
            dsimp only [evalExArg]
            split_ifs with hlt
            · refine henv'_closed _ (hcur_closed _ ?_)
              obtain ⟨hlen, _⟩ := (mem_listProdTuples_iff (k := ax.a)).mp hargs_mem
              have hi_len : (ax.args t).val < args.length := by rw [hlen]; exact hlt
              have hget_a : args.getD (ax.args t).val (SkTerm.const 0) = args[(ax.args t).val] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
              rw [hget_a]; exact List.getElem_mem hi_len
            · dsimp only [env']
              have hsub_lt : (ax.args t).val - ax.a < ax.b := by
                have := (ax.args t).isLt; omega
              split_ifs with h
              · rfl
              · exact False.elim (h ⟨rfl, rfl, hsub_lt⟩)
          rw [heq_fn]; exact hsat

private theorem riis_treeRes_size_le_two_mul_leaves {n : Nat} (t : TreeResTree n) :
    t.size + 1 = 2 * t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ _ _ ihL ihR =>
      simp only [TreeResTree.size, TreeResTree.leaves]
      omega

private theorem herbrand_depth_implies_dpll (Ψ : RelAEPrinciple) (K : Nat)
    (hUnsat : HerbrandInstUnsat Ψ K) :
    ∀ (n : Nat) (hn : max 1 K ≤ n),
      ∃ d : DPLLRefutation (relAECNF Ψ n (by omega)),
        d.tree.leaves ≤
          (n ^ maxExB Ψ + 1) ^ (skAppsOrdered Ψ K).length * 2 ^ relQueryBound Ψ K := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hKn : K ≤ n := by omega
  let baseEnv : SkTerm → Fin n := fun
    | .const k => if hk : k < n then ⟨k, hk⟩ else ⟨0, hn1⟩
    | .sk _ _ _ => ⟨0, hn1⟩
  let dTree := buildDPLLApps Ψ K n hn1 (skAppsOrdered Ψ K) baseEnv
    (emptyAssign (relVarCount Ψ.sig n))
  have hvalid : dTree.isValid (relAECNF Ψ n hn1) (emptyAssign (relVarCount Ψ.sig n)) = true :=
    buildDPLLApps_valid Ψ K n hn1 hKn hUnsat (skAppsOrdered Ψ K) [] baseEnv
      (emptyAssign (relVarCount Ψ.sig n)) rfl
      ⟨fun k hk => by
          dsimp only [baseEnv]
          have hk' : k < n := Nat.lt_of_lt_of_le hk hKn
          simp only [hk', ↓reduceDIte],
        fun _ _ _ hm => by cases hm⟩
  have hleaves : dTree.leaves ≤
      (n ^ maxExB Ψ + 1) ^ (skAppsOrdered Ψ K).length * 2 ^ relQueryBound Ψ K := by
    refine buildDPLLApps_leaves_le Ψ K n hn1 (skAppsOrdered Ψ K) baseEnv _ fun p hp ax hget => ?_
    have hup := ((fifoDedupAux_mem [] (skAppsUpTo Ψ K (K + 1))).mp hp).1
    obtain ⟨ax', hget', hmem', _⟩ := skAppsUpTo_valid_elem Ψ K hup
    rw [hget] at hget'
    obtain rfl := Option.some.inj hget'
    exact hmem'
  exact ⟨⟨dTree, hvalid⟩, hleaves⟩

private def riisHerbrandConst (Ψ : RelAEPrinciple) (K : Nat) : Nat :=
  2 * 2 ^ (skAppsOrdered Ψ K).length * 2 ^ relQueryBound Ψ K

private def riisHerbrandDeg (Ψ : RelAEPrinciple) (K : Nat) : Nat :=
  maxExB Ψ * (skAppsOrdered Ψ K).length

private theorem herbrand_depth_implies_const_treeRes_exact (Ψ : RelAEPrinciple) (K : Nat)
    (hUnsat : HerbrandInstUnsat Ψ K) (hb0 : ∀ ax ∈ Ψ.exAxioms, ax.b = 0) :
    ∀ (n : Nat) (hn : max 1 K ≤ n),
      ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ riisHerbrandConst Ψ K := by
  have hmax0 : maxExB Ψ = 0 := by
    dsimp only [maxExB]
    have hfold : ∀ (axs : List (ExAxiom Ψ.sig)) (init : Nat),
        (∀ ax ∈ axs, ax.b = 0) → axs.foldl (fun m x => max m x.b) init = init := by
      intro axs
      induction axs with
      | nil => intro init _; rfl
      | cons a as ih =>
          intro init hall
          have ha0 := hall a List.mem_cons_self
          have hmax : max init a.b = init := by omega
          dsimp only [List.foldl]
          rw [hmax]
          exact ih init fun x hx => hall x (List.mem_cons_of_mem a hx)
    exact hfold Ψ.exAxioms 0 hb0
  intro n hn
  obtain ⟨d, hd⟩ := herbrand_depth_implies_dpll Ψ K hUnsat n hn
  let p := d.toTreeRes
  have hleaves_p : p.tree.leaves ≤ d.tree.leaves :=
    dpllToTreeRes_leaves_le d.tree (emptyAssign (relVarCount Ψ.sig n))
  have hsz := riis_treeRes_size_le_two_mul_leaves p.tree
  rw [hmax0, Nat.pow_zero] at hd
  have hmul : 2 * p.tree.leaves ≤ riisHerbrandConst Ψ K := by
    calc 2 * p.tree.leaves
        ≤ 2 * (2 ^ (skAppsOrdered Ψ K).length * 2 ^ relQueryBound Ψ K) :=
            Nat.mul_le_mul_left 2 (Nat.le_trans hleaves_p hd)
      _ = riisHerbrandConst Ψ K := by
            dsimp only [riisHerbrandConst]; ac_rfl
  exact ⟨p, by omega⟩

private theorem herbrand_depth_implies_poly_treeRes_exact (Ψ : RelAEPrinciple) (K : Nat)
    (hUnsat : HerbrandInstUnsat Ψ K) :
    ∀ (n : Nat) (hn : max 1 K ≤ n),
      ∃ p : TreeResProof (relAECNF Ψ n (by omega)),
        p.tree.size ≤ riisHerbrandConst Ψ K * n ^ riisHerbrandDeg Ψ K := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  let A := (skAppsOrdered Ψ K).length
  let Q := relQueryBound Ψ K
  let B := maxExB Ψ
  obtain ⟨d, hd⟩ := herbrand_depth_implies_dpll Ψ K hUnsat n hn
  let p := d.toTreeRes
  have hleaves_p : p.tree.leaves ≤ d.tree.leaves :=
    dpllToTreeRes_leaves_le d.tree (emptyAssign (relVarCount Ψ.sig n))
  have hsz := riis_treeRes_size_le_two_mul_leaves p.tree
  have hpow_ge : 1 ≤ n ^ B := Nat.pow_pos hn1
  have hbase : n ^ B + 1 ≤ 2 * n ^ B := by omega
  have hpow_le : (n ^ B + 1) ^ A ≤ (2 * n ^ B) ^ A := Nat.pow_le_pow_left hbase A
  have hsplit : (2 * n ^ B) ^ A = 2 ^ A * n ^ (B * A) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hmul_le : 2 * p.tree.leaves ≤ riisHerbrandConst Ψ K * n ^ riisHerbrandDeg Ψ K := by
    calc 2 * p.tree.leaves
        ≤ 2 * ((n ^ B + 1) ^ A * 2 ^ Q) :=
            Nat.mul_le_mul_left 2 (Nat.le_trans hleaves_p hd)
      _ ≤ 2 * (2 ^ A * n ^ (B * A) * 2 ^ Q) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hsplit ▸ hpow_le))
      _ = riisHerbrandConst Ψ K * n ^ riisHerbrandDeg Ψ K := by
            dsimp only [riisHerbrandConst, riisHerbrandDeg, A, Q, B]; ac_rfl
  exact ⟨p, by omega⟩

/-- **Riis (2001) Bounded Herbrand Constant `O(1)` Upper Bound (`b = 0`):**
Whenever `HerbrandInstUnsat Ψ K` holds and every existential axiom has `ax.b = 0`, every
`n ≥ max 1 K` admits a `TreeResProof (relAECNF Ψ n _)` of constant size `≤ C` independent of `n`. -/
theorem herbrand_depth_implies_const_treeRes (Ψ : RelAEPrinciple) (K : Nat)
    (hUnsat : HerbrandInstUnsat Ψ K) (hb0 : ∀ ax ∈ Ψ.exAxioms, ax.b = 0) :
    ∃ C : Nat, ∀ (n : Nat) (hn : max 1 K ≤ n),
      ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C :=
  ⟨riisHerbrandConst Ψ K, herbrand_depth_implies_const_treeRes_exact Ψ K hUnsat hb0⟩

/-- **Riis (2001) Bounded Herbrand Polynomial `O(n^d)` Upper Bound:**
Whenever `HerbrandInstUnsat Ψ K` holds, there exist constants `C` and `deg` (independent of `n`)
such that every `n ≥ max 1 K` admits a `TreeResProof (relAECNF Ψ n _)` of size `≤ C * n ^ deg`. -/
theorem herbrand_depth_implies_poly_treeRes (Ψ : RelAEPrinciple) (K : Nat)
    (hUnsat : HerbrandInstUnsat Ψ K) :
    ∃ C deg : Nat, ∀ (n : Nat) (hn : max 1 K ≤ n),
      ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C * n ^ deg :=
  ⟨riisHerbrandConst Ψ K, riisHerbrandDeg Ψ K, herbrand_depth_implies_poly_treeRes_exact Ψ K hUnsat⟩

/-! ## Section 4: Complete Riis Combinatorial Gap Dichotomy & Canonical LNP Instantiation -/

/-- **Riis (2001) Combinatorial Complexity Gap Dichotomy:**
Every pure relational `∀^a ∃^b` first-order sentence `Ψ : RelAEPrinciple` satisfies an
exact dichotomy with zero intermediate complexity regimes:
1. Either `Ψ` admits a countable `InfiniteModelOf Ψ` (`sk_compactness`), forcing every
   `TreeResProof (relAECNF Ψ n hn)` (`1 ≤ n`) to have `2 ^ ((n - guardMargin Ψ) / step) ≤ size`
   (`2^{Ω(n)}`), OR
2. `Ψ` is refuted at a bounded Herbrand stage `HerbrandInstUnsat Ψ K`, yielding `O(n ^ deg)`
   `TreeRes` refutations for all `n ≥ max 1 K` (sharpening to `O(1)` when all `ax.b = 0`). -/
theorem riis_combinatorial_gap_dichotomy (Ψ : RelAEPrinciple) :
    (Nonempty (InfiniteModelOf Ψ) ∧
      ∀ (_M : InfiniteModelOf Ψ) (n : Nat) (hn : 1 ≤ n) (t : TreeResProof (relAECNF Ψ n hn)),
        2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.leaves ∧
        2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.size) ∨
    (∃ K C deg : Nat, HerbrandInstUnsat Ψ K ∧
      (∀ (n : Nat) (hn : max 1 K ≤ n),
        ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C * n ^ deg) ∧
      ((∀ ax ∈ Ψ.exAxioms, ax.b = 0) →
        ∀ (n : Nat) (hn : max 1 K ≤ n),
          ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C)) := by
  classical
  by_cases hnot : ∀ K : Nat, ¬ HerbrandInstUnsat Ψ K
  · left
    exact ⟨sk_compactness Ψ hnot, fun M n hn t => infinite_model_implies_exp_treeRes Ψ M n hn t⟩
  · right
    have hex : ∃ K : Nat, HerbrandInstUnsat Ψ K := by
      by_contra hnone
      exact hnot (fun K hK => hnone ⟨K, hK⟩)
    obtain ⟨K, hK⟩ := hex
    exact ⟨K, riisHerbrandConst Ψ K, riisHerbrandDeg Ψ K, hK,
      herbrand_depth_implies_poly_treeRes_exact Ψ K hK,
      fun hb0 => herbrand_depth_implies_const_treeRes_exact Ψ K hK hb0⟩

/-- Canonical `RelAEPrinciple` signature and axioms for the Least Number Principle (`LNP`):
irreflexivity `∀ x, ¬R(x, x)`, transitivity `∀ x y z, ¬R(x, y) ∨ ¬R(y, z) ∨ R(x, z)`, and
no minimal element `∀ x ∃ y, R(y, x)`. -/
def lnpRelPrinciple : RelAEPrinciple where
  sig := ⟨1, fun _ => 2⟩
  univClauses :=
    [ ⟨1, [.rel ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) false]⟩
    , ⟨3, [ .rel ⟨0, by decide⟩ (fun t => match t.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩) false
          , .rel ⟨0, by decide⟩ (fun t => match t.val with | 0 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩) false
          , .rel ⟨0, by decide⟩ (fun t => match t.val with | 0 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩) true ]⟩ ]
  exAxioms :=
    [ ⟨1, 1, ⟨0, by decide⟩,
        fun t => match t.val with | 0 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩, true⟩ ]

/-- Guard margin of `lnpRelPrinciple` is `3` and its maximum arity is `2`. -/
theorem lnpRelPrinciple_params :
    guardMargin lnpRelPrinciple = 3 ∧ maxArity lnpRelPrinciple.sig = 2 := by
  constructor <;> decide

/-- Explicit `InfiniteModelOf lnpRelPrinciple` realized on `(ℕ, >)` where every `x` has the
strictly larger predecessor `x + 1`. -/
def lnp_infinite_model : InfiniteModelOf lnpRelPrinciple where
  interp _ args :=
    decide (args ⟨1, show 1 < lnpRelPrinciple.sig.arity _ from Nat.lt_succ_self 1⟩ <
            args ⟨0, show 0 < lnpRelPrinciple.sig.arity _ from Nat.zero_lt_succ 1⟩)
  univ_ok uc huc ρ := by
    dsimp only [lnpRelPrinciple] at huc
    rcases List.mem_cons.mp huc with rfl | huc2
    · refine ⟨.rel ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) false, List.mem_cons_self, ?_⟩
      dsimp only [evalFOLit]
      have hirr : decide (ρ ⟨0, by decide⟩ < ρ ⟨0, by decide⟩) = false :=
        decide_eq_false (Nat.lt_irrefl _)
      rw [hirr]; rfl
    · obtain rfl := List.mem_singleton.mp huc2
      by_cases h01 : ρ ⟨1, by decide⟩ < ρ ⟨0, by decide⟩
      · by_cases h12 : ρ ⟨2, by decide⟩ < ρ ⟨1, by decide⟩
        · refine ⟨.rel ⟨0, by decide⟩
              (fun t => match t.val with | 0 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩) true,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          simp only [evalFOLit]
          have h02 : decide (ρ ⟨2, by decide⟩ < ρ ⟨0, by decide⟩) = true :=
            decide_eq_true (Nat.lt_trans h12 h01)
          rw [h02]; rfl
        · refine ⟨.rel ⟨0, by decide⟩
              (fun t => match t.val with | 0 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩) false,
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [evalFOLit]
          rw [decide_eq_false h12]; rfl
      · refine ⟨.rel ⟨0, by decide⟩
            (fun t => match t.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩) false,
          List.mem_cons_self, ?_⟩
        simp only [evalFOLit]
        rw [decide_eq_false h01]; rfl
  ex_ok ax hax x := by
    dsimp only [lnpRelPrinciple] at hax
    obtain rfl := List.mem_singleton.mp hax
    refine ⟨fun _ => x ⟨0, by decide⟩ + 1, ?_⟩
    dsimp only [evalExArg]
    exact decide_eq_true (Nat.lt_succ_self (x ⟨0, by decide⟩))

/-- Applying Riis's infinite-model lower bound directly to `lnp_infinite_model` yields a
`2 ^ ((n - 3) / 2)` Tree-Resolution lower bound on `relAECNF lnpRelPrinciple n hn`. -/
theorem lnpRelPrinciple_exp_treeRes_from_riis (n : Nat) (hn : 1 ≤ n)
    (t : TreeResProof (relAECNF lnpRelPrinciple n hn)) :
    2 ^ ((n - 3) / 2) ≤ t.tree.leaves ∧ 2 ^ ((n - 3) / 2) ≤ t.tree.size := by
  have h := infinite_model_implies_exp_treeRes lnpRelPrinciple lnp_infinite_model n hn t
  obtain ⟨hgm, hma⟩ := lnpRelPrinciple_params
  have hmax : max 1 (maxArity lnpRelPrinciple.sig) = 2 := by rw [hma]; decide
  rw [hgm, hmax] at h
  exact h

end PNP.RiisCombinatorialGapTheorem
