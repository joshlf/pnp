/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DvM14OracleCommProtocolCore

/-!
# Dell–van Melkebeek (2014) Block Packing: `d`-Hitting Set (`d ≥ 2`) and `d`-CNF-SAT (`d ≥ 3`)

This module formalizes the exact `d`-dimensional block-packing reductions at the heart of
Holger Dell and Dieter van Melkebeek (2014), *"Satisfiability Allows No Nontrivial Sparsification
Unless the Polynomial-Time Hierarchy Collapses"*, *Journal of the ACM* **61**(4):Art. 24
(`doi:10.1145/2629620`; conference version in *42nd ACM STOC '10*, pp. 251–260,
`doi:10.1145/1806689.1806725`).

## Main Components

1. **Canonical `3`-CNF Formulas and `threeCNFSATLang` (Section 1):**
   Defines literals (`Lit`), `3`-clauses (`ThreeClause`), `3`-CNF formulas (`ThreeCNF`),
   self-delimiting word codecs (`encodeThreeCNF` / `decodeThreeCNF`), fixed-slice padding
   (`padThreeCNF`, mapping any length-`m` word to an exact `(m + 1)`-variable, `(m + 1)`-clause
   equisatisfiable `3`-CNF), and proves `inNP_threeCNFSATLang`.
2. **Exact `d`-Dimensional Block Packing for `d`-Hitting Set (`∀ d ≥ 2`, Section 2):**
   Defines `d`-uniform hypergraphs (`DHypergraph d`), `HasHittingSet`, and `dHSLang d`.
   Given `t = s^d` `3`-CNF formulas `Φ_a` (`a ∈ [s]^d`) on `n` variables and `M` clauses,
   constructs a single `d`-uniform hypergraph `dHSPackHypergraph` on
   `N = (d - 1) * s * (2 * n + 3 * M + (d - 2))` vertices (linear in `s`; at `d = 2`, literally
   a graph on `s * (2 * n + 3 * M)` vertices for Vertex Cover!) using disjoint pigeonhole padding
   blocks, and proves the exact equivalence `dvm14_dHS_packing_iff`.
3. **Exact `d`-Dimensional Block Packing for `d`-CNF-SAT (`∀ d ≥ 3`, Section 3):**
   Defines bounded-width `d`-CNF formulas (`DCNF d`), `DCNF.sat`, `dCNFSATLang d`, and a linear-size
   `3`-CNF Tseitin OR-chain (`tseitinOrClauses`). Given `t = s^d` `3`-CNF formulas `Φ_a`
   (`a ∈ [s]^d`), constructs a single `d`-CNF formula `dCNFSATPackFormula` on
   `N' = 2 * s * (2 * n + 3 * M + (d - 2))` variables (linear in `s`, zero exponent loss!) and
   proves the exact equivalence `dvm14_dCNFSAT_packing_iff`.
4. **Concrete `WordProg` Packing Compilers (Section 4):**
   Constructs concrete polynomial-time `WordProg` reductions `dHSPackProg` and `dCNFSATPackProg`
   implementing `dHSPackHypergraph` and `dCNFSATPackFormula` on `orLang threeCNFSATLang (s^d)`
   inputs, proving exact `PolyReduces` and exact vertex/variable-count correspondence
   (`dHSPackProg_spec`, `dCNFSATPackProg_spec`).
-/

set_option autoImplicit false

namespace PNP.DvM14BlockPackingHittingSetAndSATCore

open PNP.DvM14OracleCommProtocolCore

/-! ## Section 1: Literals, `3`-CNF Formulas, Fixed-Slice Padding, and `threeCNFSATLang` -/

/-- A propositional literal over variable index `var : Nat` with polarity `neg : Bool`
(`neg = false` is positive `x_var`, `neg = true` is negated `¬ x_var`). -/
structure Lit where
  -- Variable index.
  var : Nat
  -- Negation flag (`true` for negated literal).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal under assignment `α : Nat → Bool`. -/
def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.neg then !α l.var else α l.var

/-- A literal conflicts with setting variable `v` to Boolean value `val`. -/
def Lit.conflicts (l : Lit) (v : Nat) (val : Bool) : Bool :=
  decide (l.var = v) && decide (l.eval (fun _ => val) = false)

/-- Characterization of `Lit.conflicts`. -/
theorem Lit.conflicts_eq_true_iff (l : Lit) (v : Nat) (val : Bool) :
    l.conflicts v val = true ↔ l.var = v ∧ (if l.neg then !val else val) = false := by
  simp [Lit.conflicts, Lit.eval]

/-- If `α l.var = val`, then `l.eval α = false` iff `l.conflicts l.var val = true`. -/
theorem Lit.eval_eq_false_iff_conflicts (α : Nat → Bool) (l : Lit) :
    l.eval α = false ↔ l.conflicts l.var (α l.var) = true := by
  simp [Lit.conflicts, Lit.eval]

/-- A propositional clause as a list of literals. -/
abbrev Clause := List Lit

/-- Evaluates a clause as the disjunction of its literals. -/
def Clause.eval (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- A clause evaluates to `true` iff some literal in it evaluates to `true`. -/
theorem Clause.eval_eq_true_iff (α : Nat → Bool) (c : Clause) :
    c.eval α = true ↔ ∃ l ∈ c, l.eval α = true := by
  simp [Clause.eval]

/-- A `3`-clause consisting of three literals. -/
structure ThreeClause where
  -- First literal.
  l0 : Lit
  -- Second literal.
  l1 : Lit
  -- Third literal.
  l2 : Lit
  deriving DecidableEq, Repr

/-- Accesses the `ℓ`-th literal (`ℓ : Fin 3`) of a `ThreeClause`. -/
def ThreeClause.litAt (c : ThreeClause) : Fin 3 → Lit
  | ⟨0, _⟩ => c.l0
  | ⟨1, _⟩ => c.l1
  | ⟨2, _⟩ => c.l2

/-- Evaluates a `ThreeClause` under assignment `α`. -/
def ThreeClause.eval (α : Nat → Bool) (c : ThreeClause) : Bool :=
  c.l0.eval α || c.l1.eval α || c.l2.eval α

/-- `ThreeClause.eval` holds iff one of the three literal positions evaluates to `true`. -/
theorem ThreeClause.eval_eq_true_iff (α : Nat → Bool) (c : ThreeClause) :
    c.eval α = true ↔ ∃ ℓ : Fin 3, (c.litAt ℓ).eval α = true := by
  unfold ThreeClause.eval
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (h0 | h1) | h2
    · exact ⟨⟨0, by omega⟩, h0⟩
    · exact ⟨⟨1, by omega⟩, h1⟩
    · exact ⟨⟨2, by omega⟩, h2⟩
  · rintro ⟨⟨k, hk⟩, h⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [ThreeClause.litAt] at h <;> simp [h]

/-- A `3`-CNF formula as a list of `ThreeClause`s. -/
abbrev ThreeCNF := List ThreeClause

/-- Evaluates a `ThreeCNF` formula under assignment `α`. -/
def ThreeCNF.eval (α : Nat → Bool) (φ : ThreeCNF) : Bool :=
  φ.all (ThreeClause.eval α)

/-- Satisfiability of a `ThreeCNF` formula. -/
def ThreeCNF.sat (φ : ThreeCNF) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- `ThreeCNF.eval` holds iff every clause evaluates to `true`. -/
theorem ThreeCNF.eval_eq_true_iff (α : Nat → Bool) (φ : ThreeCNF) :
    φ.eval α = true ↔ ∀ c ∈ φ, c.eval α = true := by
  simp [ThreeCNF.eval]

/-- Tautological `3`-clause `x_0 ∨ ¬ x_0 ∨ x_0` used for fixed-slice padding. -/
def tautThreeClause : ThreeClause :=
  ⟨⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩⟩

/-- `tautThreeClause` is satisfied by every Boolean assignment. -/
@[simp] theorem tautThreeClause_eval (α : Nat → Bool) : tautThreeClause.eval α = true := by
  unfold tautThreeClause ThreeClause.eval Lit.eval
  cases α 0 <;> rfl

/-- Encodes a `Lit` as `pairWord (unary l.var) [l.neg]`. -/
def encodeLit (l : Lit) : Word :=
  pairWord (unary l.var) [l.neg]

/-- Decodes a `Lit` from a word. -/
def decodeLit (w : Word) : Lit :=
  ⟨(fstWord w).length, wordToBool (sndWord w)⟩

/-- `decodeLit` is a left inverse to `encodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Lit) : decodeLit (encodeLit l) = l := by
  cases l; simp [encodeLit, decodeLit]

/-- Decoded variable index of `decodeLit w` is at most `w.length`. -/
theorem decodeLit_var_le (w : Word) : (decodeLit w).var ≤ w.length :=
  fstWord_length_le w

/-- Encodes a `ThreeClause` as `pairWord (encodeLit l0) (pairWord (encodeLit l1) (encodeLit l2))`. -/
def encodeThreeClause (c : ThreeClause) : Word :=
  pairWord (encodeLit c.l0) (pairWord (encodeLit c.l1) (encodeLit c.l2))

/-- Decodes a `ThreeClause` from a word. -/
def decodeThreeClause (w : Word) : ThreeClause :=
  ⟨decodeLit (fstWord w), decodeLit (fstWord (sndWord w)), decodeLit (sndWord (sndWord w))⟩

/-- `decodeThreeClause` is a left inverse to `encodeThreeClause`. -/
@[simp] theorem decodeThreeClause_encodeThreeClause (c : ThreeClause) :
    decodeThreeClause (encodeThreeClause c) = c := by
  cases c; simp [encodeThreeClause, decodeThreeClause]

/-- Every variable occurring in `decodeThreeClause w` is at most `w.length`. -/
theorem decodeThreeClause_var_le (w : Word) (ℓ : Fin 3) :
    ((decodeThreeClause w).litAt ℓ).var ≤ w.length := by
  rcases ℓ with ⟨k, hk⟩
  have h1 := fstWord_length_le w
  have h2 := sndWord_length_le w
  have h3 := fstWord_length_le (sndWord w)
  have h4 := sndWord_length_le (sndWord w)
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact le_trans (decodeLit_var_le _) h1
  · exact le_trans (decodeLit_var_le _) (le_trans h3 h2)
  · exact le_trans (decodeLit_var_le _) (le_trans h4 h2)

/-- Encodes a `ThreeCNF` as an encoded word list of encoded `ThreeClause`s. -/
def encodeThreeCNF (φ : ThreeCNF) : Word :=
  encodeWordList (φ.map encodeThreeClause)

/-- Decodes a `ThreeCNF` from a word. -/
def decodeThreeCNF (w : Word) : ThreeCNF :=
  (decodeWordList w).map decodeThreeClause

/-- `decodeThreeCNF` is a left inverse to `encodeThreeCNF`. -/
@[simp] theorem decodeThreeCNF_encodeThreeCNF (φ : ThreeCNF) :
    decodeThreeCNF (encodeThreeCNF φ) = φ := by
  simp [encodeThreeCNF, decodeThreeCNF, List.map_map, Function.comp_def]

/-- `decodeThreeCNF w` has at most `w.length` clauses. -/
theorem decodeThreeCNF_length_le (w : Word) : (decodeThreeCNF w).length ≤ w.length := by
  simpa [decodeThreeCNF] using decodeWordList_length_le w

/-- Every variable in `decodeThreeCNF w` is strictly below `w.length + 1`. -/
theorem decodeThreeCNF_vars_lt (w : Word) (c : ThreeClause) (hc : c ∈ decodeThreeCNF w)
    (ℓ : Fin 3) : (c.litAt ℓ).var < w.length + 1 := by
  obtain ⟨cw, hcw, rfl⟩ := List.mem_map.mp hc
  have h1 := decodeThreeClause_var_le cw ℓ
  have h2 := decodeWordList_mem_length_le w cw hcw
  omega

/-- Pads a `ThreeCNF` of length `≤ m` with `tautThreeClause` to exact length `m + 1`. -/
def padThreeCNF (m : Nat) (φ : ThreeCNF) : ThreeCNF :=
  φ.take (m + 1) ++ List.replicate (m + 1 - φ.length) tautThreeClause

/-- Exact clause count of `padThreeCNF m φ` is `m + 1`. -/
@[simp] theorem padThreeCNF_length (m : Nat) (φ : ThreeCNF) :
    (padThreeCNF m φ).length = m + 1 := by
  simp only [padThreeCNF, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Padding a decoded `ThreeCNF` of word length `m` preserves exact satisfiability. -/
theorem padThreeCNF_sat_iff (w : Word) :
    (padThreeCNF w.length (decodeThreeCNF w)).sat ↔ (decodeThreeCNF w).sat := by
  have hlen : (decodeThreeCNF w).length ≤ w.length := decodeThreeCNF_length_le w
  have htake : (decodeThreeCNF w).take (w.length + 1) = decodeThreeCNF w :=
    List.take_of_length_le (by omega)
  unfold ThreeCNF.sat
  constructor <;> rintro ⟨α, hα⟩ <;> refine ⟨α, ?_⟩
  · rw [ThreeCNF.eval_eq_true_iff] at hα ⊢
    intro c hc
    apply hα c
    simp only [padThreeCNF, htake, List.mem_append]
    exact Or.inl hc
  · rw [ThreeCNF.eval_eq_true_iff] at hα ⊢
    intro c hc
    simp only [padThreeCNF, htake, List.mem_append, List.mem_replicate] at hc
    rcases hc with hc | ⟨_, rfl⟩
    · exact hα c hc
    · exact tautThreeClause_eval α

/-- Every variable occurring in `padThreeCNF w.length (decodeThreeCNF w)` is strictly below
`w.length + 1`. -/
theorem padThreeCNF_vars_lt (w : Word) (c : ThreeClause)
    (hc : c ∈ padThreeCNF w.length (decodeThreeCNF w)) (ℓ : Fin 3) :
    (c.litAt ℓ).var < w.length + 1 := by
  have hlen : (decodeThreeCNF w).length ≤ w.length := decodeThreeCNF_length_le w
  have htake : (decodeThreeCNF w).take (w.length + 1) = decodeThreeCNF w :=
    List.take_of_length_le (by omega)
  simp only [padThreeCNF, htake, List.mem_append, List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · exact decodeThreeCNF_vars_lt w c hc ℓ
  · rcases ℓ with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [tautThreeClause, ThreeClause.litAt]

/-- The binary-word language `3-CNF-SAT`: `w` belongs to `threeCNFSATLang` iff
`(decodeThreeCNF w).sat`. -/
def threeCNFSATLang : Lang :=
  fun w => (decodeThreeCNF w).sat

/-- `WordProg` checking whether a single encoded literal is satisfied by assignment word `αW`
on input `pairWord αW litW`. -/
def evalLitProg : WordProg :=
  let vP : WordProg := .comp .fst .snd
  let negP : WordProg := .comp .snd .snd
  let bitP : WordProg := .bitAt vP .fst
  .ite negP bitP.notB bitP

/-- Exact evaluation of `evalLitProg`. -/
@[simp] theorem accepts_evalLitProg (αW litW : Word) :
    evalLitProg.accepts (pairWord αW litW) =
      (decodeLit litW).eval (fun v => αW.getD v false) := by
  unfold evalLitProg decodeLit Lit.eval WordProg.accepts
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
  cases h : wordToBool (sndWord litW)
  · simp
  · simp only [↓reduceIte]
    change (((WordProg.comp .fst .snd).bitAt .fst).notB).accepts (pairWord αW litW) = _
    rw [WordProg.accepts_notB]
    simp [WordProg.accepts, WordProg.eval]

/-- Single-clause verification step inside `threeCNFSATVerifyProg`. -/
def threeCNFSATVerifyStep : WordProg :=
  let clauseAt : WordProg := .nthList (.comp .fst .snd) (.comp .fst .fst)
  let αP : WordProg := .comp .snd .fst
  let l0Ok : WordProg := .comp evalLitProg (.pair αP (.comp .fst clauseAt))
  let l1Ok : WordProg := .comp evalLitProg (.pair αP (.comp .fst (.comp .snd clauseAt)))
  let l2Ok : WordProg := .comp evalLitProg (.pair αP (.comp .snd (.comp .snd clauseAt)))
  (WordProg.comp .snd .snd).andB ((l0Ok.orB l1Ok).orB l2Ok)

/-- `WordProg` verifying that an assignment word `αW` satisfies every clause of `decodeThreeCNF x`
on input `pairWord x αW`. -/
def threeCNFSATVerifyProg : WordProg :=
  .iter (.lenList .fst) (.const [true]) (.const [true]) threeCNFSATVerifyStep

/-- `threeCNFSATLang` belongs to `InNP`. -/
theorem inNP_threeCNFSATLang : InNP threeCNFSATLang := by
  obtain ⟨tV, htV⟩ := threeCNFSATVerifyProg.exists_clock
  refine ⟨threeCNFSATVerifyProg, tV, PolyBound.linear 1, htV, fun x => ?_⟩
  have hinv : ∀ (αW : Word) (k : Nat) (acc : Bool),
      wordToBool (iterEval threeCNFSATVerifyStep.eval (pairWord x αW) 1 k [acc]) = true ↔
        acc = true ∧ ∀ i < k,
          (decodeThreeClause ((decodeWordList x).getD i [])).eval
            (fun v => αW.getD v false) = true := by
    intro αW k
    induction k with
    | zero => intro acc; simp [iterEval]
    | succ k ih =>
      intro acc
      simp only [iterEval]
      have hstep : threeCNFSATVerifyStep.eval (pairWord (pairWord x αW) (pairWord (unary k) [acc])) =
          [acc && (decodeThreeClause ((decodeWordList x).getD k [])).eval
            (fun v => αW.getD v false)] := by
        unfold threeCNFSATVerifyStep
        rw [WordProg.eval_andB]
        congr 2
        · simp [WordProg.accepts, WordProg.eval]
        · rw [WordProg.accepts_orB, WordProg.accepts_orB,
            WordProg.accepts_comp, WordProg.accepts_comp, WordProg.accepts_comp]
          simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
            accepts_evalLitProg]
          rfl
      rw [hstep]
      simp only [List.take_succ_cons, List.take_zero]
      rw [ih]
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨⟨ha, hk⟩, hall⟩
        refine ⟨ha, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hk
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall k (Nat.lt_succ_self k)⟩, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
  have hacc_iff : ∀ αW : Word,
      threeCNFSATVerifyProg.accepts (pairWord x αW) = true ↔
        (decodeThreeCNF x).eval (fun v => αW.getD v false) = true := by
    intro αW
    have h0 : threeCNFSATVerifyProg.accepts (pairWord x αW) =
        wordToBool (iterEval threeCNFSATVerifyStep.eval
          (pairWord x αW) 1 (decodeWordList x).length [true]) := by
      simp [threeCNFSATVerifyProg, WordProg.accepts, WordProg.eval]
    rw [h0, hinv, ThreeCNF.eval_eq_true_iff]
    simp only [true_and, decodeThreeCNF, List.mem_map]
    constructor
    · rintro hall c ⟨cw, hcw, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcw
      have hi' := hall i hi
      simpa [List.getD_eq_getElem?_getD, hi] using hi'
    · intro hall i hi
      have hmem : (decodeWordList x)[i]'hi ∈ decodeWordList x := List.getElem_mem hi
      simpa [List.getD_eq_getElem?_getD, hi] using hall _ ⟨_, hmem, rfl⟩
  constructor
  · rintro ⟨α, hα⟩
    let αW : Word := (List.range (x.length + 1)).map α
    have hlen : αW.length ≤ (PolyBound.linear 1).eval x.length := by
      simp [αW, PolyBound.linear, PolyBound.eval]
    refine ⟨αW, hlen, (hacc_iff αW).mpr ?_⟩
    rw [ThreeCNF.eval_eq_true_iff] at hα ⊢
    intro c hc
    have hlit : ∀ ℓ : Fin 3, (c.litAt ℓ).eval (fun v => αW.getD v false) = (c.litAt ℓ).eval α := by
      intro ℓ
      have hlt := decodeThreeCNF_vars_lt x c hc ℓ
      simp [Lit.eval, αW, List.getD_eq_getElem?_getD, hlt]
    rw [ThreeClause.eval_eq_true_iff]
    obtain ⟨ℓ, hℓ⟩ := (ThreeClause.eval_eq_true_iff α c).mp (hα c hc)
    exact ⟨ℓ, by rw [hlit ℓ]; exact hℓ⟩
  · rintro ⟨αW, _, hacc⟩
    exact ⟨fun v => αW.getD v false, (hacc_iff αW).mp hacc⟩

/-! ## Section 2: Exact `d`-Dimensional Block Packing for `d`-Hitting Set (`∀ d ≥ 2`) -/

/-- A `d`-uniform hypergraph on vertices `{0, ..., numVerts - 1}` whose edges are lists of vertex
indices of length `d`. At `d = 2`, this is an undirected graph (Vertex Cover). -/
structure DHypergraph (d : Nat) where
  -- Number of vertices `N`.
  numVerts : Nat
  -- List of `d`-edges.
  edges : List (List Nat)
  deriving DecidableEq, Repr

/-- A `DHypergraph d` is well-formed (`Uniform`) if every edge has length `d` and all vertices lie
below `numVerts`. -/
def DHypergraph.Uniform {d : Nat} (H : DHypergraph d) : Prop :=
  ∀ e ∈ H.edges, e.length = d ∧ ∀ v ∈ e, v < H.numVerts

/-- `H` has a hitting set of size at most `k` (`d`-Hitting Set; at `d = 2`, Vertex Cover). -/
def HasHittingSet {d : Nat} (H : DHypergraph d) (k : Nat) : Prop :=
  ∃ S : Finset Nat, (∀ v ∈ S, v < H.numVerts) ∧ S.card ≤ k ∧ ∀ e ∈ H.edges, ∃ v ∈ e, v ∈ S

/-- Encodes a `DHypergraph d` together with hitting-set budget `k` as a binary word. -/
def encodeDHSInstance {d : Nat} (H : DHypergraph d) (k : Nat) : Word :=
  pairWord (unary H.numVerts)
    (pairWord (unary k) (encodeWordList (H.edges.map (fun e => encodeWordList (e.map unary)))))

/-- Decodes a `DHypergraph d` and budget `k` from a binary word. -/
def decodeDHSInstance (d : Nat) (w : Word) : DHypergraph d × Nat :=
  let numV := (fstWord w).length
  let body := sndWord w
  let k := (fstWord body).length
  let es := (decodeWordList (sndWord body)).map (fun ew => (decodeWordList ew).map List.length)
  (⟨numV, es⟩, k)

/-- `decodeDHSInstance` is a left inverse to `encodeDHSInstance`. -/
@[simp] theorem decodeDHSInstance_encodeDHSInstance {d : Nat} (H : DHypergraph d) (k : Nat) :
    decodeDHSInstance d (encodeDHSInstance H k) = (H, k) := by
  cases H with
  | mk numV es =>
    simp [encodeDHSInstance, decodeDHSInstance, List.map_map, Function.comp_def]

/-- Vertex count extracted from an encoded `d`-Hitting Set word. -/
def dHSVertCount (w : Word) : Nat := (fstWord w).length

/-- The binary-word language `d`-Hitting Set (`dHSLang d`, Vertex Cover at `d = 2`). -/
def dHSLang (d : Nat) : Lang :=
  fun w =>
    let (H, k) := decodeDHSInstance d w
    H.Uniform ∧ HasHittingSet H k

/-- Main vertex count per block-slice `N_main = s * (2 * n + 3 * M + (d - 2))` used by both
`d`-Hitting Set and `d`-CNF-SAT block packings. -/
def packMainVerts (d s n M : Nat) : Nat :=
  s * (2 * n + 3 * M + (d - 2))

/-- Group-0 vertex index for block `a < s`, variable `v < n`, truth value `b : Bool`. -/
def hsVarVert (n a v : Nat) (b : Bool) : Nat :=
  (a * n + v) * 2 + (if b then 1 else 0)

/-- Group-1 vertex index for block `a < s`, clause `c < M`, literal position `ℓ < 3`. -/
def hsClauseVert (s n M a c ℓ : Nat) : Nat :=
  2 * s * n + (a * M + c) * 3 + ℓ

/-- Group-`r` (`r = 2 + p`, `p < d - 2`) vertex index for block `a < s`. -/
def hsSelVert (s n M p a : Nat) : Nat :=
  2 * s * n + 3 * s * M + p * s + a

/-- Disjoint padding vertex index for padding layer `p < d - 2` and slot `w < N_main`. -/
def hsPadVert (d s n M p w : Nat) : Nat :=
  packMainVerts d s n M + p * packMainVerts d s n M + w

/-- Total vertex count of `dHSPackHypergraph`: `(d - 1) * N_main` (`= N_main` at `d = 2`). -/
def hsPackVertCount (d s n M : Nat) : Nat :=
  (d - 1) * packMainVerts d s n M

/-- Pads a forbidden main-vertex pair `(u, v)` to a `d`-edge using the `w`-th disjoint padding
tuple `(hsPadVert p w)_{p < d - 2}`. -/
def hsPairEdge (d s n M u v w : Nat) : List Nat :=
  u :: v :: (List.range (d - 2)).map (fun p => hsPadVert d s n M p w)

/-- Length of `hsPairEdge` is `d` whenever `2 ≤ d`. -/
theorem hsPairEdge_length {d s n M u v w : Nat} (hd : 2 ≤ d) :
    (hsPairEdge d s n M u v w).length = d := by
  simp only [hsPairEdge, List.length_cons, List.length_map, List.length_range]
  omega

/-- All vertices in `hsPairEdge` lie below `hsPackVertCount d s n M`. -/
theorem hsPairEdge_verts_lt {d s n M u v w : Nat} (hd : 2 ≤ d)
    (hu : u < packMainVerts d s n M) (hv : v < packMainVerts d s n M)
    (hw : w < packMainVerts d s n M) :
    ∀ x ∈ hsPairEdge d s n M u v w, x < hsPackVertCount d s n M := by
  intro x hx
  have h1le : 1 ≤ d - 1 := by omega
  have hmain_le : packMainVerts d s n M ≤ hsPackVertCount d s n M := by
    unfold hsPackVertCount
    calc
      packMainVerts d s n M = 1 * packMainVerts d s n M := (one_mul _).symm
      _ ≤ (d - 1) * packMainVerts d s n M := Nat.mul_le_mul_right _ h1le
  simp only [hsPairEdge, List.mem_cons, List.mem_map, List.mem_range] at hx
  rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
  · exact Nat.lt_of_lt_of_le hu hmain_le
  · exact Nat.lt_of_lt_of_le hv hmain_le
  · unfold hsPadVert hsPackVertCount
    have hp1 : 1 + p + 1 ≤ d - 1 := by omega
    have hmul : (1 + p) * packMainVerts d s n M + w < (d - 1) * packMainVerts d s n M := by
      calc
        (1 + p) * packMainVerts d s n M + w
            < (1 + p) * packMainVerts d s n M + packMainVerts d s n M := by omega
        _ = (1 + p + 1) * packMainVerts d s n M := by ring
        _ ≤ (d - 1) * packMainVerts d s n M := Nat.mul_le_mul_right _ hp1
    linarith

/-- Lexicographic list of all `k`-tuples over `0 .. s - 1` (length `s ^ k`). -/
def lexTuples : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, s => (List.range s).flatMap (fun a => (lexTuples k s).map (fun tl => a :: tl))

/-- Exact length of `lexTuples k s` is `s ^ k`. -/
@[simp] theorem lexTuples_length (k s : Nat) : (lexTuples k s).length = s ^ k := by
  induction k with
  | zero => simp [lexTuples]
  | succ k ih =>
    simp only [lexTuples, List.length_flatMap, List.length_map, ih]
    have hrep : (List.range s).map (fun _ => s ^ k) = List.replicate s (s ^ k) := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp
    rw [hrep, List.sum_replicate, Nat.nsmul_eq_mul, pow_succ']

/-- Membership characterization for `lexTuples k s`. -/
theorem mem_lexTuples_iff (k s : Nat) (t : List Nat) :
    t ∈ lexTuples k s ↔ t.length = k ∧ ∀ x ∈ t, x < s := by
  induction k generalizing t with
  | zero =>
    simp only [lexTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [lexTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, tl, htl, rfl⟩
      have ⟨hlen, hmem⟩ := (ih tl).mp htl
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact hmem x hx
    · rintro ⟨hlen, hmem⟩
      cases t with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨a, hmem a (by simp), tl, (ih tl).mpr ⟨hlen, fun x hx => hmem x (by simp [hx])⟩, rfl⟩

/-- All forbidden main-vertex pairs `(u, v)` enforcing unique active block per group, unique truth
value per variable, and unique literal position per clause. -/
def hsForbiddenPairs (d s n M : Nat) : List (Nat × Nat) :=
  let g0Cross := (List.range s).flatMap fun a₁ =>
    (List.range s).flatMap fun a₂ =>
      if a₁ = a₂ then [] else
      (List.range n).flatMap fun v₁ =>
        ([false, true] : List Bool).flatMap fun b₁ =>
          (List.range n).flatMap fun v₂ =>
            ([false, true] : List Bool).map fun b₂ =>
              (hsVarVert n a₁ v₁ b₁, hsVarVert n a₂ v₂ b₂)
  let g0Var := (List.range s).flatMap fun a =>
    (List.range n).map fun v =>
      (hsVarVert n a v false, hsVarVert n a v true)
  let g1Cross := (List.range s).flatMap fun a₁ =>
    (List.range s).flatMap fun a₂ =>
      if a₁ = a₂ then [] else
      (List.range M).flatMap fun c₁ =>
        (List.range 3).flatMap fun ℓ₁ =>
          (List.range M).flatMap fun c₂ =>
            (List.range 3).map fun ℓ₂ =>
              (hsClauseVert s n M a₁ c₁ ℓ₁, hsClauseVert s n M a₂ c₂ ℓ₂)
  let g1Clause := (List.range s).flatMap fun a =>
    (List.range M).flatMap fun c =>
      (List.range 3).flatMap fun ℓ₁ =>
        (List.range 3).flatMap fun ℓ₂ =>
          if ℓ₁ = ℓ₂ then [] else
            [(hsClauseVert s n M a c ℓ₁, hsClauseVert s n M a c ℓ₂)]
  let gSelCross := (List.range (d - 2)).flatMap fun p =>
    (List.range s).flatMap fun a₁ =>
      (List.range s).flatMap fun a₂ =>
        if a₁ = a₂ then [] else
          [(hsSelVert s n M p a₁, hsSelVert s n M p a₂)]
  g0Cross ++ g0Var ++ g1Cross ++ g1Clause ++ gSelCross

/-- Clean membership characterization of `hsForbiddenPairs`. -/
theorem mem_hsForbiddenPairs_iff (d s n M : Nat) (uv : Nat × Nat) :
    uv ∈ hsForbiddenPairs d s n M ↔
      (∃ a₁ < s, ∃ a₂ < s, a₁ ≠ a₂ ∧ ∃ v₁ < n, ∃ b₁ : Bool, ∃ v₂ < n, ∃ b₂ : Bool,
        uv = (hsVarVert n a₁ v₁ b₁, hsVarVert n a₂ v₂ b₂)) ∨
      (∃ a < s, ∃ v < n, uv = (hsVarVert n a v false, hsVarVert n a v true)) ∨
      (∃ a₁ < s, ∃ a₂ < s, a₁ ≠ a₂ ∧ ∃ c₁ < M, ∃ ℓ₁ < 3, ∃ c₂ < M, ∃ ℓ₂ < 3,
        uv = (hsClauseVert s n M a₁ c₁ ℓ₁, hsClauseVert s n M a₂ c₂ ℓ₂)) ∨
      (∃ a < s, ∃ c < M, ∃ ℓ₁ < 3, ∃ ℓ₂ < 3, ℓ₁ ≠ ℓ₂ ∧
        uv = (hsClauseVert s n M a c ℓ₁, hsClauseVert s n M a c ℓ₂)) ∨
      (∃ p < d - 2, ∃ a₁ < s, ∃ a₂ < s, a₁ ≠ a₂ ∧
        uv = (hsSelVert s n M p a₁, hsSelVert s n M p a₂)) := by
  unfold hsForbiddenPairs
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((((⟨a₁, ha₁, a₂, ha₂, h⟩ | ⟨a, ha, v, hv, rfl⟩) |
        ⟨a₁, ha₁, a₂, ha₂, h⟩) | ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩) |
        ⟨p, hp, a₁, ha₁, a₂, ha₂, h⟩)
    · by_cases heq : a₁ = a₂
      · simp [heq] at h
      · simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map] at h
        rcases h with ⟨v₁, hv₁, b₁, _, v₂, hv₂, b₂, _, rfl⟩
        exact Or.inl ⟨a₁, ha₁, a₂, ha₂, heq, v₁, hv₁, b₁, v₂, hv₂, b₂, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha, v, hv, rfl⟩)
    · by_cases heq : a₁ = a₂
      · simp [heq] at h
      · simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map] at h
        rcases h with ⟨c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨a₁, ha₁, a₂, ha₂, heq, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩))
    · by_cases heq : ℓ₁ = ℓ₂
      · simp [heq] at h
      · simp only [heq, ↓reduceIte, List.mem_singleton] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq, h⟩)))
    · by_cases heq : a₁ = a₂
      · simp [heq] at h
      · simp only [heq, ↓reduceIte, List.mem_singleton] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, a₁, ha₁, a₂, ha₂, heq, h⟩)))
  · rintro (⟨a₁, ha₁, a₂, ha₂, hne, v₁, hv₁, b₁, v₂, hv₂, b₂, rfl⟩ |
        ⟨a, ha, v, hv, rfl⟩ |
        ⟨a₁, ha₁, a₂, ha₂, hne, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩ |
        ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, rfl⟩ |
        ⟨p, hp, a₁, ha₁, a₂, ha₂, hne, rfl⟩)
    · left; left; left; left
      refine ⟨a₁, ha₁, a₂, ha₂, ?_⟩
      simp only [hne, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨v₁, hv₁, b₁, by cases b₁ <;> simp, v₂, hv₂, b₂, by cases b₂ <;> simp, rfl⟩
    · left; left; left; right
      exact ⟨a, ha, v, hv, rfl⟩
    · left; left; right
      refine ⟨a₁, ha₁, a₂, ha₂, ?_⟩
      simp only [hne, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩
    · left; right
      refine ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, ?_⟩
      simp [hne]
    · right
      refine ⟨p, hp, a₁, ha₁, a₂, ha₂, ?_⟩
      simp [hne]

/-- Exact conflict `d`-edges generated by a single `3`-CNF `Φ` indexed by tuple `t : List Nat`. -/
def hsInstanceConflictEdges (d s n M : Nat) (t : List Nat) (Φ : ThreeCNF) : List (List Nat) :=
  let a0 := t.getD 0 0
  let a1 := t.getD 1 0
  let tailSel : List Nat :=
    (List.range (d - 2)).map (fun p => hsSelVert s n M p (t.getD (p + 2) 0))
  (List.range M).flatMap fun cIdx =>
    let cl := Φ.getD cIdx tautThreeClause
    (List.finRange 3).flatMap fun ℓ =>
      let lit := cl.litAt ℓ
      (List.range n).flatMap fun v =>
        ([false, true] : List Bool).flatMap fun val =>
          if lit.conflicts v val then
            [hsVarVert n a0 v val :: hsClauseVert s n M a1 cIdx ℓ.val :: tailSel]
          else []

/-- Exact `d`-dimensional block-packing `d`-uniform hypergraph for `t = s^d` `3`-CNF formulas
`Φ_a` (`a ∈ lexTuples d s`), on `N = (d - 1) * s * (2 * n + 3 * M + (d - 2))` vertices. -/
def dHSPackHypergraph (d s n M : Nat) (insts : List Nat → ThreeCNF) : DHypergraph d :=
  let padEdges := (hsForbiddenPairs d s n M).flatMap fun uv =>
    (List.range (packMainVerts d s n M)).map fun w =>
      hsPairEdge d s n M uv.1 uv.2 w
  let instEdges := (lexTuples d s).flatMap fun t =>
    hsInstanceConflictEdges d s n M t (insts t)
  ⟨hsPackVertCount d s n M, padEdges ++ instEdges⟩

/-- Target hitting-set budget `N_main - (n + M + (d - 2))` for `dHSPackHypergraph`. -/
def hsPackBudget (d s n M : Nat) : Nat :=
  packMainVerts d s n M - (n + M + (d - 2))

private theorem hsVarVert_lt_2sn {s n a v : Nat} {b : Bool} (ha : a < s) (hv : v < n) :
    hsVarVert n a v b < 2 * s * n := by
  unfold hsVarVert
  have h1 : a * n + v < s * n := by
    calc
      a * n + v < a * n + n := by omega
      _ = (a + 1) * n := by ring
      _ ≤ s * n := Nat.mul_le_mul_right n ha
  have h2 : (a * n + v) * 2 + 1 < 2 * s * n := by nlinarith
  cases b <;> simp <;> omega

private theorem hsVarVert_lt {d s n M a v : Nat} {b : Bool} (ha : a < s) (hv : v < n) :
    hsVarVert n a v b < packMainVerts d s n M := by
  have h1 := hsVarVert_lt_2sn (b := b) ha hv
  have h2 : 2 * s * n ≤ packMainVerts d s n M := by unfold packMainVerts; nlinarith
  omega

private theorem hsClauseVert_range {s n M a c ℓ : Nat} (ha : a < s) (hc : c < M) (hℓ : ℓ < 3) :
    2 * s * n ≤ hsClauseVert s n M a c ℓ ∧ hsClauseVert s n M a c ℓ < 2 * s * n + 3 * s * M := by
  unfold hsClauseVert
  have h1 : a * M + c < s * M := by
    calc
      a * M + c < a * M + M := by omega
      _ = (a + 1) * M := by ring
      _ ≤ s * M := Nat.mul_le_mul_right M ha
  have h2 : (a * M + c) * 3 + ℓ < 3 * s * M := by nlinarith
  omega

private theorem hsClauseVert_lt {d s n M a c ℓ : Nat}
    (ha : a < s) (hc : c < M) (hℓ : ℓ < 3) :
    hsClauseVert s n M a c ℓ < packMainVerts d s n M := by
  have h1 := (hsClauseVert_range (n := n) ha hc hℓ).2
  have h2 : 2 * s * n + 3 * s * M ≤ packMainVerts d s n M := by unfold packMainVerts; nlinarith
  omega

private theorem hsSelVert_range {s n M p a : Nat} (ha : a < s) :
    2 * s * n + 3 * s * M + p * s ≤ hsSelVert s n M p a ∧
    hsSelVert s n M p a < 2 * s * n + 3 * s * M + (p + 1) * s := by
  unfold hsSelVert
  have h1 : (p + 1) * s = p * s + s := by ring
  omega

private theorem hsSelVert_lt {d s n M p a : Nat} (hp : p < d - 2) (ha : a < s) :
    hsSelVert s n M p a < packMainVerts d s n M := by
  unfold hsSelVert packMainVerts
  have h1 : p * s + a < (d - 2) * s := by
    calc
      p * s + a < p * s + s := by omega
      _ = (p + 1) * s := by ring
      _ ≤ (d - 2) * s := Nat.mul_le_mul_right s hp
  have h2 : 2 * s * n + 3 * s * M + (d - 2) * s = s * (2 * n + 3 * M + (d - 2)) := by ring
  omega

private theorem hsForbiddenPairs_lt {d s n M : Nat} {uv : Nat × Nat}
    (huv : uv ∈ hsForbiddenPairs d s n M) :
    uv.1 < packMainVerts d s n M ∧ uv.2 < packMainVerts d s n M := by
  rw [mem_hsForbiddenPairs_iff] at huv
  rcases huv with ⟨a₁, ha₁, a₂, ha₂, _, v₁, hv₁, b₁, v₂, hv₂, b₂, rfl⟩ |
      ⟨a, ha, v, hv, rfl⟩ |
      ⟨a₁, ha₁, a₂, ha₂, _, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩ |
      ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, _, rfl⟩ |
      ⟨p, hp, a₁, ha₁, a₂, ha₂, _, rfl⟩
  · exact ⟨hsVarVert_lt ha₁ hv₁, hsVarVert_lt ha₂ hv₂⟩
  · exact ⟨hsVarVert_lt ha hv, hsVarVert_lt ha hv⟩
  · exact ⟨hsClauseVert_lt ha₁ hc₁ hℓ₁, hsClauseVert_lt ha₂ hc₂ hℓ₂⟩
  · exact ⟨hsClauseVert_lt ha hc hℓ₁, hsClauseVert_lt ha hc hℓ₂⟩
  · exact ⟨hsSelVert_lt hp ha₁, hsSelVert_lt hp ha₂⟩

private theorem hsVarVert_decode {s n x : Nat} (hn : 1 ≤ n) (hx : x < 2 * s * n) :
    (x / 2) / n < s ∧ (x / 2) % n < n ∧
      hsVarVert n ((x / 2) / n) ((x / 2) % n) (decide (x % 2 = 1)) = x := by
  have hx2 : x / 2 < s * n := by
    have : 2 * (x / 2) ≤ x := by omega
    nlinarith
  have ha : (x / 2) / n < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hv : (x / 2) % n < n := Nat.mod_lt _ hn
  refine ⟨ha, hv, ?_⟩
  unfold hsVarVert
  have hdm := Nat.div_add_mod (x / 2) n
  have h1 : (x / 2) / n * n + (x / 2) % n = x / 2 := by linarith [mul_comm n ((x / 2) / n)]
  rw [h1]
  have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hmod2 with h0 | h1'
  · simp [h0]; omega
  · simp [h1']; omega

private theorem hsClauseVert_decode {s n M x : Nat} (hM : 1 ≤ M)
    (hlo : 2 * s * n ≤ x) (hhi : x < 2 * s * n + 3 * s * M) :
    let y := x - 2 * s * n
    (y / 3) / M < s ∧ (y / 3) % M < M ∧ y % 3 < 3 ∧
      hsClauseVert s n M ((y / 3) / M) ((y / 3) % M) (y % 3) = x := by
  set y := x - 2 * s * n
  have hy : y < 3 * s * M := by omega
  have hy3 : y / 3 < s * M := by
    have : 3 * (y / 3) ≤ y := by omega
    nlinarith
  have ha : (y / 3) / M < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hc : (y / 3) % M < M := Nat.mod_lt _ hM
  have hℓ : y % 3 < 3 := Nat.mod_lt _ (by omega)
  refine ⟨ha, hc, hℓ, ?_⟩
  unfold hsClauseVert
  have h1 : (y / 3) / M * M + (y / 3) % M = y / 3 := by
    linarith [Nat.div_add_mod (y / 3) M, mul_comm M ((y / 3) / M)]
  rw [h1]
  omega

private theorem hsVarVert_inj {n a₁ a₂ v₁ v₂ : Nat} {b₁ b₂ : Bool}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (heq : hsVarVert n a₁ v₁ b₁ = hsVarVert n a₂ v₂ b₂) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ b₁ = b₂ := by
  unfold hsVarVert at heq
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at heq ⊢ <;> omega
  subst hb
  have hmul : a₁ * n + v₁ = a₂ * n + v₂ := by cases b₁ <;> simp at heq <;> omega
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * n ≤ a₂ * n := Nat.mul_le_mul_right n hlt; nlinarith
    · have : (a₂ + 1) * n ≤ a₁ * n := Nat.mul_le_mul_right n hgt; nlinarith
  subst ha
  exact ⟨rfl, by omega, rfl⟩

private theorem hsClauseVert_inj {s n M a₁ a₂ c₁ c₂ ℓ₁ ℓ₂ : Nat}
    (hc₁ : c₁ < M) (hc₂ : c₂ < M) (hℓ₁ : ℓ₁ < 3) (hℓ₂ : ℓ₂ < 3)
    (heq : hsClauseVert s n M a₁ c₁ ℓ₁ = hsClauseVert s n M a₂ c₂ ℓ₂) :
    a₁ = a₂ ∧ c₁ = c₂ ∧ ℓ₁ = ℓ₂ := by
  unfold hsClauseVert at heq
  have hℓ : ℓ₁ = ℓ₂ := by omega
  subst hℓ
  have hmul : a₁ * M + c₁ = a₂ * M + c₂ := by omega
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * M ≤ a₂ * M := Nat.mul_le_mul_right M hlt; nlinarith
    · have : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hgt; nlinarith
  subst ha
  exact ⟨rfl, by omega, rfl⟩

private theorem hsSelVert_inj {s n M p₁ p₂ a₁ a₂ : Nat}
    (ha₁ : a₁ < s) (ha₂ : a₂ < s)
    (heq : hsSelVert s n M p₁ a₁ = hsSelVert s n M p₂ a₂) :
    p₁ = p₂ ∧ a₁ = a₂ := by
  unfold hsSelVert at heq
  have hp : p₁ = p₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (p₁ + 1) * s ≤ p₂ * s := Nat.mul_le_mul_right s hlt; nlinarith
    · have : (p₂ + 1) * s ≤ p₁ * s := Nat.mul_le_mul_right s hgt; nlinarith
  subst hp
  exact ⟨rfl, by omega⟩

/-- `dHSPackHypergraph` is `d`-uniform with all vertices strictly below `hsPackVertCount d s n M`. -/
theorem dHSPackHypergraph_uniform {d s n M : Nat} (hd : 2 ≤ d)
    (insts : List Nat → ThreeCNF) :
    (dHSPackHypergraph d s n M insts).Uniform := by
  intro e he
  unfold dHSPackHypergraph at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
  have hmain_le : packMainVerts d s n M ≤ hsPackVertCount d s n M := by
    unfold hsPackVertCount
    have h1 : 1 ≤ d - 1 := by omega
    calc
      packMainVerts d s n M = 1 * packMainVerts d s n M := (one_mul _).symm
      _ ≤ (d - 1) * packMainVerts d s n M := Nat.mul_le_mul_right _ h1
  rcases he with ⟨uv, huv, w, hw, rfl⟩ | ⟨t, ht, hce⟩
  · have huv_lt := hsForbiddenPairs_lt huv
    exact ⟨hsPairEdge_length hd, hsPairEdge_verts_lt hd huv_lt.1 huv_lt.2 hw⟩
  · unfold hsInstanceConflictEdges at hce
    simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and] at hce
    rcases hce with ⟨cIdx, hcIdx, ℓ, v, hv, val, _, hif⟩
    by_cases hconf : (((insts t).getD cIdx tautThreeClause).litAt ℓ).conflicts v val = true
    · simp only [hconf, ↓reduceIte, List.mem_singleton] at hif
      subst hif
      have ⟨htlen, htmem⟩ := (mem_lexTuples_iff d s t).mp ht
      have ha0 : t.getD 0 0 < s := by
        have h0 : 0 < t.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact htmem _ (List.getElem_mem h0)
      have ha1 : t.getD 1 0 < s := by
        have h1 : 1 < t.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact htmem _ (List.getElem_mem h1)
      refine ⟨by simp; omega, fun x hx => ?_⟩
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
      · exact Nat.lt_of_lt_of_le (hsVarVert_lt ha0 hv) hmain_le
      · exact Nat.lt_of_lt_of_le (hsClauseVert_lt ha1 hcIdx ℓ.isLt) hmain_le
      · have hp2 : p + 2 < t.length := by omega
        have hap : t.getD (p + 2) 0 < s := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
          exact htmem _ (List.getElem_mem hp2)
        exact Nat.lt_of_lt_of_le (hsSelVert_lt hp hap) hmain_le
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hconf h))] at hif
      cases hif

/-- Flagship Combinatorial Packing Theorem A (`∀ d ≥ 2`, including Vertex Cover at `d = 2`):
`dHSPackHypergraph d s n M insts` admits a hitting set of size `hsPackBudget d s n M` iff at least
one of the `s^d` `3`-CNF formulas `insts t` (`t ∈ lexTuples d s`, each with `M` clauses over
variables `< n`) is satisfiable. -/
theorem dvm14_dHS_packing_iff {d s n M : Nat} (hd : 2 ≤ d) (hs : 1 ≤ s) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (insts : List Nat → ThreeCNF)
    (hLen : ∀ t ∈ lexTuples d s, (insts t).length = M)
    (hVars : ∀ t ∈ lexTuples d s, ∀ c ∈ insts t, ∀ ℓ : Fin 3, (c.litAt ℓ).var < n) :
    HasHittingSet (dHSPackHypergraph d s n M insts) (hsPackBudget d s n M) ↔
      ∃ t ∈ lexTuples d s, (insts t).sat := by
  set Nmain := packMainVerts d s n M
  set K := n + M + (d - 2)
  have hK_lt : K < Nmain := by
    have h1 : 1 * (2 * n + 3 * M + (d - 2)) ≤ s * (2 * n + 3 * M + (d - 2)) :=
      Nat.mul_le_mul_right _ hs
    dsimp only [Nmain, K, packMainVerts]
    omega
  have hmain_le : Nmain ≤ hsPackVertCount d s n M := by
    unfold hsPackVertCount
    have h1 : 1 ≤ d - 1 := by omega
    calc
      Nmain = 1 * Nmain := (one_mul _).symm
      _ ≤ (d - 1) * Nmain := Nat.mul_le_mul_right _ h1
  constructor
  · -- Soundness (`→`): extract a satisfying tuple `t` from any hitting set `S` of size `≤ Nmain - K`.
    rintro ⟨S, _, hScard, hShits⟩
    have hS_lt : S.card < Nmain := by dsimp only [hsPackBudget] at hScard; omega
    -- Step 1: Pigeonhole yields `wStar < Nmain` whose `(d - 2)`-padding tuple avoids `S`.
    have hw_exists : ∃ w < Nmain, ∀ p < d - 2, hsPadVert d s n M p w ∉ S := by
      by_cases hd2 : d = 2
      · exact ⟨0, by omega, fun p hp => by omega⟩
      · let badW : Finset (Fin Nmain) :=
          Finset.univ.filter (fun w => ∃ p : Fin (d - 2), hsPadVert d s n M p.val w.val ∈ S)
        have hbad_le : badW.card ≤ S.card := by
          classical
          let pick : Fin Nmain → Nat := fun w =>
            if h : ∃ p : Fin (d - 2), hsPadVert d s n M p.val w.val ∈ S then
              hsPadVert d s n M (Classical.choose h).val w.val
            else 0
          have hmaps : ∀ w ∈ badW, pick w ∈ S := by
            intro w hw
            have hex := (Finset.mem_filter.mp hw).2
            simp only [pick, hex, ↓reduceDIte]
            exact Classical.choose_spec hex
          have hinj : Set.InjOn pick badW := by
            intro w₁ hw₁ w₂ hw₂ heq
            have hex₁ := (Finset.mem_filter.mp hw₁).2
            have hex₂ := (Finset.mem_filter.mp hw₂).2
            simp only [pick, hex₁, hex₂, ↓reduceDIte] at heq
            unfold hsPadVert at heq
            have hmod := congrArg (fun z => (z - Nmain) % Nmain) heq
            have h1 : (Nmain + (Classical.choose hex₁).val * Nmain + w₁.val - Nmain) % Nmain =
                w₁.val := by
              have : Nmain + (Classical.choose hex₁).val * Nmain + w₁.val - Nmain =
                  w₁.val + Nmain * (Classical.choose hex₁).val := by ring_nf; omega
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w₁.isLt]
            have h2 : (Nmain + (Classical.choose hex₂).val * Nmain + w₂.val - Nmain) % Nmain =
                w₂.val := by
              have : Nmain + (Classical.choose hex₂).val * Nmain + w₂.val - Nmain =
                  w₂.val + Nmain * (Classical.choose hex₂).val := by ring_nf; omega
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w₂.isLt]
            change (Nmain + (Classical.choose hex₁).val * Nmain + w₁.val - Nmain) % Nmain =
              (Nmain + (Classical.choose hex₂).val * Nmain + w₂.val - Nmain) % Nmain at hmod
            rw [h1, h2] at hmod
            exact Fin.ext hmod
          calc
            badW.card = (badW.image pick).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        have hlt_univ : badW.card < (Finset.univ : Finset (Fin Nmain)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        refine ⟨w.val, w.isLt, fun p hp hmem => hw_not ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨⟨p, hp⟩, hmem⟩⟩
    obtain ⟨wStar, hwStar, hpad_avoid⟩ := hw_exists
    -- Step 2: Every forbidden pair `(u, v)` is hit by `S`.
    have hforb_hit : ∀ uv ∈ hsForbiddenPairs d s n M, uv.1 ∈ S ∨ uv.2 ∈ S := by
      intro uv huv
      have hedge : hsPairEdge d s n M uv.1 uv.2 wStar ∈ (dHSPackHypergraph d s n M insts).edges := by
        unfold dHSPackHypergraph
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl ⟨uv, huv, wStar, hwStar, rfl⟩
      obtain ⟨x, hx_mem, hxS⟩ := hShits _ hedge
      simp only [hsPairEdge, List.mem_cons, List.mem_map, List.mem_range] at hx_mem
      rcases hx_mem with rfl | rfl | ⟨p, hp, rfl⟩
      · exact Or.inl hxS
      · exact Or.inr hxS
      · exact False.elim (hpad_avoid p hp hxS)
    -- Step 3: Partition uncovered main vertices `I = range Nmain \ S`.
    let I : Finset Nat := Finset.range Nmain \ S
    have hI_card : K ≤ I.card := by
      have h1 : (Finset.range Nmain).card - S.card ≤ I.card := Finset.le_card_sdiff S _
      rw [Finset.card_range] at h1
      dsimp only [hsPackBudget] at hScard; omega
    let I0 : Finset Nat := I.filter (fun x => x < 2 * s * n)
    let I1 : Finset Nat := I.filter (fun x => 2 * s * n ≤ x ∧ x < 2 * s * n + 3 * s * M)
    let Isel : Fin (d - 2) → Finset Nat := fun p =>
      I.filter (fun x =>
        2 * s * n + 3 * s * M + p.val * s ≤ x ∧ x < 2 * s * n + 3 * s * M + (p.val + 1) * s)
    let varOf : Nat → Nat := fun x => (x / 2) % n
    have hI0_maps : ∀ x ∈ I0, varOf x ∈ Finset.range n := fun _ _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ hn)
    have hI0_inj : Set.InjOn varOf I0 := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_filter.mp hx₁
      have hx₂' := Finset.mem_filter.mp hx₂
      have hnot1 : x₁ ∉ S := (Finset.mem_sdiff.mp hx₁'.1).2
      have hnot2 : x₂ ∉ S := (Finset.mem_sdiff.mp hx₂'.1).2
      have ⟨ha₁, hv₁, hrepr₁⟩ := hsVarVert_decode hn hx₁'.2
      have ⟨ha₂, hv₂, hrepr₂⟩ := hsVarVert_decode hn hx₂'.2
      set a₁ := (x₁ / 2) / n; set v₁ := (x₁ / 2) % n; set b₁ := decide (x₁ % 2 = 1)
      set a₂ := (x₂ / 2) / n; set v₂ := (x₂ / 2) % n; set b₂ := decide (x₂ % 2 = 1)
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hmem : (hsVarVert n a₁ v₁ b₁, hsVarVert n a₂ v₂ b₂) ∈ hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inl ⟨a₁, ha₁, a₂, ha₂, hne, v₁, hv₁, b₁, v₂, hv₂, b₂, rfl⟩)
        rcases hforb_hit _ hmem with h1 | h2
        · exact hnot1 (hrepr₁ ▸ h1)
        · exact hnot2 (hrepr₂ ▸ h2)
      have hv_eq : v₁ = v₂ := heq
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have hpair : (hsVarVert n a₁ v₁ false, hsVarVert n a₁ v₁ true) ∈ hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr (Or.inr (Or.inl ⟨a₁, ha₁, v₁, hv₁, rfl⟩))
        rcases hforb_hit _ hpair with hf | ht
        · cases hb1 : b₁ <;> cases hb2 : b₂
          · exact hne (hb1.trans hb2.symm)
          · rw [hb1] at hrepr₁; exact hnot1 (hrepr₁ ▸ hf)
          · rw [← ha_eq, ← hv_eq, hb2] at hrepr₂; exact hnot2 (hrepr₂ ▸ hf)
          · exact hne (hb1.trans hb2.symm)
        · cases hb1 : b₁ <;> cases hb2 : b₂
          · exact hne (hb1.trans hb2.symm)
          · rw [← ha_eq, ← hv_eq, hb2] at hrepr₂; exact hnot2 (hrepr₂ ▸ ht)
          · rw [hb1] at hrepr₁; exact hnot1 (hrepr₁ ▸ ht)
          · exact hne (hb1.trans hb2.symm)
      rw [← hrepr₁, ← hrepr₂, ha_eq, hv_eq, hb_eq]
    have hI0_le : I0.card ≤ n := by
      calc
        I0.card = (I0.image varOf).card := (Finset.card_image_of_injOn hI0_inj).symm
        _ ≤ (Finset.range n).card := Finset.card_le_card (Finset.image_subset_iff.mpr hI0_maps)
        _ = n := Finset.card_range n
    let clOf : Nat → Nat := fun x => ((x - 2 * s * n) / 3) % M
    have hI1_maps : ∀ x ∈ I1, clOf x ∈ Finset.range M := fun _ _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ hM)
    have hI1_inj : Set.InjOn clOf I1 := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_filter.mp hx₁
      have hx₂' := Finset.mem_filter.mp hx₂
      have hnot1 : x₁ ∉ S := (Finset.mem_sdiff.mp hx₁'.1).2
      have hnot2 : x₂ ∉ S := (Finset.mem_sdiff.mp hx₂'.1).2
      have ⟨ha₁, hc₁, hℓ₁, hrepr₁⟩ := hsClauseVert_decode hM hx₁'.2.1 hx₁'.2.2
      have ⟨ha₂, hc₂, hℓ₂, hrepr₂⟩ := hsClauseVert_decode hM hx₂'.2.1 hx₂'.2.2
      set y₁ := x₁ - 2 * s * n; set y₂ := x₂ - 2 * s * n
      set a₁ := (y₁ / 3) / M; set c₁ := (y₁ / 3) % M; set ℓ₁ := y₁ % 3
      set a₂ := (y₂ / 3) / M; set c₂ := (y₂ / 3) % M; set ℓ₂ := y₂ % 3
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hmem : (hsClauseVert s n M a₁ c₁ ℓ₁, hsClauseVert s n M a₂ c₂ ℓ₂) ∈
            hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inr (Or.inr (Or.inl ⟨a₁, ha₁, a₂, ha₂, hne, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩)))
        rcases hforb_hit _ hmem with h1 | h2
        · exact hnot1 (hrepr₁ ▸ h1)
        · exact hnot2 (hrepr₂ ▸ h2)
      have hc_eq : c₁ = c₂ := heq
      have hℓ_eq : ℓ₁ = ℓ₂ := by
        by_contra hne
        have hmem : (hsClauseVert s n M a₁ c₁ ℓ₁, hsClauseVert s n M a₁ c₁ ℓ₂) ∈
            hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, ha₁, c₁, hc₁, ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, rfl⟩))))
        rcases hforb_hit _ hmem with h1 | h2
        · exact hnot1 (hrepr₁ ▸ h1)
        · rw [← ha_eq, ← hc_eq] at hrepr₂; exact hnot2 (hrepr₂ ▸ h2)
      rw [← hrepr₁, ← hrepr₂, ha_eq, hc_eq, hℓ_eq]
    have hI1_le : I1.card ≤ M := by
      calc
        I1.card = (I1.image clOf).card := (Finset.card_image_of_injOn hI1_inj).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card (Finset.image_subset_iff.mpr hI1_maps)
        _ = M := Finset.card_range M
    have hIsel_le : ∀ p : Fin (d - 2), (Isel p).card ≤ 1 := by
      intro p
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have hx₁' := Finset.mem_filter.mp hx₁
      have hx₂' := Finset.mem_filter.mp hx₂
      have hnot1 : x₁ ∉ S := (Finset.mem_sdiff.mp hx₁'.1).2
      have hnot2 : x₂ ∉ S := (Finset.mem_sdiff.mp hx₂'.1).2
      set a₁ := x₁ - (2 * s * n + 3 * s * M + p.val * s)
      set a₂ := x₂ - (2 * s * n + 3 * s * M + p.val * s)
      have hps : (p.val + 1) * s = p.val * s + s := by ring
      have ha₁ : a₁ < s := by omega
      have ha₂ : a₂ < s := by omega
      have hrepr₁ : hsSelVert s n M p.val a₁ = x₁ := by unfold hsSelVert; omega
      have hrepr₂ : hsSelVert s n M p.val a₂ = x₂ := by unfold hsSelVert; omega
      by_contra hne
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [← hrepr₁, ← hrepr₂, h])
      have hmem : (hsSelVert s n M p.val a₁, hsSelVert s n M p.val a₂) ∈ hsForbiddenPairs d s n M :=
        (mem_hsForbiddenPairs_iff d s n M _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨p.val, p.isLt, a₁, ha₁, a₂, ha₂, ha_ne, rfl⟩))))
      rcases hforb_hit _ hmem with h1 | h2
      · exact hnot1 (hrepr₁ ▸ h1)
      · exact hnot2 (hrepr₂ ▸ h2)
    have hI_cover : I ⊆ I0 ∪ I1 ∪ Finset.univ.biUnion Isel := by
      intro x hx
      have hx_lt : x < Nmain := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      by_cases h0 : x < 2 * s * n
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hx, h0⟩))
      · by_cases h1 : x < 2 * s * n + 3 * s * M
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx, by omega, h1⟩))
        · right
          have hrem : x - (2 * s * n + 3 * s * M) < (d - 2) * s := by
            have hN : Nmain = 2 * s * n + 3 * s * M + (d - 2) * s := by
              dsimp only [Nmain, packMainVerts]; ring
            omega
          set r := x - (2 * s * n + 3 * s * M)
          have hp : r / s < d - 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hdm : r / s * s + r % s = r := by linarith [Nat.div_add_mod r s, mul_comm s (r / s)]
          have hmod : r % s < s := Nat.mod_lt r hs
          have hps : (r / s + 1) * s = r / s * s + s := by ring
          have hr : r = x - (2 * s * n + 3 * s * M) := rfl
          have hlo : 2 * s * n + 3 * s * M + r / s * s ≤ x := by omega
          have hhi : x < 2 * s * n + 3 * s * M + (r / s + 1) * s := by omega
          exact ⟨⟨r / s, hp⟩, Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩⟩
    have hbi_le : (Finset.univ.biUnion Isel).card ≤ d - 2 := by
      calc
        (Finset.univ.biUnion Isel).card ≤ ∑ p : Fin (d - 2), (Isel p).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin (d - 2), 1 := Finset.sum_le_sum (fun p _ => hIsel_le p)
        _ = d - 2 := by simp
    have hsum_ge : K ≤ I0.card + I1.card + (Finset.univ.biUnion Isel).card := by
      calc
        K ≤ I.card := hI_card
        _ ≤ (I0 ∪ I1 ∪ Finset.univ.biUnion Isel).card := Finset.card_le_card hI_cover
        _ ≤ (I0 ∪ I1).card + (Finset.univ.biUnion Isel).card := Finset.card_union_le _ _
        _ ≤ I0.card + I1.card + (Finset.univ.biUnion Isel).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hI0_eq : I0.card = n := by omega
    have hI1_eq : I1.card = M := by omega
    have hIsel_eq : ∀ p : Fin (d - 2), (Isel p).card = 1 := by
      intro p
      by_contra hne
      have hbi_lt : (Finset.univ.biUnion Isel).card < d - 2 := by
        have h1 : (Finset.univ.biUnion Isel).card ≤ ∑ q : Fin (d - 2), (Isel q).card :=
          Finset.card_biUnion_le
        have h2 : ∑ q : Fin (d - 2), (Isel q).card < ∑ _q : Fin (d - 2), 1 := by
          apply Finset.sum_lt_sum (fun q _ => hIsel_le q)
          exact ⟨p, Finset.mem_univ p, by have := hIsel_le p; omega⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
          mul_one] at h2
        omega
      omega
    -- Step 4: Surjectivity onto variables, clauses, and selector groups.
    have hI0_surj : ∀ v < n, ∃ a < s, ∃ b : Bool, hsVarVert n a v b ∈ I0 := by
      have himg_eq : I0.image varOf = Finset.range n := by
        apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hI0_maps)
        rw [Finset.card_image_of_injOn hI0_inj, hI0_eq, Finset.card_range]
      intro v hv
      obtain ⟨x, hxI0, hxv⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_range.mpr hv)
      have ⟨ha, _, hrepr⟩ := hsVarVert_decode hn (Finset.mem_filter.mp hxI0).2
      refine ⟨(x / 2) / n, ha, decide (x % 2 = 1), ?_⟩
      change (x / 2) % n = v at hxv
      rwa [← hxv, hrepr]
    have hI1_surj : ∀ c < M, ∃ a < s, ∃ ℓ : Fin 3, hsClauseVert s n M a c ℓ.val ∈ I1 := by
      have himg_eq : I1.image clOf = Finset.range M := by
        apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hI1_maps)
        rw [Finset.card_image_of_injOn hI1_inj, hI1_eq, Finset.card_range]
      intro c hc
      obtain ⟨x, hxI1, hxc⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_range.mpr hc)
      have hx' := Finset.mem_filter.mp hxI1
      have ⟨ha, _, hℓ, hrepr⟩ := hsClauseVert_decode hM hx'.2.1 hx'.2.2
      refine ⟨((x - 2 * s * n) / 3) / M, ha, ⟨(x - 2 * s * n) % 3, hℓ⟩, ?_⟩
      change ((x - 2 * s * n) / 3) % M = c at hxc
      rwa [← hxc, hrepr]
    obtain ⟨a0, ha0, b0, hb0⟩ := hI0_surj 0 hn
    obtain ⟨a1, ha1, ℓ0, hℓ0⟩ := hI1_surj 0 hM
    have hsel_pick : ∀ p : Fin (d - 2), ∃ a < s, hsSelVert s n M p.val a ∈ Isel p := by
      intro p
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hIsel_eq p]; omega)
      have hx' := Finset.mem_filter.mp hx
      have hps : (p.val + 1) * s = p.val * s + s := by ring
      set a := x - (2 * s * n + 3 * s * M + p.val * s)
      refine ⟨a, by omega, ?_⟩
      have hrepr : hsSelVert s n M p.val a = x := by unfold hsSelVert; omega
      rwa [hrepr]
    classical
    let t : List Nat := a0 :: a1 :: (List.finRange (d - 2)).map (fun p => Classical.choose (hsel_pick p))
    have ht_mem : t ∈ lexTuples d s := by
      rw [mem_lexTuples_iff]
      refine ⟨by simp [t]; omega, fun x hx => ?_⟩
      simp only [t, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with rfl | rfl | ⟨p, rfl⟩
      · exact ha0
      · exact ha1
      · exact (Classical.choose_spec (hsel_pick p)).1
    have hI0_block : ∀ v < n, ∃ b : Bool, hsVarVert n a0 v b ∉ S := by
      intro v hv
      obtain ⟨a', ha', b', hb'⟩ := hI0_surj v hv
      have hnot0 : hsVarVert n a0 0 b0 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb0).1).2
      have hnot' : hsVarVert n a' v b' ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb').1).2
      have ha_eq : a' = a0 := by
        by_contra hne
        have hmem : (hsVarVert n a0 0 b0, hsVarVert n a' v b') ∈ hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inl ⟨a0, ha0, a', ha', Ne.symm hne, 0, hn, b0, v, hv, b', rfl⟩)
        rcases hforb_hit _ hmem with h1 | h2
        · exact hnot0 h1
        · exact hnot' h2
      subst ha_eq; exact ⟨b', hnot'⟩
    have hI1_block : ∀ c < M, ∃ ℓ : Fin 3, hsClauseVert s n M a1 c ℓ.val ∉ S := by
      intro c hc
      obtain ⟨a', ha', ℓ', hℓ'⟩ := hI1_surj c hc
      have hnot0 : hsClauseVert s n M a1 0 ℓ0.val ∉ S :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hℓ0).1).2
      have hnot' : hsClauseVert s n M a' c ℓ'.val ∉ S :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hℓ').1).2
      have ha_eq : a' = a1 := by
        by_contra hne
        have hmem : (hsClauseVert s n M a1 0 ℓ0.val, hsClauseVert s n M a' c ℓ'.val) ∈
            hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inr (Or.inr (Or.inl ⟨a1, ha1, a', ha', Ne.symm hne, 0, hM, ℓ0.val, ℓ0.isLt,
              c, hc, ℓ'.val, ℓ'.isLt, rfl⟩)))
        rcases hforb_hit _ hmem with h1 | h2
        · exact hnot0 h1
        · exact hnot' h2
      subst ha_eq; exact ⟨ℓ', hnot'⟩
    let α : Nat → Bool := fun v => if hv : v < n then Classical.choose (hI0_block v hv) else false
    refine ⟨t, ht_mem, α, ?_⟩
    rw [ThreeCNF.eval_eq_true_iff]
    intro cl hcl
    obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hcl
    have hcM : cIdx < M := by rw [← hLen t ht_mem]; exact hcIdx
    obtain ⟨ℓ, hℓ_notS⟩ := hI1_block cIdx hcM
    rw [ThreeClause.eval_eq_true_iff]
    refine ⟨ℓ, ?_⟩
    by_contra hfalse
    have hlit_false : (((insts t)[cIdx]'hcIdx).litAt ℓ).eval α = false := by
      cases h : (((insts t)[cIdx]'hcIdx).litAt ℓ).eval α
      · rfl
      · exact False.elim (hfalse h)
    set lit := ((insts t)[cIdx]'hcIdx).litAt ℓ
    have hv_lt : lit.var < n := hVars t ht_mem _ (List.getElem_mem hcIdx) ℓ
    have hconf : lit.conflicts lit.var (α lit.var) = true :=
      (Lit.eval_eq_false_iff_conflicts α lit).mp hlit_false
    have hget_cl : (insts t).getD cIdx tautThreeClause = (insts t)[cIdx]'hcIdx := by
      simp [List.getD_eq_getElem?_getD, hcIdx]
    have ht0 : t.getD 0 0 = a0 := rfl
    have ht1 : t.getD 1 0 = a1 := rfl
    have hedge :
        (hsVarVert n a0 lit.var (α lit.var) ::
         hsClauseVert s n M a1 cIdx ℓ.val ::
         (List.range (d - 2)).map (fun p => hsSelVert s n M p (t.getD (p + 2) 0))) ∈
        (dHSPackHypergraph d s n M insts).edges := by
      unfold dHSPackHypergraph
      simp only [List.mem_append, List.mem_flatMap]
      right
      refine ⟨t, ht_mem, ?_⟩
      unfold hsInstanceConflictEdges
      simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and]
      refine ⟨cIdx, hcM, ℓ, lit.var, hv_lt, α lit.var, by cases α lit.var <;> simp, ?_⟩
      have hconf' : (((insts t).getD cIdx tautThreeClause).litAt ℓ).conflicts lit.var (α lit.var) =
          true := by rw [hget_cl]; exact hconf
      simp only [hconf', ↓reduceIte, List.mem_singleton, ht0, ht1]
    obtain ⟨x, hx_mem, hxS⟩ := hShits _ hedge
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hx_mem
    rcases hx_mem with rfl | rfl | ⟨p, hp, rfl⟩
    · have hnotS : hsVarVert n a0 lit.var (α lit.var) ∉ S := by
        simp only [α, hv_lt, ↓reduceDIte]
        exact Classical.choose_spec (hI0_block lit.var hv_lt)
      exact hnotS hxS
    · exact hℓ_notS hxS
    · have hget_t : t.getD (p + 2) 0 = Classical.choose (hsel_pick ⟨p, hp⟩) := by
        simp [t, List.getD_eq_getElem?_getD, hp]
      rw [hget_t] at hxS
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Classical.choose_spec (hsel_pick ⟨p, hp⟩)).2).1).2 hxS
  · -- Completeness (`←`): build `S := range Nmain \ I` of size `Nmain - K`.
    rintro ⟨t, ht_mem, α, hα⟩
    have ⟨ht_len, ht_lt⟩ := (mem_lexTuples_iff d s t).mp ht_mem
    have ha0 : t.getD 0 0 < s := by
      have h0 : 0 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
      exact ht_lt _ (List.getElem_mem h0)
    have ha1 : t.getD 1 0 < s := by
      have h1 : 1 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      exact ht_lt _ (List.getElem_mem h1)
    have hap : ∀ p < d - 2, t.getD (p + 2) 0 < s := by
      intro p hp
      have hp2 : p + 2 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
      exact ht_lt _ (List.getElem_mem hp2)
    set a0 := t.getD 0 0
    set a1 := t.getD 1 0
    have hcl_wit : ∀ c < M, ∃ ℓ : Fin 3,
        (((insts t).getD c tautThreeClause).litAt ℓ).eval α = true := by
      intro c hc
      have hc' : c < (insts t).length := by rw [hLen t ht_mem]; exact hc
      have hev := (ThreeCNF.eval_eq_true_iff α (insts t)).mp hα _ (List.getElem_mem hc')
      have hget : (insts t).getD c tautThreeClause = (insts t)[c]'hc' := by
        simp [List.getD_eq_getElem?_getD, hc']
      rw [hget]
      exact (ThreeClause.eval_eq_true_iff α _).mp hev
    classical
    let ℓFn : Nat → Nat := fun c => if hc : c < M then (Classical.choose (hcl_wit c hc)).val else 0
    have hℓFn_lt : ∀ c, ℓFn c < 3 := by
      intro c; dsimp only [ℓFn]; split_ifs with hc
      · exact (Classical.choose (hcl_wit c hc)).isLt
      · omega
    let I0 : Finset Nat := (Finset.range n).image (fun v => hsVarVert n a0 v (α v))
    let I1 : Finset Nat := (Finset.range M).image (fun c => hsClauseVert s n M a1 c (ℓFn c))
    let Isel : Finset Nat :=
      (Finset.range (d - 2)).image (fun p => hsSelVert s n M p (t.getD (p + 2) 0))
    let I : Finset Nat := I0 ∪ I1 ∪ Isel
    have hI0_card : I0.card = n := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro v₁ hv₁ v₂ hv₂ heq
      exact (hsVarVert_inj (Finset.mem_range.mp hv₁) (Finset.mem_range.mp hv₂) heq).2.1
    have hI1_card : I1.card = M := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro c₁ hc₁ c₂ hc₂ heq
      exact (hsClauseVert_inj (Finset.mem_range.mp hc₁) (Finset.mem_range.mp hc₂)
        (hℓFn_lt c₁) (hℓFn_lt c₂) heq).2.1
    have hIsel_card : Isel.card = d - 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro p₁ hp₁ p₂ hp₂ heq
      exact (hsSelVert_inj (hap p₁ (Finset.mem_range.mp hp₁))
        (hap p₂ (Finset.mem_range.mp hp₂)) heq).1
    have hdisj01 : Disjoint I0 I1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hx1
      have h1 := hsVarVert_lt_2sn ha0 (Finset.mem_range.mp hv) (b := α v)
      have h2 := (hsClauseVert_range (n := n) ha1 (Finset.mem_range.mp hc) (hℓFn_lt c)).1
      omega
    have hdisj01s : Disjoint (I0 ∪ I1) Isel := by
      rw [Finset.disjoint_left]
      intro x hx01 hxs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxs
      have h3 := (hsSelVert_range (n := n) (M := M) (p := p) (hap p (Finset.mem_range.mp hp))).1
      simp only [Finset.mem_union] at hx01
      rcases hx01 with hx0 | hx1
      · obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hx0
        have h1 := hsVarVert_lt_2sn ha0 (Finset.mem_range.mp hv) (b := α v)
        omega
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hx1
        have h2 := (hsClauseVert_range (n := n) ha1 (Finset.mem_range.mp hc) (hℓFn_lt c)).2
        omega
    have hI_card : I.card = K := by
      simp only [I, Finset.card_union_of_disjoint hdisj01s, Finset.card_union_of_disjoint hdisj01,
        hI0_card, hI1_card, hIsel_card, K]
    have hI_sub : I ⊆ Finset.range Nmain := by
      intro x hx
      rw [Finset.mem_range]
      simp only [I, Finset.mem_union] at hx
      rcases hx with (hx0 | hx1) | hxs
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx0
        exact hsVarVert_lt ha0 (Finset.mem_range.mp hv)
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx1
        exact hsClauseVert_lt ha1 (Finset.mem_range.mp hc) (hℓFn_lt c)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxs
        exact hsSelVert_lt (Finset.mem_range.mp hp) (hap p (Finset.mem_range.mp hp))
    have hmem0 : ∀ a v b, a < s → v < n → hsVarVert n a v b ∈ I → a = a0 ∧ b = α v := by
      intro a v b ha hv hmem
      have hlt2 := hsVarVert_lt_2sn ha hv (b := b)
      simp only [I, Finset.mem_union] at hmem
      rcases hmem with (hx0 | hx1) | hxs
      · obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hx0
        have ⟨ha', hv', hb'⟩ := hsVarVert_inj (Finset.mem_range.mp hv') hv heq
        subst ha'; subst hv'; exact ⟨rfl, hb'.symm⟩
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hx1
        have hge := (hsClauseVert_range (n := n) ha1 (Finset.mem_range.mp hc) (hℓFn_lt c)).1; omega
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hxs
        have hge := (hsSelVert_range (n := n) (M := M) (p := p) (hap p (Finset.mem_range.mp hp))).1; omega
    have hmem1 : ∀ a c ℓ, a < s → c < M → ℓ < 3 → hsClauseVert s n M a c ℓ ∈ I →
        a = a1 ∧ ℓ = ℓFn c := by
      intro a c ℓ ha hc hℓ hmem
      have hrg := hsClauseVert_range (n := n) ha hc hℓ
      simp only [I, Finset.mem_union] at hmem
      rcases hmem with (hx0 | hx1) | hxs
      · obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hx0
        have hlt := hsVarVert_lt_2sn ha0 (Finset.mem_range.mp hv') (b := α v'); omega
      · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp hx1
        have ⟨ha', hcc, hℓeq⟩ := hsClauseVert_inj (Finset.mem_range.mp hc') hc (hℓFn_lt c') hℓ heq
        subst ha'; subst hcc; exact ⟨rfl, hℓeq.symm⟩
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hxs
        have hge := (hsSelVert_range (n := n) (M := M) (p := p) (hap p (Finset.mem_range.mp hp))).1; omega
    have hmemS : ∀ p a, p < d - 2 → a < s → hsSelVert s n M p a ∈ I → a = t.getD (p + 2) 0 := by
      intro p a hp ha hmem
      have hrg := hsSelVert_range (n := n) (M := M) (p := p) ha
      simp only [I, Finset.mem_union] at hmem
      rcases hmem with (hx0 | hx1) | hxs
      · obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hx0
        have hlt := hsVarVert_lt_2sn ha0 (Finset.mem_range.mp hv') (b := α v'); omega
      · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp hx1
        have hlt := (hsClauseVert_range (n := n) ha1 (Finset.mem_range.mp hc') (hℓFn_lt c')).2; omega
      · obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hxs
        have ⟨hpp, haa⟩ := hsSelVert_inj (hap p' (Finset.mem_range.mp hp')) ha heq
        subst hpp; exact haa.symm
    let S : Finset Nat := Finset.range Nmain \ I
    refine ⟨S, ?_, ?_, ?_⟩
    · intro v hv
      exact Nat.lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1) hmain_le
    · rw [Finset.card_sdiff_of_subset hI_sub, Finset.card_range, hI_card]
      exact le_refl _
    · intro e he
      unfold dHSPackHypergraph at he
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
      rcases he with ⟨uv, huv, w, _, rfl⟩ | ⟨t', ht', hce⟩
      · have hlt12 := hsForbiddenPairs_lt huv
        have hnotBoth : ¬ (uv.1 ∈ I ∧ uv.2 ∈ I) := by
          rintro ⟨h1, h2⟩
          rw [mem_hsForbiddenPairs_iff] at huv
          rcases huv with ⟨b₁, hb₁, b₂, hb₂, hne, v₁, hv₁, c₁, v₂, hv₂, c₂, rfl⟩ |
              ⟨a, ha, v, hv, rfl⟩ |
              ⟨b₁, hb₁, b₂, hb₂, hne, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩ |
              ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, rfl⟩ |
              ⟨p, hp, b₁, hb₁, b₂, hb₂, hne, rfl⟩
          · exact hne ((hmem0 b₁ v₁ c₁ hb₁ hv₁ h1).1.trans (hmem0 b₂ v₂ c₂ hb₂ hv₂ h2).1.symm)
          · have e1 := (hmem0 a v false ha hv h1).2
            have e2 := (hmem0 a v true ha hv h2).2
            rw [← e1] at e2; cases e2
          · exact hne ((hmem1 b₁ c₁ ℓ₁ hb₁ hc₁ hℓ₁ h1).1.trans
              (hmem1 b₂ c₂ ℓ₂ hb₂ hc₂ hℓ₂ h2).1.symm)
          · exact hne ((hmem1 a c ℓ₁ ha hc hℓ₁ h1).2.trans (hmem1 a c ℓ₂ ha hc hℓ₂ h2).2.symm)
          · exact hne ((hmemS p b₁ hp hb₁ h1).trans (hmemS p b₂ hp hb₂ h2).symm)
        by_cases h1 : uv.1 ∈ I
        · exact ⟨uv.2, by simp [hsPairEdge],
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt12.2, fun h2 => hnotBoth ⟨h1, h2⟩⟩⟩
        · exact ⟨uv.1, by simp [hsPairEdge],
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt12.1, h1⟩⟩
      · unfold hsInstanceConflictEdges at hce
        simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and] at hce
        rcases hce with ⟨cIdx, hcIdx, ℓ, v, hv, val, _, hif⟩
        by_cases hconf : (((insts t').getD cIdx tautThreeClause).litAt ℓ).conflicts v val = true
        · simp only [hconf, ↓reduceIte, List.mem_singleton] at hif; subst hif
          have ⟨ht'_len, ht'_lt⟩ := (mem_lexTuples_iff d s t').mp ht'
          have hb0 : t'.getD 0 0 < s := by
            have h0 : 0 < t'.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
            exact ht'_lt _ (List.getElem_mem h0)
          have hb1 : t'.getD 1 0 < s := by
            have h1 : 1 < t'.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
            exact ht'_lt _ (List.getElem_mem h1)
          have hbp : ∀ p < d - 2, t'.getD (p + 2) 0 < s := by
            intro p hp
            have hp2 : p + 2 < t'.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
            exact ht'_lt _ (List.getElem_mem hp2)
          by_contra hno
          push Not at hno
          have hmemI : ∀ x ∈ (hsVarVert n (t'.getD 0 0) v val ::
              hsClauseVert s n M (t'.getD 1 0) cIdx ℓ.val ::
              (List.range (d - 2)).map (fun p => hsSelVert s n M p (t'.getD (p + 2) 0))),
              x ∈ I := by
            intro x hx
            have hx_lt : x < Nmain := by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
              rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
              · exact hsVarVert_lt hb0 hv
              · exact hsClauseVert_lt hb1 hcIdx ℓ.isLt
              · exact hsSelVert_lt hp (hbp p hp)
            by_contra hx_notI
            exact hno x hx (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hx_lt, hx_notI⟩)
          have h0_eq := hmem0 _ v val hb0 hv (hmemI _ (by simp))
          have h1_eq := hmem1 _ cIdx ℓ.val hb1 hcIdx ℓ.isLt (hmemI _ (by simp))
          have hp_eq : ∀ p < d - 2, t'.getD (p + 2) 0 = t.getD (p + 2) 0 := fun p hp =>
            hmemS p _ hp (hbp p hp) (hmemI _ (by simp; right; right; exact ⟨p, hp, rfl⟩))
          have ht_eq : t' = t := by
            apply List.ext_getElem (by omega)
            intro i hi₁ hi₂
            have hget' : t'.getD i 0 = t'[i]'hi₁ := by simp [List.getD_eq_getElem?_getD, hi₁]
            have hget : t.getD i 0 = t[i]'hi₂ := by simp [List.getD_eq_getElem?_getD, hi₂]
            rw [← hget', ← hget]
            by_cases hi0 : i = 0
            · subst hi0; exact h0_eq.1
            · by_cases hi1 : i = 1
              · subst hi1; exact h1_eq.1
              · have hp : i - 2 < d - 2 := by omega
                have h2 : i = (i - 2) + 2 := by omega
                rw [h2]; exact hp_eq (i - 2) hp
          subst t'
          have hℓ_eq : ℓ = Classical.choose (hcl_wit cIdx hcIdx) := by
            apply Fin.ext
            simpa [ℓFn, hcIdx] using h1_eq.2
          rw [hℓ_eq, h0_eq.2] at hconf
          have hcontra : ∀ (lit : Lit), lit.eval α = true → lit.conflicts v (α v) = true → False := by
            intro lit hev hcf
            have ⟨hv, hf⟩ := (Lit.conflicts_eq_true_iff lit v (α v)).mp hcf
            unfold Lit.eval at hev
            rw [hv, hf] at hev
            cases hev
          exact hcontra _ (Classical.choose_spec (hcl_wit cIdx hcIdx)) hconf
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hconf h))] at hif
          cases hif

/-! ## Section 3: Exact `d`-Dimensional Block Packing for `d`-CNF-SAT (`∀ d ≥ 3`) -/

/-- A bounded-width `d`-CNF formula on variables `{0, ..., numVars - 1}`. -/
structure DCNF (d : Nat) where
  -- Number of Boolean variables `n`.
  numVars : Nat
  -- List of clauses (intended to have width `≤ d` and variables `< numVars`).
  clauses : List Clause
  deriving DecidableEq, Repr

/-- A `DCNF d` is well-formed (`Valid`) if every clause has length `≤ d` and all literal variables
lie below `numVars`. -/
def DCNF.Valid {d : Nat} (φ : DCNF d) : Prop :=
  ∀ c ∈ φ.clauses, c.length ≤ d ∧ ∀ l ∈ c, l.var < φ.numVars

/-- Evaluates a `DCNF d` under assignment `α : Nat → Bool`. -/
def DCNF.eval {d : Nat} (α : Nat → Bool) (φ : DCNF d) : Bool :=
  φ.clauses.all (Clause.eval α)

/-- Satisfiability of a `DCNF d` formula. -/
def DCNF.sat {d : Nat} (φ : DCNF d) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- `DCNF.eval` holds iff every clause evaluates to `true`. -/
theorem DCNF.eval_eq_true_iff {d : Nat} (α : Nat → Bool) (φ : DCNF d) :
    φ.eval α = true ↔ ∀ c ∈ φ.clauses, c.eval α = true := by
  simp [DCNF.eval]

/-- Encodes a `DCNF d` as `pairWord (unary φ.numVars) (encodeWordList clauses)`. -/
def encodeDCNF {d : Nat} (φ : DCNF d) : Word :=
  pairWord (unary φ.numVars)
    (encodeWordList (φ.clauses.map (fun c => encodeWordList (c.map encodeLit))))

/-- Decodes a `DCNF d` from a binary word. -/
def decodeDCNF (d : Nat) (w : Word) : DCNF d :=
  let nv := (fstWord w).length
  let cs := (decodeWordList (sndWord w)).map (fun cw => (decodeWordList cw).map decodeLit)
  ⟨nv, cs⟩

/-- `decodeDCNF` is a left inverse to `encodeDCNF`. -/
@[simp] theorem decodeDCNF_encodeDCNF {d : Nat} (φ : DCNF d) :
    decodeDCNF d (encodeDCNF φ) = φ := by
  cases φ with
  | mk nv cs =>
    simp [encodeDCNF, decodeDCNF, List.map_map, Function.comp_def]

/-- Variable count extracted from an encoded `d`-CNF word. -/
def dCNFVarCount (w : Word) : Nat := (fstWord w).length

/-- The binary-word language `d`-CNF-SAT (`dCNFSATLang d`). -/
def dCNFSATLang (d : Nat) : Lang :=
  fun w =>
    let φ := decodeDCNF d w
    φ.Valid ∧ φ.sat

/-- Linear `3`-CNF Tseitin OR-chain enforcing `⋁_{i < L} x(vars i) = true` using `L` fresh
auxiliary variables `z(i) = auxBase + i` (`L ≥ 1`). Every clause has width at most `3`. -/
def tseitinOrClauses (vars : List Nat) (auxBase : Nat) : List Clause :=
  match vars with
  | [] => [[]]
  | v0 :: rest =>
    let baseClause : Clause := [⟨auxBase, true⟩, ⟨v0, false⟩]
    let stepClauses : List Clause :=
      (List.range rest.length).map fun i =>
        [⟨auxBase + i + 1, true⟩, ⟨auxBase + i, false⟩, ⟨rest.getD i 0, false⟩]
    let topClause : Clause := [⟨auxBase + rest.length, false⟩]
    baseClause :: (stepClauses ++ [topClause])

/-- Every clause of `tseitinOrClauses` has width at most `3`. -/
theorem tseitinOrClauses_width_le (vars : List Nat) (auxBase : Nat) :
    ∀ c ∈ tseitinOrClauses vars auxBase, c.length ≤ 3 := by
  cases vars with
  | nil => intro c hc; simp [tseitinOrClauses] at hc; subst hc; simp
  | cons v0 rest =>
    intro c hc
    simp only [tseitinOrClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨i, _, rfl⟩ | rfl <;> simp

/-- Every variable occurring in `tseitinOrClauses vars auxBase` is either in `vars` or in
`[auxBase, auxBase + vars.length)`. -/
theorem tseitinOrClauses_vars_lt (vars : List Nat) (auxBase N : Nat)
    (hvars : ∀ v ∈ vars, v < N) (haux : auxBase + vars.length ≤ N) :
    ∀ c ∈ tseitinOrClauses vars auxBase, ∀ l ∈ c, l.var < N := by
  cases vars with
  | nil => intro c hc l hl; simp [tseitinOrClauses] at hc; subst hc; cases hl
  | cons v0 rest =>
    simp only [List.length_cons] at haux
    intro c hc l hl
    simp only [tseitinOrClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨i, hi, rfl⟩ | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · dsimp only; omega
      · exact hvars v0 (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · dsimp only; omega
      · dsimp only; omega
      · have hmem : rest.getD i 0 ∈ v0 :: rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.mem_cons_of_mem _ (List.getElem_mem hi)
        exact hvars _ hmem
    · simp only [List.mem_singleton] at hl; subst hl; dsimp only; omega

/-- Soundness of `tseitinOrClauses`: any assignment satisfying all chain clauses must set some
`v ∈ vars` to `true`. -/
theorem tseitinOrClauses_sound (vars : List Nat) (auxBase : Nat) (α : Nat → Bool)
    (h : ∀ c ∈ tseitinOrClauses vars auxBase, Clause.eval α c = true) :
    ∃ v ∈ vars, α v = true := by
  cases vars with
  | nil =>
    have h0 := h [] (by simp [tseitinOrClauses])
    simp [Clause.eval] at h0
  | cons v0 rest =>
    have hbase : Clause.eval α [⟨auxBase, true⟩, ⟨v0, false⟩] = true :=
      h _ (by simp [tseitinOrClauses])
    have hstep : ∀ i < rest.length,
        Clause.eval α [⟨auxBase + i + 1, true⟩, ⟨auxBase + i, false⟩, ⟨rest.getD i 0, false⟩] =
          true := fun i hi =>
      h _ (by
        simp only [tseitinOrClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨i, hi, rfl⟩))
    have htop : Clause.eval α [⟨auxBase + rest.length, false⟩] = true :=
      h _ (by simp [tseitinOrClauses])
    have hchain : ∀ k ≤ rest.length, α (auxBase + k) = true →
        α v0 = true ∨ ∃ i < k, α (rest.getD i 0) = true := by
      intro k
      induction k with
      | zero =>
        intro _ h0
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
          ↓reduceIte, Bool.false_eq_true] at hbase
        simp only [Nat.add_zero] at h0
        rw [h0] at hbase; simp at hbase
        exact Or.inl hbase
      | succ k ih =>
        intro hk hsk
        have hs := hstep k (by omega)
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
          ↓reduceIte, Bool.false_eq_true] at hs
        have hsk' : α (auxBase + k + 1) = true := hsk
        rw [hsk'] at hs
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hs
        rcases hs with hk_true | hrest
        · rcases ih (Nat.le_of_succ_le hk) hk_true with hv0 | ⟨i, hi, hri⟩
          · exact Or.inl hv0
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hri⟩
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hrest⟩
    have htop' : α (auxBase + rest.length) = true := by
      simpa [Clause.eval, Lit.eval] using htop
    rcases hchain rest.length (le_refl _) htop' with hv0 | ⟨i, hi, hri⟩
    · exact ⟨v0, by simp, hv0⟩
    · refine ⟨rest.getD i 0, ?_, hri⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.mem_cons_of_mem _ (List.getElem_mem hi)

/-- Completeness of `tseitinOrClauses`: if `α` sets at least one `v ∈ vars` to `true`, and `α`
computes the prefix-OR on `[auxBase, auxBase + vars.length)`, then every chain clause holds. -/
theorem tseitinOrClauses_complete (vars : List Nat) (auxBase : Nat) (α : Nat → Bool)
    (hne : vars ≠ [])
    (hex : ∃ v ∈ vars, α v = true)
    (haux : ∀ k < vars.length, α (auxBase + k) = (vars.take (k + 1)).any α) :
    ∀ c ∈ tseitinOrClauses vars auxBase, Clause.eval α c = true := by
  cases vars with
  | nil => exact False.elim (hne rfl)
  | cons v0 rest =>
    intro c hc
    simp only [tseitinOrClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨i, hi, rfl⟩ | rfl
    · have h0 := haux 0 (by simp)
      simp only [Nat.add_zero, List.take_succ_cons, List.take_zero, List.any_cons, List.any_nil,
        Bool.or_false] at h0
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        ↓reduceIte, Bool.false_eq_true, h0]
      cases α v0 <;> rfl
    · have hi1 := haux i (by simp; omega)
      have hi2 := haux (i + 1) (by simp; omega)
      have htake : (v0 :: rest).take (i + 2) = (v0 :: rest).take (i + 1) ++ [rest.getD i 0] := by
        rw [List.take_add_one]
        simp [List.getD_eq_getElem?_getD, hi]
      have hor : ((v0 :: rest).take (i + 2)).any α =
          (((v0 :: rest).take (i + 1)).any α || α (rest.getD i 0)) := by
        rw [htake, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      rw [hor] at hi2
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        ↓reduceIte, Bool.false_eq_true]
      rw [show auxBase + i + 1 = auxBase + (i + 1) by omega, hi2, hi1]
      cases ((v0 :: rest).take (i + 1)).any α <;> cases α (rest.getD i 0) <;> rfl
    · have hlast := haux rest.length (by simp)
      rw [show rest.length + 1 = (v0 :: rest).length from rfl, List.take_length] at hlast
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        Bool.false_eq_true, ↓reduceIte, hlast]
      exact List.any_eq_true.mpr hex

/-- Total variable count of `dCNFSATPackFormula`: `2 * N_main = 2 * s * (2 * n + 3 * M + (d - 2))`. -/
def satPackVarCount (d s n M : Nat) : Nat :=
  2 * packMainVerts d s n M

/-- Variable list for Group-0 variable `v < n` across all blocks `a < s` and truth values. -/
def satGroup0Vars (s n v : Nat) : List Nat :=
  (List.range s).flatMap (fun a => [hsVarVert n a v false, hsVarVert n a v true])

/-- Variable list for Group-1 clause `c < M` across all blocks `a < s` and literal positions. -/
def satGroup1Vars (s n M c : Nat) : List Nat :=
  (List.range s).flatMap (fun a => (List.range 3).map (fun ℓ => hsClauseVert s n M a c ℓ))

/-- Variable list for selector group `p < d - 2` across all blocks `a < s`. -/
def satSelVars (s n M p : Nat) : List Nat :=
  (List.range s).map (fun a => hsSelVert s n M p a)

/-- Length of `satGroup0Vars s n v` is `2 * s`. -/
@[simp] theorem satGroup0Vars_length (s n v : Nat) : (satGroup0Vars s n v).length = 2 * s := by
  unfold satGroup0Vars
  rw [List.length_flatMap]
  have hrep : (List.range s).map (fun _ => 2) = List.replicate s 2 := by
    apply List.ext_getElem; · simp
    · intro i _ _; simp
  simp only [List.length_cons, List.length_nil]
  rw [hrep, List.sum_replicate, Nat.nsmul_eq_mul, mul_comm]

/-- Length of `satGroup1Vars s n M c` is `3 * s`. -/
@[simp] theorem satGroup1Vars_length (s n M c : Nat) : (satGroup1Vars s n M c).length = 3 * s := by
  unfold satGroup1Vars
  rw [List.length_flatMap]
  have hrep : (List.range s).map (fun _ => 3) = List.replicate s 3 := by
    apply List.ext_getElem; · simp
    · intro i _ _; simp
  simp only [List.length_map, List.length_range]
  rw [hrep, List.sum_replicate, Nat.nsmul_eq_mul, mul_comm]

/-- Length of `satSelVars s n M p` is `s`. -/
@[simp] theorem satSelVars_length (s n M p : Nat) : (satSelVars s n M p).length = s := by
  simp [satSelVars]

/-- Auxiliary-variable base index for Group-0 variable `v < n`. -/
def satAux0Base (d s n M v : Nat) : Nat :=
  packMainVerts d s n M + v * (2 * s)

/-- Auxiliary-variable base index for Group-1 clause `c < M`. -/
def satAux1Base (d s n M c : Nat) : Nat :=
  packMainVerts d s n M + 2 * s * n + c * (3 * s)

/-- Auxiliary-variable base index for selector group `p < d - 2`. -/
def satAuxSelBase (d s n M p : Nat) : Nat :=
  packMainVerts d s n M + 2 * s * n + 3 * s * M + p * s

/-- Exact `d`-CNF conflict clauses generated by a single `3`-CNF `Φ` indexed by `t ∈ lexTuples d s`. -/
def satInstanceConflictClauses (d s n M : Nat) (t : List Nat) (Φ : ThreeCNF) : List Clause :=
  (hsInstanceConflictEdges d s n M t Φ).map (fun edge => edge.map (fun u => ⟨u, true⟩))

/-- Exact `d`-dimensional block-packing `d`-CNF formula (`d ≥ 3`) for `t = s^d` `3`-CNF formulas
`insts t` (`t ∈ lexTuples d s`), on `N' = 2 * s * (2 * n + 3 * M + (d - 2))` variables. -/
def dCNFSATPackFormula (d s n M : Nat) (insts : List Nat → ThreeCNF) : DCNF d :=
  let or0 := (List.range n).flatMap (fun v => tseitinOrClauses (satGroup0Vars s n v) (satAux0Base d s n M v))
  let or1 := (List.range M).flatMap (fun c => tseitinOrClauses (satGroup1Vars s n M c) (satAux1Base d s n M c))
  let orSel := (List.range (d - 2)).flatMap (fun p =>
    tseitinOrClauses (satSelVars s n M p) (satAuxSelBase d s n M p))
  let pairClauses := (hsForbiddenPairs d s n M).map (fun uv => [⟨uv.1, true⟩, ⟨uv.2, true⟩])
  let confClauses := (lexTuples d s).flatMap (fun t => satInstanceConflictClauses d s n M t (insts t))
  ⟨satPackVarCount d s n M, or0 ++ or1 ++ orSel ++ pairClauses ++ confClauses⟩

/-- `dCNFSATPackFormula` is a valid `d`-CNF (`width ≤ d` and all variables `< satPackVarCount`)
whenever `d ≥ 3`. -/
theorem dCNFSATPackFormula_valid {d s n M : Nat} (hd : 3 ≤ d)
    (insts : List Nat → ThreeCNF) :
    (dCNFSATPackFormula d s n M insts).Valid := by
  intro cl hcl
  unfold dCNFSATPackFormula at hcl
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  have hmain_lt : ∀ x, x < packMainVerts d s n M → x < satPackVarCount d s n M := by
    intro x hx; unfold satPackVarCount; omega
  have hN_eq : packMainVerts d s n M = 2 * s * n + 3 * s * M + (d - 2) * s := by
    unfold packMainVerts; ring
  rcases hcl with (((⟨v, hv, htc⟩ | ⟨c, hc, htc⟩) | ⟨p, hp, htc⟩) | ⟨uv, huv, rfl⟩) |
      ⟨t, ht, hcl_conf⟩
  · refine ⟨le_trans (tseitinOrClauses_width_le _ _ cl htc) hd, ?_⟩
    apply tseitinOrClauses_vars_lt _ _ _ ?_ ?_ cl htc
    · intro x hx
      simp only [satGroup0Vars, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨a, ha, rfl | rfl⟩
      · exact hmain_lt _ (hsVarVert_lt ha hv)
      · exact hmain_lt _ (hsVarVert_lt ha hv)
    · rw [satGroup0Vars_length]
      dsimp only [dCNFSATPackFormula, satAux0Base, satPackVarCount]
      have h1 : v * (2 * s) + 2 * s ≤ 2 * s * n := by
        calc
          v * (2 * s) + 2 * s = (v + 1) * (2 * s) := by ring
          _ ≤ n * (2 * s) := Nat.mul_le_mul_right _ hv
          _ = 2 * s * n := by ring
      omega
  · refine ⟨le_trans (tseitinOrClauses_width_le _ _ cl htc) hd, ?_⟩
    apply tseitinOrClauses_vars_lt _ _ _ ?_ ?_ cl htc
    · intro x hx
      simp only [satGroup1Vars, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, ha, ℓ, hℓ, rfl⟩
      exact hmain_lt _ (hsClauseVert_lt ha hc hℓ)
    · rw [satGroup1Vars_length]
      dsimp only [dCNFSATPackFormula, satAux1Base, satPackVarCount]
      have h1 : c * (3 * s) + 3 * s ≤ 3 * s * M := by
        calc
          c * (3 * s) + 3 * s = (c + 1) * (3 * s) := by ring
          _ ≤ M * (3 * s) := Nat.mul_le_mul_right _ hc
          _ = 3 * s * M := by ring
      omega
  · refine ⟨le_trans (tseitinOrClauses_width_le _ _ cl htc) hd, ?_⟩
    apply tseitinOrClauses_vars_lt _ _ _ ?_ ?_ cl htc
    · intro x hx
      simp only [satSelVars, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact hmain_lt _ (hsSelVert_lt hp ha)
    · rw [satSelVars_length]
      dsimp only [dCNFSATPackFormula, satAuxSelBase, satPackVarCount]
      have h1 : p * s + s ≤ (d - 2) * s := by
        calc
          p * s + s = (p + 1) * s := by ring
          _ ≤ (d - 2) * s := Nat.mul_le_mul_right _ hp
      omega
  · refine ⟨by simp; omega, fun l hl => ?_⟩
    have huv_lt := hsForbiddenPairs_lt huv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hmain_lt _ huv_lt.1
    · exact hmain_lt _ huv_lt.2
  · unfold satInstanceConflictClauses at hcl_conf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcl_conf
    unfold hsInstanceConflictEdges at he
    simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and] at he
    rcases he with ⟨cIdx, hcIdx, ℓ, v, hv, val, _, hif⟩
    by_cases hconf : (((insts t).getD cIdx tautThreeClause).litAt ℓ).conflicts v val = true
    · simp only [hconf, ↓reduceIte, List.mem_singleton] at hif; subst hif
      have ⟨htlen, htmem⟩ := (mem_lexTuples_iff d s t).mp ht
      have ha0 : t.getD 0 0 < s := by
        have h0 : 0 < t.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact htmem _ (List.getElem_mem h0)
      have ha1 : t.getD 1 0 < s := by
        have h1 : 1 < t.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact htmem _ (List.getElem_mem h1)
      refine ⟨by simp; omega, fun l hl => ?_⟩
      simp only [List.mem_map, List.mem_cons, List.mem_range] at hl
      rcases hl with ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
      · exact hmain_lt _ (hsVarVert_lt ha0 hv)
      · exact hmain_lt _ (hsClauseVert_lt ha1 hcIdx ℓ.isLt)
      · have hp2 : p + 2 < t.length := by omega
        have hap : t.getD (p + 2) 0 < s := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
          exact htmem _ (List.getElem_mem hp2)
        exact hmain_lt _ (hsSelVert_lt hp hap)
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hconf h))] at hif
      cases hif

/-- Flagship Combinatorial Packing Theorem B (`∀ d ≥ 3`):
`dCNFSATPackFormula d s n M insts` is satisfiable iff at least one of the `s^d` `3`-CNF formulas
`insts t` (`t ∈ lexTuples d s`, each with `M` clauses over variables `< n`) is satisfiable. -/
theorem dvm14_dCNFSAT_packing_iff {d s n M : Nat} (hd : 3 ≤ d) (hs : 1 ≤ s) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (insts : List Nat → ThreeCNF)
    (hLen : ∀ t ∈ lexTuples d s, (insts t).length = M)
    (hVars : ∀ t ∈ lexTuples d s, ∀ c ∈ insts t, ∀ ℓ : Fin 3, (c.litAt ℓ).var < n) :
    (dCNFSATPackFormula d s n M insts).sat ↔ ∃ t ∈ lexTuples d s, (insts t).sat := by
  constructor
  · -- Soundness (`→`).
    rintro ⟨β, hβ⟩
    rw [DCNF.eval_eq_true_iff] at hβ
    have hforb : ∀ uv ∈ hsForbiddenPairs d s n M, β uv.1 = false ∨ β uv.2 = false := by
      intro uv huv
      have hcl : Clause.eval β [⟨uv.1, true⟩, ⟨uv.2, true⟩] = true := by
        apply hβ
        unfold dCNFSATPackFormula
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨uv, huv, rfl⟩)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hcl
      exact hcl
    have h0_ex : ∀ v < n, ∃ a < s, ∃ b : Bool, β (hsVarVert n a v b) = true := by
      intro v hv
      have hts := tseitinOrClauses_sound (satGroup0Vars s n v) (satAux0Base d s n M v) β (fun c hc => by
        apply hβ; unfold dCNFSATPackFormula
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨v, hv, hc⟩))))
      obtain ⟨x, hx, hβx⟩ := hts
      simp only [satGroup0Vars, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨a, ha, rfl | rfl⟩
      · exact ⟨a, ha, false, hβx⟩
      · exact ⟨a, ha, true, hβx⟩
    have h1_ex : ∀ c < M, ∃ a < s, ∃ ℓ : Fin 3, β (hsClauseVert s n M a c ℓ.val) = true := by
      intro c hc
      have hts := tseitinOrClauses_sound (satGroup1Vars s n M c) (satAux1Base d s n M c) β
        (fun cl hcl => by
          apply hβ; unfold dCNFSATPackFormula
          simp only [List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, hcl⟩))))
      obtain ⟨x, hx, hβx⟩ := hts
      simp only [satGroup1Vars, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, ha, ℓ, hℓ, rfl⟩
      exact ⟨a, ha, ⟨ℓ, hℓ⟩, hβx⟩
    have hsel_ex : ∀ p : Fin (d - 2), ∃ a < s, β (hsSelVert s n M p.val a) = true := by
      intro p
      have hts := tseitinOrClauses_sound (satSelVars s n M p.val) (satAuxSelBase d s n M p.val) β
        (fun cl hcl => by
          apply hβ; unfold dCNFSATPackFormula
          simp only [List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inl (Or.inr ⟨p.val, p.isLt, hcl⟩)))
      obtain ⟨x, hx, hβx⟩ := hts
      simp only [satSelVars, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact ⟨a, ha, hβx⟩
    obtain ⟨a0, ha0, b0, hb0⟩ := h0_ex 0 hn
    obtain ⟨a1, ha1, ℓ0, hℓ0⟩ := h1_ex 0 hM
    classical
    let t : List Nat := a0 :: a1 :: (List.finRange (d - 2)).map (fun p => Classical.choose (hsel_ex p))
    have ht_mem : t ∈ lexTuples d s := by
      rw [mem_lexTuples_iff]
      refine ⟨by simp [t]; omega, fun x hx => ?_⟩
      simp only [t, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with rfl | rfl | ⟨p, rfl⟩
      · exact ha0
      · exact ha1
      · exact (Classical.choose_spec (hsel_ex p)).1
    have h0_block : ∀ v < n, ∃ b : Bool, β (hsVarVert n a0 v b) = true := by
      intro v hv
      obtain ⟨a', ha', b', hb'⟩ := h0_ex v hv
      have ha_eq : a' = a0 := by
        by_contra hne
        have hmem : (hsVarVert n a0 0 b0, hsVarVert n a' v b') ∈ hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inl ⟨a0, ha0, a', ha', Ne.symm hne, 0, hn, b0, v, hv, b', rfl⟩)
        rcases hforb _ hmem with h1 | h2
        · rw [hb0] at h1; cases h1
        · rw [hb'] at h2; cases h2
      subst ha_eq; exact ⟨b', hb'⟩
    have h1_block : ∀ c < M, ∃ ℓ : Fin 3, β (hsClauseVert s n M a1 c ℓ.val) = true := by
      intro c hc
      obtain ⟨a', ha', ℓ', hℓ'⟩ := h1_ex c hc
      have ha_eq : a' = a1 := by
        by_contra hne
        have hmem : (hsClauseVert s n M a1 0 ℓ0.val, hsClauseVert s n M a' c ℓ'.val) ∈
            hsForbiddenPairs d s n M :=
          (mem_hsForbiddenPairs_iff d s n M _).mpr
            (Or.inr (Or.inr (Or.inl ⟨a1, ha1, a', ha', Ne.symm hne, 0, hM, ℓ0.val, ℓ0.isLt,
              c, hc, ℓ'.val, ℓ'.isLt, rfl⟩)))
        rcases hforb _ hmem with h1 | h2
        · rw [hℓ0] at h1; cases h1
        · rw [hℓ'] at h2; cases h2
      subst ha_eq; exact ⟨ℓ', hℓ'⟩
    let α : Nat → Bool := fun v => if hv : v < n then Classical.choose (h0_block v hv) else false
    refine ⟨t, ht_mem, α, ?_⟩
    rw [ThreeCNF.eval_eq_true_iff]
    intro cl hcl
    obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hcl
    have hcM : cIdx < M := by rw [← hLen t ht_mem]; exact hcIdx
    obtain ⟨ℓ, hℓ_true⟩ := h1_block cIdx hcM
    rw [ThreeClause.eval_eq_true_iff]
    refine ⟨ℓ, ?_⟩
    by_contra hfalse
    have hlit_false : (((insts t)[cIdx]'hcIdx).litAt ℓ).eval α = false := by
      cases h : (((insts t)[cIdx]'hcIdx).litAt ℓ).eval α
      · rfl
      · exact False.elim (hfalse h)
    set lit := ((insts t)[cIdx]'hcIdx).litAt ℓ
    have hv_lt : lit.var < n := hVars t ht_mem _ (List.getElem_mem hcIdx) ℓ
    have hconf : lit.conflicts lit.var (α lit.var) = true :=
      (Lit.eval_eq_false_iff_conflicts α lit).mp hlit_false
    have hget_cl : (insts t).getD cIdx tautThreeClause = (insts t)[cIdx]'hcIdx := by
      simp [List.getD_eq_getElem?_getD, hcIdx]
    have ht0 : t.getD 0 0 = a0 := rfl
    have ht1 : t.getD 1 0 = a1 := rfl
    have hcl_mem :
        ((hsVarVert n a0 lit.var (α lit.var) ::
          hsClauseVert s n M a1 cIdx ℓ.val ::
          (List.range (d - 2)).map (fun p => hsSelVert s n M p (t.getD (p + 2) 0))).map
          (fun u => ⟨u, true⟩)) ∈ (dCNFSATPackFormula d s n M insts).clauses := by
      unfold dCNFSATPackFormula
      simp only [List.mem_append, List.mem_flatMap]
      right
      refine ⟨t, ht_mem, ?_⟩
      unfold satInstanceConflictClauses
      rw [List.mem_map]
      refine ⟨_, ?_, rfl⟩
      unfold hsInstanceConflictEdges
      simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and]
      refine ⟨cIdx, hcM, ℓ, lit.var, hv_lt, α lit.var, by cases α lit.var <;> simp, ?_⟩
      have hconf' : (((insts t).getD cIdx tautThreeClause).litAt ℓ).conflicts lit.var (α lit.var) =
          true := by rw [hget_cl]; exact hconf
      simp only [hconf', ↓reduceIte, List.mem_singleton, ht0, ht1]
    obtain ⟨l, hl_mem, hl_true⟩ := (Clause.eval_eq_true_iff β _).mp (hβ _ hcl_mem)
    simp only [List.mem_map, List.mem_cons, List.mem_range] at hl_mem
    rcases hl_mem with ⟨x, hx, rfl⟩
    simp only [Lit.eval, ↓reduceIte, Bool.not_eq_true'] at hl_true
    rcases hx with rfl | rfl | ⟨p, hp, rfl⟩
    · have hβv : β (hsVarVert n a0 lit.var (α lit.var)) = true := by
        simp only [α, hv_lt, ↓reduceDIte]
        exact Classical.choose_spec (h0_block lit.var hv_lt)
      rw [hβv] at hl_true; cases hl_true
    · rw [hℓ_true] at hl_true; cases hl_true
    · have hget_t : t.getD (p + 2) 0 = Classical.choose (hsel_ex ⟨p, hp⟩) := by
        simp [t, List.getD_eq_getElem?_getD, hp]
      rw [hget_t] at hl_true
      rw [(Classical.choose_spec (hsel_ex ⟨p, hp⟩)).2] at hl_true; cases hl_true
  · -- Completeness (`←`).
    rintro ⟨t, ht_mem, α, hα⟩
    have ⟨ht_len, ht_lt⟩ := (mem_lexTuples_iff d s t).mp ht_mem
    have ha0 : t.getD 0 0 < s := by
      have h0 : 0 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
      exact ht_lt _ (List.getElem_mem h0)
    have ha1 : t.getD 1 0 < s := by
      have h1 : 1 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      exact ht_lt _ (List.getElem_mem h1)
    have hap : ∀ p < d - 2, t.getD (p + 2) 0 < s := by
      intro p hp
      have hp2 : p + 2 < t.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
      exact ht_lt _ (List.getElem_mem hp2)
    set a0 := t.getD 0 0
    set a1 := t.getD 1 0
    have hcl_wit : ∀ c < M, ∃ ℓ : Fin 3,
        (((insts t).getD c tautThreeClause).litAt ℓ).eval α = true := by
      intro c hc
      have hc' : c < (insts t).length := by rw [hLen t ht_mem]; exact hc
      have hev := (ThreeCNF.eval_eq_true_iff α (insts t)).mp hα _ (List.getElem_mem hc')
      have hget : (insts t).getD c tautThreeClause = (insts t)[c]'hc' := by
        simp [List.getD_eq_getElem?_getD, hc']
      rw [hget]
      exact (ThreeClause.eval_eq_true_iff α _).mp hev
    classical
    let ℓFn : Nat → Nat := fun c => if hc : c < M then (Classical.choose (hcl_wit c hc)).val else 0
    let mainVal : Nat → Bool := fun x =>
      if x < 2 * s * n then
        let a := (x / 2) / n
        let v := (x / 2) % n
        let b := decide (x % 2 = 1)
        decide (a = a0 ∧ b = α v)
      else if x < 2 * s * n + 3 * s * M then
        let y := x - 2 * s * n
        let a := (y / 3) / M
        let c := (y / 3) % M
        let ℓ := y % 3
        decide (a = a1 ∧ ℓ = ℓFn c)
      else if x < packMainVerts d s n M then
        let y := x - (2 * s * n + 3 * s * M)
        let p := y / s
        let a := y % s
        decide (a = t.getD (p + 2) 0)
      else false
    let β : Nat → Bool := fun x =>
      if x < packMainVerts d s n M then mainVal x
      else
        let r := x - packMainVerts d s n M
        if r < 2 * s * n then
          ((satGroup0Vars s n (r / (2 * s))).take (r % (2 * s) + 1)).any mainVal
        else if r < 2 * s * n + 3 * s * M then
          let r1 := r - 2 * s * n
          ((satGroup1Vars s n M (r1 / (3 * s))).take (r1 % (3 * s) + 1)).any mainVal
        else
          let r2 := r - (2 * s * n + 3 * s * M)
          ((satSelVars s n M (r2 / s)).take (r2 % s + 1)).any mainVal
    have hβ_var : ∀ a v b, a < s → v < n →
        β (hsVarVert n a v b) = decide (a = a0 ∧ b = α v) := by
      intro a v b ha hv
      have hltM := hsVarVert_lt (d := d) (M := M) ha hv (b := b)
      have hlt2 := hsVarVert_lt_2sn ha hv (b := b)
      simp only [β, hltM, ↓reduceIte, mainVal, hlt2]
      have hdiv2 : hsVarVert n a v b / 2 = a * n + v := by
        unfold hsVarVert; cases b <;> simp; omega
      have hmod2 : decide (hsVarVert n a v b % 2 = 1) = b := by
        unfold hsVarVert; cases b <;> simp
      have hdivn : (a * n + v) / n = a := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
      have hmodn : (a * n + v) % n = v := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      rw [hdiv2, hmod2, hdivn, hmodn]
    have hβ_cl : ∀ a c ℓ, a < s → c < M → ℓ < 3 →
        β (hsClauseVert s n M a c ℓ) = decide (a = a1 ∧ ℓ = ℓFn c) := by
      intro a c ℓ ha hc hℓ
      have hltM := hsClauseVert_lt (d := d) (n := n) ha hc hℓ
      have hrg := hsClauseVert_range (n := n) ha hc hℓ
      have hnot2 : ¬ hsClauseVert s n M a c ℓ < 2 * s * n := by omega
      simp only [β, hltM, ↓reduceIte, mainVal, hnot2, hrg.2]
      have hsub : hsClauseVert s n M a c ℓ - 2 * s * n = (a * M + c) * 3 + ℓ := by
        unfold hsClauseVert; omega
      have hdiv3 : ((a * M + c) * 3 + ℓ) / 3 = a * M + c := by omega
      have hmod3 : ((a * M + c) * 3 + ℓ) % 3 = ℓ := by omega
      have hdivM : (a * M + c) / M = a := by
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hmodM : (a * M + c) % M = c := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      rw [hsub, hdiv3, hmod3, hdivM, hmodM]
    have hβ_sel : ∀ p a, p < d - 2 → a < s →
        β (hsSelVert s n M p a) = decide (a = t.getD (p + 2) 0) := by
      intro p a hp ha
      have hltM := hsSelVert_lt (d := d) (n := n) (M := M) hp ha
      have hrg := hsSelVert_range (n := n) (M := M) (p := p) ha
      have hnot0 : ¬ hsSelVert s n M p a < 2 * s * n := by omega
      have hnot1 : ¬ hsSelVert s n M p a < 2 * s * n + 3 * s * M := by omega
      simp only [β, hltM, ↓reduceIte, mainVal, hnot0, hnot1]
      have hsub : hsSelVert s n M p a - (2 * s * n + 3 * s * M) = p * s + a := by
        unfold hsSelVert; omega
      have hdiv : (p * s + a) / s = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt ha, Nat.add_zero]
      have hmod : (p * s + a) % s = a := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      rw [hsub, hdiv, hmod]
    refine ⟨β, ?_⟩
    rw [DCNF.eval_eq_true_iff]
    intro cl hcl
    unfold dCNFSATPackFormula at hcl
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
    rcases hcl with (((⟨v, hv, htc⟩ | ⟨c, hc, htc⟩) | ⟨p, hp, htc⟩) | ⟨uv, huv, rfl⟩) |
        ⟨t', ht', hcl_conf⟩
    · apply tseitinOrClauses_complete (satGroup0Vars s n v) (satAux0Base d s n M v) β
      · intro hnil; have := congrArg List.length hnil; simp at this; omega
      · refine ⟨hsVarVert n a0 v (α v), ?_, by rw [hβ_var a0 v (α v) ha0 hv]; simp⟩
        simp only [satGroup0Vars, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨a0, ha0, by cases α v <;> simp⟩
      · intro k hk
        rw [satGroup0Vars_length] at hk
        have hge : ¬ satAux0Base d s n M v + k < packMainVerts d s n M := by
          unfold satAux0Base; omega
        have hsub : satAux0Base d s n M v + k - packMainVerts d s n M = v * (2 * s) + k := by
          unfold satAux0Base; omega
        have hlt2sn : v * (2 * s) + k < 2 * s * n := by
          calc
            v * (2 * s) + k < v * (2 * s) + 2 * s := by omega
            _ = (v + 1) * (2 * s) := by ring
            _ ≤ n * (2 * s) := Nat.mul_le_mul_right _ hv
            _ = 2 * s * n := by ring
        have h2s : 0 < 2 * s := by omega
        have hdiv : (v * (2 * s) + k) / (2 * s) = v := by
          rw [Nat.mul_comm, Nat.mul_add_div h2s, Nat.div_eq_of_lt hk, Nat.add_zero]
        have hmod : (v * (2 * s) + k) % (2 * s) = k := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        simp only [β, hge, ↓reduceIte, hsub, hlt2sn, hdiv, hmod]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        refine exists_congr fun x => and_congr_right fun hx => ?_
        have hmem := List.mem_of_mem_take hx
        simp only [satGroup0Vars, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨a, ha, rfl | rfl⟩
        · simp [hsVarVert_lt (d := d) (M := M) ha hv]
        · simp [hsVarVert_lt (d := d) (M := M) ha hv]
      · exact htc
    · apply tseitinOrClauses_complete (satGroup1Vars s n M c) (satAux1Base d s n M c) β
      · intro hnil; have := congrArg List.length hnil; simp at this; omega
      · refine ⟨hsClauseVert s n M a1 c (ℓFn c), ?_, ?_⟩
        · have hℓlt : ℓFn c < 3 := by
            simp only [ℓFn, hc, ↓reduceDIte]; exact (Classical.choose (hcl_wit c hc)).isLt
          simp only [satGroup1Vars, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨a1, ha1, ℓFn c, hℓlt, rfl⟩
        · have hℓlt : ℓFn c < 3 := by
            simp only [ℓFn, hc, ↓reduceDIte]; exact (Classical.choose (hcl_wit c hc)).isLt
          rw [hβ_cl a1 c (ℓFn c) ha1 hc hℓlt]; simp
      · intro k hk
        rw [satGroup1Vars_length] at hk
        have hge : ¬ satAux1Base d s n M c + k < packMainVerts d s n M := by
          unfold satAux1Base; omega
        have hsub : satAux1Base d s n M c + k - packMainVerts d s n M =
            2 * s * n + c * (3 * s) + k := by unfold satAux1Base; omega
        have hnot0 : ¬ 2 * s * n + c * (3 * s) + k < 2 * s * n := by omega
        have hlt1 : 2 * s * n + c * (3 * s) + k < 2 * s * n + 3 * s * M := by
          have : c * (3 * s) + k < 3 * s * M := by
            calc
              c * (3 * s) + k < c * (3 * s) + 3 * s := by omega
              _ = (c + 1) * (3 * s) := by ring
              _ ≤ M * (3 * s) := Nat.mul_le_mul_right _ hc
              _ = 3 * s * M := by ring
          omega
        have h3s : 0 < 3 * s := by omega
        have hsub1 : 2 * s * n + c * (3 * s) + k - 2 * s * n = c * (3 * s) + k := by omega
        have hdiv : (c * (3 * s) + k) / (3 * s) = c := by
          rw [Nat.mul_comm, Nat.mul_add_div h3s, Nat.div_eq_of_lt hk, Nat.add_zero]
        have hmod : (c * (3 * s) + k) % (3 * s) = k := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        simp only [β, hge, ↓reduceIte, hsub, hnot0, hlt1, hsub1, hdiv, hmod]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        refine exists_congr fun x => and_congr_right fun hx => ?_
        have hmem := List.mem_of_mem_take hx
        simp only [satGroup1Vars, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨a, ha, ℓ, hℓ, rfl⟩
        simp [hsClauseVert_lt (d := d) (n := n) ha hc hℓ]
      · exact htc
    · apply tseitinOrClauses_complete (satSelVars s n M p) (satAuxSelBase d s n M p) β
      · intro hnil; have := congrArg List.length hnil; simp at this; omega
      · refine ⟨hsSelVert s n M p (t.getD (p + 2) 0), ?_,
          by rw [hβ_sel p (t.getD (p + 2) 0) hp (hap p hp)]; simp⟩
        simp only [satSelVars, List.mem_map, List.mem_range]
        exact ⟨t.getD (p + 2) 0, hap p hp, rfl⟩
      · intro k hk
        rw [satSelVars_length] at hk
        have hge : ¬ satAuxSelBase d s n M p + k < packMainVerts d s n M := by
          unfold satAuxSelBase; omega
        have hsub : satAuxSelBase d s n M p + k - packMainVerts d s n M =
            2 * s * n + 3 * s * M + p * s + k := by unfold satAuxSelBase; omega
        have hnot0 : ¬ 2 * s * n + 3 * s * M + p * s + k < 2 * s * n := by omega
        have hnot1 : ¬ 2 * s * n + 3 * s * M + p * s + k < 2 * s * n + 3 * s * M := by omega
        have hsub2 : 2 * s * n + 3 * s * M + p * s + k - (2 * s * n + 3 * s * M) = p * s + k := by
          omega
        have hdiv : (p * s + k) / s = p := by
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
        have hmod : (p * s + k) % s = k := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        simp only [β, hge, ↓reduceIte, hsub, hnot0, hnot1, hsub2, hdiv, hmod]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        refine exists_congr fun x => and_congr_right fun hx => ?_
        have hmem := List.mem_of_mem_take hx
        simp only [satSelVars, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨a, ha, rfl⟩
        simp [hsSelVert_lt (d := d) (n := n) (M := M) hp ha]
      · exact htc
    · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true']
      rw [mem_hsForbiddenPairs_iff] at huv
      rcases huv with ⟨b₁, hb₁, b₂, hb₂, hne, v₁, hv₁, c₁, v₂, hv₂, c₂, rfl⟩ |
          ⟨a, ha, v, hv, rfl⟩ |
          ⟨b₁, hb₁, b₂, hb₂, hne, c₁, hc₁, ℓ₁, hℓ₁, c₂, hc₂, ℓ₂, hℓ₂, rfl⟩ |
          ⟨a, ha, c, hc, ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, rfl⟩ |
          ⟨p, hp, b₁, hb₁, b₂, hb₂, hne, rfl⟩
      · rw [hβ_var b₁ v₁ c₁ hb₁ hv₁, hβ_var b₂ v₂ c₂ hb₂ hv₂]
        by_cases h1 : b₁ = a0
        · right; have h2 : b₂ ≠ a0 := fun h' => hne (h1.trans h'.symm); simp [h2]
        · left; simp [h1]
      · rw [hβ_var a v false ha hv, hβ_var a v true ha hv]
        cases α v <;> simp
      · rw [hβ_cl b₁ c₁ ℓ₁ hb₁ hc₁ hℓ₁, hβ_cl b₂ c₂ ℓ₂ hb₂ hc₂ hℓ₂]
        by_cases h1 : b₁ = a1
        · right; have h2 : b₂ ≠ a1 := fun h' => hne (h1.trans h'.symm); simp [h2]
        · left; simp [h1]
      · rw [hβ_cl a c ℓ₁ ha hc hℓ₁, hβ_cl a c ℓ₂ ha hc hℓ₂]
        by_cases h1 : ℓ₁ = ℓFn c
        · right; have h2 : ℓ₂ ≠ ℓFn c := fun h' => hne (h1.trans h'.symm); simp [h2]
        · left; simp [h1]
      · rw [hβ_sel p b₁ hp hb₁, hβ_sel p b₂ hp hb₂]
        by_cases h1 : b₁ = t.getD (p + 2) 0
        · right; have h2 : b₂ ≠ t.getD (p + 2) 0 := fun h' => hne (h1.trans h'.symm)
          simp only [decide_eq_false_iff_not]; exact h2
        · left; simp only [decide_eq_false_iff_not]; exact h1
    · unfold satInstanceConflictClauses at hcl_conf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcl_conf
      unfold hsInstanceConflictEdges at he
      simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and] at he
      rcases he with ⟨cIdx, hcIdx, ℓ, v, hv, val, _, hif⟩
      by_cases hconf : (((insts t').getD cIdx tautThreeClause).litAt ℓ).conflicts v val = true
      · simp only [hconf, ↓reduceIte, List.mem_singleton] at hif; subst hif
        have ⟨ht'_len, ht'_lt⟩ := (mem_lexTuples_iff d s t').mp ht'
        have hb0 : t'.getD 0 0 < s := by
          have h0 : 0 < t'.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
          exact ht'_lt _ (List.getElem_mem h0)
        have hb1 : t'.getD 1 0 < s := by
          have h1 : 1 < t'.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
          exact ht'_lt _ (List.getElem_mem h1)
        have hbp : ∀ p < d - 2, t'.getD (p + 2) 0 < s := by
          intro p hp
          have hp2 : p + 2 < t'.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
          exact ht'_lt _ (List.getElem_mem hp2)
        rw [Clause.eval_eq_true_iff]
        by_contra hno
        push Not at hno
        have hAllTrue : ∀ x ∈ (hsVarVert n (t'.getD 0 0) v val ::
            hsClauseVert s n M (t'.getD 1 0) cIdx ℓ.val ::
            (List.range (d - 2)).map (fun p => hsSelVert s n M p (t'.getD (p + 2) 0))),
            β x = true := by
          intro x hx
          have hne := hno ⟨x, true⟩ (List.mem_map.mpr ⟨x, hx, rfl⟩)
          simp only [Lit.eval, ↓reduceIte] at hne
          cases hβx : β x
          · rw [hβx] at hne; exact False.elim (hne rfl)
          · rfl
        have h0_true : β (hsVarVert n (t'.getD 0 0) v val) = true := hAllTrue _ (by simp)
        rw [hβ_var (t'.getD 0 0) v val hb0 hv, decide_eq_true_eq] at h0_true
        have h1_true : β (hsClauseVert s n M (t'.getD 1 0) cIdx ℓ.val) = true := hAllTrue _ (by simp)
        rw [hβ_cl (t'.getD 1 0) cIdx ℓ.val hb1 hcIdx ℓ.isLt, decide_eq_true_eq] at h1_true
        have hp_eq : ∀ p < d - 2, t'.getD (p + 2) 0 = t.getD (p + 2) 0 := by
          intro p hp
          have hs_true : β (hsSelVert s n M p (t'.getD (p + 2) 0)) = true :=
            hAllTrue _ (by simp; right; right; exact ⟨p, hp, rfl⟩)
          rw [hβ_sel p (t'.getD (p + 2) 0) hp (hbp p hp), decide_eq_true_eq] at hs_true
          exact hs_true
        have ht_eq : t' = t := by
          apply List.ext_getElem (by omega)
          intro i hi₁ hi₂
          have hget' : t'.getD i 0 = t'[i]'hi₁ := by simp [List.getD_eq_getElem?_getD, hi₁]
          have hget : t.getD i 0 = t[i]'hi₂ := by simp [List.getD_eq_getElem?_getD, hi₂]
          rw [← hget', ← hget]
          by_cases hi0 : i = 0
          · subst hi0; exact h0_eq_true_0 h0_true.1
          · by_cases hi1 : i = 1
            · subst hi1; exact h1_true.1
            · have hp : i - 2 < d - 2 := by omega
              have h2 : i = (i - 2) + 2 := by omega
              rw [h2]; exact hp_eq (i - 2) hp
        subst t'
        have hℓ_eq : ℓ = Classical.choose (hcl_wit cIdx hcIdx) := by
          apply Fin.ext; simpa [ℓFn, hcIdx] using h1_true.2
        rw [hℓ_eq, h0_true.2] at hconf
        have hcontra : ∀ (lit : Lit), lit.eval α = true → lit.conflicts v (α v) = true → False := by
          intro lit hev hcf
          have ⟨hv, hf⟩ := (Lit.conflicts_eq_true_iff lit v (α v)).mp hcf
          unfold Lit.eval at hev
          rw [hv, hf] at hev
          cases hev
        exact hcontra _ (Classical.choose_spec (hcl_wit cIdx hcIdx)) hconf
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hconf h))] at hif
        cases hif
  where
    h0_eq_true_0 {x y : Nat} (h : x = y) : x = y := h

/-! ## Section 4: Concrete `WordProg` Block-Packing Compilers -/

/-- `WordProg` emitting `[unary 0, ..., unary (s - 1)]^k` (the encoded `lexTuples k s`) from input
`unary s`. -/
def lexTuplesProg : Nat → WordProg
  | 0 => .const (encodeWordList [[]])
  | k + 1 =>
    let recP := lexTuplesProg k
    let innerBody : WordProg := .consList (.comp .snd .fst) .snd
    let outerBody : WordProg :=
      .comp (.mapList innerBody) (.pair .id (.comp recP .fst))
    .comp (.flatMapList outerBody) (.pair .id (.rangeList .id))

/-- Exact evaluation of `lexTuplesProg k` on `unary s`. -/
theorem eval_lexTuplesProg (k s : Nat) :
    decodeWordList ((lexTuplesProg k).eval (unary s)) =
      (lexTuples k s).map (fun t => encodeWordList (t.map unary)) := by
  induction k with
  | zero =>
    unfold lexTuplesProg lexTuples
    simp only [WordProg.eval, List.map_cons, List.map_nil]
    exact decodeWordList_encodeWordList [[]]
  | succ k ih =>
    simp only [lexTuplesProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList, lexTuples]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext a
    simp only [decodeWordList_encodeWordList, ih, List.map_map, Function.comp_def]
    congr 1

/-- `WordProg` computing `unary (hsVarVert n a v b)`. -/
def hsVarVertProg (nP aP vP bP : WordProg) : WordProg :=
  .addLen (.mulLen (.addLen (.mulLen aP nP) vP) (.const (unary 2)))
    (.ite bP (.const [true]) (.const []))

/-- `WordProg` computing `unary (hsClauseVert s n M a c ℓ)`. -/
def hsClauseVertProg (sP nP MP aP cP ℓP : WordProg) : WordProg :=
  .addLen (.addLen (.mulLen (.mulLen (.const (unary 2)) sP) nP)
    (.mulLen (.addLen (.mulLen aP MP) cP) (.const (unary 3)))) ℓP

/-- `WordProg` computing `unary (hsSelVert s n M p a)`. -/
def hsSelVertProg (sP nP MP pP aP : WordProg) : WordProg :=
  .addLen (.addLen (.addLen (.mulLen (.mulLen (.const (unary 2)) sP) nP)
    (.mulLen (.mulLen (.const (unary 3)) sP) MP)) (.mulLen pP sP)) aP

/-- `WordProg` computing `unary (packMainVerts d s n M)`. -/
def packMainVertsProg (d : Nat) (sP nP MP : WordProg) : WordProg :=
  .mulLen sP (.addLen (.addLen (.mulLen (.const (unary 2)) nP)
    (.mulLen (.const (unary 3)) MP)) (.const (unary (d - 2))))

/-- `WordProg` computing `encodeWordList (hsForbiddenPairs d s n M)` from
`pairWord (unary s) (pairWord (unary n) (unary M))`. -/
def hsForbiddenPairsProg (d : Nat) : WordProg :=
  let sP : WordProg := .fst
  let nP : WordProg := .comp .fst .snd
  let MP : WordProg := .comp .snd .snd
  let boolList : WordProg := .const (encodeWordList [[false], [true]])
  let g0Cross : WordProg :=
    let b2Body : WordProg :=
      let c := WordProg.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
      let a1 := WordProg.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
      let a2 := WordProg.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))
      let v1 := WordProg.comp .snd (.comp .fst (.comp .fst .fst))
      let b1 := WordProg.comp .snd (.comp .fst .fst)
      let v2 := WordProg.comp .snd .fst
      let b2 := WordProg.snd
      .pair (hsVarVertProg (.comp nP c) a1 v1 b1) (hsVarVertProg (.comp nP c) a2 v2 b2)
    let v2Body : WordProg := .comp (.mapList b2Body) (.pair .id boolList)
    let b1Body : WordProg := .comp (.flatMapList v2Body)
      (.pair .id (.rangeList (.comp nP (.comp .fst (.comp .fst (.comp .fst .fst))))))
    let v1Body : WordProg := .comp (.flatMapList b1Body) (.pair .id boolList)
    let a2Body : WordProg :=
      .ite (.eqW (.comp .snd .fst) .snd) (.const [])
        (.comp (.flatMapList v1Body) (.pair .id (.rangeList (.comp nP (.comp .fst .fst)))))
    let a1Body : WordProg := .comp (.flatMapList a2Body) (.pair .id (.rangeList (.comp sP .fst)))
    .comp (.flatMapList a1Body) (.pair .id (.rangeList sP))
  let g0Var : WordProg :=
    let vBody : WordProg :=
      let c := WordProg.comp .fst .fst
      let a := WordProg.comp .snd .fst
      let v := WordProg.snd
      .pair (hsVarVertProg (.comp nP c) a v (.const [false]))
            (hsVarVertProg (.comp nP c) a v (.const [true]))
    let aBody : WordProg := .comp (.mapList vBody) (.pair .id (.rangeList (.comp nP .fst)))
    .comp (.flatMapList aBody) (.pair .id (.rangeList sP))
  let g1Cross : WordProg :=
    let l2Body : WordProg :=
      let c := WordProg.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
      let a1 := WordProg.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
      let a2 := WordProg.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))
      let c1 := WordProg.comp .snd (.comp .fst (.comp .fst .fst))
      let l1 := WordProg.comp .snd (.comp .fst .fst)
      let c2 := WordProg.comp .snd .fst
      let l2 := WordProg.snd
      .pair (hsClauseVertProg (.comp sP c) (.comp nP c) (.comp MP c) a1 c1 l1)
            (hsClauseVertProg (.comp sP c) (.comp nP c) (.comp MP c) a2 c2 l2)
    let c2Body : WordProg := .comp (.mapList l2Body) (.pair .id (.rangeList (.const (unary 3))))
    let l1Body : WordProg := .comp (.flatMapList c2Body)
      (.pair .id (.rangeList (.comp MP (.comp .fst (.comp .fst (.comp .fst .fst))))))
    let c1Body : WordProg := .comp (.flatMapList l1Body) (.pair .id (.rangeList (.const (unary 3))))
    let a2Body : WordProg :=
      .ite (.eqW (.comp .snd .fst) .snd) (.const [])
        (.comp (.flatMapList c1Body) (.pair .id (.rangeList (.comp MP (.comp .fst .fst)))))
    let a1Body : WordProg := .comp (.flatMapList a2Body) (.pair .id (.rangeList (.comp sP .fst)))
    .comp (.flatMapList a1Body) (.pair .id (.rangeList sP))
  let g1Clause : WordProg :=
    let l2Body : WordProg :=
      let c := WordProg.comp .fst (.comp .fst (.comp .fst .fst))
      let a := WordProg.comp .snd (.comp .fst (.comp .fst .fst))
      let cl := WordProg.comp .snd (.comp .fst .fst)
      let l1 := WordProg.comp .snd .fst
      let l2 := WordProg.snd
      .ite (.eqW l1 l2) (.const [])
        (.consList (.pair (hsClauseVertProg (.comp sP c) (.comp nP c) (.comp MP c) a cl l1)
                          (hsClauseVertProg (.comp sP c) (.comp nP c) (.comp MP c) a cl l2))
          (.const []))
    let l1Body : WordProg := .comp (.flatMapList l2Body) (.pair .id (.rangeList (.const (unary 3))))
    let cBody : WordProg := .comp (.flatMapList l1Body) (.pair .id (.rangeList (.const (unary 3))))
    let aBody : WordProg := .comp (.flatMapList cBody) (.pair .id (.rangeList (.comp MP .fst)))
    .comp (.flatMapList aBody) (.pair .id (.rangeList sP))
  let gSelCross : WordProg :=
    let a2Body : WordProg :=
      let c := WordProg.comp .fst (.comp .fst .fst)
      let p := WordProg.comp .snd (.comp .fst .fst)
      let a1 := WordProg.comp .snd .fst
      let a2 := WordProg.snd
      .ite (.eqW a1 a2) (.const [])
        (.consList (.pair (hsSelVertProg (.comp sP c) (.comp nP c) (.comp MP c) p a1)
                          (hsSelVertProg (.comp sP c) (.comp nP c) (.comp MP c) p a2))
          (.const []))
    let a1Body : WordProg :=
      .comp (.flatMapList a2Body) (.pair .id (.rangeList (.comp sP (.comp .fst .fst))))
    let pBody : WordProg := .comp (.flatMapList a1Body) (.pair .id (.rangeList (.comp sP .fst)))
    .comp (.flatMapList pBody) (.pair .id (.rangeList (.const (unary (d - 2)))))
  .appendList (.appendList (.appendList (.appendList g0Cross g0Var) g1Cross) g1Clause) gSelCross

private theorem list_append5_congr {α : Type} {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : List α}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    a1 ++ a2 ++ a3 ++ a4 ++ a5 = b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

private theorem list_append3_r_congr {α : Type} {a1 a2 a3 b1 b2 b3 : List α}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    a1 ++ (a2 ++ a3) = b1 ++ (b2 ++ b3) := by
  subst h1; subst h2; subst h3; rfl

private theorem list_eq_map_finRange {α : Type*} (l : List α) :
    l = (List.finRange l.length).map (fun i => l[i.val]'i.isLt) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp

private theorem lexTuples_nodup (k s : Nat) : (lexTuples k s).Nodup := by
  induction k with
  | zero => simp [lexTuples]
  | succ k ih =>
    simp only [lexTuples, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply List.Pairwise.imp (fun {a₁ a₂} hne => ?_) List.nodup_range
    intro t ht₁ ht₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨_, _, h⟩ := List.mem_map.mp ht₂
    exact hne (List.cons.inj h).1.symm

private theorem list_range_eq_map_finRange (n : Nat) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp

private theorem eval_appendList (p q : WordProg) (w : Word) :
    decodeWordList ((WordProg.appendList p q).eval w) =
      decodeWordList (p.eval w) ++ decodeWordList (q.eval w) := by
  simp [WordProg.eval]

private theorem eval_hsForbiddenPairsProg (d s n M : Nat) :
    decodeWordList ((hsForbiddenPairsProg d).eval
      (pairWord (unary s) (pairWord (unary n) (unary M)))) =
      (hsForbiddenPairs d s n M).map (fun uv => pairWord (unary uv.1) (unary uv.2)) := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  unfold hsForbiddenPairsProg hsForbiddenPairs
  simp only [eval_appendList, List.map_append]
  apply list_append5_congr
  · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList]
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₁ _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₂ _
    by_cases hEq : a₁ = a₂
    · subst hEq; simp [hdec_nil]
    · have hne : unary a₁ ≠ unary a₂ := fun h => hEq (by simpa using congrArg List.length h)
      simp only [hEq, ↓reduceIte, hne, decide_false, wordToBool_singleton, Bool.false_eq_true,
        decodeWordList_encodeWordList]
      rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro v₁ _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
      congr 1
      · rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro v₂ _
        simp only [List.map_cons, List.map_nil, hsVarVertProg, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, unary_length, wordToBool_singleton, ↓reduceIte, Bool.false_eq_true,
          List.length_singleton, List.length_nil, Nat.add_zero, hsVarVert]
      · rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro v₂ _
        simp only [List.map_cons, List.map_nil, hsVarVertProg, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, unary_length, wordToBool_singleton, ↓reduceIte, Bool.false_eq_true,
          List.length_singleton, List.length_nil, Nat.add_zero, hsVarVert]
  · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList]
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro v _
    simp only [Function.comp_apply, hsVarVertProg, WordProg.eval, fstWord_pairWord,
      sndWord_pairWord, unary_length, wordToBool_singleton, ↓reduceIte, Bool.false_eq_true,
      List.length_singleton, List.length_nil, Nat.add_zero, hsVarVert]
  · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList]
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₁ _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₂ _
    by_cases hEq : a₁ = a₂
    · subst hEq; simp [hdec_nil]
    · have hne : unary a₁ ≠ unary a₂ := fun h => hEq (by simpa using congrArg List.length h)
      simp only [hEq, ↓reduceIte, hne, decide_false, wordToBool_singleton, Bool.false_eq_true,
        decodeWordList_encodeWordList]
      rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro c₁ _
      rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro ℓ₁ _
      rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro c₂ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro ℓ₂ _
      simp only [Function.comp_apply, hsClauseVertProg, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, unary_length, hsClauseVert]
  · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList]
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro c _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro ℓ₁ _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro ℓ₂ _
    by_cases hEq : ℓ₁ = ℓ₂
    · subst hEq; simp [hdec_nil]
    · have hne : unary ℓ₁ ≠ unary ℓ₂ := fun h => hEq (by simpa using congrArg List.length h)
      simp only [hEq, ↓reduceIte, hne, decide_false, wordToBool_singleton, Bool.false_eq_true,
        decodeWordList_encodeWordList, List.map_cons, List.map_nil, hsClauseVertProg, WordProg.eval,
        fstWord_pairWord, sndWord_pairWord, unary_length, hsClauseVert, hdec_nil]
  · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeWordList_encodeWordList]
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro p _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₁ _
    rw [List.flatMap_map, List.map_flatMap]; apply List.flatMap_congr; intro a₂ _
    by_cases hEq : a₁ = a₂
    · subst hEq; simp [hdec_nil]
    · have hne : unary a₁ ≠ unary a₂ := fun h => hEq (by simpa using congrArg List.length h)
      simp only [hEq, ↓reduceIte, hne, decide_false, wordToBool_singleton, Bool.false_eq_true,
        decodeWordList_encodeWordList, List.map_cons, List.map_nil, hsSelVertProg, WordProg.eval,
        fstWord_pairWord, sndWord_pairWord, unary_length, hsSelVert, hdec_nil]

/-- `WordProg` testing whether a single encoded literal `litW` conflicts with `(v, val)` on input
`pairWord litW (pairWord (unary v) [val])`. -/
def litConflictsProg : WordProg :=
  let litVar : WordProg := .unaryLen (.comp .fst .fst)
  let litNeg : WordProg := .comp .snd .fst
  let vP : WordProg := .comp .fst .snd
  let valP : WordProg := .comp .snd .snd
  let evalVal : WordProg := .ite litNeg valP.notB valP
  (WordProg.eqW litVar vP).andB evalVal.notB

/-- Exact semantics of `litConflictsProg`. -/
@[simp] theorem accepts_litConflictsProg (litW : Word) (v : Nat) (val : Bool) :
    litConflictsProg.accepts (pairWord litW (pairWord (unary v) [val])) =
      (decodeLit litW).conflicts v val := by
  unfold litConflictsProg
  rw [WordProg.accepts_andB, WordProg.accepts_notB]
  have h1 : (WordProg.eqW (.unaryLen (.comp .fst .fst)) (.comp .fst .snd)).accepts
      (pairWord litW (pairWord (unary v) [val])) = decide ((fstWord litW).length = v) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    by_cases h : (fstWord litW).length = v
    · rw [h]; simp
    · have hne : unary (fstWord litW).length ≠ unary v := fun heq =>
        h (by simpa using congrArg List.length heq)
      rw [decide_eq_false h, decide_eq_false hne]
  have h2 : (WordProg.ite (.comp .snd .fst) (WordProg.comp .snd .snd).notB
      (.comp .snd .snd)).accepts (pairWord litW (pairWord (unary v) [val])) =
      (decodeLit litW).eval (fun _ => val) := by
    unfold WordProg.accepts decodeLit Lit.eval
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    cases hneg : wordToBool (sndWord litW)
    · simp
    · simp only [↓reduceIte]
      change (WordProg.comp .snd .snd).notB.accepts (pairWord litW (pairWord (unary v) [val])) = _
      rw [WordProg.accepts_notB]
      simp [WordProg.accepts, WordProg.eval]
  rw [h1, h2]
  unfold Lit.conflicts decodeLit
  cases (if wordToBool (sndWord litW) then !val else val) <;> simp

/-- `WordProg` emitting conflict edges for a single `3`-CNF `y` (padded to `m + 1` clauses) at
tuple `tW`, from input `pairWord (pairWord (unary s) (unary m)) (pairWord tW y)`. -/
def hsInstConflictEdgesProg (d : Nat) : WordProg :=
  let sP : WordProg := .comp .fst .fst
  let mP : WordProg := .comp .snd .fst
  let nP : WordProg := .addLen mP (.const [true])
  let tP : WordProg := .comp .fst .snd
  let yP : WordProg := .comp .snd .snd
  let a0P : WordProg := .nthList (.const []) tP
  let a1P : WordProg := .nthList (.const [true]) tP
  let tailSelBody : WordProg :=
    let orig := WordProg.fst
    let p := WordProg.snd
    hsSelVertProg (.comp sP orig) (.comp nP orig) (.comp nP orig) p
      (.nthList (.addLen p (.const (unary 2))) (.comp tP orig))
  let tailSelP : WordProg :=
    .comp (.mapList tailSelBody) (.pair .id (.rangeList (.const (unary (d - 2)))))
  let tautW : Word := encodeThreeClause tautThreeClause
  let valBody : WordProg :=
    let orig := WordProg.comp .fst (.comp .fst (.comp .fst .fst))
    let cIdx := WordProg.comp .snd (.comp .fst (.comp .fst .fst))
    let lIdx := WordProg.comp .snd (.comp .fst .fst)
    let v := WordProg.comp .snd .fst
    let val := WordProg.snd
    let clW : WordProg :=
      .ite (.lenLt cIdx (.lenList (.comp yP orig))) (.nthList cIdx (.comp yP orig)) (.const tautW)
    let litW : WordProg :=
      .ite (.eqW lIdx (.const [])) (.comp .fst clW)
        (.ite (.eqW lIdx (.const [true])) (.comp .fst (.comp .snd clW))
          (.comp .snd (.comp .snd clW)))
    let isConf : WordProg := .comp litConflictsProg (.pair litW (.pair v val))
    let edge : WordProg :=
      .consList (hsVarVertProg (.comp nP orig) (.comp a0P orig) v val)
        (.consList (hsClauseVertProg (.comp sP orig) (.comp nP orig) (.comp nP orig)
          (.comp a1P orig) cIdx lIdx) (.comp tailSelP orig))
    .ite isConf (.consList edge (.const [])) (.const [])
  let vBody : WordProg :=
    .comp (.flatMapList valBody) (.pair .id (.const (encodeWordList [[false], [true]])))
  let lBody : WordProg :=
    .comp (.flatMapList vBody) (.pair .id (.rangeList (.comp nP (.comp .fst .fst))))
  let cBody : WordProg :=
    .comp (.flatMapList lBody) (.pair .id (.rangeList (.const (unary 3))))
  .comp (.flatMapList cBody) (.pair .id (.rangeList nP))

private theorem eval_hsInstConflictEdgesProg (d s m : Nat) (t : List Nat) (y : Word)
    (hy : y.length = m) :
    decodeWordList ((hsInstConflictEdgesProg d).eval
      (pairWord (pairWord (unary s) (unary m))
        (pairWord (encodeWordList (t.map unary)) y))) =
      (hsInstanceConflictEdges d s (m + 1) (m + 1) t (padThreeCNF m (decodeThreeCNF y))).map
        (fun e => encodeWordList (e.map unary)) := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  have hylen : (decodeThreeCNF y).length ≤ m := by rw [← hy]; exact decodeThreeCNF_length_le y
  have hdl_len : (decodeWordList y).length = (decodeThreeCNF y).length := by simp [decodeThreeCNF]
  have hget_pad : ∀ cIdx < m + 1,
      (padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause =
        if cIdx < (decodeWordList y).length then
          decodeThreeClause ((decodeWordList y).getD cIdx [])
        else tautThreeClause := by
    intro cIdx hcIdx
    have htake : (decodeThreeCNF y).take (m + 1) = decodeThreeCNF y :=
      List.take_of_length_le (by omega)
    unfold padThreeCNF
    rw [htake]
    by_cases hlt : cIdx < (decodeWordList y).length
    · have hlt' : cIdx < (decodeThreeCNF y).length := by omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlt)), List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt', List.getD_eq_getElem?_getD]
      simp only [decodeThreeCNF, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some]
    · have hge : (decodeThreeCNF y).length ≤ cIdx := by omega
      have hsub : cIdx - (decodeThreeCNF y).length < m + 1 - (decodeThreeCNF y).length := by omega
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hlt h)), List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge]
      simp only [List.getElem?_replicate, hsub, ↓reduceIte, Option.getD_some]
  have hget_t : ∀ i : Nat, ((t.map unary).getD i []).length = t.getD i 0 := by
    intro i
    by_cases hi : i < t.length
    · simp [List.getD_eq_getElem?_getD, hi]
    · have hge : t.length ≤ i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  unfold hsInstConflictEdgesProg hsInstanceConflictEdges
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    List.length_singleton, decodeWordList_encodeWordList]
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro cIdx hcIdx_mem
  have hcIdx : cIdx < m + 1 := List.mem_range.mp hcIdx_mem
  have hcl_dec :
      decodeThreeClause (if cIdx < (decodeWordList y).length then
          (decodeWordList y).getD cIdx [] else encodeThreeClause tautThreeClause) =
        (padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause := by
    rw [hget_pad cIdx hcIdx]
    split_ifs <;> simp
  set clW := if cIdx < (decodeWordList y).length then
    (decodeWordList y).getD cIdx [] else encodeThreeClause tautThreeClause
  have hclW_ite :
      (if decide (cIdx < (decodeWordList y).length) = true then
          (decodeWordList y).getD cIdx [] else encodeThreeClause tautThreeClause) = clW := by
    simp only [decide_eq_true_eq, clW]
  have h3 : (List.range 3).map unary = [unary 0, unary 1, unary 2] := rfl
  have hf3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
  rw [h3, hf3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  have hstep_lit : ∀ (ℓ : Fin 3) (litW : Word),
      decodeLit litW = ((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ℓ →
      (List.map unary (List.range (m + 1))).flatMap (fun vW =>
        ([([false] : Word), [true]]).flatMap (fun valW =>
          if wordToBool (litConflictsProg.eval (pairWord litW (pairWord vW valW))) = true then
            [encodeWordList (unary (hsVarVert (m + 1) (t.getD 0 0) vW.length (wordToBool valW)) ::
              unary (hsClauseVert s (m + 1) (m + 1) (t.getD 1 0) cIdx ℓ.val) ::
              (List.range (d - 2)).map (fun p =>
                unary (hsSelVert s (m + 1) (m + 1) p (t.getD (p + 2) 0))))]
          else [])) =
      ((List.range (m + 1)).flatMap fun v =>
        ([false, true] : List Bool).flatMap fun val =>
          if (((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ℓ).conflicts v val
          then [hsVarVert (m + 1) (t.getD 0 0) v val ::
            hsClauseVert s (m + 1) (m + 1) (t.getD 1 0) cIdx ℓ.val ::
            (List.range (d - 2)).map (fun p => hsSelVert s (m + 1) (m + 1) p (t.getD (p + 2) 0))]
          else []).map (fun e => encodeWordList (e.map unary)) := by
    intro ℓ litW hlitW
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext v
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, unary_length,
      wordToBool_singleton]
    have hcF : wordToBool (litConflictsProg.eval (pairWord litW (pairWord (unary v) [false]))) =
        (((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ℓ).conflicts v false := by
      change litConflictsProg.accepts _ = _
      rw [accepts_litConflictsProg, hlitW]
    have hcT : wordToBool (litConflictsProg.eval (pairWord litW (pairWord (unary v) [true]))) =
        (((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ℓ).conflicts v true := by
      change litConflictsProg.accepts _ = _
      rw [accepts_litConflictsProg, hlitW]
    rw [hcF, hcT]
    congr 1 <;> (split_ifs <;> simp [List.map_map, Function.comp_def])
  have hl0 : decodeLit (fstWord clW) =
      ((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ⟨0, by omega⟩ := by
    rw [← hcl_dec]; rfl
  have hl1 : decodeLit (fstWord (sndWord clW)) =
      ((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ⟨1, by omega⟩ := by
    rw [← hcl_dec]; rfl
  have hl2 : decodeLit (sndWord (sndWord clW)) =
      ((padThreeCNF m (decodeThreeCNF y)).getD cIdx tautThreeClause).litAt ⟨2, by omega⟩ := by
    rw [← hcl_dec]; rfl
  have hu0 : unary 0 = [] := rfl
  have hu1 : unary 1 = [true] := rfl
  have hu2 : unary 2 = [true, true] := rfl
  have hdec_ite : ∀ (P : Prop) [Decidable P] (w : Word),
      decodeWordList (if P then encodeWordList [w] else []) = if P then [w] else [] := by
    intro P _ w; split_ifs <;> simp [hdec_nil]
  apply list_append3_r_congr
  · trans ((List.map unary (List.range (m + 1))).flatMap (fun vW =>
      ([([false] : Word), [true]]).flatMap (fun valW =>
        if wordToBool (litConflictsProg.eval (pairWord (fstWord clW) (pairWord vW valW))) = true
        then [encodeWordList (unary (hsVarVert (m + 1) (t.getD 0 0) vW.length (wordToBool valW)) ::
          unary (hsClauseVert s (m + 1) (m + 1) (t.getD 1 0) cIdx 0) ::
          (List.range (d - 2)).map (fun p =>
            unary (hsSelVert s (m + 1) (m + 1) p (t.getD (p + 2) 0))))]
        else [])))
    · apply List.flatMap_congr; intro vW _
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length, List.length_singleton,
        decodeWordList_encodeWordList, hget_t, hsVarVertProg, hsClauseVertProg, hsSelVertProg,
        WordProg.eval, hsVarVert, hsClauseVert, hsSelVert, hdec_nil, hu0, List.map_map,
        Function.comp_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        wordToBool_singleton, hclW_ite, decide_true, ↓reduceIte, hdec_ite, List.length_nil]
      rfl
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hstep_lit ⟨0, by omega⟩ (fstWord clW) hl0
  · trans ((List.map unary (List.range (m + 1))).flatMap (fun vW =>
      ([([false] : Word), [true]]).flatMap (fun valW =>
        if wordToBool (litConflictsProg.eval
            (pairWord (fstWord (sndWord clW)) (pairWord vW valW))) = true
        then [encodeWordList (unary (hsVarVert (m + 1) (t.getD 0 0) vW.length (wordToBool valW)) ::
          unary (hsClauseVert s (m + 1) (m + 1) (t.getD 1 0) cIdx 1) ::
          (List.range (d - 2)).map (fun p =>
            unary (hsSelVert s (m + 1) (m + 1) p (t.getD (p + 2) 0))))]
        else [])))
    · apply List.flatMap_congr; intro vW _
      have h10 : ([true] : Word) ≠ [] := by simp
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length, List.length_singleton,
        decodeWordList_encodeWordList, hget_t, hsVarVertProg, hsClauseVertProg, hsSelVertProg,
        WordProg.eval, hsVarVert, hsClauseVert, hsSelVert, hdec_nil, hu1, h10, List.map_map,
        Function.comp_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        wordToBool_singleton, hclW_ite, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        hdec_ite, List.length_nil]
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hstep_lit ⟨1, by omega⟩ (fstWord (sndWord clW)) hl1
  · trans ((List.map unary (List.range (m + 1))).flatMap (fun vW =>
      ([([false] : Word), [true]]).flatMap (fun valW =>
        if wordToBool (litConflictsProg.eval
            (pairWord (sndWord (sndWord clW)) (pairWord vW valW))) = true
        then [encodeWordList (unary (hsVarVert (m + 1) (t.getD 0 0) vW.length (wordToBool valW)) ::
          unary (hsClauseVert s (m + 1) (m + 1) (t.getD 1 0) cIdx 2) ::
          (List.range (d - 2)).map (fun p =>
            unary (hsSelVert s (m + 1) (m + 1) p (t.getD (p + 2) 0))))]
        else [])))
    · apply List.flatMap_congr; intro vW _
      have h20 : ([true, true] : Word) ≠ [] := by simp
      have h21 : ([true, true] : Word) ≠ [true] := by simp
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length,
        decodeWordList_encodeWordList, hget_t, hsVarVertProg, hsClauseVertProg, hsSelVertProg,
        WordProg.eval, hsVarVert, hsClauseVert, hsSelVert, hdec_nil, hu2, h20, h21, List.map_map,
        Function.comp_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        wordToBool_singleton, hclW_ite, decide_false, Bool.false_eq_true, ↓reduceIte, hdec_ite,
        List.length_nil, List.length_cons]
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hstep_lit ⟨2, by omega⟩ (sndWord (sndWord clW)) hl2

/-- `WordProg` checking whether `w` is a canonical slice input of `orLang threeCNFSATLang (s^d)`
for `s = sPoly.eval m`. -/
def isValidOrInputProg (d : Nat) (sPoly : PolyBound) : WordProg :=
  let mP : WordProg := .fst
  let xsP : WordProg := .snd
  let sP : WordProg := .comp (WordProg.polyProg sPoly) mP
  let tupsP : WordProg := .comp (lexTuplesProg d) sP
  let canonOk : WordProg :=
    .eqW .id (.pair (.unaryLen mP) (.appendList xsP (.const [])))
  let lenOk : WordProg := .eqW (.lenList xsP) (.lenList tupsP)
  let sliceOk : WordProg := .comp WordProg.allLenEqProg (.pair mP xsP)
  (canonOk.andB lenOk).andB sliceOk

/-- Exact characterization of `isValidOrInputProg`. -/
theorem accepts_isValidOrInputProg (d : Nat) (sPoly : PolyBound) (w : Word) :
    (isValidOrInputProg d sPoly).accepts w = true ↔
      ∃ (m : Nat) (xs : List Word),
        w = pairWord (unary m) (encodeWordList xs) ∧
        xs.length = (sPoly.eval m) ^ d ∧
        ∀ y ∈ xs, y.length = m := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  unfold isValidOrInputProg
  rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_comp]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hcanon, hlen⟩, hslice⟩
    simp only [WordProg.accepts, WordProg.eval, hdec_nil, List.append_nil, wordToBool_singleton,
      decide_eq_true_eq] at hcanon
    set m := (fstWord w).length
    set xs := decodeWordList (sndWord w)
    have hw_eq : w = pairWord (unary m) (encodeWordList xs) := hcanon
    refine ⟨m, xs, hw_eq, ?_, ?_⟩
    · rw [hw_eq] at hlen
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        WordProg.eval_polyProg, unary_length, decodeWordList_encodeWordList,
        eval_lexTuplesProg, List.length_map, lexTuples_length, wordToBool_singleton,
        decide_eq_true_eq] at hlen
      simpa using congrArg List.length hlen
    · rw [hw_eq] at hslice
      simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord] at hslice
      have hall := (WordProg.accepts_allLenEqProg (unary m) (encodeWordList xs)).mp hslice
      simpa using hall
  · rintro ⟨m, xs, rfl, hlen, hslice⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [WordProg.accepts, WordProg.eval, hdec_nil]
    · simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        WordProg.eval_polyProg, unary_length, decodeWordList_encodeWordList,
        eval_lexTuplesProg, List.length_map, lexTuples_length, wordToBool_singleton,
        decide_eq_true_eq, hlen]
    · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
      exact (WordProg.accepts_allLenEqProg (unary m) (encodeWordList xs)).mpr (by simpa using hslice)

/-- `WordProg` computing `encodeWordList ((hsInstanceConflictEdges ...).map ...)` summed across all
`k < s^d` instances of an `orLang` input `w`. -/
def allInstConflictEdgesProg (d : Nat) (sPoly : PolyBound) : WordProg :=
  let mP : WordProg := .fst
  let xsP : WordProg := .snd
  let sP : WordProg := .comp (WordProg.polyProg sPoly) mP
  let tupsP : WordProg := .comp (lexTuplesProg d) sP
  let body : WordProg :=
    let orig := WordProg.fst
    let k := WordProg.snd
    let tW := WordProg.nthList k (.comp tupsP orig)
    let yW := WordProg.nthList k (.comp xsP orig)
    .comp (hsInstConflictEdgesProg d) (.pair (.pair (.comp sP orig) (.comp mP orig)) (.pair tW yW))
  .comp (.flatMapList body) (.pair .id (.rangeList (.lenList tupsP)))

private theorem eval_allInstConflictEdgesProg (d : Nat) (sPoly : PolyBound) (m : Nat)
    (xs : List Word) (hxs_len : xs.length = (sPoly.eval m) ^ d)
    (hxs_m : ∀ y ∈ xs, y.length = m) :
    let s := sPoly.eval m
    let insts : List Nat → ThreeCNF := fun t =>
      padThreeCNF m (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) []))
    decodeWordList ((allInstConflictEdgesProg d sPoly).eval
      (pairWord (unary m) (encodeWordList xs))) =
      ((lexTuples d s).flatMap (fun t =>
        hsInstanceConflictEdges d s (m + 1) (m + 1) t (insts t))).map
          (fun e => encodeWordList (e.map unary)) := by
  intro s insts
  have hnodup : (lexTuples d s).Nodup := lexTuples_nodup d s
  have hlen_tups : (lexTuples d s).length = s ^ d := lexTuples_length d s
  unfold allInstConflictEdgesProg
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, WordProg.eval_polyProg,
    unary_length, decodeWordList_encodeWordList, eval_lexTuplesProg, List.length_map]
  rw [List.flatMap_map, List.map_flatMap]
  conv_rhs => rw [list_eq_map_finRange (lexTuples d s)]
  rw [List.flatMap_map, list_range_eq_map_finRange (lexTuples d (sPoly.eval m)).length,
    List.flatMap_map]
  apply List.flatMap_congr
  intro idx _
  simp only [unary_length]
  have hidx_lt : idx.val < (lexTuples d s).length := idx.isLt
  have hget_tup :
      ((lexTuples d s).map (fun t => encodeWordList (t.map unary))).getD idx.val [] =
      encodeWordList (((lexTuples d s)[idx.val]'hidx_lt).map unary) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx_lt,
      Option.map_some, Option.getD_some]
  have hy_len : (xs.getD idx.val []).length = m := by
    have hk : idx.val < xs.length := by rw [hxs_len, ← hlen_tups]; exact idx.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hxs_m _ (List.getElem_mem hk)
  rw [hget_tup, eval_hsInstConflictEdgesProg d s m _ _ hy_len]
  simp only [insts, List.Nodup.idxOf_getElem hnodup idx.val idx.isLt]

/-- Concrete `WordProg` packing `orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d)` into
`dHSLang d` (`∀ d ≥ 2`, including Vertex Cover at `d = 2`). -/
def dHSPackProg (d : Nat) (sPoly : PolyBound) : WordProg :=
  let mP : WordProg := .fst
  let sP : WordProg := .comp (WordProg.polyProg sPoly) mP
  let nP : WordProg := .addLen mP (.const [true])
  let nMainP : WordProg := packMainVertsProg d sP nP nP
  let numVertsP : WordProg := .mulLen (.const (unary (d - 1))) nMainP
  let budgetP : WordProg :=
    .subLen nMainP (.addLen (.addLen nP nP) (.const (unary (d - 2))))
  let pairsP : WordProg := .comp (hsForbiddenPairsProg d) (.pair sP (.pair nP nP))
  -- Emit `hsPairEdge` for each `uv ∈ pairsP` and `w ∈ rangeList nMainP`.
  let padTailBody : WordProg :=
    let nm := WordProg.comp .fst .fst
    let w := WordProg.comp .snd .fst
    let p := WordProg.snd
    .addLen (.mulLen (.addLen p (.const [true])) nm) w
  let wBody : WordProg :=
    let nm := WordProg.comp .fst .fst
    let uv := WordProg.comp .snd .fst
    let w := WordProg.snd
    let tail := WordProg.comp (.mapList padTailBody)
      (.pair (.pair nm w) (.rangeList (.const (unary (d - 2)))))
    .consList (.comp .fst uv) (.consList (.comp .snd uv) tail)
  let uvBody : WordProg :=
    let nm := WordProg.fst
    .comp (.mapList wBody) (.pair .id (.rangeList nm))
  let padEdgesP : WordProg := .comp (.flatMapList uvBody) (.pair nMainP pairsP)
  let allEdgesP : WordProg := .appendList padEdgesP (allInstConflictEdgesProg d sPoly)
  let packed : WordProg := .pair numVertsP (.pair budgetP allEdgesP)
  let noInst : Word := encodeDHSInstance (⟨0, [List.replicate d 0]⟩ : DHypergraph d) 0
  .ite (isValidOrInputProg d sPoly) packed (.const noInst)

/-- Exact correspondence theorem for `dHSPackProg d sPoly` (`∀ d ≥ 2`, `∀ m, 1 ≤ sPoly.eval m`):
maps `orLang threeCNFSATLang (s^d)` into `dHSLang d` with exact slice-uniform vertex count
`hsPackVertCount d (sPoly.eval m) (m + 1) (m + 1)`. -/
theorem dHSPackProg_spec {d : Nat} (hd : 2 ≤ d) (sPoly : PolyBound)
    (hs : ∀ m : Nat, 1 ≤ sPoly.eval m) :
    (∀ w : Word,
      orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) w ↔
        dHSLang d ((dHSPackProg d sPoly).eval w)) ∧
    (∀ (m : Nat) (xs : List Word),
      xs.length = (sPoly.eval m) ^ d → (∀ y ∈ xs, y.length = m) →
      dHSVertCount ((dHSPackProg d sPoly).eval (pairWord (unary m) (encodeWordList xs))) =
        hsPackVertCount d (sPoly.eval m) (m + 1) (m + 1)) := by
  -- Helper evaluating `dHSPackProg` on any valid slice input.
  have heval_valid : ∀ (m : Nat) (xs : List Word),
      xs.length = (sPoly.eval m) ^ d → (∀ y ∈ xs, y.length = m) →
      let s := sPoly.eval m
      let insts : List Nat → ThreeCNF := fun t =>
        let idx := (lexTuples d s).idxOf t
        padThreeCNF m (decodeThreeCNF (xs.getD idx []))
      (dHSPackProg d sPoly).eval (pairWord (unary m) (encodeWordList xs)) =
        encodeDHSInstance (dHSPackHypergraph d s (m + 1) (m + 1) insts)
          (hsPackBudget d s (m + 1) (m + 1)) := by
    intro m xs hxs_len hxs_m s insts
    have hvalid : (isValidOrInputProg d sPoly).accepts (pairWord (unary m) (encodeWordList xs)) =
        true := (accepts_isValidOrInputProg d sPoly _).mpr ⟨m, xs, rfl, hxs_len, hxs_m⟩
    have hvalid' : wordToBool ((isValidOrInputProg d sPoly).eval
        (pairWord (unary m) (encodeWordList xs))) = true := hvalid
    unfold dHSPackProg encodeDHSInstance dHSPackHypergraph
    simp only [WordProg.eval, hvalid', ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
      WordProg.eval_polyProg, unary_length, List.length_singleton, packMainVertsProg,
      packMainVerts, hsPackVertCount, hsPackBudget]
    congr 1
    congr 1
    rw [List.map_append]
    congr 1
    rw [decodeWordList_encodeWordList]
    congr 1
    · -- padEdges match
      rw [eval_hsForbiddenPairsProg, List.flatMap_map, List.map_flatMap]
      congr 1; funext uv
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length, decodeWordList_encodeWordList,
        List.map_map, Function.comp_def]
      congr 1; funext w
      simp only [hsPairEdge, hsPadVert, packMainVerts, List.map_cons, List.map_map,
        Function.comp_def, encodeWordList]
      congr 1; congr 1; congr 1; congr 1; funext p
      dsimp only [s]; congr 1; ring
    · exact eval_allInstConflictEdgesProg d sPoly m xs hxs_len hxs_m
  constructor
  · intro w
    by_cases hvalid : (isValidOrInputProg d sPoly).accepts w = true
    · obtain ⟨m, xs, rfl, hxs_len, hxs_m⟩ := (accepts_isValidOrInputProg d sPoly w).mp hvalid
      set s := sPoly.eval m
      let insts : List Nat → ThreeCNF := fun t =>
        padThreeCNF m (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) []))
      rw [heval_valid m xs hxs_len hxs_m]
      unfold dHSLang
      rw [decodeDHSInstance_encodeDHSInstance]
      have hunif : (dHSPackHypergraph d s (m + 1) (m + 1) insts).Uniform :=
        dHSPackHypergraph_uniform hd insts
      have hlen_inst : ∀ t ∈ lexTuples d s, (insts t).length = m + 1 := fun _ _ =>
        padThreeCNF_length m _
      have hvars_inst : ∀ t ∈ lexTuples d s, ∀ c ∈ insts t, ∀ ℓ : Fin 3, (c.litAt ℓ).var < m + 1 := by
        intro t ht c hc ℓ
        have hidx_lt : (lexTuples d s).idxOf t < xs.length := by
          rw [hxs_len, ← lexTuples_length d s]
          exact List.idxOf_lt_length_iff.mpr ht
        have hy_len : (xs.getD ((lexTuples d s).idxOf t) []).length = m := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact hxs_m _ (List.getElem_mem hidx_lt)
        have hc' : c ∈ padThreeCNF (xs.getD ((lexTuples d s).idxOf t) []).length
            (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) [])) := by
          rw [hy_len]; exact hc
        have := padThreeCNF_vars_lt (xs.getD ((lexTuples d s).idxOf t) []) c hc' ℓ
        omega
      have hpack := dvm14_dHS_packing_iff hd (hs m) (Nat.succ_pos m) (Nat.succ_pos m)
        insts hlen_inst hvars_inst
      change orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) _ ↔
        (dHSPackHypergraph d s (m + 1) (m + 1) insts).Uniform ∧
          HasHittingSet (dHSPackHypergraph d s (m + 1) (m + 1) insts)
            (hsPackBudget d s (m + 1) (m + 1))
      rw [and_iff_right hunif, hpack]
      have hnodup : (lexTuples d s).Nodup := lexTuples_nodup d s
      constructor
      · rintro ⟨m', xs', heq, _, _, y, hy, hLy⟩
        have ⟨hm', hxs'⟩ := pairWord_injective heq
        have hm_eq : m = m' := by simpa using congrArg List.length hm'
        have hxs_eq : xs = xs' := encodeWordList_injective hxs'
        subst hm_eq; subst hxs_eq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        have hk_tups : k < (lexTuples d s).length := by rw [lexTuples_length]; omega
        refine ⟨(lexTuples d s)[k]'hk_tups, List.getElem_mem hk_tups, ?_⟩
        dsimp only [insts]
        rw [List.Nodup.idxOf_getElem hnodup k hk_tups]
        have hget : xs.getD k [] = xs[k]'hk := by simp [List.getD_eq_getElem?_getD, hk]
        rw [hget]
        have hy_m : (xs[k]'hk).length = m := hxs_m _ (List.getElem_mem hk)
        rw [← hy_m]
        exact (padThreeCNF_sat_iff (xs[k]'hk)).mpr hLy
      · rintro ⟨t, ht, hsat⟩
        have hk_tups : (lexTuples d s).idxOf t < (lexTuples d s).length :=
          List.idxOf_lt_length_iff.mpr ht
        have hk : (lexTuples d s).idxOf t < xs.length := by rw [hxs_len, ← lexTuples_length d s]; exact hk_tups
        have hget : xs.getD ((lexTuples d s).idxOf t) [] = xs[(lexTuples d s).idxOf t]'hk := by
          simp [List.getD_eq_getElem?_getD, hk]
        have hy_m : (xs[(lexTuples d s).idxOf t]'hk).length = m := hxs_m _ (List.getElem_mem hk)
        dsimp only [insts] at hsat
        rw [hget, ← hy_m] at hsat
        exact ⟨m, xs, rfl, hxs_len, hxs_m, xs[(lexTuples d s).idxOf t]'hk, List.getElem_mem hk,
          (padThreeCNF_sat_iff _).mp hsat⟩
    · have hfalse : wordToBool ((isValidOrInputProg d sPoly).eval w) = false := by
        cases h : (isValidOrInputProg d sPoly).accepts w
        · exact h
        · exact False.elim (hvalid h)
      have hnot_or : ¬ orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) w := by
        rintro ⟨m, xs, rfl, hlen, hm, _⟩
        exact hvalid ((accepts_isValidOrInputProg d sPoly _).mpr ⟨m, xs, rfl, hlen, hm⟩)
      have hnot_hs : ¬ dHSLang d ((dHSPackProg d sPoly).eval w) := by
        unfold dHSPackProg
        simp only [WordProg.eval, hfalse, Bool.false_eq_true, ↓reduceIte, dHSLang,
          decodeDHSInstance_encodeDHSInstance]
        rintro ⟨hunif, _⟩
        have h0 := (hunif (List.replicate d 0) (by simp)).2 0
          (List.mem_replicate.mpr ⟨by omega, rfl⟩)
        dsimp only at h0
        omega
      exact ⟨fun h => False.elim (hnot_or h), fun h => False.elim (hnot_hs h)⟩
  · intro m xs hxs_len hxs_m
    rw [heval_valid m xs hxs_len hxs_m]
    simp [dHSVertCount, encodeDHSInstance, dHSPackHypergraph]

/-- `WordProg` computing `encodeWordList (tseitinOrClauses vars auxBase)` from
`pairWord (unary auxBase) (encodeWordList (vars.map unary))` (for nonempty `vars`). -/
def tseitinOrClausesProg : WordProg :=
  let auxP : WordProg := .fst
  let varsP : WordProg := .snd
  let v0P : WordProg := .nthList (.const []) varsP
  let lenP : WordProg := .lenList varsP
  let restLenP : WordProg := .subLen lenP (.const [true])
  let baseCl : WordProg :=
    .consList (.pair auxP (.const [true]))
      (.consList (.pair v0P (.const [false])) (.const []))
  let stepBody : WordProg :=
    let orig := WordProg.fst
    let i := WordProg.snd
    let aux := WordProg.comp auxP orig
    let vars := WordProg.comp varsP orig
    let ai := WordProg.addLen aux i
    let ai1 := WordProg.addLen ai (.const [true])
    let vi1 := WordProg.nthList (.addLen i (.const [true])) vars
    .consList (.pair ai1 (.const [true]))
      (.consList (.pair ai (.const [false]))
        (.consList (.pair vi1 (.const [false])) (.const [])))
  let stepCls : WordProg := .comp (.mapList stepBody) (.pair .id (.rangeList restLenP))
  let topCl : WordProg :=
    .consList (.pair (.addLen auxP restLenP) (.const [false])) (.const [])
  .consList baseCl (.appendList stepCls (.consList topCl (.const [])))

private theorem eval_tseitinOrClausesProg (v0 : Nat) (rest : List Nat) (auxBase : Nat) :
    decodeWordList (tseitinOrClausesProg.eval
      (pairWord (unary auxBase) (encodeWordList ((v0 :: rest).map unary)))) =
      (tseitinOrClauses (v0 :: rest) auxBase).map
        (fun cl => encodeWordList (cl.map encodeLit)) := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  unfold tseitinOrClausesProg tseitinOrClauses
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    decodeWordList_encodeWordList, List.map_cons, List.length_cons, List.length_map,
    List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.getD_cons_zero, hdec_nil,
    List.map_append]
  rw [List.cons.injEq]
  refine ⟨by simp [encodeLit, encodeWordList], ?_⟩
  congr 1
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < rest.length := List.mem_range.mp hi
  have hget : (unary v0 :: rest.map unary).getD (i + 1) [] = unary (rest.getD i 0) := by
    simp [List.getD_eq_getElem?_getD, hi']
  simp only [Function.comp_apply, unary_length, hget, List.map_cons, List.map_nil, encodeLit,
    encodeWordList]

/-- Concrete `WordProg` packing `orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d)` into
`dCNFSATLang d` (`∀ d ≥ 3`). -/
def dCNFSATPackProg (d : Nat) (sPoly : PolyBound) : WordProg :=
  let mP : WordProg := .fst
  let sP : WordProg := .comp (WordProg.polyProg sPoly) mP
  let nP : WordProg := .addLen mP (.const [true])
  let nMainP : WordProg := packMainVertsProg d sP nP nP
  let numVarsP : WordProg := .mulLen (.const (unary 2)) nMainP
  -- Tseitin OR-chains for Group 0 (`v < m + 1`), Group 1 (`c < m + 1`), and Groups `2..d-1`.
  let or0Body : WordProg :=
    let orig := WordProg.fst
    let v := WordProg.snd
    let s := WordProg.comp sP orig
    let nm := WordProg.comp nMainP orig
    let aux := WordProg.addLen nm (.mulLen v (.mulLen (.const (unary 2)) s))
    let aBody : WordProg :=
      let o2 := WordProg.fst
      let a := WordProg.snd
      let n2 := WordProg.comp nP (.comp .fst o2)
      let v2 := WordProg.comp .snd o2
      .consList (hsVarVertProg n2 a v2 (.const [false]))
        (.consList (hsVarVertProg n2 a v2 (.const [true])) (.const []))
    let vars := WordProg.comp (.flatMapList aBody) (.pair .id (.rangeList s))
    .comp tseitinOrClausesProg (.pair aux vars)
  let or0P : WordProg := .comp (.flatMapList or0Body) (.pair .id (.rangeList nP))
  let or1Body : WordProg :=
    let orig := WordProg.fst
    let c := WordProg.snd
    let s := WordProg.comp sP orig
    let n := WordProg.comp nP orig
    let nm := WordProg.comp nMainP orig
    let aux := WordProg.addLen (.addLen nm (.mulLen (.mulLen (.const (unary 2)) s) n))
      (.mulLen c (.mulLen (.const (unary 3)) s))
    let lBody : WordProg :=
      let o3 := WordProg.comp .fst (.comp .fst .fst)
      let c3 := WordProg.comp .snd (.comp .fst .fst)
      let a3 := WordProg.comp .snd .fst
      let ℓ := WordProg.snd
      hsClauseVertProg (.comp sP o3) (.comp nP o3) (.comp nP o3) a3 c3 ℓ
    let aBody : WordProg :=
      .comp (.mapList lBody) (.pair .id (.rangeList (.const (unary 3))))
    let vars := WordProg.comp (.flatMapList aBody) (.pair .id (.rangeList s))
    .comp tseitinOrClausesProg (.pair aux vars)
  let or1P : WordProg := .comp (.flatMapList or1Body) (.pair .id (.rangeList nP))
  let orSelBody : WordProg :=
    let orig := WordProg.fst
    let p := WordProg.snd
    let s := WordProg.comp sP orig
    let n := WordProg.comp nP orig
    let nm := WordProg.comp nMainP orig
    let aux := WordProg.addLen (.addLen (.addLen nm (.mulLen (.mulLen (.const (unary 2)) s) n))
      (.mulLen (.mulLen (.const (unary 3)) s) n)) (.mulLen p s)
    let aBody : WordProg :=
      let o2 := WordProg.comp .fst .fst
      let p2 := WordProg.comp .snd .fst
      let a := WordProg.snd
      hsSelVertProg (.comp sP o2) (.comp nP o2) (.comp nP o2) p2 a
    let vars := WordProg.comp (.mapList aBody) (.pair .id (.rangeList s))
    .comp tseitinOrClausesProg (.pair aux vars)
  let orSelP : WordProg :=
    .comp (.flatMapList orSelBody) (.pair .id (.rangeList (.const (unary (d - 2)))))
  let pairsP : WordProg := .comp (hsForbiddenPairsProg d) (.pair sP (.pair nP nP))
  let pairClBody : WordProg :=
    .consList (.pair (.comp .fst .snd) (.const [true]))
      (.consList (.pair (.comp .snd .snd) (.const [true])) (.const []))
  let pairClausesP : WordProg := .comp (.mapList pairClBody) (.pair (.const []) pairsP)
  let negLitBody : WordProg := .pair .snd (.const [true])
  let negEdgeBody : WordProg := .comp (.mapList negLitBody) (.pair (.const []) .snd)
  let confClausesP : WordProg :=
    .comp (.mapList negEdgeBody) (.pair (.const []) (allInstConflictEdgesProg d sPoly))
  let allClausesP : WordProg :=
    .appendList (.appendList (.appendList (.appendList or0P or1P) orSelP) pairClausesP) confClausesP
  let packed : WordProg := .pair numVarsP allClausesP
  let noInst : Word := encodeDCNF (⟨0, [[]]⟩ : DCNF d)
  .ite (isValidOrInputProg d sPoly) packed (.const noInst)

/-- Exact correspondence theorem for `dCNFSATPackProg d sPoly` (`∀ d ≥ 3`, `∀ m, 1 ≤ sPoly.eval m`):
maps `orLang threeCNFSATLang (s^d)` into `dCNFSATLang d` with exact slice-uniform variable count
`satPackVarCount d (sPoly.eval m) (m + 1) (m + 1)`. -/
theorem dCNFSATPackProg_spec {d : Nat} (hd : 3 ≤ d) (sPoly : PolyBound)
    (hs : ∀ m : Nat, 1 ≤ sPoly.eval m) :
    (∀ w : Word,
      orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) w ↔
        dCNFSATLang d ((dCNFSATPackProg d sPoly).eval w)) ∧
    (∀ (m : Nat) (xs : List Word),
      xs.length = (sPoly.eval m) ^ d → (∀ y ∈ xs, y.length = m) →
      dCNFVarCount ((dCNFSATPackProg d sPoly).eval (pairWord (unary m) (encodeWordList xs))) =
        satPackVarCount d (sPoly.eval m) (m + 1) (m + 1)) := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  have heval_valid : ∀ (m : Nat) (xs : List Word),
      xs.length = (sPoly.eval m) ^ d → (∀ y ∈ xs, y.length = m) →
      let s := sPoly.eval m
      let insts : List Nat → ThreeCNF := fun t =>
        padThreeCNF m (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) []))
      (dCNFSATPackProg d sPoly).eval (pairWord (unary m) (encodeWordList xs)) =
        encodeDCNF (dCNFSATPackFormula d s (m + 1) (m + 1) insts) := by
    intro m xs hxs_len hxs_m s insts
    have hs_pos : 1 ≤ s := hs m
    have hvalid : (isValidOrInputProg d sPoly).accepts (pairWord (unary m) (encodeWordList xs)) =
        true := (accepts_isValidOrInputProg d sPoly _).mpr ⟨m, xs, rfl, hxs_len, hxs_m⟩
    have hvalid' : wordToBool ((isValidOrInputProg d sPoly).eval
        (pairWord (unary m) (encodeWordList xs))) = true := hvalid
    unfold dCNFSATPackProg encodeDCNF dCNFSATPackFormula
    simp only [WordProg.eval, hvalid', ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
      WordProg.eval_polyProg, unary_length, List.length_singleton, packMainVertsProg,
      packMainVerts, satPackVarCount]
    congr 1
    simp only [decodeWordList_encodeWordList, List.map_append]
    congr 1
    apply list_append5_congr
    · -- or0P
      rw [List.flatMap_map, List.map_flatMap]; congr 1; funext v
      have hne0 : ∃ v0 rest, satGroup0Vars s (m + 1) v = v0 :: rest := by
        cases h : satGroup0Vars s (m + 1) v with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons v0 rest => exact ⟨v0, rest, rfl⟩
      rcases hne0 with ⟨v0, rest, h0eq⟩
      have hvars0 :
          (List.flatMap (fun x =>
            [unary ((x.length * (m + 1) + v) * 2), unary ((x.length * (m + 1) + v) * 2 + 1)])
            (List.map unary (List.range s))) =
          (v0 :: rest).map unary := by
        rw [← h0eq, List.flatMap_map, satGroup0Vars, List.map_flatMap]
        congr 1; funext a; simp [hsVarVert]
      simp only [hsVarVertProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, List.length_singleton, hdec_nil]
      change decodeWordList (tseitinOrClausesProg.eval (pairWord
        (unary (satAux0Base d s (m + 1) (m + 1) v))
        (encodeWordList (List.flatMap (fun x =>
          [unary ((x.length * (m + 1) + v) * 2), unary ((x.length * (m + 1) + v) * 2 + 1)])
          (List.map unary (List.range s)))))) = _
      rw [hvars0, h0eq]
      exact eval_tseitinOrClausesProg v0 rest (satAux0Base d s (m + 1) (m + 1) v)
    · -- or1P
      rw [List.flatMap_map, List.map_flatMap]; congr 1; funext c
      have hne1 : ∃ v0 rest, satGroup1Vars s (m + 1) (m + 1) c = v0 :: rest := by
        cases h : satGroup1Vars s (m + 1) (m + 1) c with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons v0 rest => exact ⟨v0, rest, rfl⟩
      rcases hne1 with ⟨v0, rest, h1eq⟩
      have hvars1 :
          (List.flatMap (fun aW =>
            (List.map unary (List.range 3)).map (fun lW =>
              unary (hsClauseVert s (m + 1) (m + 1) aW.length c lW.length)))
            (List.map unary (List.range s))) =
          (v0 :: rest).map unary := by
        rw [← h1eq, List.flatMap_map, satGroup1Vars, List.map_flatMap]
        congr 1; funext a
        simp [List.map_map, Function.comp_def, unary_length]
      simp only [hsClauseVertProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        WordProg.eval_polyProg, unary_length, List.length_singleton]
      change decodeWordList (tseitinOrClausesProg.eval (pairWord
        (unary (satAux1Base d s (m + 1) (m + 1) c))
        (encodeWordList (List.flatMap (fun aW =>
          (List.map unary (List.range 3)).map (fun lW =>
            unary (hsClauseVert s (m + 1) (m + 1) aW.length c lW.length)))
          (List.map unary (List.range s)))))) = _
      rw [hvars1, h1eq]
      exact eval_tseitinOrClausesProg v0 rest (satAux1Base d s (m + 1) (m + 1) c)
    · -- orSelP
      rw [List.flatMap_map, List.map_flatMap]; congr 1; funext p
      have hneS : ∃ v0 rest, satSelVars s (m + 1) (m + 1) p = v0 :: rest := by
        cases h : satSelVars s (m + 1) (m + 1) p with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons v0 rest => exact ⟨v0, rest, rfl⟩
      rcases hneS with ⟨v0, rest, hSeq⟩
      have hvarsS :
          ((List.map unary (List.range s)).map (fun aW =>
            unary (hsSelVert s (m + 1) (m + 1) p aW.length))) =
          (v0 :: rest).map unary := by
        rw [← hSeq]; simp [satSelVars, List.map_map, Function.comp_def]
      simp only [hsSelVertProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        WordProg.eval_polyProg, unary_length, List.length_singleton]
      change decodeWordList (tseitinOrClausesProg.eval (pairWord
        (unary (satAuxSelBase d s (m + 1) (m + 1) p))
        (encodeWordList ((List.map unary (List.range s)).map (fun aW =>
          unary (hsSelVert s (m + 1) (m + 1) p aW.length)))))) = _
      rw [hvarsS, hSeq]
      exact eval_tseitinOrClausesProg v0 rest (satAuxSelBase d s (m + 1) (m + 1) p)
    · -- pairClausesP
      rw [eval_hsForbiddenPairsProg, List.map_map, List.map_map]
      congr 1; funext uv
      simp [encodeLit, encodeWordList, hdec_nil]
    · -- confClausesP
      have hinstEdges := eval_allInstConflictEdgesProg d sPoly m xs hxs_len hxs_m
      rw [hinstEdges, List.map_map, List.map_flatMap]
      unfold satInstanceConflictClauses
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro t _
      simp only [List.map_map, Function.comp_def, decodeWordList_encodeWordList, encodeLit]
      rfl
  constructor
  · intro w
    by_cases hvalid : (isValidOrInputProg d sPoly).accepts w = true
    · obtain ⟨m, xs, rfl, hxs_len, hxs_m⟩ := (accepts_isValidOrInputProg d sPoly w).mp hvalid
      set s := sPoly.eval m
      let insts : List Nat → ThreeCNF := fun t =>
        padThreeCNF m (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) []))
      rw [heval_valid m xs hxs_len hxs_m]
      unfold dCNFSATLang
      rw [decodeDCNF_encodeDCNF]
      have hval : (dCNFSATPackFormula d s (m + 1) (m + 1) insts).Valid :=
        dCNFSATPackFormula_valid hd insts
      have hlen_inst : ∀ t ∈ lexTuples d s, (insts t).length = m + 1 := fun _ _ =>
        padThreeCNF_length m _
      have hvars_inst : ∀ t ∈ lexTuples d s, ∀ c ∈ insts t, ∀ ℓ : Fin 3, (c.litAt ℓ).var < m + 1 := by
        intro t ht c hc ℓ
        have hidx_lt : (lexTuples d s).idxOf t < xs.length := by
          rw [hxs_len, ← lexTuples_length d s]
          exact List.idxOf_lt_length_iff.mpr ht
        have hy_len : (xs.getD ((lexTuples d s).idxOf t) []).length = m := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact hxs_m _ (List.getElem_mem hidx_lt)
        have hc' : c ∈ padThreeCNF (xs.getD ((lexTuples d s).idxOf t) []).length
            (decodeThreeCNF (xs.getD ((lexTuples d s).idxOf t) [])) := by
          rw [hy_len]; exact hc
        have := padThreeCNF_vars_lt (xs.getD ((lexTuples d s).idxOf t) []) c hc' ℓ
        omega
      have hpack := dvm14_dCNFSAT_packing_iff hd (hs m) (Nat.succ_pos m) (Nat.succ_pos m)
        insts hlen_inst hvars_inst
      change orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) _ ↔
        (dCNFSATPackFormula d s (m + 1) (m + 1) insts).Valid ∧
          (dCNFSATPackFormula d s (m + 1) (m + 1) insts).sat
      rw [and_iff_right hval, hpack]
      have hnodup : (lexTuples d s).Nodup := lexTuples_nodup d s
      constructor
      · rintro ⟨m', xs', heq, _, _, y, hy, hLy⟩
        have ⟨hm', hxs'⟩ := pairWord_injective heq
        have hm_eq : m = m' := by simpa using congrArg List.length hm'
        have hxs_eq : xs = xs' := encodeWordList_injective hxs'
        subst hm_eq; subst hxs_eq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        have hk_tups : k < (lexTuples d s).length := by rw [lexTuples_length]; omega
        refine ⟨(lexTuples d s)[k]'hk_tups, List.getElem_mem hk_tups, ?_⟩
        dsimp only [insts]
        rw [List.Nodup.idxOf_getElem hnodup k hk_tups]
        have hget : xs.getD k [] = xs[k]'hk := by simp [List.getD_eq_getElem?_getD, hk]
        rw [hget]
        have hy_m : (xs[k]'hk).length = m := hxs_m _ (List.getElem_mem hk)
        rw [← hy_m]
        exact (padThreeCNF_sat_iff (xs[k]'hk)).mpr hLy
      · rintro ⟨t, ht, hsat⟩
        have hk_tups : (lexTuples d s).idxOf t < (lexTuples d s).length :=
          List.idxOf_lt_length_iff.mpr ht
        have hk : (lexTuples d s).idxOf t < xs.length := by
          rw [hxs_len, ← lexTuples_length d s]; exact hk_tups
        have hget : xs.getD ((lexTuples d s).idxOf t) [] = xs[(lexTuples d s).idxOf t]'hk := by
          simp [List.getD_eq_getElem?_getD, hk]
        have hy_m : (xs[(lexTuples d s).idxOf t]'hk).length = m := hxs_m _ (List.getElem_mem hk)
        dsimp only [insts] at hsat
        rw [hget, ← hy_m] at hsat
        exact ⟨m, xs, rfl, hxs_len, hxs_m, xs[(lexTuples d s).idxOf t]'hk, List.getElem_mem hk,
          (padThreeCNF_sat_iff _).mp hsat⟩
    · have hfalse : wordToBool ((isValidOrInputProg d sPoly).eval w) = false := by
        cases h : (isValidOrInputProg d sPoly).accepts w
        · exact h
        · exact False.elim (hvalid h)
      have hnot_or : ¬ orLang threeCNFSATLang (fun m => (sPoly.eval m) ^ d) w := by
        rintro ⟨m, xs, rfl, hlen, hm, _⟩
        exact hvalid ((accepts_isValidOrInputProg d sPoly _).mpr ⟨m, xs, rfl, hlen, hm⟩)
      have hnot_sat : ¬ dCNFSATLang d ((dCNFSATPackProg d sPoly).eval w) := by
        unfold dCNFSATPackProg
        simp only [WordProg.eval, hfalse, Bool.false_eq_true, ↓reduceIte, dCNFSATLang,
          decodeDCNF_encodeDCNF]
        rintro ⟨_, α, hα⟩
        have h0 := (DCNF.eval_eq_true_iff α _).mp hα [] (by simp)
        simp [Clause.eval] at h0
      exact ⟨fun h => False.elim (hnot_or h), fun h => False.elim (hnot_sat h)⟩
  · intro m xs hxs_len hxs_m
    rw [heval_valid m xs hxs_len hxs_m]
    simp [dCNFVarCount, encodeDCNF, dCNFSATPackFormula]

end PNP.DvM14BlockPackingHittingSetAndSATCore
