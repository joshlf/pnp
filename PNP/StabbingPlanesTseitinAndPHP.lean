/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StabbingPlanesCore

/-!
# Stabbing Planes Refutations of `PHP_n` and `Tseitin`, & Strict Separation `DAGRes ⊊_p SP`

Constructs short, balanced Stabbing Planes (`SP`) refutations of the Pigeonhole Principle (`phpCNF`)
and Tseitin parity contradictions (`tseitinCNF`), and establishes the unconditional strict
`p`-simulation separations `TreeRes ⊊_p SP` and `DAGRes ⊊_p SP` (and `DAGRes ≰_p Unary-SP`):

1. **Certified Farkas Derivations (`FarkasDeriv`) & Balanced Slab Binary Search:**
   - Packages certified non-negative integer combinations of `cnf` clauses, `[0, 1]^n` box axioms,
     and root-to-leaf path inequalities (`FarkasDeriv`) with constant-overhead weakening, addition,
     non-negative scaling, list summation, box-bound generation, and leaf closure.
   - Implements generic balanced binary search (`spBinarySearch`) over any bounded integer linear
     form `lo ≤ a · x ≤ lo + width` in depth `≤ Nat.log 2 (width + 1) + 1` and exact leaf count
     `width + 1`, plus a general unary-weight transfer lemma (`spTree_unarySize_le`).

2. **Balanced `O(n ^ 3)`-Size, `O(log n)`-Depth `SP` Refutation of `PHP_n` (`sp_refutes_php_poly`):**
   - Halves the set of holes `J` via `∑_{j ∈ J} ∑_i p_{i,j} ≥ |J| + 1` in `O(log n)` depth to
     isolate a single overloaded hole `j` (`∑_i p_{i,j} ≥ 2`).
   - Recursively halves the pigeon set `I` to isolate a colliding pair `(i₁, i₂)` in `O(log n)`
     depth and exact leaf count `C(|I|, 2)`, yielding total size `O(n ^ 3)`, depth `O(log n)`,
     and `{-1, 0, 1}` query coefficients.

3. **Quasipolynomial `SP` Refutation of Arbitrary `Tseitin` (`sp_refutes_tseitin_quasipoly`) &
   Polynomial `SP` Refutation of Bounded-Cutwidth / Cycle `Tseitin` (`sp_refutes_tseitin_cutwidth_poly`):**
   - Implements Beame–Fleming–Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere's (*ITCS 2018* /
     *JACM 2022*) recursive parity-sum halving on arbitrary loopless multigraphs `TseitinGraph`:
     binary-searching `∑_{e} x_e` at the root yields an even total incidence sum `2 * q`, and
     recursive balanced bisection of the vertex set maintains a wrong-parity half in depth
     `O(log |V| · log |E| + maxDeg)` and quasipolynomial size `(2|E| + 1)^{O(log |V|)} · 2^{maxDeg}`.
   - Implements the cut-edge parity-halving variant for bounded-cutwidth graphs, giving explicit
     polynomial-size `O(|V|^{2 log₂(W + 1)})`, `O(log |V| · log W)`-depth `SP` refutations
     (instantiated to polynomial size and `O(log n)` depth on odd-charged cycles `cycleGraph n`).

4. **Unconditional Strict Separations `TreeRes ⊊_p SP` & `DAGRes ⊊_p SP`:**
   - Specializing `sp_refutes_tseitin_quasipoly` to the 4D grid family `gridTseitinCNF m hm`
     gives `2^{O(log² m)}`-size unary-weight `SP` refutations, unconditionally beating the
     `2^{m² / 4096}` general DAG Resolution lower bound (`gridTseitin_dag_resolution_lower_bound`)
     and proving `dagRes_cannot_p_simulate_sp`, `dagRes_cannot_p_simulate_unarySP`,
     `dagRes_strictly_p_dominated_by_sp`, and `treeRes_strictly_p_dominated_by_sp`.

## References

- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere (2018 / 2022), *Stabbing Planes*, ITCS 2018 / J. ACM 69(5).
- Daniel Dadush and Samarth Tiwari (2020), *On the Complexity of Branching Proofs*, IPCO 2020.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StabbingPlanes

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.TC0Frege
open PNP.BussFregePHP
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Certified Farkas Derivations (`FarkasDeriv`) & Balanced Slab Binary Search -/

/-- A certified non-negative integer combination of sources from `(cnf, ctx)` equalling `ineq`. -/
structure FarkasDeriv {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (ineq : CPLineq n) where
  terms : List (Nat × SPBaseSource n)
  valid_terms : terms.all (fun p => p.2.isValid cnf ctx) = true
  combine_eq : FarkasCert.combine ctx ⟨terms⟩ = ineq

/-- Helper lemma: `CPLineq.add` is associative. -/
theorem cplineq_add_assoc {n : Nat} (a b c : CPLineq n) :
    (a.add b).add c = a.add (b.add c) := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.add]; omega
  · dsimp only [CPLineq.add]; omega

/-- Helper lemma: `CPLineq.zero n` is a left identity for `CPLineq.add`. -/
theorem cplineq_zero_add {n : Nat} (a : CPLineq n) :
    (CPLineq.zero n).add a = a := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.add, CPLineq.zero]; omega
  · dsimp only [CPLineq.add, CPLineq.zero]; omega

/-- Helper lemma: `CPLineq.zero n` is a right identity for `CPLineq.add`. -/
theorem cplineq_add_zero_right {n : Nat} (a : CPLineq n) :
    a.add (.zero n) = a := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.add, CPLineq.zero]; omega
  · dsimp only [CPLineq.add, CPLineq.zero]; omega

/-- Helper lemma: scaling by `1` is the identity on `CPLineq n`. -/
theorem cplineq_scale_one_eq {n : Nat} (a : CPLineq n) : a.scale 1 = a := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale]; exact Int.one_mul _
  · dsimp only [CPLineq.scale]; exact Int.one_mul _

/-- Helper lemma: `scale k` distributes over `CPLineq.add`. -/
theorem cplineq_scale_add {n : Nat} (k : Nat) (a b : CPLineq n) :
    (a.add b).scale k = (a.scale k).add (b.scale k) := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale, CPLineq.add]; exact Int.mul_add _ _ _
  · dsimp only [CPLineq.scale, CPLineq.add]; exact Int.mul_add _ _ _

/-- Helper lemma: `scale k₁ (scale k₂ a) = scale (k₁ * k₂) a`. -/
theorem cplineq_scale_mul {n : Nat} (k₁ k₂ : Nat) (a : CPLineq n) :
    (a.scale k₂).scale k₁ = a.scale (k₁ * k₂) := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale]; rw [Int.natCast_mul, Int.mul_assoc]
  · dsimp only [CPLineq.scale]; rw [Int.natCast_mul, Int.mul_assoc]

/-- Helper lemma: `scale k (.zero n) = .zero n`. -/
theorem cplineq_scale_zero_ineq {n : Nat} (k : Nat) :
    (CPLineq.zero n).scale k = .zero n := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale, CPLineq.zero]; exact Int.mul_zero _
  · dsimp only [CPLineq.scale, CPLineq.zero]; exact Int.mul_zero _

/-- Helper lemma: `FarkasCert.combine` over list concatenation equals `CPLineq.add`. -/
theorem farkasCombine_append {n : Nat} (ctx : List (CPLineq n))
    (t₁ t₂ : List (Nat × SPBaseSource n)) :
    FarkasCert.combine ctx ⟨t₁ ++ t₂⟩ =
      (FarkasCert.combine ctx ⟨t₁⟩).add (FarkasCert.combine ctx ⟨t₂⟩) := by
  induction t₁ with
  | nil =>
      dsimp only [List.nil_append, FarkasCert.combine, List.foldr_nil]
      exact (cplineq_zero_add _).symm
  | cons p ps ih =>
      dsimp only [List.cons_append, FarkasCert.combine, List.foldr_cons] at ih ⊢
      rw [ih, cplineq_add_assoc]

/-- Helper lemma: scaling all weights in `terms` by `k` scales `FarkasCert.combine` by `k`. -/
theorem farkasCombine_scale {n : Nat} (ctx : List (CPLineq n)) (k : Nat)
    (terms : List (Nat × SPBaseSource n)) :
    FarkasCert.combine ctx ⟨terms.map fun p => (k * p.1, p.2)⟩ =
      (FarkasCert.combine ctx ⟨terms⟩).scale k := by
  induction terms with
  | nil =>
      dsimp only [List.map_nil, FarkasCert.combine, List.foldr_nil]
      exact (cplineq_scale_zero_ineq k).symm
  | cons p ps ih =>
      simp only [List.map_cons, FarkasCert.combine, List.foldr_cons] at ih ⊢
      rw [ih, ← cplineq_scale_mul, ← cplineq_scale_add]

/-- Trivial derivation of `0 ≥ 0` (`0` terms). -/
def FarkasDeriv.zero {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) :
    FarkasDeriv cnf ctx (.zero n) where
  terms := []
  valid_terms := rfl
  combine_eq := rfl

/-- Derivation of box lower bound `x_v ≥ 0` (`1` term). -/
def FarkasDeriv.boxNonneg {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (v : Fin n) :
    FarkasDeriv cnf ctx (spBoxNonneg v) where
  terms := [(1, .boxNonneg v)]
  valid_terms := rfl
  combine_eq := by
    dsimp only [FarkasCert.combine, List.foldr_cons, List.foldr_nil, SPBaseSource.ineq]
    rw [cplineq_scale_one_eq, cplineq_add_zero_right]

/-- Derivation of box upper bound `-x_v ≥ -1` (`1` term). -/
def FarkasDeriv.boxUpper {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (v : Fin n) :
    FarkasDeriv cnf ctx (spBoxUpper v) where
  terms := [(1, .boxUpper v)]
  valid_terms := rfl
  combine_eq := by
    dsimp only [FarkasCert.combine, List.foldr_cons, List.foldr_nil, SPBaseSource.ineq]
    rw [cplineq_scale_one_eq, cplineq_add_zero_right]

/-- Derivation of a CNF clause inequality `clauseToCPLineq c` (`1` term). -/
def FarkasDeriv.clause {n : Nat} {cnf : CNF n} (ctx : List (CPLineq n))
    {c : Clause n} (hc : c ∈ cnf) :
    FarkasDeriv cnf ctx (clauseToCPLineq c) where
  terms := [(1, .clause c)]
  valid_terms := by
    dsimp only [List.all_cons, List.all_nil, SPBaseSource.isValid]
    rw [decide_eq_true hc]; rfl
  combine_eq := by
    dsimp only [FarkasCert.combine, List.foldr_cons, List.foldr_nil, SPBaseSource.ineq]
    rw [cplineq_scale_one_eq, cplineq_add_zero_right]

/-- Derivation of an accumulated path inequality `ctx.getD idx (.zero n)` (`1` term). -/
def FarkasDeriv.path {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    {idx : Nat} (hlt : idx < ctx.length) :
    FarkasDeriv cnf ctx (ctx.getD idx (.zero n)) where
  terms := [(1, .path idx)]
  valid_terms := by
    dsimp only [List.all_cons, List.all_nil, SPBaseSource.isValid]
    rw [decide_eq_true hlt]; rfl
  combine_eq := by
    dsimp only [FarkasCert.combine, List.foldr_cons, List.foldr_nil, SPBaseSource.ineq]
    rw [cplineq_scale_one_eq, cplineq_add_zero_right]

/-- Rewrite the derived inequality along a propositional equality `h : l₁ = l₂`. -/
def FarkasDeriv.cast {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l₁ l₂ : CPLineq n}
    (d : FarkasDeriv cnf ctx l₁) (h : l₁ = l₂) : FarkasDeriv cnf ctx l₂ where
  terms := d.terms
  valid_terms := d.valid_terms
  combine_eq := h ▸ d.combine_eq

/-- Rewrite the path context along a propositional equality `h : ctx₁ = ctx₂`, keeping `terms`
definitionally identical. -/
def FarkasDeriv.castCtx {n : Nat} {cnf : CNF n} {ctx₁ ctx₂ : List (CPLineq n)} {l : CPLineq n}
    (d : FarkasDeriv cnf ctx₁ l) (h : ctx₁ = ctx₂) : FarkasDeriv cnf ctx₂ l where
  terms := d.terms
  valid_terms := h ▸ d.valid_terms
  combine_eq := h ▸ d.combine_eq

private theorem log2_two_mul {m : Nat} (hm : m ≠ 0) :
    Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
  rw [Nat.mul_comm, Nat.log_mul_base (by decide : 1 < 2) hm]

/-- Add two `FarkasDeriv`s together by concatenating their term lists. -/
def FarkasDeriv.add {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l₁ l₂ : CPLineq n}
    (d₁ : FarkasDeriv cnf ctx l₁) (d₂ : FarkasDeriv cnf ctx l₂) :
    FarkasDeriv cnf ctx (l₁.add l₂) where
  terms := d₁.terms ++ d₂.terms
  valid_terms := by
    rw [List.all_append, d₁.valid_terms, d₂.valid_terms]; rfl
  combine_eq := by
    rw [farkasCombine_append, d₁.combine_eq, d₂.combine_eq]

/-- Scale a `FarkasDeriv` by a non-negative integer `k : Nat`. -/
def FarkasDeriv.scale {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l : CPLineq n}
    (k : Nat) (d : FarkasDeriv cnf ctx l) : FarkasDeriv cnf ctx (l.scale k) where
  terms := d.terms.map fun p => (k * p.1, p.2)
  valid_terms := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.all_eq_true.mp d.valid_terms q hq
  combine_eq := by
    rw [farkasCombine_scale, d.combine_eq]

private theorem spSource_weaken_valid {n : Nat} {cnf : CNF n}
    (ctx extra : List (CPLineq n)) {src : SPBaseSource n}
    (hv : src.isValid cnf ctx = true) :
    src.isValid cnf (ctx ++ extra) = true ∧ src.ineq (ctx ++ extra) = src.ineq ctx := by
  cases src with
  | boxNonneg _ => exact ⟨rfl, rfl⟩
  | boxUpper _ => exact ⟨rfl, rfl⟩
  | clause _ => exact ⟨hv, rfl⟩
  | path idx =>
      have hlt : idx < ctx.length := of_decide_eq_true hv
      have hlt' : idx < (ctx ++ extra).length := by rw [List.length_append]; omega
      refine ⟨decide_eq_true hlt', ?_⟩
      dsimp only [SPBaseSource.ineq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Weaken a `FarkasDeriv` into an extended path context `ctx ++ extra` with zero term overhead. -/
def FarkasDeriv.weaken {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l : CPLineq n}
    (d : FarkasDeriv cnf ctx l) (extra : List (CPLineq n)) :
    FarkasDeriv cnf (ctx ++ extra) l where
  terms := d.terms
  valid_terms := by
    rw [List.all_eq_true]
    intro p hp
    exact (spSource_weaken_valid ctx extra (List.all_eq_true.mp d.valid_terms p hp)).1
  combine_eq := by
    have heq : ∀ ts : List (Nat × SPBaseSource n),
        ts.all (fun p => p.2.isValid cnf ctx) = true →
        FarkasCert.combine (ctx ++ extra) ⟨ts⟩ = FarkasCert.combine ctx ⟨ts⟩ := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hts
          simp only [FarkasCert.combine, List.foldr_cons] at ih ⊢
          rw [(spSource_weaken_valid ctx extra hts.1).2, ih hts.2]
    rw [heq d.terms d.valid_terms, d.combine_eq]

/-- Derive the newly appended inequality `q` at the end of `ctx ++ [q]` in `1` term. -/
def FarkasDeriv.pathLast {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (q : CPLineq n) :
    FarkasDeriv cnf (ctx ++ [q]) q :=
  (FarkasDeriv.path cnf (ctx ++ [q]) (idx := ctx.length)
    (by rw [List.length_append, List.length_singleton]; omega)).cast (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some])

/-- Close a Stabbing Planes leaf directly from a `FarkasDeriv` of a contradiction inequality. -/
def FarkasDeriv.toLeaf {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l : CPLineq n}
    (d : FarkasDeriv cnf ctx l) : StabbingPlanesTree n :=
  .leaf ⟨d.terms⟩

/-- Validity of `FarkasDeriv.toLeaf` whenever `l.isContradiction = true`. -/
theorem FarkasDeriv.toLeaf_valid {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {l : CPLineq n}
    (d : FarkasDeriv cnf ctx l) (hcon : l.isContradiction = true) :
    d.toLeaf.isValid cnf ctx = true := by
  dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.isValid, FarkasCert.isValid]
  rw [d.valid_terms, d.combine_eq, hcon]; rfl

/-- Maximum weight bound predicate on a list of Farkas terms. -/
def TermsWeightLe {n : Nat} (W : Nat) (ts : List (Nat × SPBaseSource n)) : Prop :=
  ∀ p ∈ ts, p.1 ≤ W

/-- `TermsWeightLe` is monotone in `W`. -/
theorem TermsWeightLe.mono {n : Nat} {W₁ W₂ : Nat} (h : W₁ ≤ W₂)
    {ts : List (Nat × SPBaseSource n)} (hw : TermsWeightLe W₁ ts) : TermsWeightLe W₂ ts :=
  fun p hp => Nat.le_trans (hw p hp) h

/-- `TermsWeightLe` holds across list concatenation. -/
theorem TermsWeightLe.append {n : Nat} {W : Nat} {t₁ t₂ : List (Nat × SPBaseSource n)}
    (h₁ : TermsWeightLe W t₁) (h₂ : TermsWeightLe W t₂) : TermsWeightLe W (t₁ ++ t₂) := by
  intro p hp
  rcases List.mem_append.mp hp with hp' | hp'
  · exact h₁ p hp'
  · exact h₂ p hp'

/-- `TermsWeightLe` scales cleanly under `FarkasDeriv.scale`. -/
theorem TermsWeightLe.scale {n : Nat} {W k : Nat} {ts : List (Nat × SPBaseSource n)}
    (hw : TermsWeightLe W ts) :
    TermsWeightLe (k * W) (ts.map fun p => (k * p.1, p.2)) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Nat.mul_le_mul_left k (hw q hq)

/-- Tree-wide bound predicate for converting `(nodeCount, T, W, B)` directly into `spUnarySize`. -/
def TreeBounded {n : Nat} (B T W : Nat) : StabbingPlanesTree n → Prop
  | .leaf cert => cert.terms.length ≤ T ∧ TermsWeightLe W cert.terms
  | .branch q l r =>
      lineqUnaryWeight q ≤ B ∧ lineqUnaryWeight (negSlab q) ≤ B ∧
      TreeBounded B T W l ∧ TreeBounded B T W r

/-- `TreeBounded` is monotone in `(B, T, W)`. -/
theorem TreeBounded.mono {n : Nat} {B₁ B₂ T₁ T₂ W₁ W₂ : Nat}
    (hB : B₁ ≤ B₂) (hT : T₁ ≤ T₂) (hW : W₁ ≤ W₂) :
    ∀ {t : StabbingPlanesTree n}, TreeBounded B₁ T₁ W₁ t → TreeBounded B₂ T₂ W₂ t
  | .leaf _, ⟨ht, hw⟩ => ⟨Nat.le_trans ht hT, hw.mono hW⟩
  | .branch _ _ _, ⟨hq, hnq, hl, hr⟩ =>
      ⟨Nat.le_trans hq hB, Nat.le_trans hnq hB, hl.mono hB hT hW, hr.mono hB hT hW⟩

private theorem lineqUnaryWeight_boxNonneg {n : Nat} (v : Fin n) :
    lineqUnaryWeight (spBoxNonneg v) ≤ 2 := by
  have hll : (lineqLits (spBoxNonneg v)).length ≤ 1 := by
    dsimp only [lineqLits, spBoxNonneg]
    suffices ∀ (vs : List (Fin n)), vs.Nodup →
        (vs.flatMap fun w => coeffLits w (if w == v then (1 : Int) else 0)).length ≤ 1 from
      this (List.finRange n) (List.nodup_finRange n)
    intro vs hnd
    induction vs with
    | nil => exact Nat.zero_le 1
    | cons u us ih =>
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.length_append]
        by_cases huv : u = v
        · subst huv
          have h0 : (us.flatMap fun w => coeffLits w (if w == u then (1 : Int) else 0)).length = 0 := by
            have hnil : (us.flatMap fun w => coeffLits w (if w == u then (1 : Int) else 0)) = [] :=
              List.flatMap_eq_nil_iff.mpr fun w hw => by
                have hne : w ≠ u := fun h => hu_nin (h ▸ hw)
                simp [beq_false_of_ne hne, coeffLits]
            rw [hnil]; rfl
          have h1 : (coeffLits u (if u == u then (1 : Int) else 0)).length = 1 := by
            simp [beq_self_eq_true, coeffLits]
          omega
        · have h1 : (coeffLits u (if u == v then (1 : Int) else 0)).length = 0 := by
            simp [beq_false_of_ne huv, coeffLits]
          have hih := ih hus_nd
          omega
  have hsh : lineqShift (spBoxNonneg v) = 0 := by
    dsimp only [lineqShift, spBoxNonneg]
    suffices ∀ vs : List (Fin n), shiftSum (fun w => if w == v then (1 : Int) else 0) vs = 0 from
      this _
    intro vs; induction vs with
    | nil => rfl
    | cons u us ih => rw [shiftSum, ih]; cases (u == v) <;> simp [coeffShift]
  dsimp only [lineqUnaryWeight, spBoxNonneg] at hll hsh ⊢
  omega

private theorem lineqUnaryWeight_boxUpper {n : Nat} (v : Fin n) :
    lineqUnaryWeight (spBoxUpper v) ≤ 4 := by
  have hll : (lineqLits (spBoxUpper v)).length ≤ 1 := by
    dsimp only [lineqLits, spBoxUpper]
    suffices ∀ (vs : List (Fin n)), vs.Nodup →
        (vs.flatMap fun w => coeffLits w (if w == v then (-1 : Int) else 0)).length ≤ 1 from
      this (List.finRange n) (List.nodup_finRange n)
    intro vs hnd
    induction vs with
    | nil => exact Nat.zero_le 1
    | cons u us ih =>
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.length_append]
        by_cases huv : u = v
        · subst huv
          have h0 : (us.flatMap fun w => coeffLits w (if w == u then (-1 : Int) else 0)).length = 0 := by
            have hnil : (us.flatMap fun w => coeffLits w (if w == u then (-1 : Int) else 0)) = [] :=
              List.flatMap_eq_nil_iff.mpr fun w hw => by
                have hne : w ≠ u := fun h => hu_nin (h ▸ hw)
                simp [beq_false_of_ne hne, coeffLits]
            rw [hnil]; rfl
          have h1 : (coeffLits u (if u == u then (-1 : Int) else 0)).length = 1 := by
            simp [beq_self_eq_true, coeffLits]
          omega
        · have h1 : (coeffLits u (if u == v then (-1 : Int) else 0)).length = 0 := by
            simp [beq_false_of_ne huv, coeffLits]
          have hih := ih hus_nd
          omega
  have hsh : lineqShift (spBoxUpper v) ≤ 1 := by
    dsimp only [lineqShift, spBoxUpper]
    suffices ∀ (vs : List (Fin n)), vs.Nodup →
        shiftSum (fun w => if w == v then (-1 : Int) else 0) vs ≤ 1 from
      this (List.finRange n) (List.nodup_finRange n)
    intro vs hnd
    induction vs with
    | nil => exact Nat.zero_le 1
    | cons u us ih =>
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
        rw [shiftSum]
        by_cases huv : u = v
        · subst huv
          have h0 : ∀ xs : List (Fin n), u ∉ xs →
              shiftSum (fun w => if w == u then (-1 : Int) else 0) xs = 0 := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons a as iha =>
                intro ha_nin
                have hne : a ≠ u := fun h => ha_nin (h ▸ List.mem_cons_self)
                have hnin' : u ∉ as := fun h => ha_nin (List.mem_cons_of_mem _ h)
                rw [shiftSum, iha hnin']
                simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, coeffShift]; rfl
          rw [h0 us hu_nin]
          simp only [beq_self_eq_true, ↓reduceIte, coeffShift]; decide
        · have hih := ih hus_nd
          simp only [beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte]
          have hcs0 : coeffShift (0 : Int) = 0 := rfl
          rw [hcs0]; omega
  dsimp only [lineqUnaryWeight, spBoxUpper] at hll hsh ⊢
  omega

/-- Bound `lineqUnaryWeight l` whenever every coefficient and `|l.rhs|` are bounded. -/
theorem lineqUnaryWeight_le_of_bounds {n : Nat} (l : CPLineq n) (C R : Nat)
    (hc : ∀ v : Fin n, (l.coeffs v).natAbs ≤ C) (hr : l.rhs.natAbs ≤ R) :
    lineqUnaryWeight l ≤ 2 * (n * C) + R + 1 := by
  have hll : (lineqLits l).length ≤ n * C := by
    dsimp only [lineqLits]
    suffices ∀ vs : List (Fin n),
        (vs.flatMap fun v => coeffLits v (l.coeffs v)).length ≤ vs.length * C by
      have h := this (List.finRange n); rwa [List.length_finRange] at h
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hlen : (coeffLits v (l.coeffs v)).length ≤ C := by
          have hv := hc v
          dsimp only [coeffLits]
          split <;> simp only [List.length_replicate] <;> omega
        omega
  have hsh : lineqShift l ≤ n * C := by
    dsimp only [lineqShift]
    suffices ∀ vs : List (Fin n), shiftSum l.coeffs vs ≤ vs.length * C by
      have h := this (List.finRange n); rwa [List.length_finRange] at h
    intro vs
    induction vs with
    | nil => simp [shiftSum]
    | cons v vs ih =>
        rw [shiftSum, List.length_cons, Nat.succ_mul]
        have hcs : coeffShift (l.coeffs v) ≤ C := by
          have hv := hc v
          dsimp only [coeffShift]
          split <;> omega
        omega
  dsimp only [lineqUnaryWeight]
  omega

/-- Bound `lineqUnaryWeight (clauseToCPLineq c)` in terms of `c.length`. -/
theorem lineqUnaryWeight_clause_le {n : Nat} (c : Clause n) :
    lineqUnaryWeight (clauseToCPLineq c) ≤ 2 * (n * c.length) + c.length + 2 := by
  refine lineqUnaryWeight_le_of_bounds (clauseToCPLineq c) c.length (c.length + 1) ?_ ?_
  · intro v
    dsimp only [clauseToCPLineq]
    induction c with
    | nil => simp [intSum_nil]
    | cons l ls ih =>
        rw [intSum_cons, List.length_cons]
        have h1 : (if l.var == v then if l.sign then (1 : Int) else -1 else 0).natAbs ≤ 1 := by
          cases (l.var == v) <;> cases l.sign <;> decide
        omega
  · dsimp only [clauseToCPLineq]
    have hneg : (intSum c (fun l => if l.sign then (0 : Int) else 1)).natAbs ≤ c.length := by
      induction c with
      | nil => simp [intSum_nil]
      | cons l ls ih =>
          rw [intSum_cons, List.length_cons]
          cases l.sign <;> simp <;> omega
    omega

/-- **Master Unary-Weight Transfer Lemma (`spTree_unarySize_le`):**
Bounds `t.unarySize ctx` uniformly from `TreeBounded B T W t` and clause/context weight `≤ B`. -/
theorem spTree_unarySize_le {n : Nat} {cnf : CNF n} {B T W : Nat} (hB4 : 4 ≤ B)
    (hcnfB : ∀ c ∈ cnf, lineqUnaryWeight (clauseToCPLineq c) ≤ B) :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      (∀ l ∈ ctx, lineqUnaryWeight l ≤ B) →
      TreeBounded B T W t →
      t.unarySize ctx ≤ t.nodeCount * ((T + 1) * ((W + 1) * (B + 1) + 1) + 2 * B + 2)
  | .leaf cert, ctx, hv, hctxB, ⟨hT, hW⟩ => by
      rcases cert with ⟨terms⟩
      dsimp only [StabbingPlanesTree.isValid, FarkasCert.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hcert_u : ∀ ts : List (Nat × SPBaseSource n),
          ts.all (fun p => p.2.isValid cnf ctx) = true →
          TermsWeightLe W ts →
          (FarkasCert.mk ts).unaryWeight ctx ≤ ts.length * ((W + 1) * (B + 1) + 1) + 1 := by
        intro ts hts htw
        induction ts with
        | nil => simp [FarkasCert.unaryWeight]
        | cons p ps ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hts
            have hpw : p.1 ≤ W := htw p List.mem_cons_self
            have hps_w : TermsWeightLe W ps := fun x hx => htw x (List.mem_cons_of_mem _ hx)
            have hih := ih hts.2 hps_w
            have hsrcB : lineqUnaryWeight (p.2.ineq ctx) ≤ B := by
              cases hsrc : p.2 with
              | boxNonneg v =>
                  dsimp only [SPBaseSource.ineq]
                  have := lineqUnaryWeight_boxNonneg v; omega
              | boxUpper v =>
                  dsimp only [SPBaseSource.ineq]
                  have := lineqUnaryWeight_boxUpper v; omega
              | clause c =>
                  rw [hsrc] at hts
                  exact hcnfB c (of_decide_eq_true hts.1)
              | path idx =>
                  rw [hsrc] at hts
                  have hlt : idx < ctx.length := of_decide_eq_true hts.1
                  dsimp only [SPBaseSource.ineq]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                  exact hctxB _ (List.getElem_mem hlt)
            have hmul : (p.1 + 1) * (lineqUnaryWeight (p.2.ineq ctx) + 1) ≤ (W + 1) * (B + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hsm : (ps.length + 1) * ((W + 1) * (B + 1) + 1) =
                ps.length * ((W + 1) * (B + 1) + 1) + ((W + 1) * (B + 1) + 1) := Nat.succ_mul _ _
            simp only [FarkasCert.unaryWeight, List.foldr_cons, List.length_cons] at hih ⊢
            omega
      have hc := hcert_u terms hv.1 hW
      have hTm : terms.length * ((W + 1) * (B + 1) + 1) ≤ T * ((W + 1) * (B + 1) + 1) :=
        Nat.mul_le_mul_right ((W + 1) * (B + 1) + 1) hT
      dsimp only [StabbingPlanesTree.unarySize, StabbingPlanesTree.nodeCount]
      rw [Nat.one_mul, Nat.succ_mul]
      have hB0 : 1 ≤ ((W + 1) * (B + 1) + 1) := by omega
      omega
  | .branch q l r, ctx, hv, hctxB, ⟨hqB, hnqB, hbl, hbr⟩ => by
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      have hctxL : ∀ x ∈ ctx ++ [q], lineqUnaryWeight x ≤ B := fun x hx => by
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hctxB x hx'
        · rw [List.mem_singleton.mp hx']; exact hqB
      have hctxR : ∀ x ∈ ctx ++ [negSlab q], lineqUnaryWeight x ≤ B := fun x hx => by
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hctxB x hx'
        · rw [List.mem_singleton.mp hx']; exact hnqB
      have ihl := spTree_unarySize_le hB4 hcnfB l (ctx ++ [q]) hv.1 hctxL hbl
      have ihr := spTree_unarySize_le hB4 hcnfB r (ctx ++ [negSlab q]) hv.2 hctxR hbr
      dsimp only [StabbingPlanesTree.unarySize, StabbingPlanesTree.nodeCount]
      let K := (T + 1) * ((W + 1) * (B + 1) + 1) + 2 * B + 2
      change lineqUnaryWeight q + lineqUnaryWeight (negSlab q) +
          l.unarySize (ctx ++ [q]) + r.unarySize (ctx ++ [negSlab q]) + 1 ≤
        (1 + l.nodeCount + r.nodeCount) * K
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      dsimp only [K] at ihl ihr ⊢
      omega

/-- Sum of `c v` over a list `vs : List (Fin n)`. -/
def finNatSum {n : Nat} (c : Fin n → Nat) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => c v + finNatSum c vs

/-- Derive `∑_{v ∈ vs} c_v x_v ≥ 0` over a duplicate-free list `vs` (`≤ vs.length` terms). -/
def farkasBoxLowerAux {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (c : Fin n → Nat) :
    ∀ (vs : List (Fin n)), vs.Nodup →
      FarkasDeriv cnf ctx ⟨fun w => if w ∈ vs then (c w : Int) else 0, 0⟩
  | [], _ =>
      (FarkasDeriv.zero cnf ctx).cast (by apply cplineq_ext <;> simp [CPLineq.zero])
  | v :: vs, hnd =>
      let hpair := List.nodup_cons.mp hnd
      let dHead := (FarkasDeriv.boxNonneg cnf ctx v).scale (c v)
      let dTail := farkasBoxLowerAux cnf ctx c vs hpair.2
      (dHead.add dTail).cast (by
        apply cplineq_ext
        · intro w
          dsimp only [CPLineq.add, CPLineq.scale, spBoxNonneg]
          by_cases hwv : w = v
          · subst hwv
            have hbeq : (w == w) = true := beq_self_eq_true w
            simp [hbeq, hpair.1]
          · have hbeq : (w == v) = false := beq_false_of_ne hwv
            simp [hbeq, hwv]
        · dsimp only [CPLineq.add, CPLineq.scale, spBoxNonneg]; omega)

/-- Term-count and weight bounds for `farkasBoxLowerAux`. -/
theorem farkasBoxLowerAux_bounds {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    (c : Fin n → Nat) (W : Nat) (hW : ∀ v, c v ≤ W) :
    ∀ (vs : List (Fin n)) (hnd : vs.Nodup),
      (farkasBoxLowerAux cnf ctx c vs hnd).terms.length = vs.length ∧
      TermsWeightLe W (farkasBoxLowerAux cnf ctx c vs hnd).terms
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | v :: vs, hnd => by
      have hpair := List.nodup_cons.mp hnd
      obtain ⟨hlen, hw⟩ := farkasBoxLowerAux_bounds cnf ctx c W hW vs hpair.2
      dsimp only [farkasBoxLowerAux, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.scale,
        FarkasDeriv.boxNonneg]
      refine ⟨by simp [hlen], ?_⟩
      apply TermsWeightLe.append
      · intro p hp
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
        subst hp; simpa using hW v
      · exact hw

/-- Derive `∑_v c_v x_v ≥ 0` over all `Fin n` (`n` terms, weights `c v`). -/
def farkasBoxLower {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (c : Fin n → Nat) :
    FarkasDeriv cnf ctx ⟨fun w => (c w : Int), 0⟩ :=
  (farkasBoxLowerAux cnf ctx c (List.finRange n) (List.nodup_finRange n)).cast (by
    apply cplineq_ext
    · intro w; simp [List.mem_finRange]
    · rfl)

/-- Term-count and weight bounds for `farkasBoxLower`. -/
theorem farkasBoxLower_bounds {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    (c : Fin n → Nat) (W : Nat) (hW : ∀ v, c v ≤ W) :
    (farkasBoxLower cnf ctx c).terms.length = n ∧
    TermsWeightLe W (farkasBoxLower cnf ctx c).terms := by
  obtain ⟨hl, hw⟩ := farkasBoxLowerAux_bounds cnf ctx c W hW (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hl
  exact ⟨hl, hw⟩

/-- Derive `-∑_{v ∈ vs} c_v x_v ≥ -(∑_{v ∈ vs} c_v)` over a duplicate-free list `vs`. -/
def farkasBoxUpperAux {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (c : Fin n → Nat) :
    ∀ (vs : List (Fin n)), vs.Nodup →
      FarkasDeriv cnf ctx ⟨fun w => if w ∈ vs then -(c w : Int) else 0, -(finNatSum c vs : Int)⟩
  | [], _ =>
      (FarkasDeriv.zero cnf ctx).cast (by apply cplineq_ext <;> simp [CPLineq.zero, finNatSum])
  | v :: vs, hnd =>
      let hpair := List.nodup_cons.mp hnd
      let dHead := (FarkasDeriv.boxUpper cnf ctx v).scale (c v)
      let dTail := farkasBoxUpperAux cnf ctx c vs hpair.2
      (dHead.add dTail).cast (by
        apply cplineq_ext
        · intro w
          dsimp only [CPLineq.add, CPLineq.scale, spBoxUpper]
          by_cases hwv : w = v
          · subst hwv
            have hbeq : (w == w) = true := beq_self_eq_true w
            simp [hbeq, hpair.1]
          · have hbeq : (w == v) = false := beq_false_of_ne hwv
            simp [hbeq, hwv]
        · dsimp only [CPLineq.add, CPLineq.scale, spBoxUpper, finNatSum]; omega)

/-- Term-count and weight bounds for `farkasBoxUpperAux`. -/
theorem farkasBoxUpperAux_bounds {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    (c : Fin n → Nat) (W : Nat) (hW : ∀ v, c v ≤ W) :
    ∀ (vs : List (Fin n)) (hnd : vs.Nodup),
      (farkasBoxUpperAux cnf ctx c vs hnd).terms.length = vs.length ∧
      TermsWeightLe W (farkasBoxUpperAux cnf ctx c vs hnd).terms
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | v :: vs, hnd => by
      have hpair := List.nodup_cons.mp hnd
      obtain ⟨hlen, hw⟩ := farkasBoxUpperAux_bounds cnf ctx c W hW vs hpair.2
      dsimp only [farkasBoxUpperAux, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.scale,
        FarkasDeriv.boxUpper]
      refine ⟨by simp [hlen], ?_⟩
      apply TermsWeightLe.append
      · intro p hp
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
        subst hp; simpa using hW v
      · exact hw

/-- Derive `-∑_v c_v x_v ≥ -(∑_v c_v)` over all `Fin n` (`n` terms, weights `c v`). -/
def farkasBoxUpper {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) (c : Fin n → Nat) :
    FarkasDeriv cnf ctx ⟨fun w => -(c w : Int), -(finNatSum c (List.finRange n) : Int)⟩ :=
  (farkasBoxUpperAux cnf ctx c (List.finRange n) (List.nodup_finRange n)).cast (by
    apply cplineq_ext
    · intro w; simp [List.mem_finRange]
    · rfl)

/-- Term-count and weight bounds for `farkasBoxUpper`. -/
theorem farkasBoxUpper_bounds {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    (c : Fin n → Nat) (W : Nat) (hW : ∀ v, c v ≤ W) :
    (farkasBoxUpper cnf ctx c).terms.length = n ∧
    TermsWeightLe W (farkasBoxUpper cnf ctx c).terms := by
  obtain ⟨hl, hw⟩ := farkasBoxUpperAux_bounds cnf ctx c W hW (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hl
  exact ⟨hl, hw⟩

/-- **Generic Balanced Binary Search in Stabbing Planes (`spBinarySearch`):**
Given `lo ≤ a · x ≤ lo + width` certified by `(dLo, dHi)` in an extension `ctx0 ++ extra` and a
continuation `cont` that closes every exact-value leaf `a · x = k` (`lo0 ≤ k ≤ lo0 + width0`),
constructs a balanced `SP` tree of depth `≤ Nat.log 2 (width + 1) + 1 + D` and leaf count
`≤ (width + 1) * L`. -/
theorem spBinarySearch {n : Nat} {cnf : CNF n} (a : Fin n → Int)
    (B D L T_in T_tree W_in W_tree : Nat) (ctx0 : List (CPLineq n))
    (lo0 : Int) (width0 : Nat)
    (hQ : ∀ (k : Int), lo0 ≤ k → k ≤ lo0 + (width0 : Int) →
      lineqUnaryWeight ⟨a, k⟩ ≤ B ∧ lineqUnaryWeight (negSlab ⟨a, k⟩) ≤ B)
    (cont : ∀ (extra : List (CPLineq n)) (k : Int),
      lo0 ≤ k → k ≤ lo0 + (width0 : Int) →
      (dLo : FarkasDeriv cnf (ctx0 ++ extra) ⟨a, k⟩) →
      (dHi : FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -k⟩) →
      dLo.terms.length ≤ T_in → dHi.terms.length ≤ T_in →
      TermsWeightLe W_in dLo.terms → TermsWeightLe W_in dHi.terms →
      ∃ t : StabbingPlanesTree n,
        t.isValid cnf (ctx0 ++ extra) = true ∧ t.depth ≤ D ∧ t.leaves ≤ L ∧
        TreeBounded B T_tree W_tree t) :
    ∀ (width : Nat) (lo : Int) (extra : List (CPLineq n)),
      lo0 ≤ lo → lo + (width : Int) ≤ lo0 + (width0 : Int) →
      (dLo : FarkasDeriv cnf (ctx0 ++ extra) ⟨a, lo⟩) →
      (dHi : FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -(lo + (width : Int))⟩) →
      dLo.terms.length ≤ T_in → dHi.terms.length ≤ T_in →
      TermsWeightLe W_in dLo.terms → TermsWeightLe W_in dHi.terms →
      1 ≤ T_in → 1 ≤ W_in →
      ∃ t : StabbingPlanesTree n,
        t.isValid cnf (ctx0 ++ extra) = true ∧
        t.depth ≤ (if width = 0 then 0 else Nat.log 2 width + 1) + D ∧
        t.leaves ≤ (width + 1) * L ∧
        TreeBounded B T_tree W_tree t := by
  intro width
  induction width using Nat.strong_induction_on with
  | h width ih =>
      intro lo extra hlo_ge hhi_le dLo dHi hdLo_len hdHi_len hdLo_w hdHi_w hT1 hW1
      if hw0 : width = 0 then
        subst hw0
        let dHi' : FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -lo⟩ :=
          dHi.cast (by apply cplineq_ext; intro _; rfl; simp)
        obtain ⟨t, hv, hdp, hlv, hbd⟩ :=
          cont extra lo hlo_ge (by simp at hhi_le; omega) dLo dHi' hdLo_len hdHi_len hdLo_w hdHi_w
        refine ⟨t, hv, by simpa using hdp, by simpa using hlv, hbd⟩
      else
        let half := width / 2
        let mid : Int := lo + (half : Int) + 1
        let wL : Nat := width - (half + 1)
        let wR : Nat := half
        have hwL_lt : wL < width := by dsimp only [wL, half]; omega
        have hwR_lt : wR < width := by dsimp only [wR, half]; omega
        have hmid_hi : mid + (wL : Int) = lo + (width : Int) := by
          dsimp only [mid, wL, half]; omega
        let q : CPLineq n := ⟨a, mid⟩
        have hqB := hQ mid (by dsimp only [mid, half]; omega)
          (by dsimp only [mid, half]; omega)
        -- Left branch: `a · x ≥ mid` (`mid ≤ a · x ≤ lo + width`)
        have hctxL_eq : (ctx0 ++ extra) ++ [q] = ctx0 ++ (extra ++ [q]) := List.append_assoc _ _ _
        let dLoL : FarkasDeriv cnf (ctx0 ++ (extra ++ [q])) ⟨a, mid⟩ :=
          (FarkasDeriv.pathLast cnf (ctx0 ++ extra) q).castCtx hctxL_eq
        let dHiL : FarkasDeriv cnf (ctx0 ++ (extra ++ [q])) ⟨fun v => -a v, -(mid + (wL : Int))⟩ :=
          ((dHi.weaken [q]).cast (by apply cplineq_ext; intro _; rfl; rw [hmid_hi])).castCtx hctxL_eq
        have hdLoL_len : dLoL.terms.length ≤ T_in := by
          dsimp only [dLoL, FarkasDeriv.castCtx, FarkasDeriv.pathLast, FarkasDeriv.cast,
            FarkasDeriv.path]
          simpa using hT1
        have hdLoL_w : TermsWeightLe W_in dLoL.terms := fun p hp => by
          dsimp only [dLoL, FarkasDeriv.castCtx, FarkasDeriv.pathLast, FarkasDeriv.cast,
            FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW1
        obtain ⟨tL, hvL, hdpL, hlvL, hbdL⟩ :=
          ih wL hwL_lt mid (extra ++ [q]) (by dsimp only [mid, half]; omega) (by omega)
            dLoL dHiL hdLoL_len hdHi_len hdLoL_w hdHi_w hT1 hW1
        -- Right branch: `-a · x ≥ 1 - mid` (`lo ≤ a · x ≤ lo + wR`)
        have hctxR_eq : (ctx0 ++ extra) ++ [negSlab q] = ctx0 ++ (extra ++ [negSlab q]) :=
          List.append_assoc _ _ _
        let dLoR : FarkasDeriv cnf (ctx0 ++ (extra ++ [negSlab q])) ⟨a, lo⟩ :=
          (dLo.weaken [negSlab q]).castCtx hctxR_eq
        let dHiR : FarkasDeriv cnf (ctx0 ++ (extra ++ [negSlab q]))
            ⟨fun v => -a v, -(lo + (wR : Int))⟩ :=
          ((FarkasDeriv.pathLast cnf (ctx0 ++ extra) (negSlab q)).cast (by
            apply cplineq_ext
            · intro _; rfl
            · dsimp only [negSlab, q, mid, wR, half]; omega)).castCtx hctxR_eq
        have hdHiR_len : dHiR.terms.length ≤ T_in := by
          dsimp only [dHiR, FarkasDeriv.castCtx, FarkasDeriv.pathLast, FarkasDeriv.cast,
            FarkasDeriv.path]
          simpa using hT1
        have hdHiR_w : TermsWeightLe W_in dHiR.terms := fun p hp => by
          dsimp only [dHiR, FarkasDeriv.castCtx, FarkasDeriv.pathLast, FarkasDeriv.cast,
            FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW1
        obtain ⟨tR, hvR, hdpR, hlvR, hbdR⟩ :=
          ih wR hwR_lt lo (extra ++ [negSlab q]) hlo_ge (by dsimp only [wR, half]; omega)
            dLoR dHiR hdLo_len hdHiR_len hdLo_w hdHiR_w hT1 hW1
        refine ⟨.branch q tL tR, ?_, ?_, ?_, ⟨hqB.1, hqB.2, hbdL, hbdR⟩⟩
        · dsimp only [StabbingPlanesTree.isValid]
          rw [hctxL_eq, hctxR_eq, hvL, hvR]; rfl
        · dsimp only [StabbingPlanesTree.depth]
          have hlog_step : ∀ m : Nat, m ≤ width / 2 →
              (if m = 0 then 0 else Nat.log 2 m + 1) + 1 ≤ Nat.log 2 width + 1 := by
            intro m hm
            if hm0 : m = 0 then
              simp [hm0]
            else
              simp only [hm0, ↓reduceIte]
              have h2m : 2 * m ≤ width := by omega
              have hlt : Nat.log 2 m + 1 ≤ Nat.log 2 width := by
                rw [← log2_two_mul hm0]
                exact Nat.log_mono_right h2m
              omega
          have hL_d := hlog_step wL (by dsimp only [wL, half]; omega)
          have hR_d := hlog_step wR (by dsimp only [wR, half]; omega)
          simp only [hw0, ↓reduceIte]
          omega
        · dsimp only [StabbingPlanesTree.leaves]
          have hsum_w : (wL + 1) + (wR + 1) = width + 1 := by dsimp only [wL, wR, half]; omega
          rw [← hsum_w, Nat.add_mul]
          exact Nat.add_le_add hlvL hlvR

/-! ## Section 2: Balanced `O(n ^ 3)`-Size, `O(log n)`-Depth `SP` Refutation of `PHP_n` -/

/-- Sum of `p_{i, j}` over all pigeons `i` and holes `j ∈ J` with RHS `|J| + 1`. -/
def phpHoleSumIneq (n : Nat) (J : List (Fin n)) : CPLineq ((n + 1) * n) :=
  ⟨fun v => if (decodePhpVar n v).2 ∈ J then 1 else 0, (J.length : Int) + 1⟩

/-- Sum of `p_{i, j}` over a fixed hole `j` and pigeons `i ∈ I` with RHS `r`. -/
def phpPigeonSumIneq (n : Nat) (j : Fin n) (I : List (Fin (n + 1))) (r : Int) :
    CPLineq ((n + 1) * n) :=
  ⟨fun v => if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1 ∈ I then 1 else 0, r⟩

private theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      dsimp only [decodePhpVar, phpVar]
      ext
      · dsimp only
        rw [Nat.mul_comm i.val (m + 1), Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · dsimp only
        rw [Nat.mul_comm i.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem phpVar_decodePhpVar (n : Nat) (v : Fin ((n + 1) * n)) :
    phpVar n (decodePhpVar n v).1 (decodePhpVar n v).2 = v := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ v.isLt)
  | succ m =>
      ext
      dsimp only [phpVar, decodePhpVar]
      have hdm := Nat.div_add_mod v.val (m + 1)
      rw [Nat.mul_comm] at hdm
      exact hdm

private theorem clauseToCPLineq_phpTotality (n : Nat) (i : Fin (n + 1)) :
    clauseToCPLineq (phpTotalityClause n i) =
      ⟨fun v => if (decodePhpVar n v).1 = i then 1 else 0, 1⟩ := by
  apply cplineq_ext
  · intro v
    dsimp only [clauseToCPLineq, phpTotalityClause]
    rw [intSum_map]
    have hnd := List.nodup_finRange n
    by_cases hi : (decodePhpVar n v).1 = i
    · simp only [hi, ↓reduceIte]
      have hsingle : intSum (List.finRange n)
          (fun j => if phpVar n i j == v then (1 : Int) else 0) = 1 := by
        have hv_eq : phpVar n i (decodePhpVar n v).2 = v := by
          rw [← hi]; exact phpVar_decodePhpVar n v
        have h1 : ∀ j ∈ List.finRange n, j ≠ (decodePhpVar n v).2 →
            (if phpVar n i j == v then (1 : Int) else 0) = 0 := fun j _ hne => by
          have hne_v : phpVar n i j ≠ v := fun heq => by
            have := congrArg (decodePhpVar n) heq
            rw [decodePhpVar_phpVar] at this
            exact hne (congrArg Prod.snd this)
          simp [beq_false_of_ne hne_v]
        have hsum := intSum_congr (l := List.finRange n)
          (f := fun j => if phpVar n i j == v then (1 : Int) else 0)
          (g := fun j => if j = (decodePhpVar n v).2 then (1 : Int) else 0)
          (fun j hj => by
            by_cases hjv : j = (decodePhpVar n v).2
            · subst hjv; simp [hv_eq]
            · rw [h1 j hj hjv]; simp [hjv])
        rw [hsum]
        suffices ∀ (js : List (Fin n)) (t : Fin n), js.Nodup → t ∈ js →
            intSum js (fun j => if j = t then (1 : Int) else 0) = 1 from
          this (List.finRange n) (decodePhpVar n v).2 hnd (List.mem_finRange _)
        intro js t hjnd ht
        induction js with
        | nil => cases ht
        | cons x xs ih =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hjnd
            rw [intSum_cons]
            rcases List.mem_cons.mp ht with htx | ht'
            · subst htx
              have h0 : intSum xs (fun j => if j = t then (1 : Int) else 0) = 0 := by
                have hz : intSum xs (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
                exact (intSum_congr fun j hj => by
                  have hne : j ≠ t := fun h => hx_nin (h ▸ hj)
                  simp [hne]).trans hz
              simp [h0]
            · have hne : x ≠ t := fun h => hx_nin (h ▸ ht')
              simp [hne, ih hxs_nd ht']
      exact hsingle
    · simp only [hi, ↓reduceIte]
      have hz : intSum (List.finRange n) (fun _ => (0 : Int)) = 0 := by
        rw [intSum_const, Int.mul_zero]
      exact (intSum_congr fun j _ => by
        have hne : phpVar n i j ≠ v := fun heq => by
          have := congrArg (decodePhpVar n) heq
          rw [decodePhpVar_phpVar] at this
          exact hi (congrArg Prod.fst this).symm
        simp [beq_false_of_ne hne]).trans hz
  · dsimp only [clauseToCPLineq, phpTotalityClause]
    rw [intSum_map]
    simp only [↓reduceIte]
    have hz : intSum (List.finRange n) (fun _ => (0 : Int)) = 0 := by
      rw [intSum_const, Int.mul_zero]
    rw [hz]; omega

private theorem clauseToCPLineq_phpInjectivity (n : Nat) {i₁ i₂ : Fin (n + 1)}
    (hne : i₁ ≠ i₂) (j : Fin n) :
    clauseToCPLineq (phpInjectivityClause n i₁ i₂ j) =
      ⟨fun v => if v = phpVar n i₁ j ∨ v = phpVar n i₂ j then -1 else 0, -1⟩ := by
  have hv_ne : phpVar n i₁ j ≠ phpVar n i₂ j := fun h => hne (phpVar_inj h).1
  apply cplineq_ext
  · intro v
    dsimp only [clauseToCPLineq, phpInjectivityClause]
    rw [intSum_cons, intSum_cons, intSum_nil]
    by_cases h1 : v = phpVar n i₁ j
    · subst h1
      have h2 : (phpVar n i₂ j == phpVar n i₁ j) = false := beq_false_of_ne hv_ne.symm
      simp [beq_self_eq_true, h2]
    · by_cases h2 : v = phpVar n i₂ j
      · subst h2
        have h1' : (phpVar n i₁ j == phpVar n i₂ j) = false := beq_false_of_ne hv_ne
        simp [beq_self_eq_true, h1']
      · have h1' : (phpVar n i₁ j == v) = false := beq_false_of_ne (fun h => h1 h.symm)
        have h2' : (phpVar n i₂ j == v) = false := beq_false_of_ne (fun h => h2 h.symm)
        simp [h1, h2, h1', h2']
  · dsimp only [clauseToCPLineq, phpInjectivityClause]
    rw [intSum_cons, intSum_cons, intSum_nil]; simp

private def phpInjectivityDeriv (n : Nat) (ctx : List (CPLineq ((n + 1) * n)))
    {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) (j : Fin n) :
    FarkasDeriv (phpCNF n) ctx
      ⟨fun v => if v = phpVar n i₁ j ∨ v = phpVar n i₂ j then -1 else 0, -1⟩ :=
  if hlt : i₁.val < i₂.val then
    (FarkasDeriv.clause ctx (phpInjectivityClause_mem_phpCNF hlt j)).cast
      (clauseToCPLineq_phpInjectivity n hne j)
  else
    have hgt : i₂.val < i₁.val := by
      have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
      omega
    (FarkasDeriv.clause ctx (phpInjectivityClause_mem_phpCNF hgt j)).cast (by
      rw [clauseToCPLineq_phpInjectivity n hne.symm j]
      apply cplineq_ext
      · intro v; simp [or_comm]
      · rfl)

private theorem phpInjectivityDeriv_terms (n : Nat) (ctx : List (CPLineq ((n + 1) * n)))
    {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) (j : Fin n) :
    (phpInjectivityDeriv n ctx hne j).terms.length = 1 := by
  dsimp only [phpInjectivityDeriv]
  split <;> rfl

private def phpRootDerivAux (n : Nat) (ctx : List (CPLineq ((n + 1) * n))) :
    ∀ (is : List (Fin (n + 1))), is.Nodup →
      FarkasDeriv (phpCNF n) ctx
        ⟨fun v => if (decodePhpVar n v).1 ∈ is then 1 else 0, (is.length : Int)⟩
  | [], _ =>
      (FarkasDeriv.zero (phpCNF n) ctx).cast (by apply cplineq_ext <;> simp [CPLineq.zero])
  | i :: is, hnd =>
      let hpair := List.nodup_cons.mp hnd
      let dHead := (FarkasDeriv.clause ctx (phpTotalityClause_mem_phpCNF n i)).cast
        (clauseToCPLineq_phpTotality n i)
      let dTail := phpRootDerivAux n ctx is hpair.2
      (dHead.add dTail).cast (by
        apply cplineq_ext
        · intro v
          dsimp only [CPLineq.add]
          by_cases hvi : (decodePhpVar n v).1 = i
          · simp [hvi, hpair.1]
          · simp [hvi]
        · dsimp only [CPLineq.add, List.length_cons]
          rw [Int.natCast_succ]; omega)

private theorem phpRootDerivAux_terms {n : Nat} (ctx : List (CPLineq ((n + 1) * n))) :
    ∀ (is : List (Fin (n + 1))) (hnd : is.Nodup),
      (phpRootDerivAux n ctx is hnd).terms.length = is.length
  | [], _ => rfl
  | _ :: is, hnd => by
      dsimp only [phpRootDerivAux, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.clause]
      simp [phpRootDerivAux_terms ctx is (List.nodup_cons.mp hnd).2]

/-- Root `PHP_n` derivation: `∑_{i, j} p_{i, j} ≥ n + 1` from the `n + 1` totality clauses. -/
private def phpRootDeriv (n : Nat) :
    FarkasDeriv (phpCNF n) [] (phpHoleSumIneq n (List.finRange n)) :=
  (phpRootDerivAux n [] (List.finRange (n + 1)) (List.nodup_finRange (n + 1))).cast (by
    apply cplineq_ext
    · intro v; dsimp only [phpHoleSumIneq]; simp [List.mem_finRange]
    · dsimp only [phpHoleSumIneq]; rw [List.length_finRange, List.length_finRange]
      rw [Int.natCast_succ])

/-- Helper: given `∑_{i ∈ I} p_{i, j} ≥ 2` (`2 ≤ |I|`), refute `phpCNF n` in depth
`≤ 2 * Nat.log 2 (|I| - 1) + 4` and exact leaf bound `≤ |I| * (|I| - 1) / 2 + |I|`. -/
private theorem phpRefuteHole (n : Nat) (j : Fin n) :
    ∀ (k : Nat) (I : List (Fin (n + 1))), I.length = k → I.Nodup → 2 ≤ k →
      ∀ (ctx : List (CPLineq ((n + 1) * n)))
        (dI : FarkasDeriv (phpCNF n) ctx (phpPigeonSumIneq n j I 2)),
        dI.terms.length ≤ n + 2 + ctx.length →
        ∃ t : StabbingPlanesTree ((n + 1) * n),
          t.isValid (phpCNF n) ctx = true ∧
          t.depth ≤ 2 * (Nat.log 2 (k - 1) + 1) + 2 ∧
          t.leaves ≤ k * (k - 1) / 2 + k ∧
          t.totalFarkasTerms ≤ (k * (k - 1) / 2 + k) *
            (2 * (n + 4 + ctx.length + 2 * (Nat.log 2 (k - 1) + 1) + 2)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro I hlen hnd hk2 ctx dI hdI_len
      if hk_eq : k = 2 then
        subst hk_eq
        rcases I with _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩
        · simp at hlen
        · simp at hlen
        · have hne : i₁ ≠ i₂ := by
            intro heq; subst heq
            exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
          let dInj := phpInjectivityDeriv n ctx hne j
          let dBot := dI.add dInj
          have hcon : ((phpPigeonSumIneq n j [i₁, i₂] 2).add
              ⟨fun v => if v = phpVar n i₁ j ∨ v = phpVar n i₂ j then -1 else 0, -1⟩).isContradiction = true := by
            dsimp only [CPLineq.isContradiction, CPLineq.add, phpPigeonSumIneq]
            rw [Bool.and_eq_true]
            refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr ?_, decide_eq_true (by omega)⟩
            by_cases h1 : v = phpVar n i₁ j
            · subst h1; simp [decodePhpVar_phpVar]
            · by_cases h2 : v = phpVar n i₂ j
              · subst h2; simp [decodePhpVar_phpVar]
              · have hno : ¬ ((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1 ∈ [i₁, i₂]) := by
                  rintro ⟨hjv, hmem⟩
                  rcases List.mem_cons.mp hmem with h1' | h2'
                  · apply h1; rw [← phpVar_decodePhpVar n v, h1', hjv]
                  · apply h2; rw [← phpVar_decodePhpVar n v, List.mem_singleton.mp h2', hjv]
                simp only [h1, h2, or_self, ↓reduceIte, hno]; rfl
          refine ⟨dBot.toLeaf, dBot.toLeaf_valid hcon, Nat.zero_le _,
            by dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.leaves]; omega, ?_⟩
          dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.totalFarkasTerms, dBot, FarkasDeriv.add]
          rw [List.length_append, phpInjectivityDeriv_terms]
          omega
        · simp at hlen
      else
        have hk3 : 3 ≤ k := by omega
        let half := k / 2
        let I₁ := I.take half
        let I₂ := I.drop half
        have hI_eq : I = I₁ ++ I₂ := (List.take_append_drop half I).symm
        have hnd_app : (I₁ ++ I₂).Nodup := hI_eq ▸ hnd
        have hnd1 : I₁.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : I₂.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ x ∈ I₁, x ∉ I₂ := fun x hx hx2 => (List.nodup_append.mp hnd_app).2.2 x hx x hx2 rfl
        have hlen1 : I₁.length = half := by dsimp only [I₁]; rw [List.length_take]; omega
        have hlen2 : I₂.length = k - half := by dsimp only [I₂]; rw [List.length_drop]; omega
        have h1_lt : half < k := by dsimp only [half]; omega
        have h2_lt : k - half < k := by dsimp only [half]; omega
        have h1_ge1 : 1 ≤ half := by dsimp only [half]; omega
        have h2_ge2 : 2 ≤ k - half := by dsimp only [half]; omega
        -- Query 1: `∑_{I₁} p_{i,j} ≥ 2`
        let q₁ := phpPigeonSumIneq n j I₁ 2
        let ctxL := ctx ++ [q₁]
        let ctxR := ctx ++ [negSlab q₁]
        -- Left child of q₁: `∑_{I₁} ≥ 2`
        have hLeft : ∃ tL : StabbingPlanesTree ((n + 1) * n),
            tL.isValid (phpCNF n) ctxL = true ∧
            tL.depth ≤ 2 * (Nat.log 2 (k - 1) + 1) + 1 ∧
            tL.leaves ≤ half * (half - 1) / 2 + half ∧
            tL.totalFarkasTerms ≤ (half * (half - 1) / 2 + half) *
              (2 * (n + 4 + ctx.length + 2 * (Nat.log 2 (k - 1) + 1) + 2)) := by
          if hh1 : half = 1 then
            rcases hI1_cases : I₁ with _ | ⟨i₁, _ | _⟩
            · rw [hI1_cases] at hlen1; simp at hlen1; omega
            · let d1 : FarkasDeriv (phpCNF n) ctxL (phpPigeonSumIneq n j [i₁] 2) :=
                (FarkasDeriv.pathLast (phpCNF n) ctx q₁).cast (by dsimp only [q₁]; rw [hI1_cases])
              let dBot := d1.add (FarkasDeriv.boxUpper (phpCNF n) ctxL (phpVar n i₁ j))
              have hcon : ((phpPigeonSumIneq n j [i₁] 2).add
                  (spBoxUpper (phpVar n i₁ j))).isContradiction = true := by
                dsimp only [CPLineq.isContradiction, CPLineq.add, phpPigeonSumIneq, spBoxUpper]
                rw [Bool.and_eq_true]
                refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr ?_, decide_eq_true (by omega)⟩
                by_cases hv : v = phpVar n i₁ j
                · subst hv; simp [decodePhpVar_phpVar]
                · have hno : ¬ ((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1 ∈ [i₁]) := by
                    rintro ⟨hjv, hmem⟩
                    apply hv; rw [← phpVar_decodePhpVar n v, List.mem_singleton.mp hmem, hjv]
                  simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, hno]; rfl
              refine ⟨dBot.toLeaf, dBot.toLeaf_valid hcon, Nat.zero_le _,
                by dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.leaves]; simp [hh1], ?_⟩
              dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.totalFarkasTerms, dBot,
                FarkasDeriv.add, d1, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path,
                FarkasDeriv.boxUpper]
              simp only [List.length_append, List.length_singleton, hh1]
              omega
            · rw [hI1_cases] at hlen1; simp at hlen1; omega
          else
            have hh2 : 2 ≤ half := by omega
            let d1 : FarkasDeriv (phpCNF n) ctxL (phpPigeonSumIneq n j I₁ 2) :=
              FarkasDeriv.pathLast (phpCNF n) ctx q₁
            have hd1_len : d1.terms.length ≤ n + 2 + ctxL.length := by
              dsimp only [d1, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path,
                List.length_singleton]; omega
            obtain ⟨tL, hvL, hdpL, hlvL, hftL⟩ := ih half h1_lt I₁ hlen1 hnd1 hh2 ctxL d1 hd1_len
            have hlogL : Nat.log 2 (half - 1) + 1 ≤ Nat.log 2 (k - 1) := by
              rw [← log2_two_mul (by omega : half - 1 ≠ 0)]
              exact Nat.log_mono_right (by dsimp only [half]; omega)
            have hctxL_len : ctxL.length = ctx.length + 1 := by
              dsimp only [ctxL]; rw [List.length_append, List.length_singleton]
            refine ⟨tL, hvL, by omega, hlvL,
              Nat.le_trans hftL (Nat.mul_le_mul_left _ (by rw [hctxL_len]; omega))⟩
        -- Right child of q₁ (`-∑_{I₁} ≥ -1`): Query 2: `∑_{I₁} ≥ 1`
        let q₂ := phpPigeonSumIneq n j I₁ 1
        let ctxRL := ctxR ++ [q₂]
        let ctxRR := ctxR ++ [negSlab q₂]
        -- Right-Right (`∑_{I₁} ≤ 0`): derive `∑_{I₂} ≥ 2` and recurse on `I₂`
        have hctxRR_eq : ctx ++ [negSlab q₁, negSlab q₂] = ctxRR := by
          dsimp only [ctxRR, ctxR]; rw [List.append_assoc]; rfl
        let dI₂_ge2 : FarkasDeriv (phpCNF n) ctxRR (phpPigeonSumIneq n j I₂ 2) :=
          (((dI.weaken [negSlab q₁, negSlab q₂]).castCtx hctxRR_eq).add
            (FarkasDeriv.pathLast (phpCNF n) ctxR (negSlab q₂))).cast (by
              apply cplineq_ext
              · intro v
                dsimp only [CPLineq.add, negSlab, q₂, phpPigeonSumIneq]
                rw [hI_eq]
                by_cases hjv : (decodePhpVar n v).2 = j
                · by_cases h1 : (decodePhpVar n v).1 ∈ I₁
                  · have h2 : (decodePhpVar n v).1 ∉ I₂ := hdisj _ h1
                    simp [hjv, h1, h2]
                  · by_cases h2 : (decodePhpVar n v).1 ∈ I₂ <;> simp [hjv, h1, h2]
                · simp [hjv]
              · dsimp only [CPLineq.add, negSlab, q₂, phpPigeonSumIneq]; omega)
        have hdI₂_len : dI₂_ge2.terms.length ≤ n + 2 + ctxRR.length := by
          dsimp only [dI₂_ge2, FarkasDeriv.cast, FarkasDeriv.castCtx, FarkasDeriv.add,
            FarkasDeriv.weaken, FarkasDeriv.pathLast, FarkasDeriv.path, ctxRR, ctxR]
          simp only [List.length_append, List.length_singleton]
          omega
        obtain ⟨tRR, hvRR, hdpRR, hlvRR, hftRR⟩ :=
          ih (k - half) h2_lt I₂ hlen2 hnd2 h2_ge2 ctxRR dI₂_ge2 hdI₂_len
        -- Right-Left (`∑_{I₁} ≥ 1` and `-∑_{I₁} ≥ -1`): derive `∑_{I₂} ≥ 1` and search `I₁ × I₂`
        let dI₁_ge1 : FarkasDeriv (phpCNF n) ctxRL (phpPigeonSumIneq n j I₁ 1) :=
          FarkasDeriv.pathLast (phpCNF n) ctxR q₂
        let dI₂_ge1 : FarkasDeriv (phpCNF n) ctxRL (phpPigeonSumIneq n j I₂ 1) :=
          (((dI.weaken [negSlab q₁]).add (FarkasDeriv.pathLast (phpCNF n) ctx (negSlab q₁))).weaken
            [q₂]).cast (by
              apply cplineq_ext
              · intro v
                dsimp only [CPLineq.add, negSlab, q₁, phpPigeonSumIneq]
                rw [hI_eq]
                by_cases hjv : (decodePhpVar n v).2 = j
                · by_cases h1 : (decodePhpVar n v).1 ∈ I₁
                  · have h2 : (decodePhpVar n v).1 ∉ I₂ := hdisj _ h1
                    simp [hjv, h1, h2]
                  · by_cases h2 : (decodePhpVar n v).1 ∈ I₂ <;> simp [hjv, h1, h2]
                · simp [hjv]
              · dsimp only [CPLineq.add, negSlab, q₁, phpPigeonSumIneq]; omega)
        -- Helper: for any `i₁ ∈ I₁` with `p_{i₁, j} ≥ 1`, search `I₂` for `i₂ ∈ I₂` and close!
        have hlog1 : (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) ≤ Nat.log 2 (k - 1) := by
          if hh : half ≤ 1 then
            simp [hh]
          else
            simp only [hh, ↓reduceIte]
            rw [← log2_two_mul (by omega : half - 1 ≠ 0)]
            exact Nat.log_mono_right (by dsimp only [half]; omega)
        have hlog2 : (if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1) ≤
            Nat.log 2 (k - 1) := by
          have hn1 : ¬ k - half ≤ 1 := by omega
          simp only [hn1, ↓reduceIte]
          rw [← log2_two_mul (by omega : k - half - 1 ≠ 0)]
          exact Nat.log_mono_right (by dsimp only [half]; omega)
        -- Use a clean direct search on `I₁` then `I₂`:
        have hSearchPair : ∀ (m₁ : Nat) (A : List (Fin (n + 1))),
            A.length = m₁ → A.Nodup → 1 ≤ m₁ → (∀ x ∈ A, x ∈ I₁) →
            ∀ (ctxA : List (CPLineq ((n + 1) * n)))
              (dA : FarkasDeriv (phpCNF n) ctxA (phpPigeonSumIneq n j A 1))
              (dB : FarkasDeriv (phpCNF n) ctxA (phpPigeonSumIneq n j I₂ 1)),
              dA.terms.length ≤ n + 3 + ctxA.length →
              dB.terms.length ≤ n + 3 + ctxA.length →
              ∃ t : StabbingPlanesTree ((n + 1) * n),
                t.isValid (phpCNF n) ctxA = true ∧
                t.depth ≤ (if m₁ ≤ 1 then 0 else Nat.log 2 (m₁ - 1) + 1) +
                  (Nat.log 2 (k - half - 1) + 1) ∧
                t.leaves ≤ m₁ * (k - half) ∧
                t.totalFarkasTerms ≤ m₁ * (k - half) *
                  (2 * (n + 3 + ctxA.length + (if m₁ ≤ 1 then 0 else Nat.log 2 (m₁ - 1) + 1) +
                    (Nat.log 2 (k - half - 1) + 1)) + 1) := by
          -- Inner search on `I₂` once `i₁ ∈ I₁` is fixed
          have hSearchB : ∀ (i₁ : Fin (n + 1)), i₁ ∈ I₁ →
              ∀ (m₂ : Nat) (B : List (Fin (n + 1))),
                B.length = m₂ → B.Nodup → 1 ≤ m₂ → (∀ y ∈ B, y ∈ I₂) →
                ∀ (ctxB : List (CPLineq ((n + 1) * n)))
                  (d1 : FarkasDeriv (phpCNF n) ctxB (phpPigeonSumIneq n j [i₁] 1))
                  (d2 : FarkasDeriv (phpCNF n) ctxB (phpPigeonSumIneq n j B 1)),
                  d1.terms.length ≤ n + 3 + ctxB.length →
                  d2.terms.length ≤ n + 3 + ctxB.length →
                  ∃ t : StabbingPlanesTree ((n + 1) * n),
                    t.isValid (phpCNF n) ctxB = true ∧
                    t.depth ≤ (if m₂ ≤ 1 then 0 else Nat.log 2 (m₂ - 1) + 1) ∧
                    t.leaves ≤ m₂ ∧
                    t.totalFarkasTerms ≤ m₂ *
                      (2 * (n + 3 + ctxB.length + (if m₂ ≤ 1 then 0 else Nat.log 2 (m₂ - 1) + 1)) + 1) := by
            intro i₁ hi₁ m₂
            induction m₂ using Nat.strong_induction_on with
            | h m₂ ih2 =>
                intro B hm₂ hndB hm₂1 hsubB ctxB d1 d2 hd1l hd2l
                if hm2_eq : m₂ = 1 then
                  subst hm2_eq
                  rcases B with _ | ⟨i₂, _ | _⟩
                  · simp at hm₂
                  · have hne : i₁ ≠ i₂ := fun heq =>
                      hdisj i₁ hi₁ (heq ▸ hsubB i₂ List.mem_cons_self)
                    let dInj := phpInjectivityDeriv n ctxB hne j
                    let dBot := (d1.add d2).add dInj
                    have hcon : (((phpPigeonSumIneq n j [i₁] 1).add
                        (phpPigeonSumIneq n j [i₂] 1)).add
                        ⟨fun v => if v = phpVar n i₁ j ∨ v = phpVar n i₂ j then -1 else 0,
                          -1⟩).isContradiction = true := by
                      dsimp only [CPLineq.isContradiction, CPLineq.add, phpPigeonSumIneq]
                      rw [Bool.and_eq_true]
                      refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr ?_,
                        decide_eq_true (by omega)⟩
                      by_cases h1 : v = phpVar n i₁ j
                      · subst h1
                        have h12 : ¬ (i₁ = i₂) := hne
                        simp [decodePhpVar_phpVar, h12]
                      · by_cases h2 : v = phpVar n i₂ j
                        · subst h2
                          have h21 : ¬ (i₂ = i₁) := fun h => hne h.symm
                          simp [decodePhpVar_phpVar, h21]
                        · have hno1 : ¬ ((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1 = i₁) := by
                            rintro ⟨hjv, h1'⟩; apply h1; rw [← phpVar_decodePhpVar n v, h1', hjv]
                          have hno2 : ¬ ((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1 = i₂) := by
                            rintro ⟨hjv, h2'⟩; apply h2; rw [← phpVar_decodePhpVar n v, h2', hjv]
                          simp [h1, h2, hno1, hno2]
                    refine ⟨dBot.toLeaf, dBot.toLeaf_valid hcon, Nat.zero_le _,
                      by dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.leaves]; omega, ?_⟩
                    dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.totalFarkasTerms, dBot,
                      FarkasDeriv.add]
                    rw [List.length_append, List.length_append, phpInjectivityDeriv_terms]
                    simp only [Nat.one_mul, Nat.le_refl, ↓reduceIte, Nat.add_zero]
                    omega
                  · simp at hm₂
                else
                  let h2 := m₂ / 2
                  let B₁ := B.take h2
                  let B₂ := B.drop h2
                  have hB_eq : B = B₁ ++ B₂ := (List.take_append_drop h2 B).symm
                  have hndB_app : (B₁ ++ B₂).Nodup := hB_eq ▸ hndB
                  have hndB1 : B₁.Nodup := (List.nodup_append.mp hndB_app).1
                  have hndB2 : B₂.Nodup := (List.nodup_append.mp hndB_app).2.1
                  have hdisjB : ∀ x ∈ B₁, x ∉ B₂ :=
                    fun x hx hx2 => (List.nodup_append.mp hndB_app).2.2 x hx x hx2 rfl
                  have hlenB1 : B₁.length = h2 := by dsimp only [B₁]; rw [List.length_take]; omega
                  have hlenB2 : B₂.length = m₂ - h2 := by dsimp only [B₂]; rw [List.length_drop]; omega
                  let qB := phpPigeonSumIneq n j B₁ 1
                  let d2L : FarkasDeriv (phpCNF n) (ctxB ++ [qB]) (phpPigeonSumIneq n j B₁ 1) :=
                    FarkasDeriv.pathLast (phpCNF n) ctxB qB
                  let d2R : FarkasDeriv (phpCNF n) (ctxB ++ [negSlab qB]) (phpPigeonSumIneq n j B₂ 1) :=
                    ((d2.weaken [negSlab qB]).add (FarkasDeriv.pathLast (phpCNF n) ctxB (negSlab qB))).cast (by
                      apply cplineq_ext
                      · intro v
                        dsimp only [CPLineq.add, negSlab, qB, phpPigeonSumIneq]
                        rw [hB_eq]
                        by_cases hjv : (decodePhpVar n v).2 = j
                        · by_cases h1 : (decodePhpVar n v).1 ∈ B₁
                          · simp [hjv, h1, hdisjB _ h1]
                          · by_cases h2' : (decodePhpVar n v).1 ∈ B₂ <;> simp [hjv, h1, h2']
                        · simp [hjv]
                      · dsimp only [CPLineq.add, negSlab, qB, phpPigeonSumIneq]; omega)
                  have hlenL : (ctxB ++ [qB]).length = ctxB.length + 1 := by
                    rw [List.length_append, List.length_singleton]
                  have hlenR : (ctxB ++ [negSlab qB]).length = ctxB.length + 1 := by
                    rw [List.length_append, List.length_singleton]
                  obtain ⟨tL, hvL, hdpL, hlvL, hftL⟩ := ih2 h2 (by dsimp only [h2]; omega) B₁ hlenB1 hndB1
                    (by dsimp only [h2]; omega) (fun y hy => hsubB y (hB_eq ▸ List.mem_append_left _ hy))
                    (ctxB ++ [qB]) (d1.weaken [qB]) d2L (by dsimp only [FarkasDeriv.weaken]; omega)
                    (by dsimp only [d2L, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path,
                          List.length_singleton]; omega)
                  obtain ⟨tR, hvR, hdpR, hlvR, hftR⟩ := ih2 (m₂ - h2) (by dsimp only [h2]; omega) B₂ hlenB2 hndB2
                    (by dsimp only [h2]; omega) (fun y hy => hsubB y (hB_eq ▸ List.mem_append_right _ hy))
                    (ctxB ++ [negSlab qB]) (d1.weaken [negSlab qB]) d2R (by dsimp only [FarkasDeriv.weaken]; omega)
                    (by dsimp only [d2R, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
                          FarkasDeriv.pathLast, FarkasDeriv.path]
                        simp only [List.length_append, List.length_singleton]; omega)
                  have hstep : ∀ m : Nat, 1 ≤ m → m ≤ (m₂ + 1) / 2 →
                      (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) + 1 ≤ Nat.log 2 (m₂ - 1) + 1 := by
                    intro m hm1 hle
                    if hm_eq : m ≤ 1 then simp [hm_eq]
                    else
                      simp only [hm_eq, ↓reduceIte]
                      rw [← log2_two_mul (by omega : m - 1 ≠ 0)]
                      have := Nat.log_mono_right (b := 2) (show 2 * (m - 1) ≤ m₂ - 1 by omega)
                      omega
                  have hnm2 : ¬ m₂ ≤ 1 := by omega
                  have hdL := hstep h2 (by dsimp only [h2]; omega) (by dsimp only [h2]; omega)
                  have hdR := hstep (m₂ - h2) (by dsimp only [h2]; omega) (by dsimp only [h2]; omega)
                  refine ⟨.branch qB tL tR, by dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvR]; rfl,
                    ?_, ?_, ?_⟩
                  · dsimp only [StabbingPlanesTree.depth]; simp only [hnm2, ↓reduceIte]; omega
                  · dsimp only [StabbingPlanesTree.leaves]; omega
                  · dsimp only [StabbingPlanesTree.totalFarkasTerms]
                    simp only [hnm2, ↓reduceIte]
                    have hsum : h2 + (m₂ - h2) = m₂ := by dsimp only [h2]; omega
                    let K := 2 * (n + 3 + ctxB.length + (Nat.log 2 (m₂ - 1) + 1)) + 1
                    have hL' : tL.totalFarkasTerms ≤ h2 * K :=
                      Nat.le_trans hftL (Nat.mul_le_mul_left h2 (by dsimp only [K]; rw [hlenL]; omega))
                    have hR' : tR.totalFarkasTerms ≤ (m₂ - h2) * K :=
                      Nat.le_trans hftR (Nat.mul_le_mul_left (m₂ - h2) (by dsimp only [K]; rw [hlenR]; omega))
                    have hadd := Nat.add_le_add hL' hR'
                    rw [← Nat.add_mul, hsum] at hadd
                    exact hadd
          intro m₁
          induction m₁ using Nat.strong_induction_on with
          | h m₁ ih1 =>
              intro A hm₁ hndA hm₁1 hsubA ctxA dA dB hdAl hdBl
              if hm1_eq : m₁ = 1 then
                subst hm1_eq
                rcases A with _ | ⟨i₁, _ | _⟩
                · simp at hm₁
                · obtain ⟨t, hv, hdp, hlv, hft⟩ := hSearchB i₁ (hsubA i₁ List.mem_cons_self)
                    (k - half) I₂ hlen2 hnd2 (by omega) (fun _ h => h) ctxA dA dB hdAl hdBl
                  have hnk : ¬ k - half ≤ 1 := by omega
                  simp only [hnk, ↓reduceIte] at hdp hft
                  refine ⟨t, hv, by simp; exact hdp, by simpa using hlv, ?_⟩
                  simp only [Nat.le_refl, ↓reduceIte, Nat.zero_add, Nat.one_mul, Nat.add_zero]
                  exact hft
                · simp at hm₁
              else
                let h1 := m₁ / 2
                let A₁ := A.take h1
                let A₂ := A.drop h1
                have hA_eq : A = A₁ ++ A₂ := (List.take_append_drop h1 A).symm
                have hndA_app : (A₁ ++ A₂).Nodup := hA_eq ▸ hndA
                have hndA1 : A₁.Nodup := (List.nodup_append.mp hndA_app).1
                have hndA2 : A₂.Nodup := (List.nodup_append.mp hndA_app).2.1
                have hdisjA : ∀ x ∈ A₁, x ∉ A₂ :=
                  fun x hx hx2 => (List.nodup_append.mp hndA_app).2.2 x hx x hx2 rfl
                have hlenA1 : A₁.length = h1 := by dsimp only [A₁]; rw [List.length_take]; omega
                have hlenA2 : A₂.length = m₁ - h1 := by dsimp only [A₂]; rw [List.length_drop]; omega
                let qA := phpPigeonSumIneq n j A₁ 1
                let dAL : FarkasDeriv (phpCNF n) (ctxA ++ [qA]) (phpPigeonSumIneq n j A₁ 1) :=
                  FarkasDeriv.pathLast (phpCNF n) ctxA qA
                let dAR : FarkasDeriv (phpCNF n) (ctxA ++ [negSlab qA]) (phpPigeonSumIneq n j A₂ 1) :=
                  ((dA.weaken [negSlab qA]).add (FarkasDeriv.pathLast (phpCNF n) ctxA (negSlab qA))).cast (by
                    apply cplineq_ext
                    · intro v
                      dsimp only [CPLineq.add, negSlab, qA, phpPigeonSumIneq]
                      rw [hA_eq]
                      by_cases hjv : (decodePhpVar n v).2 = j
                      · by_cases h1' : (decodePhpVar n v).1 ∈ A₁
                        · simp [hjv, h1', hdisjA _ h1']
                        · by_cases h2' : (decodePhpVar n v).1 ∈ A₂ <;> simp [hjv, h1', h2']
                      · simp [hjv]
                    · dsimp only [CPLineq.add, negSlab, qA, phpPigeonSumIneq]; omega)
                have hlenL : (ctxA ++ [qA]).length = ctxA.length + 1 := by
                  rw [List.length_append, List.length_singleton]
                have hlenR : (ctxA ++ [negSlab qA]).length = ctxA.length + 1 := by
                  rw [List.length_append, List.length_singleton]
                obtain ⟨tL, hvL, hdpL, hlvL, hftL⟩ := ih1 h1 (by dsimp only [h1]; omega) A₁ hlenA1 hndA1
                  (by dsimp only [h1]; omega) (fun x hx => hsubA x (hA_eq ▸ List.mem_append_left _ hx))
                  (ctxA ++ [qA]) dAL (dB.weaken [qA])
                  (by dsimp only [dAL, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path,
                        List.length_singleton]; omega)
                  (by dsimp only [FarkasDeriv.weaken]; omega)
                obtain ⟨tR, hvR, hdpR, hlvR, hftR⟩ := ih1 (m₁ - h1) (by dsimp only [h1]; omega) A₂ hlenA2 hndA2
                  (by dsimp only [h1]; omega) (fun x hx => hsubA x (hA_eq ▸ List.mem_append_right _ hx))
                  (ctxA ++ [negSlab qA]) dAR (dB.weaken [negSlab qA])
                  (by dsimp only [dAR, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
                        FarkasDeriv.pathLast, FarkasDeriv.path]
                      simp only [List.length_append, List.length_singleton]; omega)
                  (by dsimp only [FarkasDeriv.weaken]; omega)
                have hstep : ∀ m : Nat, 1 ≤ m → m ≤ (m₁ + 1) / 2 →
                    (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) + 1 ≤ Nat.log 2 (m₁ - 1) + 1 := by
                  intro m hm1 hle
                  if hm_eq : m ≤ 1 then simp [hm_eq]
                  else
                    simp only [hm_eq, ↓reduceIte]
                    rw [← log2_two_mul (by omega : m - 1 ≠ 0)]
                    have := Nat.log_mono_right (b := 2) (show 2 * (m - 1) ≤ m₁ - 1 by omega)
                    omega
                have hnm1 : ¬ m₁ ≤ 1 := by omega
                have hdL := hstep h1 (by dsimp only [h1]; omega) (by dsimp only [h1]; omega)
                have hdR := hstep (m₁ - h1) (by dsimp only [h1]; omega) (by dsimp only [h1]; omega)
                refine ⟨.branch qA tL tR, by dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvR]; rfl,
                  ?_, ?_, ?_⟩
                · dsimp only [StabbingPlanesTree.depth]; simp only [hnm1, ↓reduceIte]; omega
                · dsimp only [StabbingPlanesTree.leaves]
                  have hsum : h1 + (m₁ - h1) = m₁ := by dsimp only [h1]; omega
                  have hadd := Nat.add_le_add hlvL hlvR
                  rw [← Nat.add_mul, hsum] at hadd
                  exact hadd
                · dsimp only [StabbingPlanesTree.totalFarkasTerms]
                  simp only [hnm1, ↓reduceIte]
                  have hsum : h1 + (m₁ - h1) = m₁ := by dsimp only [h1]; omega
                  let K := 2 * (n + 3 + ctxA.length + (Nat.log 2 (m₁ - 1) + 1) +
                    (Nat.log 2 (k - half - 1) + 1)) + 1
                  have hL' : tL.totalFarkasTerms ≤ h1 * (k - half) * K :=
                    Nat.le_trans hftL (Nat.mul_le_mul_left (h1 * (k - half)) (by dsimp only [K]; rw [hlenL]; omega))
                  have hR' : tR.totalFarkasTerms ≤ (m₁ - h1) * (k - half) * K :=
                    Nat.le_trans hftR (Nat.mul_le_mul_left ((m₁ - h1) * (k - half))
                      (by dsimp only [K]; rw [hlenR]; omega))
                  have hadd := Nat.add_le_add hL' hR'
                  rw [← Nat.add_mul, ← Nat.add_mul, hsum] at hadd
                  exact hadd
        -- Combine Left, Right-Left, Right-Right
        obtain ⟨tL, hvL, hdpL, hlvL, hftL⟩ := hLeft
        have hctxRL_len : ctxRL.length = ctx.length + 2 := by
          dsimp only [ctxRL, ctxR]; simp only [List.length_append, List.length_singleton]
        obtain ⟨tRL, hvRL, hdpRL, hlvRL, hftRL⟩ := hSearchPair half I₁ hlen1 hnd1 h1_ge1
          (fun _ h => h) ctxRL dI₁_ge1 dI₂_ge1
          (by dsimp only [dI₁_ge1, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path]
              rw [List.length_singleton]; omega)
          (by dsimp only [dI₂_ge1, FarkasDeriv.cast, FarkasDeriv.weaken, FarkasDeriv.add,
                FarkasDeriv.pathLast, FarkasDeriv.path]
              simp only [List.length_append, List.length_singleton]; omega)
        have hctxRR_len : ctxRR.length = ctx.length + 2 := by
          dsimp only [ctxRR, ctxR]; simp only [List.length_append, List.length_singleton]
        have hlogRR : Nat.log 2 (k - half - 1) + 1 ≤ Nat.log 2 (k - 1) := by
          rw [← log2_two_mul (by omega : k - half - 1 ≠ 0)]
          exact Nat.log_mono_right (by dsimp only [half]; omega)
        -- Key combinatorial identity: C(half, 2) + half*(k - half) + C(k - half, 2) = C(k, 2)
        have hcomb_leaves : (half * (half - 1) / 2 + half) +
            (half * (k - half) + ((k - half) * (k - half - 1) / 2 + (k - half))) ≤
            k * (k - 1) / 2 + k := by
          have h2eq : 2 * (half * (half - 1) / 2) = half * (half - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self half |>.two_dvd)
          have h2eq2 : 2 * ((k - half) * (k - half - 1) / 2) = (k - half) * (k - half - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self (k - half) |>.two_dvd)
          have h2eqK : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self k |>.two_dvd)
          have hident : half * (half - 1) + 2 * (half * (k - half)) + (k - half) * (k - half - 1) =
              k * (k - 1) := by
            let b := k - half
            have hk_eq' : k = half + b := by dsimp only [b, half]; omega
            change half * (half - 1) + 2 * (half * b) + b * (b - 1) = k * (k - 1)
            rw [hk_eq']
            have h1 : half * (half - 1) + half = half * half := by
              cases half with | zero => omega | succ m => simp [Nat.mul_succ]
            have h2 : b * (b - 1) + b = b * b := by
              cases b with | zero => omega | succ m => simp [Nat.mul_succ]
            have h3 : (half + b) * (half + b - 1) + (half + b) = (half + b) * (half + b) := by
              have hpos : 1 ≤ half + b := by omega
              cases hsum : half + b with
              | zero => omega
              | succ m => simp [Nat.mul_succ]
            have hsq : (half + b) * (half + b) = half * half + 2 * (half * b) + b * b := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b half]
              omega
            omega
          omega
        refine ⟨.branch q₁ tL (.branch q₂ tRL tRR), ?_, ?_, ?_, ?_⟩
        · dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvRL, hvRR]; rfl
        · dsimp only [StabbingPlanesTree.depth]; omega
        · dsimp only [StabbingPlanesTree.leaves]; omega
        · dsimp only [StabbingPlanesTree.totalFarkasTerms]
          let M := 2 * (n + 4 + ctx.length + 2 * (Nat.log 2 (k - 1) + 1) + 2)
          have hRL_bd : tRL.totalFarkasTerms ≤ half * (k - half) * M :=
            Nat.le_trans hftRL (Nat.mul_le_mul_left (half * (k - half)) (by
              dsimp only [M]; rw [hctxRL_len]; omega))
          have hRR_bd : tRR.totalFarkasTerms ≤
              ((k - half) * (k - half - 1) / 2 + (k - half)) * M :=
            Nat.le_trans hftRR (Nat.mul_le_mul_left ((k - half) * (k - half - 1) / 2 + (k - half)) (by
              dsimp only [M]; rw [hctxRR_len]; omega))
          have hsum_bd := Nat.add_le_add hftL (Nat.add_le_add hRL_bd hRR_bd)
          have hfac : (half * (half - 1) / 2 + half) * M +
              (half * (k - half) * M + ((k - half) * (k - half - 1) / 2 + (k - half)) * M) =
              ((half * (half - 1) / 2 + half) +
                (half * (k - half) + ((k - half) * (k - half - 1) / 2 + (k - half)))) * M := by
            simp only [Nat.add_mul]
          rw [hfac] at hsum_bd
          exact Nat.le_trans hsum_bd (Nat.mul_le_mul_right M hcomb_leaves)

/-- Helper: balanced hole-halving refutation of `phpCNF n` (`1 ≤ n`). -/
private theorem phpHoleHalving (n : Nat) (hn : 1 ≤ n) :
    ∀ (m : Nat) (J : List (Fin n)), J.length = m → J.Nodup → 1 ≤ m →
      ∀ (ctx : List (CPLineq ((n + 1) * n)))
        (dJ : FarkasDeriv (phpCNF n) ctx (phpHoleSumIneq n J)),
        dJ.terms.length ≤ n + 2 + ctx.length →
        ∃ t : StabbingPlanesTree ((n + 1) * n),
          t.isValid (phpCNF n) ctx = true ∧
          t.depth ≤ (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) +
            2 * (Nat.log 2 n + 1) + 2 ∧
          t.leaves ≤ m * ((n + 1) * n / 2 + (n + 1)) ∧
          t.totalFarkasTerms ≤ m * ((n + 1) * n / 2 + (n + 1)) *
            (2 * (n + 4 + ctx.length + m + 2 * (Nat.log 2 n + 1) + 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro J hm hnd hm1 ctx dJ hdJ_len
      if hm_eq : m = 1 then
        subst hm_eq
        rcases J with _ | ⟨j, _ | _⟩
        · simp at hm
        · let dH : FarkasDeriv (phpCNF n) ctx (phpPigeonSumIneq n j (List.finRange (n + 1)) 2) :=
            dJ.cast (by
              apply cplineq_ext
              · intro v; dsimp only [phpHoleSumIneq, phpPigeonSumIneq]
                simp [List.mem_finRange]
              · dsimp only [phpHoleSumIneq, phpPigeonSumIneq]; rfl)
          obtain ⟨t, hv, hdp, hlv, hft⟩ := phpRefuteHole n j (n + 1) (List.finRange (n + 1))
            (List.length_finRange) (List.nodup_finRange (n + 1)) (by omega) ctx dH hdJ_len
          refine ⟨t, hv, ?_, by simpa using hlv, ?_⟩
          · simp only [Nat.le_refl, ↓reduceIte, Nat.zero_add]
            simpa using hdp
          · simp only [Nat.one_mul]
            exact Nat.le_trans hft (Nat.mul_le_mul_left _ (by
              have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
              rw [hsub]; omega))
        · simp at hm
      else
        let half := m / 2
        let J₁ := J.take half
        let J₂ := J.drop half
        have hJ_eq : J = J₁ ++ J₂ := (List.take_append_drop half J).symm
        have hnd_app : (J₁ ++ J₂).Nodup := hJ_eq ▸ hnd
        have hnd1 : J₁.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : J₂.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ x ∈ J₁, x ∉ J₂ :=
          fun x hx hx2 => (List.nodup_append.mp hnd_app).2.2 x hx x hx2 rfl
        have hlen1 : J₁.length = half := by dsimp only [J₁]; rw [List.length_take]; omega
        have hlen2 : J₂.length = m - half := by dsimp only [J₂]; rw [List.length_drop]; omega
        let q := phpHoleSumIneq n J₁
        let dL : FarkasDeriv (phpCNF n) (ctx ++ [q]) (phpHoleSumIneq n J₁) :=
          FarkasDeriv.pathLast (phpCNF n) ctx q
        let dR : FarkasDeriv (phpCNF n) (ctx ++ [negSlab q]) (phpHoleSumIneq n J₂) :=
          ((dJ.weaken [negSlab q]).add (FarkasDeriv.pathLast (phpCNF n) ctx (negSlab q))).cast (by
            apply cplineq_ext
            · intro v
              dsimp only [CPLineq.add, negSlab, q, phpHoleSumIneq]
              rw [hJ_eq]
              by_cases h1 : (decodePhpVar n v).2 ∈ J₁
              · simp [h1, hdisj _ h1]
              · by_cases h2 : (decodePhpVar n v).2 ∈ J₂ <;> simp [h1, h2]
            · dsimp only [CPLineq.add, negSlab, q, phpHoleSumIneq]; rw [hlen1, hlen2, hm]; omega)
        have hlenL : (ctx ++ [q]).length = ctx.length + 1 := by
          rw [List.length_append, List.length_singleton]
        have hlenR : (ctx ++ [negSlab q]).length = ctx.length + 1 := by
          rw [List.length_append, List.length_singleton]
        obtain ⟨tL, hvL, hdpL, hlvL, hftL⟩ := ih half (by dsimp only [half]; omega) J₁ hlen1 hnd1
          (by dsimp only [half]; omega) (ctx ++ [q]) dL
          (by dsimp only [dL, FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path,
                List.length_singleton]; omega)
        obtain ⟨tR, hvR, hdpR, hlvR, hftR⟩ := ih (m - half) (by dsimp only [half]; omega) J₂ hlen2 hnd2
          (by dsimp only [half]; omega) (ctx ++ [negSlab q]) dR
          (by dsimp only [dR, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
                FarkasDeriv.pathLast, FarkasDeriv.path]
              simp only [List.length_append, List.length_singleton]; omega)
        have hstep : ∀ k : Nat, 1 ≤ k → k ≤ (m + 1) / 2 →
            (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) + 1 ≤ Nat.log 2 (m - 1) + 1 := by
          intro k hk1 hle
          if hk_eq : k ≤ 1 then simp [hk_eq]
          else
            simp only [hk_eq, ↓reduceIte]
            rw [← log2_two_mul (by omega : k - 1 ≠ 0)]
            have := Nat.log_mono_right (b := 2) (show 2 * (k - 1) ≤ m - 1 by omega)
            omega
        have hnm : ¬ m ≤ 1 := by omega
        have hdL := hstep half (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        have hdR := hstep (m - half) (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        refine ⟨.branch q tL tR, by dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvR]; rfl,
          ?_, ?_, ?_⟩
        · dsimp only [StabbingPlanesTree.depth]; simp only [hnm, ↓reduceIte]; omega
        · dsimp only [StabbingPlanesTree.leaves]
          have hsum : half + (m - half) = m := by dsimp only [half]; omega
          have hadd := Nat.add_le_add hlvL hlvR
          rw [← Nat.add_mul, hsum] at hadd
          exact hadd
        · dsimp only [StabbingPlanesTree.totalFarkasTerms]
          have hsum : half + (m - half) = m := by dsimp only [half]; omega
          let K := 2 * (n + 4 + ctx.length + m + 2 * (Nat.log 2 n + 1) + 2)
          have hL' : tL.totalFarkasTerms ≤ half * ((n + 1) * n / 2 + (n + 1)) * K :=
            Nat.le_trans hftL (Nat.mul_le_mul_left (half * ((n + 1) * n / 2 + (n + 1)))
              (by dsimp only [K]; rw [hlenL]; dsimp only [half]; omega))
          have hR' : tR.totalFarkasTerms ≤ (m - half) * ((n + 1) * n / 2 + (n + 1)) * K :=
            Nat.le_trans hftR (Nat.mul_le_mul_left ((m - half) * ((n + 1) * n / 2 + (n + 1)))
              (by dsimp only [K]; rw [hlenR]; dsimp only [half]; omega))
          have hadd := Nat.add_le_add hL' hR'
          rw [← Nat.add_mul, ← Nat.add_mul, hsum] at hadd
          exact hadd

/-- **Theorem (`sp_refutes_php_poly`):**
Every pigeonhole contradiction `phpCNF n` admits an explicit balanced Stabbing Planes refutation
of size `spSize π ≤ 2 * (n + 1) ^ 3`, total proof size `spProofSize π ≤ 16 * (n + 1) ^ 4`, and
logarithmic depth `spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5`. -/
theorem sp_refutes_php_poly (n : Nat) :
    ∃ π : StabbingPlanesProof (phpCNF n),
      spSize π ≤ 2 * (n + 1) ^ 3 ∧
      spProofSize π ≤ 16 * (n + 1) ^ 4 ∧
      spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5 := by
  if hn0 : n = 0 then
    subst hn0
    let d0 := (FarkasDeriv.clause (n := 0) (cnf := phpCNF 0) []
      (phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩))
    have hcon : (clauseToCPLineq (phpTotalityClause 0 ⟨0, Nat.zero_lt_one⟩)).isContradiction = true := by
      decide
    refine ⟨⟨d0.toLeaf, d0.toLeaf_valid hcon⟩, ?_, ?_, ?_⟩
    · dsimp only [spSize, d0, FarkasDeriv.toLeaf, StabbingPlanesTree.nodeCount]; omega
    · dsimp only [spProofSize, spSize, d0, FarkasDeriv.toLeaf, FarkasDeriv.clause,
        StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
      decide
    · dsimp only [spDepth, d0, FarkasDeriv.toLeaf, StabbingPlanesTree.depth]; omega
  else
    have hn1 : 1 ≤ n := by omega
    let dR := phpRootDeriv n
    have hdR_len : dR.terms.length ≤ n + 2 + ([] : List (CPLineq ((n + 1) * n))).length := by
      dsimp only [dR, phpRootDeriv, FarkasDeriv.cast]
      rw [phpRootDerivAux_terms, List.length_finRange]; omega
    obtain ⟨t, hv, hdp, hlv, hft⟩ := phpHoleHalving n hn1 n (List.finRange n)
      List.length_finRange (List.nodup_finRange n) hn1 [] dR hdR_len
    have hlv_le : t.leaves ≤ (n + 1) ^ 3 := by
      have h1 : (n + 1) * n / 2 ≤ (n + 1) * n := Nat.div_le_self _ 2
      have h2 : n * ((n + 1) * n / 2 + (n + 1)) ≤ n * ((n + 1) * n + (n + 1)) :=
        Nat.mul_le_mul_left n (by omega)
      have h3 : (n + 1) * n + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.mul_succ]
      rw [h3] at h2
      have h4 : n * ((n + 1) * (n + 1)) ≤ (n + 1) * ((n + 1) * (n + 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_succ n)
      have hcube : (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [hcube]
      exact Nat.le_trans hlv (Nat.le_trans h2 h4)
    have hsz : spSize ⟨t, hv⟩ ≤ 2 * (n + 1) ^ 3 := by
      have hnc := t.nodeCount_eq_two_leaves_sub_one
      dsimp only [spSize]; omega
    refine ⟨⟨t, hv⟩, hsz, ?_, ?_⟩
    · dsimp only [spProofSize]
      have hlog_le_n : Nat.log 2 n ≤ n := by
        have hlt := Nat.log_lt_self 2 (by omega : n ≠ 0)
        omega
      have hfac : 2 * (n + 4 + ([] : List (CPLineq ((n + 1) * n))).length + n +
          2 * (Nat.log 2 n + 1) + 2) ≤ 14 * (n + 1) := by
        simp only [List.length_nil]; omega
      have hlv_factor : n * ((n + 1) * n / 2 + (n + 1)) ≤ (n + 1) ^ 3 := by
        have h1 : (n + 1) * n / 2 ≤ (n + 1) * n := Nat.div_le_self _ 2
        have h2 : n * ((n + 1) * n / 2 + (n + 1)) ≤ n * ((n + 1) * n + (n + 1)) :=
          Nat.mul_le_mul_left n (by omega)
        have h3 : (n + 1) * n + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.mul_succ]
        rw [h3] at h2
        have h4 : n * ((n + 1) * (n + 1)) ≤ (n + 1) * ((n + 1) * (n + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ n)
        have hcube : (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [hcube]
        exact Nat.le_trans h2 h4
      have hft_le : t.totalFarkasTerms ≤ (n + 1) ^ 3 * (14 * (n + 1)) :=
        Nat.le_trans hft (Nat.mul_le_mul hlv_factor hfac)
      have hpow4 : (n + 1) ^ 4 = (n + 1) ^ 3 * (n + 1) := Nat.pow_succ (n + 1) 3
      have hcube_le_4 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
        rw [hpow4]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h14 : (n + 1) ^ 3 * (14 * (n + 1)) = 14 * (n + 1) ^ 4 := by
        rw [hpow4, Nat.mul_left_comm, Nat.mul_comm 14]
      rw [h14] at hft_le
      change t.nodeCount + t.totalFarkasTerms ≤ 16 * (n + 1) ^ 4
      change t.nodeCount ≤ 2 * (n + 1) ^ 3 at hsz
      omega
    · dsimp only [spDepth]
      have hlog_le : (if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1) ≤ Nat.log 2 (n + 1) + 1 := by
        split
        · exact Nat.zero_le _
        · have := Nat.log_mono_right (b := 2) (show n - 1 ≤ n + 1 by omega); omega
      have hlog_le2 : Nat.log 2 n ≤ Nat.log 2 (n + 1) :=
        Nat.log_mono_right (Nat.le_succ n)
      have hdp' : t.depth ≤ (if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1) +
          2 * (Nat.log 2 n + 1) + 2 := hdp
      omega

/-! ## Section 3: Quasipolynomial Arbitrary-Graph `Tseitin` & Polynomial Cutwidth/Cycle `Tseitin` -/

/-- Indicator linear form for a list of variables `es`: `coeffs e = 1` if `e ∈ es`, else `0`. -/
def edgeSetCoeffs {m : Nat} (es : List (Fin m)) : Fin m → Int :=
  fun e => if e ∈ es then 1 else 0

/-- Helper: adding `x_e ≥ 1` (`path`) to `clauseToCPLineq (⟨e, false⟩ :: c)` yields `clauseToCPLineq c`. -/
private theorem clauseToCPLineq_cons_false_add {m : Nat} (e : Fin m) (c : Clause m) :
    (clauseToCPLineq (⟨e, false⟩ :: c)).add ⟨fun w => if w == e then 1 else 0, 1⟩ =
      clauseToCPLineq c := by
  apply cplineq_ext
  · intro w
    dsimp only [CPLineq.add, clauseToCPLineq]
    rw [intSum_cons]
    by_cases hwe : w = e
    · subst hwe; simp [beq_self_eq_true]
    · have h1 : (e == w) = false := beq_false_of_ne (fun h => hwe h.symm)
      have h2 : (w == e) = false := beq_false_of_ne hwe
      simp [h1, h2]
  · dsimp only [CPLineq.add, clauseToCPLineq]
    rw [intSum_cons]; simp; omega

/-- Helper: adding `-x_e ≥ 0` (`negSlab`) to `clauseToCPLineq (⟨e, true⟩ :: c)` yields `clauseToCPLineq c`. -/
private theorem clauseToCPLineq_cons_true_add {m : Nat} (e : Fin m) (c : Clause m) :
    (clauseToCPLineq (⟨e, true⟩ :: c)).add (negSlab ⟨fun w => if w == e then 1 else 0, 1⟩) =
      clauseToCPLineq c := by
  apply cplineq_ext
  · intro w
    dsimp only [CPLineq.add, negSlab, clauseToCPLineq]
    rw [intSum_cons]
    by_cases hwe : w = e
    · subst hwe; simp [beq_self_eq_true]
    · have h1 : (e == w) = false := beq_false_of_ne (fun h => hwe h.symm)
      have h2 : (w == e) = false := beq_false_of_ne hwe
      simp [h1, h2]
  · dsimp only [CPLineq.add, negSlab, clauseToCPLineq]
    rw [intSum_cons]; simp

/-- Single-vertex parity refutation: given `∑_{e ∈ es} x_e = M` with wrong parity (`M % 2 ≠ target`)
and `FarkasDeriv`s for every clause of `parityClausesAux es target`, refute in depth `≤ es.length`
and leaves `≤ 2 ^ es.length`. -/
private theorem spRefuteParityList {m : Nat} {cnf : CNF m} (B W : Nat)
    (hB : 4 ≤ B) (hW : 1 ≤ W) :
    ∀ (es : List (Fin m)), es.Nodup →
      ∀ (target : Bool) (M : Int) (ctx : List (CPLineq m)) (T : Nat)
        (dLo : FarkasDeriv cnf ctx ⟨edgeSetCoeffs es, M⟩)
        (dHi : FarkasDeriv cnf ctx ⟨fun w => -(edgeSetCoeffs es w), -M⟩)
        (_ : ∀ c ∈ parityClausesAux es target,
          ∃ d : FarkasDeriv cnf ctx (clauseToCPLineq c),
            d.terms.length ≤ T ∧ TermsWeightLe W d.terms),
        M % 2 ≠ (if target then 1 else 0) →
        dLo.terms.length ≤ T → dHi.terms.length ≤ T →
        TermsWeightLe W dLo.terms → TermsWeightLe W dHi.terms →
        ∃ t : StabbingPlanesTree m,
          t.isValid cnf ctx = true ∧
          t.depth ≤ es.length ∧
          t.leaves ≤ 2 ^ es.length ∧
          TreeBounded B (T + es.length) W t
  | [], _, target, M, ctx, T, dLo, dHi, dClauses, hpar, hdLoL, hdHiL, hdLoW, hdHiW => by
      if hpos : 1 ≤ M then
        have hcon : (⟨edgeSetCoeffs [], M⟩ : CPLineq m).isContradiction = true := by
          dsimp only [CPLineq.isContradiction, edgeSetCoeffs]
          rw [Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true hpos⟩
        exact ⟨dLo.toLeaf, dLo.toLeaf_valid hcon, Nat.zero_le _, Nat.le_refl 1,
          ⟨by simpa using hdLoL, hdLoW⟩⟩
      else if hneg : M ≤ -1 then
        have hcon : (⟨fun w => -(edgeSetCoeffs [] w), -M⟩ : CPLineq m).isContradiction = true := by
          dsimp only [CPLineq.isContradiction, edgeSetCoeffs]
          rw [Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
        exact ⟨dHi.toLeaf, dHi.toLeaf_valid hcon, Nat.zero_le _, Nat.le_refl 1,
          ⟨by simpa using hdHiL, hdHiW⟩⟩
      else
        have hM0 : M = 0 := by omega
        subst hM0
        cases target with
        | false => exact absurd rfl hpar
        | true =>
            obtain ⟨dBot, hlen, hw⟩ := dClauses [] (by simp [parityClausesAux])
            have hcon : (clauseToCPLineq ([] : Clause m)).isContradiction = true := by
              dsimp only [CPLineq.isContradiction, clauseToCPLineq, intSum_nil]
              rw [Bool.and_eq_true]
              exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
            exact ⟨dBot.toLeaf, dBot.toLeaf_valid hcon, Nat.zero_le _, Nat.le_refl 1,
              ⟨by simpa using hlen, hw⟩⟩
  | e :: es, hnd, target, M, ctx, T, dLo, dHi, dClauses, hpar, hdLoL, hdHiL, hdLoW, hdHiW => by
      obtain ⟨he_nin, hes_nd⟩ := List.nodup_cons.mp hnd
      let q : CPLineq m := ⟨fun w => if w == e then 1 else 0, 1⟩
      have hqB : lineqUnaryWeight q ≤ B := by
        have hbn := lineqUnaryWeight_boxNonneg e
        have heq_lits : lineqLits q = lineqLits (spBoxNonneg e) := rfl
        have heq_sh : lineqShift q = lineqShift (spBoxNonneg e) := rfl
        have h1 : lineqUnaryWeight q ≤ 4 := by
          dsimp only [lineqUnaryWeight] at hbn ⊢
          rw [heq_lits, heq_sh]
          dsimp only [q, spBoxNonneg] at hbn ⊢
          omega
        omega
      have hnqB : lineqUnaryWeight (negSlab q) ≤ B := by
        have hbu := lineqUnaryWeight_boxUpper e
        have heq_lits : lineqLits (negSlab q) = lineqLits (spBoxUpper e) := by
          dsimp only [lineqLits, negSlab, q, spBoxUpper]
          congr 1; funext w; cases (w == e) <;> rfl
        have heq_sh : lineqShift (negSlab q) = lineqShift (spBoxUpper e) := by
          dsimp only [lineqShift, negSlab, q, spBoxUpper]
          have : (fun w => -(if w == e then (1 : Int) else 0)) =
              (fun w => if w == e then (-1 : Int) else 0) := by
            funext w; cases (w == e) <;> rfl
          rw [this]
        have h1 : lineqUnaryWeight (negSlab q) ≤ 4 := by
          dsimp only [lineqUnaryWeight] at hbu ⊢
          rw [heq_lits, heq_sh]
          dsimp only [negSlab, q, spBoxUpper] at hbu ⊢
          omega
        omega
      -- Left branch (`x_e ≥ 1`): `∑_{es} x = M - 1`, parity `!target`
      let ctxL := ctx ++ [q]
      let dLoL : FarkasDeriv cnf ctxL ⟨edgeSetCoeffs es, M - 1⟩ :=
        ((dLo.weaken [q]).add (FarkasDeriv.boxUpper cnf ctxL e)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, edgeSetCoeffs, spBoxUpper]
            by_cases hwe : w = e
            · subst hwe; simp [beq_self_eq_true, he_nin]
            · simp [beq_false_of_ne hwe, hwe]
          · dsimp only [CPLineq.add, spBoxUpper]; omega)
      let dHiL : FarkasDeriv cnf ctxL ⟨fun w => -(edgeSetCoeffs es w), -(M - 1)⟩ :=
        ((dHi.weaken [q]).add (FarkasDeriv.pathLast cnf ctx q)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, edgeSetCoeffs, q]
            by_cases hwe : w = e
            · subst hwe; simp [beq_self_eq_true, he_nin]
            · simp [beq_false_of_ne hwe, hwe]
          · dsimp only [CPLineq.add, q]; omega)
      have dClausesL : ∀ c ∈ parityClausesAux es (!target),
          ∃ d : FarkasDeriv cnf ctxL (clauseToCPLineq c),
            d.terms.length ≤ T + 1 ∧ TermsWeightLe W d.terms := by
        intro c hc
        have hmem : (⟨e, false⟩ :: c) ∈ parityClausesAux (e :: es) target := by
          dsimp only [parityClausesAux]
          exact List.mem_append_left _ (List.mem_map_of_mem hc)
        obtain ⟨d, hdl, hdw⟩ := dClauses _ hmem
        refine ⟨((d.weaken [q]).add (FarkasDeriv.pathLast cnf ctx q)).cast
          (clauseToCPLineq_cons_false_add e c), ?_, ?_⟩
        · dsimp only [FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
            FarkasDeriv.pathLast, FarkasDeriv.path]
          simp only [List.length_append, List.length_singleton]; omega
        · apply TermsWeightLe.append hdw
          intro p hp
          dsimp only [FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW
      have hparL : (M - 1) % 2 ≠ (if (!target) then 1 else 0) := by
        cases target <;> simp at hpar ⊢ <;> omega
      obtain ⟨tL, hvL, hdpL, hlvL, hbdL⟩ := spRefuteParityList B W hB hW es hes_nd (!target)
        (M - 1) ctxL (T + 1) dLoL dHiL dClausesL hparL
        (by dsimp only [dLoL, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
              FarkasDeriv.boxUpper]
            simp only [List.length_append, List.length_singleton]; omega)
        (by dsimp only [dHiL, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
              FarkasDeriv.pathLast, FarkasDeriv.path]
            simp only [List.length_append, List.length_singleton]; omega)
        (TermsWeightLe.append hdLoW (fun p hp => by
          dsimp only [FarkasDeriv.boxUpper] at hp; rw [List.mem_singleton.mp hp]; exact hW))
        (TermsWeightLe.append hdHiW (fun p hp => by
          dsimp only [FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW))
      -- Right branch (`-x_e ≥ 0`): `∑_{es} x = M`, parity `target`
      let ctxR := ctx ++ [negSlab q]
      let dLoR : FarkasDeriv cnf ctxR ⟨edgeSetCoeffs es, M⟩ :=
        ((dLo.weaken [negSlab q]).add (FarkasDeriv.pathLast cnf ctx (negSlab q))).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, negSlab, edgeSetCoeffs, q]
            by_cases hwe : w = e
            · subst hwe; simp [beq_self_eq_true, he_nin]
            · simp [beq_false_of_ne hwe, hwe]
          · dsimp only [CPLineq.add, negSlab, q]; omega)
      let dHiR : FarkasDeriv cnf ctxR ⟨fun w => -(edgeSetCoeffs es w), -M⟩ :=
        ((dHi.weaken [negSlab q]).add (FarkasDeriv.boxNonneg cnf ctxR e)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, edgeSetCoeffs, spBoxNonneg]
            by_cases hwe : w = e
            · subst hwe; simp [beq_self_eq_true, he_nin]
            · simp [beq_false_of_ne hwe, hwe]
          · dsimp only [CPLineq.add, spBoxNonneg]; omega)
      have dClausesR : ∀ c ∈ parityClausesAux es target,
          ∃ d : FarkasDeriv cnf ctxR (clauseToCPLineq c),
            d.terms.length ≤ T + 1 ∧ TermsWeightLe W d.terms := by
        intro c hc
        have hmem : (⟨e, true⟩ :: c) ∈ parityClausesAux (e :: es) target := by
          dsimp only [parityClausesAux]
          exact List.mem_append_right _ (List.mem_map_of_mem hc)
        obtain ⟨d, hdl, hdw⟩ := dClauses _ hmem
        refine ⟨((d.weaken [negSlab q]).add (FarkasDeriv.pathLast cnf ctx (negSlab q))).cast
          (clauseToCPLineq_cons_true_add e c), ?_, ?_⟩
        · dsimp only [FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
            FarkasDeriv.pathLast, FarkasDeriv.path]
          simp only [List.length_append, List.length_singleton]; omega
        · apply TermsWeightLe.append hdw
          intro p hp
          dsimp only [FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW
      obtain ⟨tR, hvR, hdpR, hlvR, hbdR⟩ := spRefuteParityList B W hB hW es hes_nd target
        M ctxR (T + 1) dLoR dHiR dClausesR hpar
        (by dsimp only [dLoR, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
              FarkasDeriv.pathLast, FarkasDeriv.path]
            simp only [List.length_append, List.length_singleton]; omega)
        (by dsimp only [dHiR, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
              FarkasDeriv.boxNonneg]
            simp only [List.length_append, List.length_singleton]; omega)
        (TermsWeightLe.append hdLoW (fun p hp => by
          dsimp only [FarkasDeriv.pathLast, FarkasDeriv.cast, FarkasDeriv.path] at hp
          rw [List.mem_singleton.mp hp]; exact hW))
        (TermsWeightLe.append hdHiW (fun p hp => by
          dsimp only [FarkasDeriv.boxNonneg] at hp; rw [List.mem_singleton.mp hp]; exact hW))
      refine ⟨.branch q tL tR, by dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvR]; rfl,
        ?_, ?_, ?_⟩
      · dsimp only [StabbingPlanesTree.depth, List.length_cons]; omega
      · dsimp only [StabbingPlanesTree.leaves, List.length_cons]
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add hlvL hlvR
      · refine ⟨hqB, hnqB, ?_, ?_⟩
        · exact hbdL.mono (Nat.le_refl B) (by simp only [List.length_cons]; omega) (Nat.le_refl W)
        · exact hbdR.mono (Nat.le_refl B) (by simp only [List.length_cons]; omega) (Nat.le_refl W)

/-- Incidence multiplicity of edge `e` in vertex set `S` (`∈ {0, 1, 2}` for duplicate-free `S`). -/
def vertexEdgeCount (G : TseitinGraph) (S : List (Fin G.numV)) (e : Fin G.numE) : Nat :=
  (S.filter fun v => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)).length

/-- Integer coefficient vector of `∑_{v ∈ S} ∑_{e ∈ δ(v)} x_e`. -/
def vertexSumCoeffs (G : TseitinGraph) (S : List (Fin G.numV)) : Fin G.numE → Int :=
  fun e => (vertexEdgeCount G S e : Int)

/-- Number of odd-charged vertices in `S`. -/
def chargeCount (G : TseitinGraph) (charge : Fin G.numV → Bool) : List (Fin G.numV) → Nat
  | [] => 0
  | v :: vs => (if charge v then 1 else 0) + chargeCount G charge vs

private theorem chargeCount_append (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S₁ S₂ : List (Fin G.numV)) :
    chargeCount G charge (S₁ ++ S₂) = chargeCount G charge S₁ + chargeCount G charge S₂ := by
  induction S₁ with
  | nil => simp [chargeCount]
  | cons v vs ih => simp only [List.cons_append, chargeCount, ih]; omega

private theorem chargeCount_mod2_eq_xorList (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    ∀ S : List (Fin G.numV),
      chargeCount G charge S % 2 = if xorList charge S then 1 else 0
  | [] => rfl
  | v :: vs => by
      dsimp only [chargeCount, xorList]
      have ih := chargeCount_mod2_eq_xorList G charge vs
      have hstep : ∀ (a b : Bool) (m : Nat), m % 2 = (if b then 1 else 0) →
          ((if a then 1 else 0) + m) % 2 = if a ^^ b then 1 else 0 := by
        intro a b m hm; cases a <;> cases b <;> simp at hm ⊢ <;> omega
      exact hstep (charge v) (xorList charge vs) (chargeCount G charge vs) ih

private theorem vertexEdgeCount_append (G : TseitinGraph) (S₁ S₂ : List (Fin G.numV))
    (e : Fin G.numE) :
    vertexEdgeCount G (S₁ ++ S₂) e = vertexEdgeCount G S₁ e + vertexEdgeCount G S₂ e := by
  dsimp only [vertexEdgeCount]
  rw [List.filter_append, List.length_append]

private theorem vertexEdgeCount_singleton (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    (vertexEdgeCount G [v] e : Int) = edgeSetCoeffs (incEdges G v) e := by
  dsimp only [vertexEdgeCount, edgeSetCoeffs, incEdges]
  by_cases h : ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true
  · have hmem : e ∈ (List.finRange G.numE).filter
        (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)) :=
      List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true h⟩
    simp only [hmem, ↓reduceIte, List.filter_cons, decide_eq_true h, List.filter_nil]; rfl
  · have hnin : e ∉ (List.finRange G.numE).filter
        (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)) := by
      intro hm; exact h (of_decide_eq_true (List.mem_filter.mp hm).2)
    have hf : decide (((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true) = false :=
      decide_eq_false h
    simp only [hnin, ↓reduceIte, List.filter_cons, hf, List.filter_nil]; rfl

private theorem vertexEdgeCount_le_two (G : TseitinGraph) (S : List (Fin G.numV)) (hnd : S.Nodup)
    (e : Fin G.numE) : vertexEdgeCount G S e ≤ 2 := by
  dsimp only [vertexEdgeCount]
  have hsub : ∀ v ∈ S.filter (fun v => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)),
      v ∈ [(G.endpoints e).1, (G.endpoints e).2] := by
    intro v hv
    have h := of_decide_eq_true (List.mem_filter.mp hv).2
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · rw [← of_decide_eq_true h1]; exact List.mem_cons_self
    · rw [← of_decide_eq_true h2]; exact List.mem_cons_of_mem _ List.mem_cons_self
  exact nodup_length_le_of_subset _ _ (hnd.filter _) hsub

private theorem vertexEdgeCount_finRange (G : TseitinGraph) (e : Fin G.numE) :
    vertexEdgeCount G (List.finRange G.numV) e = 2 := by
  have hle := vertexEdgeCount_le_two G (List.finRange G.numV) (List.nodup_finRange G.numV) e
  have hge : 2 ≤ vertexEdgeCount G (List.finRange G.numV) e := by
    dsimp only [vertexEdgeCount]
    have hnd2 : [(G.endpoints e).1, (G.endpoints e).2].Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => G.no_self_loop e (List.mem_singleton.mp h), List.nodup_singleton _⟩
    have hsub : ∀ v ∈ [(G.endpoints e).1, (G.endpoints e).2],
        v ∈ (List.finRange G.numV).filter
          (fun v => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)) := by
      intro v hv
      rw [List.mem_filter]
      refine ⟨List.mem_finRange v, ?_⟩
      rcases List.mem_cons.mp hv with rfl | h2
      · simp
      · rw [List.mem_singleton.mp h2]; simp
    exact nodup_length_le_of_subset _ _ hnd2 hsub
  omega

private theorem finNatSum_vertexEdgeCount_le (G : TseitinGraph) (S : List (Fin G.numV))
    (hnd : S.Nodup) :
    finNatSum (vertexEdgeCount G S) (List.finRange G.numE) ≤ 2 * G.numE := by
  suffices ∀ es : List (Fin G.numE), finNatSum (vertexEdgeCount G S) es ≤ 2 * es.length by
    have h := this (List.finRange G.numE); rwa [List.length_finRange] at h
  intro es
  induction es with
  | nil => exact Nat.zero_le 0
  | cons e es ih =>
      rw [finNatSum, List.length_cons]
      have h2 := vertexEdgeCount_le_two G S hnd e
      omega

/-- Recursive BFIKPPR vertex-bisection refutation of `tseitinCNF G charge`. -/
private theorem spRefuteTseitinRec (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (D : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) :
    let B := 2 * G.numE * D + 6 * G.numE + 4 * D + 8
    ∀ (k : Nat) (S : List (Fin G.numV)), S.length = k → S.Nodup →
      ∀ (M : Int) (ctx : List (CPLineq G.numE)) (T : Nat)
        (dLo : FarkasDeriv (tseitinCNF G charge) ctx ⟨vertexSumCoeffs G S, M⟩)
        (dHi : FarkasDeriv (tseitinCNF G charge) ctx ⟨fun e => -(vertexSumCoeffs G S e), -M⟩),
        (M % 2 ≠ (chargeCount G charge S % 2 : Int)) →
        dLo.terms.length ≤ T → dHi.terms.length ≤ T →
        TermsWeightLe 2 dLo.terms → TermsWeightLe 2 dHi.terms →
        1 ≤ T →
        ∃ t : StabbingPlanesTree G.numE,
          t.isValid (tseitinCNF G charge) ctx = true ∧
          t.depth ≤ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) *
            (Nat.log 2 (2 * G.numE + 1) + 1) + D ∧
          t.leaves ≤ (2 * G.numE + 1) ^ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * 2 ^ D ∧
          TreeBounded B
            (T + (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * (G.numE + 1) + D) 2 t := by
  intro B k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hlen hnd M ctx T dLo dHi hpar hdLoL hdHiL hdLoW hdHiW hT1
      if hk0 : k = 0 then
        subst hk0
        rcases S with _ | ⟨_, _⟩
        · have hMne : M ≠ 0 := by
            intro h0; subst h0; simp [chargeCount] at hpar
          have hzero_c : vertexSumCoeffs G [] = fun _ => 0 := funext fun _ => rfl
          if hpos : 1 ≤ M then
            have hcon : (⟨vertexSumCoeffs G [], M⟩ : CPLineq G.numE).isContradiction = true := by
              rw [hzero_c]; dsimp only [CPLineq.isContradiction]
              rw [Bool.and_eq_true]
              exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true hpos⟩
            exact ⟨dLo.toLeaf, dLo.toLeaf_valid hcon, Nat.zero_le _,
              by simp; exact Nat.one_le_two_pow,
              ⟨by simp; omega, hdLoW⟩⟩
          else
            have hcon :
                (⟨fun e => -(vertexSumCoeffs G [] e), -M⟩ : CPLineq G.numE).isContradiction = true := by
              rw [hzero_c]; dsimp only [CPLineq.isContradiction]
              rw [Bool.and_eq_true]
              exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
            exact ⟨dHi.toLeaf, dHi.toLeaf_valid hcon, Nat.zero_le _,
              by simp; exact Nat.one_le_two_pow,
              ⟨by simp; omega, hdHiW⟩⟩
        · simp at hlen
      else if hk1 : k = 1 then
        subst hk1
        rcases S with _ | ⟨v, _ | _⟩
        · simp at hlen
        · have hvs : vertexSumCoeffs G [v] = edgeSetCoeffs (incEdges G v) :=
            funext fun e => vertexEdgeCount_singleton G v e
          let dLo' : FarkasDeriv (tseitinCNF G charge) ctx ⟨edgeSetCoeffs (incEdges G v), M⟩ :=
            dLo.cast (by apply cplineq_ext; intro e; exact congrFun hvs e; rfl)
          let dHi' : FarkasDeriv (tseitinCNF G charge) ctx
              ⟨fun e => -(edgeSetCoeffs (incEdges G v) e), -M⟩ :=
            dHi.cast (by apply cplineq_ext; intro e; simp [congrFun hvs e]; rfl)
          have hpar' : M % 2 ≠ (if charge v then 1 else 0) := by
            dsimp only [chargeCount] at hpar
            cases hv : charge v <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] at hpar ⊢ <;> omega
          have dCl : ∀ c ∈ parityClausesAux (incEdges G v) (charge v),
              ∃ d : FarkasDeriv (tseitinCNF G charge) ctx (clauseToCPLineq c),
                d.terms.length ≤ T ∧ TermsWeightLe 2 d.terms := by
            intro c hc
            have hmem : c ∈ tseitinCNF G charge := by
              dsimp only [tseitinCNF]
              exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
            refine ⟨FarkasDeriv.clause ctx hmem, ?_, fun p hp => by
              dsimp only [FarkasDeriv.clause] at hp; rw [List.mem_singleton.mp hp]; omega⟩
            dsimp only [FarkasDeriv.clause, List.length_singleton]; exact hT1
          have hnd_inc : (incEdges G v).Nodup := (List.nodup_finRange G.numE).filter _
          obtain ⟨t, hv, hdp, hlv, hbd⟩ := spRefuteParityList B 2 (by dsimp only [B]; omega)
            (by decide) (incEdges G v) hnd_inc (charge v) M ctx T dLo' dHi' dCl hpar'
            hdLoL hdHiL hdLoW hdHiW
          have hdv := hdeg v
          refine ⟨t, hv, by simp; omega, ?_, ?_⟩
          · simp only [Nat.le_refl, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
            exact Nat.le_trans hlv (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdv)
          · simp only [Nat.le_refl, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
            exact hbd.mono (Nat.le_refl B) (by omega) (Nat.le_refl 2)
        · simp at hlen
      else
        have hk2 : 2 ≤ k := by omega
        let half := k / 2
        let S₁ := S.take half
        let S₂ := S.drop half
        have hS_eq : S = S₁ ++ S₂ := (List.take_append_drop half S).symm
        have hnd_app : (S₁ ++ S₂).Nodup := hS_eq ▸ hnd
        have hnd1 : S₁.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : S₂.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hlen1 : S₁.length = half := by dsimp only [S₁]; rw [List.length_take]; omega
        have hlen2 : S₂.length = k - half := by dsimp only [S₂]; rw [List.length_drop]; omega
        let width := finNatSum (vertexEdgeCount G S₁) (List.finRange G.numE)
        have hwidth_le : width ≤ 2 * G.numE := finNatSum_vertexEdgeCount_le G S₁ hnd1
        let dLo₁ := farkasBoxLower (tseitinCNF G charge) ctx (vertexEdgeCount G S₁)
        let dHi₁ := farkasBoxUpper (tseitinCNF G charge) ctx (vertexEdgeCount G S₁)
        have hdLo₁_b := farkasBoxLower_bounds (tseitinCNF G charge) ctx (vertexEdgeCount G S₁) 2
          (fun e => vertexEdgeCount_le_two G S₁ hnd1 e)
        have hdHi₁_b := farkasBoxUpper_bounds (tseitinCNF G charge) ctx (vertexEdgeCount G S₁) 2
          (fun e => vertexEdgeCount_le_two G S₁ hnd1 e)
        let subSteps := Nat.log 2 (k - 1)
        let D_sub := subSteps * (Nat.log 2 (2 * G.numE + 1) + 1) + D
        let L_sub := (2 * G.numE + 1) ^ subSteps * 2 ^ D
        let T_in := G.numE + 1
        let T_next := T + (G.numE + 1)
        let T_tree := T + (subSteps + 1) * (G.numE + 1) + D
        have hstep_log : ∀ m : Nat, 1 ≤ m → m ≤ (k + 1) / 2 →
            (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) ≤ subSteps := by
          intro m hm1 hle
          if hm : m ≤ 1 then simp [hm]
          else
            simp only [hm, ↓reduceIte]
            rw [← log2_two_mul (by omega : m - 1 ≠ 0)]
            exact Nat.log_mono_right (by omega)
        have hsub1 : (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) ≤ subSteps :=
          hstep_log half (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        have hsub2 : (if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1) ≤ subSteps :=
          hstep_log (k - half) (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        have hQ_bd : ∀ (r : Int), 0 ≤ r → r ≤ 0 + (width : Int) →
            lineqUnaryWeight ⟨vertexSumCoeffs G S₁, r⟩ ≤ B ∧
            lineqUnaryWeight (negSlab ⟨vertexSumCoeffs G S₁, r⟩) ≤ B := by
          intro r h1 h2
          have hq1 := lineqUnaryWeight_le_of_bounds ⟨vertexSumCoeffs G S₁, r⟩ 2 (2 * G.numE)
            (fun e => by
              dsimp only [vertexSumCoeffs]; have := vertexEdgeCount_le_two G S₁ hnd1 e; omega)
            (by dsimp only; omega)
          have hq2 := lineqUnaryWeight_le_of_bounds (negSlab ⟨vertexSumCoeffs G S₁, r⟩) 2
            (2 * G.numE + 1)
            (fun e => by
              dsimp only [negSlab, vertexSumCoeffs]
              have := vertexEdgeCount_le_two G S₁ hnd1 e; omega)
            (by dsimp only [negSlab]; omega)
          dsimp only [B]; omega
        have hcont : ∀ (extra : List (CPLineq G.numE)) (r : Int),
            0 ≤ r → r ≤ 0 + (width : Int) →
            (dLo₁' : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra) ⟨vertexSumCoeffs G S₁, r⟩) →
            (dHi₁' : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra)
              ⟨fun e => -(vertexSumCoeffs G S₁ e), -r⟩) →
            dLo₁'.terms.length ≤ T_in → dHi₁'.terms.length ≤ T_in →
            TermsWeightLe 2 dLo₁'.terms → TermsWeightLe 2 dHi₁'.terms →
            ∃ t : StabbingPlanesTree G.numE,
              t.isValid (tseitinCNF G charge) (ctx ++ extra) = true ∧
              t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ TreeBounded B T_tree 2 t := by
          intro extra r _ _ dLo₁' dHi₁' hdL1 hdH1 hwL1 hwH1
          if hpar1 : r % 2 ≠ (chargeCount G charge S₁ % 2 : Int) then
            obtain ⟨t, hv, hdp, hlv, hbd⟩ := ih half (by dsimp only [half]; omega) S₁ hlen1 hnd1
              r (ctx ++ extra) T_next dLo₁' dHi₁' hpar1 (by dsimp only [T_next, T_in] at *; omega)
              (by dsimp only [T_next, T_in] at *; omega) hwL1 hwH1 (by dsimp only [T_next]; omega)
            refine ⟨t, hv, ?_, ?_, ?_⟩
            · have hm := Nat.mul_le_mul_right (Nat.log 2 (2 * G.numE + 1) + 1) hsub1
              dsimp only [D_sub]; omega
            · exact Nat.le_trans hlv (Nat.mul_le_mul_right (2 ^ D)
                (Nat.pow_le_pow_right (by omega : 1 ≤ 2 * G.numE + 1) hsub1))
            · have hTle : T_next + (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) * (G.numE + 1) + D
                  ≤ T_tree := by
                have hm := Nat.mul_le_mul_right (G.numE + 1) hsub1
                dsimp only [T_next, T_tree]; rw [Nat.succ_mul]; omega
              exact hbd.mono (Nat.le_refl B) hTle (Nat.le_refl 2)
          else
            have hcc_eq : chargeCount G charge S =
                chargeCount G charge S₁ + chargeCount G charge S₂ := by
              rw [hS_eq, chargeCount_append]
            have hpar2 : (M - r) % 2 ≠ (chargeCount G charge S₂ % 2 : Int) := by
              rw [hcc_eq] at hpar; omega
            let dLo₂ : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra)
                ⟨vertexSumCoeffs G S₂, M - r⟩ :=
              ((dLo.weaken extra).add dHi₁').cast (by
                apply cplineq_ext
                · intro e
                  dsimp only [CPLineq.add, vertexSumCoeffs]
                  rw [hS_eq, vertexEdgeCount_append]; omega
                · dsimp only [CPLineq.add]; omega)
            let dHi₂ : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra)
                ⟨fun e => -(vertexSumCoeffs G S₂ e), -(M - r)⟩ :=
              ((dHi.weaken extra).add dLo₁').cast (by
                apply cplineq_ext
                · intro e
                  dsimp only [CPLineq.add, vertexSumCoeffs]
                  rw [hS_eq, vertexEdgeCount_append]; omega
                · dsimp only [CPLineq.add]; omega)
            have hdL2 : dLo₂.terms.length ≤ T_next := by
              dsimp only [dLo₂, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken, T_next, T_in]
              rw [List.length_append]; omega
            have hdH2 : dHi₂.terms.length ≤ T_next := by
              dsimp only [dHi₂, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken, T_next, T_in]
              rw [List.length_append]; omega
            have hwL2 : TermsWeightLe 2 dLo₂.terms := TermsWeightLe.append hdLoW hwH1
            have hwH2 : TermsWeightLe 2 dHi₂.terms := TermsWeightLe.append hdHiW hwL1
            obtain ⟨t, hv, hdp, hlv, hbd⟩ := ih (k - half) (by dsimp only [half]; omega) S₂ hlen2
              hnd2 (M - r) (ctx ++ extra) T_next dLo₂ dHi₂ hpar2 hdL2 hdH2 hwL2 hwH2
              (by dsimp only [T_next]; omega)
            refine ⟨t, hv, ?_, ?_, ?_⟩
            · have hm := Nat.mul_le_mul_right (Nat.log 2 (2 * G.numE + 1) + 1) hsub2
              dsimp only [D_sub]; omega
            · exact Nat.le_trans hlv (Nat.mul_le_mul_right (2 ^ D)
                (Nat.pow_le_pow_right (by omega : 1 ≤ 2 * G.numE + 1) hsub2))
            · have hTle : T_next +
                  (if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1) * (G.numE + 1) + D
                  ≤ T_tree := by
                have hm := Nat.mul_le_mul_right (G.numE + 1) hsub2
                dsimp only [T_next, T_tree]; rw [Nat.succ_mul]; omega
              exact hbd.mono (Nat.le_refl B) hTle (Nat.le_refl 2)
        have hctx0 : ctx = ctx ++ [] := (List.append_nil ctx).symm
        let dLo₁0 : FarkasDeriv (tseitinCNF G charge) (ctx ++ []) ⟨vertexSumCoeffs G S₁, 0⟩ :=
          dLo₁.castCtx hctx0
        let dHi₁0 : FarkasDeriv (tseitinCNF G charge) (ctx ++ [])
            ⟨fun e => -(vertexSumCoeffs G S₁ e), -(0 + (width : Int))⟩ :=
          (dHi₁.cast (by apply cplineq_ext; intro _; rfl; dsimp only; omega)).castCtx hctx0
        have hdL10 : dLo₁0.terms.length ≤ T_in := by
          dsimp only [dLo₁0, FarkasDeriv.castCtx, T_in]; rw [hdLo₁_b.1]; omega
        have hdH10 : dHi₁0.terms.length ≤ T_in := by
          dsimp only [dHi₁0, FarkasDeriv.castCtx, FarkasDeriv.cast, T_in]; rw [hdHi₁_b.1]; omega
        obtain ⟨t, hv, hdp, hlv, hbd⟩ := spBinarySearch (cnf := tseitinCNF G charge)
          (vertexSumCoeffs G S₁) B D_sub L_sub T_in T_tree 2 2 ctx 0 width hQ_bd hcont
          width 0 [] (Int.le_refl 0) (Int.le_refl _) dLo₁0 dHi₁0 hdL10 hdH10 hdLo₁_b.2 hdHi₁_b.2
          (by dsimp only [T_in]; omega) (by decide)
        rw [← hctx0] at hv
        have hnk1 : ¬ k ≤ 1 := by omega
        refine ⟨t, hv, ?_, ?_, ?_⟩
        · simp only [hnk1, ↓reduceIte]
          have hlogw : (if width = 0 then 0 else Nat.log 2 width + 1) ≤
              Nat.log 2 (2 * G.numE + 1) + 1 := by
            split
            · exact Nat.zero_le _
            · have := Nat.log_mono_right (b := 2) (show width ≤ 2 * G.numE + 1 by omega); omega
          have hmul_s : (subSteps + 1) * (Nat.log 2 (2 * G.numE + 1) + 1) =
              subSteps * (Nat.log 2 (2 * G.numE + 1) + 1) + (Nat.log 2 (2 * G.numE + 1) + 1) :=
            Nat.succ_mul _ _
          dsimp only [D_sub, subSteps] at hdp hmul_s ⊢
          omega
        · simp only [hnk1, ↓reduceIte]
          have hpow_s : (2 * G.numE + 1) ^ (subSteps + 1) * 2 ^ D =
              (2 * G.numE + 1) * ((2 * G.numE + 1) ^ subSteps * 2 ^ D) := by
            rw [Nat.pow_succ, Nat.mul_comm ((2 * G.numE + 1) ^ subSteps), Nat.mul_assoc]
          dsimp only [L_sub, subSteps] at hlv hpow_s ⊢
          rw [hpow_s]
          exact Nat.le_trans hlv (Nat.mul_le_mul_right _ (by omega))
        · simp only [hnk1, ↓reduceIte]
          exact hbd

private theorem finNatSum_const_one {m : Nat} (es : List (Fin m)) :
    finNatSum (fun _ => 1) es = es.length := by
  induction es with
  | nil => rfl
  | cons _ es ih => rw [finNatSum, ih, List.length_cons]; omega

/-- **Theorem (`sp_refutes_tseitin_quasipoly`):**
Beame–Fleming–Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere (*ITCS 2018* / *JACM 2022*)
quasipolynomial Stabbing Planes refutation of arbitrary odd-charged Tseitin formulas:
every loopless multigraph `G` of maximum degree `≤ D` with odd total charge admits an explicit
`SP` refutation `π` of `tseitinCNF G charge` with:
- depth `O(log |V| · log |E| + D)`,
- leaf count `≤ (2|E| + 1)^{log₂(|V| + 1) + 2} · 2^D`,
- explicit polynomial-overhead unary-weight proof size `spUnarySize π`. -/
theorem sp_refutes_tseitin_quasipoly (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (D : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) :
    let B := 2 * G.numE * D + 6 * G.numE + 4 * D + 8
    let L := (2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 2) * 2 ^ D
    let T := (G.numE + 1) * (Nat.log 2 (G.numV + 1) + 2) + D
    ∃ π : StabbingPlanesProof (tseitinCNF G charge),
      spDepth π ≤ (Nat.log 2 (G.numV + 1) + 2) * (Nat.log 2 (2 * G.numE + 1) + 1) + D ∧
      spLeaves π ≤ L ∧
      spSize π ≤ 2 * L ∧
      spUnarySize π ≤ (2 * L) * ((T + 1) * (3 * (B + 1) + 1) + 2 * B + 2) := by
  intro B L T
  let aAll : Fin G.numE → Int := fun _ => 1
  let dLo0 := farkasBoxLower (tseitinCNF G charge) [] (fun _ => 1)
  let dHi0 := farkasBoxUpper (tseitinCNF G charge) [] (fun _ => 1)
  have hdLo0_b := farkasBoxLower_bounds (tseitinCNF G charge) [] (fun _ => 1) 1 (fun _ => Nat.le_refl 1)
  have hdHi0_b := farkasBoxUpper_bounds (tseitinCNF G charge) [] (fun _ => 1) 1 (fun _ => Nat.le_refl 1)
  have hsum1 : finNatSum (fun _ : Fin G.numE => 1) (List.finRange G.numE) = G.numE := by
    rw [finNatSum_const_one, List.length_finRange]
  let recSteps := if G.numV ≤ 1 then 0 else Nat.log 2 (G.numV - 1) + 1
  have hrec_le : recSteps ≤ Nat.log 2 (G.numV + 1) + 1 := by
    dsimp only [recSteps]
    split
    · exact Nat.zero_le _
    · have := Nat.log_mono_right (b := 2) (show G.numV - 1 ≤ G.numV + 1 by omega); omega
  let D_sub := recSteps * (Nat.log 2 (2 * G.numE + 1) + 1) + D
  let L_sub := (2 * G.numE + 1) ^ recSteps * 2 ^ D
  let T_in := G.numE + 1
  let T_tree := T_in + recSteps * (G.numE + 1) + D
  have hQ0 : ∀ (r : Int), 0 ≤ r → r ≤ 0 + (G.numE : Int) →
      lineqUnaryWeight ⟨aAll, r⟩ ≤ B ∧ lineqUnaryWeight (negSlab ⟨aAll, r⟩) ≤ B := by
    intro r h1 h2
    have hq1 := lineqUnaryWeight_le_of_bounds ⟨aAll, r⟩ 1 G.numE
      (fun _ => by dsimp only [aAll]; decide) (by dsimp only; omega)
    have hq2 := lineqUnaryWeight_le_of_bounds (negSlab ⟨aAll, r⟩) 1 (G.numE + 1)
      (fun _ => by dsimp only [negSlab, aAll]; decide) (by dsimp only [negSlab]; omega)
    dsimp only [B]; omega
  have hcont0 : ∀ (extra : List (CPLineq G.numE)) (r : Int),
      0 ≤ r → r ≤ 0 + (G.numE : Int) →
      (dLo_r : FarkasDeriv (tseitinCNF G charge) ([] ++ extra) ⟨aAll, r⟩) →
      (dHi_r : FarkasDeriv (tseitinCNF G charge) ([] ++ extra) ⟨fun e => -aAll e, -r⟩) →
      dLo_r.terms.length ≤ T_in → dHi_r.terms.length ≤ T_in →
      TermsWeightLe 1 dLo_r.terms → TermsWeightLe 1 dHi_r.terms →
      ∃ t : StabbingPlanesTree G.numE,
        t.isValid (tseitinCNF G charge) ([] ++ extra) = true ∧
        t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ TreeBounded B T_tree 2 t := by
    intro extra r _ _ dLo_r dHi_r hdLr hdHr hwLr hwHr
    let dLoV : FarkasDeriv (tseitinCNF G charge) ([] ++ extra)
        ⟨vertexSumCoeffs G (List.finRange G.numV), 2 * r⟩ :=
      (dLo_r.scale 2).cast (by
        apply cplineq_ext
        · intro e
          dsimp only [CPLineq.scale, aAll, vertexSumCoeffs]
          rw [vertexEdgeCount_finRange G e]; decide
        · dsimp only [CPLineq.scale]; omega)
    let dHiV : FarkasDeriv (tseitinCNF G charge) ([] ++ extra)
        ⟨fun e => -(vertexSumCoeffs G (List.finRange G.numV) e), -(2 * r)⟩ :=
      (dHi_r.scale 2).cast (by
        apply cplineq_ext
        · intro e
          dsimp only [CPLineq.scale, aAll, vertexSumCoeffs]
          rw [vertexEdgeCount_finRange G e]; decide
        · dsimp only [CPLineq.scale]; omega)
    have hparV : (2 * r) % 2 ≠ (chargeCount G charge (List.finRange G.numV) % 2 : Int) := by
      have hcc := chargeCount_mod2_eq_xorList G charge (List.finRange G.numV)
      dsimp only [totalCharge] at hodd
      rw [hodd] at hcc
      have hcc' : chargeCount G charge (List.finRange G.numV) % 2 = 1 := hcc
      omega
    have hdLV : dLoV.terms.length ≤ T_in := by
      dsimp only [dLoV, FarkasDeriv.cast, FarkasDeriv.scale]; rw [List.length_map]; exact hdLr
    have hdHV : dHiV.terms.length ≤ T_in := by
      dsimp only [dHiV, FarkasDeriv.cast, FarkasDeriv.scale]; rw [List.length_map]; exact hdHr
    have hwLV : TermsWeightLe 2 dLoV.terms := by
      dsimp only [dLoV, FarkasDeriv.cast, FarkasDeriv.scale]
      exact hwLr.scale.mono (by decide)
    have hwHV : TermsWeightLe 2 dHiV.terms := by
      dsimp only [dHiV, FarkasDeriv.cast, FarkasDeriv.scale]
      exact hwHr.scale.mono (by decide)
    exact spRefuteTseitinRec G charge D hdeg G.numV (List.finRange G.numV)
      List.length_finRange (List.nodup_finRange G.numV) (2 * r) ([] ++ extra) T_in
      dLoV dHiV hparV hdLV hdHV hwLV hwHV (by dsimp only [T_in]; omega)
  let dLo0' : FarkasDeriv (tseitinCNF G charge) ([] ++ []) ⟨aAll, 0⟩ := dLo0
  let dHi0' : FarkasDeriv (tseitinCNF G charge) ([] ++ [])
      ⟨fun e => -aAll e, -(0 + (G.numE : Int))⟩ :=
    dHi0.cast (by apply cplineq_ext; intro _; rfl; dsimp only; rw [hsum1]; omega)
  obtain ⟨t, hv, hdp, hlv, hbd⟩ := spBinarySearch (cnf := tseitinCNF G charge) aAll
    B D_sub L_sub T_in T_tree 1 2 [] 0 G.numE hQ0 hcont0
    G.numE 0 [] (Int.le_refl 0) (Int.le_refl _) dLo0' dHi0'
    (by dsimp only [dLo0', T_in]; rw [hdLo0_b.1]; omega)
    (by dsimp only [dHi0', FarkasDeriv.cast, T_in]; rw [hdHi0_b.1]; omega)
    hdLo0_b.2 hdHi0_b.2 (by dsimp only [T_in]; omega) (Nat.le_refl 1)
  have hcnfB : ∀ c ∈ tseitinCNF G charge, lineqUnaryWeight (clauseToCPLineq c) ≤ B := by
    have hplen : ∀ (es : List (Fin G.numE)) (target : Bool) (c : Clause G.numE),
        c ∈ parityClausesAux es target → c.length ≤ es.length := by
      intro es
      induction es with
      | nil =>
          intro target c hc
          cases target <;> simp [parityClausesAux] at hc
          subst hc; exact Nat.le_refl 0
      | cons e es ih =>
          intro target c hc
          dsimp only [parityClausesAux] at hc
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
            have := ih (!target) c' hc'; simp only [List.length_cons]; omega
          · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
            have := ih target c' hc'; simp only [List.length_cons]; omega
    intro c hc
    dsimp only [tseitinCNF] at hc
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
    have hcl := Nat.le_trans (hplen _ _ c hcv) (hdeg v)
    have h1 := lineqUnaryWeight_clause_le c
    have h2 : G.numE * c.length ≤ G.numE * D := Nat.mul_le_mul_left G.numE hcl
    have h3 : 2 * (G.numE * D) = 2 * G.numE * D := (Nat.mul_assoc 2 G.numE D).symm
    dsimp only [B]; omega
  have hT_tree_le : T_tree ≤ T := by
    have hm := Nat.mul_le_mul_left (G.numE + 1) hrec_le
    dsimp only [T_tree, T_in, T]
    rw [Nat.mul_comm recSteps (G.numE + 1)]
    have h1 : (G.numE + 1) * (Nat.log 2 (G.numV + 1) + 2) =
        (G.numE + 1) * (Nat.log 2 (G.numV + 1) + 1) + (G.numE + 1) := by
      rw [Nat.mul_succ]
    omega
  have hlv_le : t.leaves ≤ L := by
    have h1 : (2 * G.numE + 1) ^ recSteps ≤ (2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 1) :=
      Nat.pow_le_pow_right (by omega) hrec_le
    have h2 : (G.numE + 1) * ((2 * G.numE + 1) ^ recSteps * 2 ^ D) ≤
        (2 * G.numE + 1) * ((2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 1) * 2 ^ D) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right (2 ^ D) h1)
    have hpow : (2 * G.numE + 1) * ((2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 1) * 2 ^ D) = L := by
      dsimp only [L]
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * G.numE + 1), ← Nat.pow_succ]
    rw [hpow] at h2
    exact Nat.le_trans hlv h2
  have hsz_le : t.nodeCount ≤ 2 * L := by
    have hnc := t.nodeCount_eq_two_leaves_sub_one; omega
  have hdp_le : t.depth ≤ (Nat.log 2 (G.numV + 1) + 2) * (Nat.log 2 (2 * G.numE + 1) + 1) + D := by
    have hlogE : (if G.numE = 0 then 0 else Nat.log 2 G.numE + 1) ≤
        Nat.log 2 (2 * G.numE + 1) + 1 := by
      split
      · exact Nat.zero_le _
      · have := Nat.log_mono_right (b := 2) (show G.numE ≤ 2 * G.numE + 1 by omega); omega
    have hm := Nat.mul_le_mul_right (Nat.log 2 (2 * G.numE + 1) + 1) hrec_le
    have hs : (Nat.log 2 (G.numV + 1) + 2) * (Nat.log 2 (2 * G.numE + 1) + 1) =
        (Nat.log 2 (G.numV + 1) + 1) * (Nat.log 2 (2 * G.numE + 1) + 1) +
        (Nat.log 2 (2 * G.numE + 1) + 1) := Nat.succ_mul _ _
    dsimp only [D_sub] at hdp; omega
  have hu_le : t.unarySize [] ≤ (2 * L) * ((T + 1) * (3 * (B + 1) + 1) + 2 * B + 2) := by
    have hu := spTree_unarySize_le (B := B) (T := T) (W := 2) (by dsimp only [B]; omega) hcnfB t []
      hv (fun _ h => by cases h) (hbd.mono (Nat.le_refl B) hT_tree_le (Nat.le_refl 2))
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ hsz_le)
  exact ⟨⟨t, hv⟩, hdp_le, hlv_le, hsz_le, hu_le⟩

/-! ### Part 3B: Polynomial-Size `SP` Refutation of Bounded-Cutwidth & Cycle `Tseitin` -/

/-- Edges with one endpoint in `S₁` and the other in `S₂`. -/
def betweenEdges (G : TseitinGraph) (S₁ S₂ : List (Fin G.numV)) : List (Fin G.numE) :=
  (List.finRange G.numE).filter fun e =>
    (memBool (G.endpoints e).1 S₁ && memBool (G.endpoints e).2 S₂) ||
    (memBool (G.endpoints e).1 S₂ && memBool (G.endpoints e).2 S₁)

/-- Boolean list membership `memBool x xs = true` iff `x ∈ xs`. -/
theorem sp_memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (ih.mp h')),
             fun h => h.elim Or.inl (fun h' => Or.inr (ih.mpr h'))⟩

private theorem mem_cutEdges_iff {G : TseitinGraph} {S : List (Fin G.numV)} {e : Fin G.numE} :
    e ∈ cutEdges G S ↔
      xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S) = true := by
  dsimp only [cutEdges]
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange e, h⟩⟩

private theorem cutEdges_split_identity (G : TseitinGraph) (S₁ S₂ : List (Fin G.numV))
    (hdisj : ∀ v ∈ S₁, v ∉ S₂) (e : Fin G.numE) :
    edgeSetCoeffs (cutEdges G S₁) e + edgeSetCoeffs (cutEdges G S₂) e =
      edgeSetCoeffs (cutEdges G (S₁ ++ S₂)) e + 2 * edgeSetCoeffs (betweenEdges G S₁ S₂) e := by
  have hmem_app : ∀ v, memBool v (S₁ ++ S₂) = (memBool v S₁ || memBool v S₂) := fun v => by
    cases h : memBool v (S₁ ++ S₂) with
    | true =>
        rcases List.mem_append.mp (sp_memBool_iff.mp h) with h1 | h2
        · rw [sp_memBool_iff.mpr h1]; rfl
        · rw [sp_memBool_iff.mpr h2]; simp
    | false =>
        cases h1 : memBool v S₁ with
        | true =>
            have := sp_memBool_iff.mpr (List.mem_append_left S₂ (sp_memBool_iff.mp h1))
            rw [h] at this; cases this
        | false =>
            cases h2 : memBool v S₂ with
            | true =>
                have := sp_memBool_iff.mpr (List.mem_append_right S₁ (sp_memBool_iff.mp h2))
                rw [h] at this; cases this
            | false => rfl
  have hnotboth : ∀ v, ¬ (memBool v S₁ = true ∧ memBool v S₂ = true) := fun v ⟨h1, h2⟩ =>
    hdisj v (sp_memBool_iff.mp h1) (sp_memBool_iff.mp h2)
  have hb : e ∈ betweenEdges G S₁ S₂ ↔
      ((memBool (G.endpoints e).1 S₁ && memBool (G.endpoints e).2 S₂) ||
       (memBool (G.endpoints e).1 S₂ && memBool (G.endpoints e).2 S₁)) = true := by
    dsimp only [betweenEdges]; rw [List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange e, h⟩⟩
  dsimp only [edgeSetCoeffs]
  simp only [mem_cutEdges_iff, hb, hmem_app]
  have hnb1 := hnotboth (G.endpoints e).1
  have hnb2 := hnotboth (G.endpoints e).2
  cases ha1 : memBool (G.endpoints e).1 S₁ <;>
  cases ha2 : memBool (G.endpoints e).1 S₂ <;>
  cases hb1 : memBool (G.endpoints e).2 S₁ <;>
  cases hb2 : memBool (G.endpoints e).2 S₂ <;>
  simp [ha1, ha2, hb1, hb2] at hnb1 hnb2 ⊢

private theorem betweenEdges_length_le_cutEdges (G : TseitinGraph) (S₁ S₂ : List (Fin G.numV))
    (hdisj : ∀ v ∈ S₁, v ∉ S₂) :
    (betweenEdges G S₁ S₂).length ≤ (cutEdges G S₁).length := by
  apply nodup_length_le_of_subset _ _ ((List.nodup_finRange G.numE).filter _)
  intro e he
  have hcond := (List.mem_filter.mp he).2
  rw [mem_cutEdges_iff]
  have hnb : ∀ v, memBool v S₂ = true → memBool v S₁ = false := fun v h2 => by
    cases h1 : memBool v S₁ with
    | false => rfl
    | true => exact False.elim (hdisj v (sp_memBool_iff.mp h1) (sp_memBool_iff.mp h2))
  rcases Bool.or_eq_true _ _ |>.mp hcond with h12 | h21
  · rcases Bool.and_eq_true _ _ |>.mp h12 with ⟨ha, hb⟩
    rw [ha, hnb _ hb]; rfl
  · rcases Bool.and_eq_true _ _ |>.mp h21 with ⟨ha, hb⟩
    rw [hnb _ ha, hb]; rfl

private theorem finNatSum_indicator_eq_length {m : Nat} (es : List (Fin m)) (hnd : es.Nodup) :
    finNatSum (fun e => if e ∈ es then 1 else 0) (List.finRange m) = es.length := by
  suffices ∀ (xs : List (Fin m)),
      finNatSum (fun e => if e ∈ es then 1 else 0) xs = (xs.filter fun e => decide (e ∈ es)).length by
    have h := this (List.finRange m)
    rw [h]
    have hle1 : ((List.finRange m).filter fun e => decide (e ∈ es)).length ≤ es.length :=
      nodup_length_le_of_subset _ _ ((List.nodup_finRange m).filter _)
        (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
    have hle2 : es.length ≤ ((List.finRange m).filter fun e => decide (e ∈ es)).length :=
      nodup_length_le_of_subset _ _ hnd
        (fun e he => List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩)
    omega
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [finNatSum, ih, List.filter_cons]
      by_cases hx : x ∈ es
      · have hd : decide (x ∈ es) = true := decide_eq_true hx
        rw [hd]; simp only [hx, ↓reduceIte, List.length_cons]; omega
      · have hd : decide (x ∈ es) = false := decide_eq_false hx
        rw [hd]; simp only [hx, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]

/-- Predicate: every recursive balanced bisection of vertex ordering `S` has cut size `≤ W`. -/
def HasBisectionCutwidth (G : TseitinGraph) (W : Nat) (S : List (Fin G.numV)) : Prop :=
  ∀ (a len : Nat), a + len ≤ S.length → (cutEdges G ((S.drop a).take len)).length ≤ W

private theorem HasBisectionCutwidth.take {G : TseitinGraph} {W : Nat} {S : List (Fin G.numV)}
    (h : HasBisectionCutwidth G W S) (k : Nat) : HasBisectionCutwidth G W (S.take k) := by
  intro a len hle
  rw [List.length_take] at hle
  have hle' : a + len ≤ S.length := by rw [Nat.min_def] at hle; split at hle <;> omega
  have hslice : ((S.take k).drop a).take len = (S.drop a).take len := by
    rw [List.drop_take, List.take_take]
    have hk : min len (k - a) = len := by
      rw [Nat.min_def] at hle ⊢; split at hle <;> split <;> omega
    rw [hk]
  rw [hslice]
  exact h a len hle'

private theorem HasBisectionCutwidth.drop {G : TseitinGraph} {W : Nat} {S : List (Fin G.numV)}
    (h : HasBisectionCutwidth G W S) (k : Nat) : HasBisectionCutwidth G W (S.drop k) := by
  intro a len hle
  have hld := List.length_drop (i := k) (l := S)
  if hlen0 : len = 0 then
    subst hlen0
    have h0 : ((S.drop k).drop a).take 0 = (S.drop 0).take 0 := rfl
    rw [h0]; exact h 0 0 (Nat.zero_le _)
  else
    have hle' : (k + a) + len ≤ S.length := by omega
    rw [List.drop_drop]
    exact h (k + a) len hle'

private theorem cutEdges_singleton_eq_incEdges (G : TseitinGraph) (v : Fin G.numV) :
    cutEdges G [v] = incEdges G v := by
  dsimp only [cutEdges, incEdges]
  congr 1; funext e
  have hne := G.no_self_loop e
  dsimp only [memBool, List.any_cons, List.any_nil, Bool.or_false]
  by_cases h1 : (G.endpoints e).1 = v
  · have h2 : (G.endpoints e).2 ≠ v := fun h2 => hne (h1.trans h2.symm)
    simp [h1, h2]
  · by_cases h2 : (G.endpoints e).2 = v
    · simp [h1, h2]
    · simp [h1, h2]

private theorem cutEdges_finRange_eq_nil (G : TseitinGraph) :
    cutEdges G (List.finRange G.numV) = [] := by
  dsimp only [cutEdges]
  rw [List.filter_eq_nil_iff]
  intro e _
  have h1 : memBool (G.endpoints e).1 (List.finRange G.numV) = true :=
    sp_memBool_iff.mpr (List.mem_finRange _)
  have h2 : memBool (G.endpoints e).2 (List.finRange G.numV) = true :=
    sp_memBool_iff.mpr (List.mem_finRange _)
  rw [h1, h2]; decide

/-- Recursive cut-edge parity-halving `SP` refutation for graphs of bisection cutwidth `≤ W`. -/
private theorem spRefuteTseitinCutwidthRec (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (W D : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) :
    let B := 2 * G.numE * D + 6 * G.numE + 4 * D + 8
    ∀ (k : Nat) (S : List (Fin G.numV)), S.length = k → S.Nodup →
      HasBisectionCutwidth G W S →
      ∀ (M : Int) (ctx : List (CPLineq G.numE)) (T : Nat)
        (dLo : FarkasDeriv (tseitinCNF G charge) ctx ⟨edgeSetCoeffs (cutEdges G S), M⟩)
        (dHi : FarkasDeriv (tseitinCNF G charge) ctx ⟨fun e => -(edgeSetCoeffs (cutEdges G S) e), -M⟩),
        (M % 2 ≠ (chargeCount G charge S % 2 : Int)) →
        dLo.terms.length ≤ T → dHi.terms.length ≤ T →
        TermsWeightLe 2 dLo.terms → TermsWeightLe 2 dHi.terms →
        1 ≤ T →
        ∃ t : StabbingPlanesTree G.numE,
          t.isValid (tseitinCNF G charge) ctx = true ∧
          t.depth ≤ 2 * (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) *
            (Nat.log 2 (W + 1) + 1) + D ∧
          t.leaves ≤ ((W + 1) ^ 2) ^ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * 2 ^ D ∧
          TreeBounded B
            (T + 2 * (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * (G.numE + 1) + D) 2 t := by
  intro B k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hlen hnd hcw M ctx T dLo dHi hpar hdLoL hdHiL hdLoW hdHiW hT1
      if hk0 : k = 0 then
        subst hk0
        rcases S with _ | ⟨_, _⟩
        · have hMne : M ≠ 0 := by
            intro h0; subst h0; simp [chargeCount] at hpar
          have hcut0 : cutEdges G [] = [] := by
            dsimp only [cutEdges]; rw [List.filter_eq_nil_iff]
            intro _ _; simp [memBool]
          have hzero_c : edgeSetCoeffs (cutEdges G []) = fun _ => 0 := by
            rw [hcut0]; funext _; rfl
          if hpos : 1 ≤ M then
            have hcon : (⟨edgeSetCoeffs (cutEdges G []), M⟩ : CPLineq G.numE).isContradiction = true := by
              rw [hzero_c]; dsimp only [CPLineq.isContradiction]
              rw [Bool.and_eq_true]
              exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true hpos⟩
            exact ⟨dLo.toLeaf, dLo.toLeaf_valid hcon, Nat.zero_le _,
              by simp; exact Nat.one_le_two_pow,
              ⟨by simp; omega, hdLoW⟩⟩
          else
            have hcon :
                (⟨fun e => -(edgeSetCoeffs (cutEdges G []) e), -M⟩ : CPLineq G.numE).isContradiction = true := by
              rw [hzero_c]; dsimp only [CPLineq.isContradiction]
              rw [Bool.and_eq_true]
              exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
            exact ⟨dHi.toLeaf, dHi.toLeaf_valid hcon, Nat.zero_le _,
              by simp; exact Nat.one_le_two_pow,
              ⟨by simp; omega, hdHiW⟩⟩
        · simp at hlen
      else if hk1 : k = 1 then
        subst hk1
        rcases S with _ | ⟨v, _ | _⟩
        · simp at hlen
        · have hce := cutEdges_singleton_eq_incEdges G v
          let dLo' : FarkasDeriv (tseitinCNF G charge) ctx ⟨edgeSetCoeffs (incEdges G v), M⟩ :=
            dLo.cast (by rw [hce])
          let dHi' : FarkasDeriv (tseitinCNF G charge) ctx
              ⟨fun e => -(edgeSetCoeffs (incEdges G v) e), -M⟩ :=
            dHi.cast (by rw [hce])
          have hpar' : M % 2 ≠ (if charge v then 1 else 0) := by
            dsimp only [chargeCount] at hpar
            cases hv : charge v <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] at hpar ⊢ <;> omega
          have dCl : ∀ c ∈ parityClausesAux (incEdges G v) (charge v),
              ∃ d : FarkasDeriv (tseitinCNF G charge) ctx (clauseToCPLineq c),
                d.terms.length ≤ T ∧ TermsWeightLe 2 d.terms := by
            intro c hc
            have hmem : c ∈ tseitinCNF G charge :=
              List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
            refine ⟨FarkasDeriv.clause ctx hmem, ?_, fun p hp => by
              dsimp only [FarkasDeriv.clause] at hp; rw [List.mem_singleton.mp hp]; omega⟩
            dsimp only [FarkasDeriv.clause, List.length_singleton]; exact hT1
          have hnd_inc : (incEdges G v).Nodup := (List.nodup_finRange G.numE).filter _
          obtain ⟨t, hv, hdp, hlv, hbd⟩ := spRefuteParityList B 2 (by dsimp only [B]; omega)
            (by decide) (incEdges G v) hnd_inc (charge v) M ctx T dLo' dHi' dCl hpar'
            hdLoL hdHiL hdLoW hdHiW
          have hdv := hdeg v
          refine ⟨t, hv, by simp; omega, ?_, ?_⟩
          · simp only [Nat.le_refl, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
            exact Nat.le_trans hlv (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdv)
          · simp only [Nat.le_refl, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
            exact hbd.mono (Nat.le_refl B) (by omega) (Nat.le_refl 2)
        · simp at hlen
      else
        have hk2 : 2 ≤ k := by omega
        let half := k / 2
        let S₁ := S.take half
        let S₂ := S.drop half
        have hS_eq : S = S₁ ++ S₂ := (List.take_append_drop half S).symm
        have hnd_app : (S₁ ++ S₂).Nodup := hS_eq ▸ hnd
        have hnd1 : S₁.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : S₂.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ v ∈ S₁, v ∉ S₂ :=
          fun v hv hv2 => (List.nodup_append.mp hnd_app).2.2 v hv v hv2 rfl
        have hlen1 : S₁.length = half := by dsimp only [S₁]; rw [List.length_take]; omega
        have hlen2 : S₂.length = k - half := by dsimp only [S₂]; rw [List.length_drop]; omega
        have hcw1 : HasBisectionCutwidth G W S₁ := hcw.take half
        have hcw2 : HasBisectionCutwidth G W S₂ := hcw.drop half
        have hcut1_le : (cutEdges G S₁).length ≤ W := by
          have h := hcw 0 half (by dsimp only [half]; omega)
          simpa [S₁] using h
        have hcut1_le_E : (cutEdges G S₁).length ≤ G.numE := by
          dsimp only [cutEdges]
          exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        have hbet_le : (betweenEdges G S₁ S₂).length ≤ W :=
          Nat.le_trans (betweenEdges_length_le_cutEdges G S₁ S₂ hdisj) hcut1_le
        have hbet_le_E : (betweenEdges G S₁ S₂).length ≤ G.numE :=
          Nat.le_trans (betweenEdges_length_le_cutEdges G S₁ S₂ hdisj) hcut1_le_E
        let subSteps := Nat.log 2 (k - 1)
        let D_sub := 2 * subSteps * (Nat.log 2 (W + 1) + 1) + D
        let L_sub := ((W + 1) ^ 2) ^ subSteps * 2 ^ D
        let T_in := G.numE + 1
        let T_next := T + 2 * (G.numE + 1)
        let T_tree := T + 2 * (subSteps + 1) * (G.numE + 1) + D
        have hstep_log : ∀ m : Nat, 1 ≤ m → m ≤ (k + 1) / 2 →
            (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) ≤ subSteps := by
          intro m hm1 hle
          if hm : m ≤ 1 then simp [hm]
          else
            simp only [hm, ↓reduceIte]
            rw [← log2_two_mul (by omega : m - 1 ≠ 0)]
            exact Nat.log_mono_right (by omega)
        have hsub1 := hstep_log half (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        have hsub2 := hstep_log (k - half) (by dsimp only [half]; omega) (by dsimp only [half]; omega)
        let w1 := (cutEdges G S₁).length
        let wb := (betweenEdges G S₁ S₂).length
        let ind1 : Fin G.numE → Nat := fun e => if e ∈ cutEdges G S₁ then 1 else 0
        let indB : Fin G.numE → Nat := fun e => if e ∈ betweenEdges G S₁ S₂ then 1 else 0
        have hind1_sum : finNatSum ind1 (List.finRange G.numE) = w1 :=
          finNatSum_indicator_eq_length (cutEdges G S₁) ((List.nodup_finRange G.numE).filter _)
        have hindB_sum : finNatSum indB (List.finRange G.numE) = wb :=
          finNatSum_indicator_eq_length (betweenEdges G S₁ S₂) ((List.nodup_finRange G.numE).filter _)
        have hQ1 : ∀ (r : Int), 0 ≤ r → r ≤ 0 + (w1 : Int) →
            lineqUnaryWeight ⟨edgeSetCoeffs (cutEdges G S₁), r⟩ ≤ B ∧
            lineqUnaryWeight (negSlab ⟨edgeSetCoeffs (cutEdges G S₁), r⟩) ≤ B := by
          intro r h1 h2
          have hq1 := lineqUnaryWeight_le_of_bounds ⟨edgeSetCoeffs (cutEdges G S₁), r⟩ 1 G.numE
            (fun e => by dsimp only [edgeSetCoeffs]; split <;> decide) (by dsimp only; omega)
          have hq2 := lineqUnaryWeight_le_of_bounds (negSlab ⟨edgeSetCoeffs (cutEdges G S₁), r⟩)
            1 (G.numE + 1)
            (fun e => by dsimp only [negSlab, edgeSetCoeffs]; split <;> decide)
            (by dsimp only [negSlab]; omega)
          dsimp only [B]; omega
        have hQB : ∀ (r : Int), 0 ≤ r → r ≤ 0 + (wb : Int) →
            lineqUnaryWeight ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), r⟩ ≤ B ∧
            lineqUnaryWeight (negSlab ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), r⟩) ≤ B := by
          intro r h1 h2
          have hq1 := lineqUnaryWeight_le_of_bounds ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), r⟩
            1 G.numE (fun e => by dsimp only [edgeSetCoeffs]; split <;> decide) (by dsimp only; omega)
          have hq2 := lineqUnaryWeight_le_of_bounds
            (negSlab ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), r⟩) 1 (G.numE + 1)
            (fun e => by dsimp only [negSlab, edgeSetCoeffs]; split <;> decide)
            (by dsimp only [negSlab]; omega)
          dsimp only [B]; omega
        -- Outer binary search on `cutEdges G S₁` (`[0, w1]`)
        have hcont1 : ∀ (extra1 : List (CPLineq G.numE)) (r₁ : Int),
            0 ≤ r₁ → r₁ ≤ 0 + (w1 : Int) →
            (dLo₁ : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra1)
              ⟨edgeSetCoeffs (cutEdges G S₁), r₁⟩) →
            (dHi₁ : FarkasDeriv (tseitinCNF G charge) (ctx ++ extra1)
              ⟨fun e => -(edgeSetCoeffs (cutEdges G S₁) e), -r₁⟩) →
            dLo₁.terms.length ≤ T_in → dHi₁.terms.length ≤ T_in →
            TermsWeightLe 1 dLo₁.terms → TermsWeightLe 1 dHi₁.terms →
            ∃ t : StabbingPlanesTree G.numE,
              t.isValid (tseitinCNF G charge) (ctx ++ extra1) = true ∧
              t.depth ≤ (Nat.log 2 (W + 1) + 1) + D_sub ∧
              t.leaves ≤ (W + 1) * L_sub ∧
              TreeBounded B T_tree 2 t := by
          intro extra1 r₁ _ _ dLo₁ dHi₁ hdL1 hdH1 hwL1 hwH1
          if hpar1 : r₁ % 2 ≠ (chargeCount G charge S₁ % 2 : Int) then
            obtain ⟨t, hv, hdp, hlv, hbd⟩ := ih half (by dsimp only [half]; omega) S₁ hlen1 hnd1
              hcw1 r₁ (ctx ++ extra1) T_next dLo₁ dHi₁ hpar1
              (by dsimp only [T_next, T_in] at *; omega)
              (by dsimp only [T_next, T_in] at *; omega)
              (hwL1.mono (by decide)) (hwH1.mono (by decide))
              (by dsimp only [T_next]; omega)
            refine ⟨t, hv, ?_, ?_, ?_⟩
            · have hm := Nat.mul_le_mul_right (Nat.log 2 (W + 1) + 1)
                (Nat.mul_le_mul_left 2 hsub1)
              have hdp' : t.depth ≤ 2 * (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) *
                  (Nat.log 2 (W + 1) + 1) + D := hdp
              dsimp only [D_sub]; omega
            · have h1 := Nat.pow_le_pow_right (Nat.pow_pos (n := 2) (Nat.succ_pos W)) hsub1
              have h2 : L_sub ≤ (W + 1) * L_sub := Nat.le_mul_of_pos_left L_sub (by omega)
              exact Nat.le_trans hlv (Nat.le_trans (Nat.mul_le_mul_right (2 ^ D) h1) h2)
            · have hTle : T_next + 2 * (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) *
                  (G.numE + 1) + D ≤ T_tree := by
                have hm := Nat.mul_le_mul_right (G.numE + 1) (Nat.mul_le_mul_left 2 hsub1)
                dsimp only [T_next, T_tree]
                have h2s : 2 * (subSteps + 1) * (G.numE + 1) =
                    2 * subSteps * (G.numE + 1) + 2 * (G.numE + 1) := by
                  calc 2 * (subSteps + 1) * (G.numE + 1)
                      = (2 * subSteps + 2) * (G.numE + 1) := by rw [Nat.mul_add 2 subSteps 1, Nat.mul_one]
                    _ = 2 * subSteps * (G.numE + 1) + 2 * (G.numE + 1) := Nat.add_mul _ _ _
                omega
              exact hbd.mono (Nat.le_refl B) hTle (Nat.le_refl 2)
          else
            -- Inner binary search on `betweenEdges G S₁ S₂` (`[0, wb]`)
            have hcontB : ∀ (extra2 : List (CPLineq G.numE)) (rB : Int),
                0 ≤ rB → rB ≤ 0 + (wb : Int) →
                (dLoB : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ extra2)
                  ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), rB⟩) →
                (dHiB : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ extra2)
                  ⟨fun e => -(edgeSetCoeffs (betweenEdges G S₁ S₂) e), -rB⟩) →
                dLoB.terms.length ≤ T_in → dHiB.terms.length ≤ T_in →
                TermsWeightLe 1 dLoB.terms → TermsWeightLe 1 dHiB.terms →
                ∃ t : StabbingPlanesTree G.numE,
                  t.isValid (tseitinCNF G charge) ((ctx ++ extra1) ++ extra2) = true ∧
                  t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ TreeBounded B T_tree 2 t := by
              intro extra2 rB _ _ dLoB dHiB hdLB hdHB hwLB hwHB
              have hcc_eq : chargeCount G charge S =
                  chargeCount G charge S₁ + chargeCount G charge S₂ := by
                rw [hS_eq, chargeCount_append]
              have hpar2 : (M + 2 * rB - r₁) % 2 ≠ (chargeCount G charge S₂ % 2 : Int) := by
                rw [hcc_eq] at hpar; omega
              let dLo₂ : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ extra2)
                  ⟨edgeSetCoeffs (cutEdges G S₂), M + 2 * rB - r₁⟩ :=
                ((((dLo.weaken extra1).weaken extra2).add (dLoB.scale 2)).add
                  (dHi₁.weaken extra2)).cast (by
                    apply cplineq_ext
                    · intro e
                      have hid := cutEdges_split_identity G S₁ S₂ hdisj e
                      rw [← hS_eq] at hid
                      dsimp only [CPLineq.add, CPLineq.scale]; omega
                    · dsimp only [CPLineq.add, CPLineq.scale]; omega)
              let dHi₂ : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ extra2)
                  ⟨fun e => -(edgeSetCoeffs (cutEdges G S₂) e), -(M + 2 * rB - r₁)⟩ :=
                ((((dHi.weaken extra1).weaken extra2).add (dHiB.scale 2)).add
                  (dLo₁.weaken extra2)).cast (by
                    apply cplineq_ext
                    · intro e
                      have hid := cutEdges_split_identity G S₁ S₂ hdisj e
                      rw [← hS_eq] at hid
                      dsimp only [CPLineq.add, CPLineq.scale]; omega
                    · dsimp only [CPLineq.add, CPLineq.scale]; omega)
              have hdL2 : dLo₂.terms.length ≤ T_next := by
                dsimp only [dLo₂, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
                  FarkasDeriv.scale, T_next, T_in]
                simp only [List.length_append, List.length_map]; omega
              have hdH2 : dHi₂.terms.length ≤ T_next := by
                dsimp only [dHi₂, FarkasDeriv.cast, FarkasDeriv.add, FarkasDeriv.weaken,
                  FarkasDeriv.scale, T_next, T_in]
                simp only [List.length_append, List.length_map]; omega
              have hwL2 : TermsWeightLe 2 dLo₂.terms :=
                TermsWeightLe.append (TermsWeightLe.append hdLoW (hwLB.scale.mono (by decide)))
                  (hwH1.mono (by decide))
              have hwH2 : TermsWeightLe 2 dHi₂.terms :=
                TermsWeightLe.append (TermsWeightLe.append hdHiW (hwHB.scale.mono (by decide)))
                  (hwL1.mono (by decide))
              obtain ⟨t, hv, hdp, hlv, hbd⟩ := ih (k - half) (by dsimp only [half]; omega) S₂ hlen2
                hnd2 hcw2 (M + 2 * rB - r₁) ((ctx ++ extra1) ++ extra2) T_next dLo₂ dHi₂ hpar2
                hdL2 hdH2 hwL2 hwH2 (by dsimp only [T_next]; omega)
              refine ⟨t, hv, ?_, ?_, ?_⟩
              · have hm := Nat.mul_le_mul_right (Nat.log 2 (W + 1) + 1)
                  (Nat.mul_le_mul_left 2 hsub2)
                have hdp' : t.depth ≤ 2 * (if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1) *
                    (Nat.log 2 (W + 1) + 1) + D := hdp
                dsimp only [D_sub]; omega
              · exact Nat.le_trans hlv (Nat.mul_le_mul_right (2 ^ D)
                  (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos W)) hsub2))
              · have hTle : T_next + 2 * (if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1) *
                    (G.numE + 1) + D ≤ T_tree := by
                  have hm := Nat.mul_le_mul_right (G.numE + 1) (Nat.mul_le_mul_left 2 hsub2)
                  dsimp only [T_next, T_tree]
                  have h2s : 2 * (subSteps + 1) * (G.numE + 1) =
                      2 * subSteps * (G.numE + 1) + 2 * (G.numE + 1) := by
                    calc 2 * (subSteps + 1) * (G.numE + 1)
                        = (2 * subSteps + 2) * (G.numE + 1) := by rw [Nat.mul_add 2 subSteps 1, Nat.mul_one]
                      _ = 2 * subSteps * (G.numE + 1) + 2 * (G.numE + 1) := Nat.add_mul _ _ _
                  omega
                exact hbd.mono (Nat.le_refl B) hTle (Nat.le_refl 2)
            let dLoB0 := farkasBoxLower (tseitinCNF G charge) (ctx ++ extra1) indB
            let dHiB0 := farkasBoxUpper (tseitinCNF G charge) (ctx ++ extra1) indB
            have hdLoB0_b := farkasBoxLower_bounds (tseitinCNF G charge) (ctx ++ extra1) indB 1
              (fun e => by dsimp only [indB]; split <;> decide)
            have hdHiB0_b := farkasBoxUpper_bounds (tseitinCNF G charge) (ctx ++ extra1) indB 1
              (fun e => by dsimp only [indB]; split <;> decide)
            have hctxB0 : ctx ++ extra1 = (ctx ++ extra1) ++ [] := (List.append_nil _).symm
            let dLoB0' : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ [])
                ⟨edgeSetCoeffs (betweenEdges G S₁ S₂), 0⟩ :=
              (dLoB0.cast (by
                apply cplineq_ext
                · intro e; dsimp only [indB, edgeSetCoeffs]; split <;> rfl
                · rfl)).castCtx hctxB0
            let dHiB0' : FarkasDeriv (tseitinCNF G charge) ((ctx ++ extra1) ++ [])
                ⟨fun e => -(edgeSetCoeffs (betweenEdges G S₁ S₂) e), -(0 + (wb : Int))⟩ :=
              (dHiB0.cast (by
                apply cplineq_ext
                · intro e; dsimp only [indB, edgeSetCoeffs]; split <;> rfl
                · dsimp only; rw [hindB_sum]; omega)).castCtx hctxB0
            have hdLB0_l : dLoB0'.terms.length ≤ T_in := by
              dsimp only [dLoB0', FarkasDeriv.castCtx, FarkasDeriv.cast, T_in]; rw [hdLoB0_b.1]; omega
            have hdHB0_l : dHiB0'.terms.length ≤ T_in := by
              dsimp only [dHiB0', FarkasDeriv.castCtx, FarkasDeriv.cast, T_in]; rw [hdHiB0_b.1]; omega
            obtain ⟨tB, hvB, hdpB, hlvB, hbdB⟩ := spBinarySearch (cnf := tseitinCNF G charge)
              (edgeSetCoeffs (betweenEdges G S₁ S₂)) B D_sub L_sub T_in T_tree 1 2
              (ctx ++ extra1) 0 wb hQB hcontB wb 0 [] (Int.le_refl 0) (Int.le_refl _)
              dLoB0' dHiB0' hdLB0_l hdHB0_l hdLoB0_b.2 hdHiB0_b.2 (by dsimp only [T_in]; omega)
              (Nat.le_refl 1)
            rw [← hctxB0] at hvB
            refine ⟨tB, hvB, ?_, Nat.le_trans hlvB (Nat.mul_le_mul_right L_sub (by omega)), hbdB⟩
            have hlogb : (if wb = 0 then 0 else Nat.log 2 wb + 1) ≤ Nat.log 2 (W + 1) + 1 := by
              split
              · exact Nat.zero_le _
              · have := Nat.log_mono_right (b := 2) (show wb ≤ W + 1 by omega); omega
            omega
        let dLo10 := farkasBoxLower (tseitinCNF G charge) ctx ind1
        let dHi10 := farkasBoxUpper (tseitinCNF G charge) ctx ind1
        have hdLo10_b := farkasBoxLower_bounds (tseitinCNF G charge) ctx ind1 1
          (fun e => by dsimp only [ind1]; split <;> decide)
        have hdHi10_b := farkasBoxUpper_bounds (tseitinCNF G charge) ctx ind1 1
          (fun e => by dsimp only [ind1]; split <;> decide)
        have hctx0 : ctx = ctx ++ [] := (List.append_nil ctx).symm
        let dLo10' : FarkasDeriv (tseitinCNF G charge) (ctx ++ [])
            ⟨edgeSetCoeffs (cutEdges G S₁), 0⟩ :=
          (dLo10.cast (by
            apply cplineq_ext
            · intro e; dsimp only [ind1, edgeSetCoeffs]; split <;> rfl
            · rfl)).castCtx hctx0
        let dHi10' : FarkasDeriv (tseitinCNF G charge) (ctx ++ [])
            ⟨fun e => -(edgeSetCoeffs (cutEdges G S₁) e), -(0 + (w1 : Int))⟩ :=
          (dHi10.cast (by
            apply cplineq_ext
            · intro e; dsimp only [ind1, edgeSetCoeffs]; split <;> rfl
            · dsimp only; rw [hind1_sum]; omega)).castCtx hctx0
        have hdL10_l : dLo10'.terms.length ≤ T_in := by
          dsimp only [dLo10', FarkasDeriv.castCtx, FarkasDeriv.cast, T_in]; rw [hdLo10_b.1]; omega
        have hdH10_l : dHi10'.terms.length ≤ T_in := by
          dsimp only [dHi10', FarkasDeriv.castCtx, FarkasDeriv.cast, T_in]; rw [hdHi10_b.1]; omega
        obtain ⟨t, hv, hdp, hlv, hbd⟩ := spBinarySearch (cnf := tseitinCNF G charge)
          (edgeSetCoeffs (cutEdges G S₁)) B ((Nat.log 2 (W + 1) + 1) + D_sub) ((W + 1) * L_sub)
          T_in T_tree 1 2 ctx 0 w1 hQ1 hcont1 w1 0 [] (Int.le_refl 0) (Int.le_refl _)
          dLo10' dHi10' hdL10_l hdH10_l hdLo10_b.2 hdHi10_b.2 (by dsimp only [T_in]; omega)
          (Nat.le_refl 1)
        rw [← hctx0] at hv
        have hnk1 : ¬ k ≤ 1 := by omega
        refine ⟨t, hv, ?_, ?_, ?_⟩
        · simp only [hnk1, ↓reduceIte]
          have hlog1 : (if w1 = 0 then 0 else Nat.log 2 w1 + 1) ≤ Nat.log 2 (W + 1) + 1 := by
            split
            · exact Nat.zero_le _
            · have := Nat.log_mono_right (b := 2) (show w1 ≤ W + 1 by omega); omega
          have h2s : 2 * (subSteps + 1) * (Nat.log 2 (W + 1) + 1) =
              2 * subSteps * (Nat.log 2 (W + 1) + 1) + 2 * (Nat.log 2 (W + 1) + 1) := by
            calc 2 * (subSteps + 1) * (Nat.log 2 (W + 1) + 1)
                = (2 * subSteps + 2) * (Nat.log 2 (W + 1) + 1) := by
                  rw [Nat.mul_add 2 subSteps 1, Nat.mul_one]
              _ = 2 * subSteps * (Nat.log 2 (W + 1) + 1) + 2 * (Nat.log 2 (W + 1) + 1) :=
                  Nat.add_mul _ _ _
          dsimp only [D_sub, subSteps] at hdp h2s ⊢; omega
        · simp only [hnk1, ↓reduceIte]
          have hsq : (W + 1) * ((W + 1) * L_sub) = ((W + 1) ^ 2) ^ (subSteps + 1) * 2 ^ D := by
            dsimp only [L_sub]
            calc (W + 1) * ((W + 1) * (((W + 1) ^ 2) ^ subSteps * 2 ^ D))
                = ((W + 1) * (W + 1)) * (((W + 1) ^ 2) ^ subSteps * 2 ^ D) := by rw [← Nat.mul_assoc]
              _ = ((W + 1) ^ 2) * (((W + 1) ^ 2) ^ subSteps * 2 ^ D) := by rw [← Nat.pow_two]
              _ = (((W + 1) ^ 2) ^ subSteps * ((W + 1) ^ 2)) * 2 ^ D := by
                    rw [← Nat.mul_assoc, Nat.mul_comm ((W + 1) ^ 2)]
              _ = ((W + 1) ^ 2) ^ (subSteps + 1) * 2 ^ D := by rw [← Nat.pow_succ]
          rw [← hsq]
          exact Nat.le_trans hlv (Nat.mul_le_mul_right ((W + 1) * L_sub) (by omega))
        · simp only [hnk1, ↓reduceIte]
          exact hbd

/-- **Theorem (`sp_refutes_tseitin_cutwidth_poly`):**
Every odd-charged Tseitin graph `G` of maximum degree `≤ D` admitting a vertex ordering of
bisection cutwidth `≤ W` has an explicit polynomial-size, logarithmic-depth Stabbing Planes
refutation (`O(|V|^{2 log₂(W + 1) + 2} · 2^D)` leaves and depth `O(log |V| · log(W + 1) + D)`). -/
theorem sp_refutes_tseitin_cutwidth_poly (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (W D : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hcw : HasBisectionCutwidth G W (List.finRange G.numV)) :
    let e := Nat.log 2 ((W + 1) ^ 2) + 1
    let L := 2 ^ e * (G.numV + 1) ^ e * 2 ^ D
    ∃ π : StabbingPlanesProof (tseitinCNF G charge),
      spDepth π ≤ 2 * (Nat.log 2 (G.numV + 1) + 1) * (Nat.log 2 (W + 1) + 1) + D ∧
      spLeaves π ≤ L ∧
      spSize π ≤ 2 * L := by
  intro e L
  have hcutV := cutEdges_finRange_eq_nil G
  let d0 : FarkasDeriv (tseitinCNF G charge) [] ⟨edgeSetCoeffs (cutEdges G (List.finRange G.numV)), 0⟩ :=
    (FarkasDeriv.zero (tseitinCNF G charge) []).cast (by
      apply cplineq_ext
      · intro edge; rw [hcutV]; rfl
      · rfl)
  let d0Neg : FarkasDeriv (tseitinCNF G charge) []
      ⟨fun edge => -(edgeSetCoeffs (cutEdges G (List.finRange G.numV)) edge), -0⟩ :=
    (FarkasDeriv.zero (tseitinCNF G charge) []).cast (by
      apply cplineq_ext
      · intro edge; rw [hcutV]; rfl
      · rfl)
  have hpar : (0 : Int) % 2 ≠ (chargeCount G charge (List.finRange G.numV) % 2 : Int) := by
    have hcc := chargeCount_mod2_eq_xorList G charge (List.finRange G.numV)
    dsimp only [totalCharge] at hodd
    rw [hodd] at hcc
    have hcc' : chargeCount G charge (List.finRange G.numV) % 2 = 1 := hcc
    omega
  obtain ⟨t, hv, hdp, hlv, _⟩ := spRefuteTseitinCutwidthRec G charge W D hdeg
    G.numV (List.finRange G.numV) List.length_finRange (List.nodup_finRange G.numV) hcw
    0 [] 1 d0 d0Neg hpar
    (by dsimp only [d0, FarkasDeriv.cast, FarkasDeriv.zero]; exact Nat.zero_le 1)
    (by dsimp only [d0Neg, FarkasDeriv.cast, FarkasDeriv.zero]; exact Nat.zero_le 1)
    (fun _ h => by cases h) (fun _ h => by cases h) (Nat.le_refl 1)
  have hsteps_le : (if G.numV ≤ 1 then 0 else Nat.log 2 (G.numV - 1) + 1) ≤
      Nat.log 2 (G.numV + 1) + 1 := by
    split
    · exact Nat.zero_le _
    · have := Nat.log_mono_right (b := 2) (show G.numV - 1 ≤ G.numV + 1 by omega); omega
  have hpow_le : ((W + 1) ^ 2) ^ (if G.numV ≤ 1 then 0 else Nat.log 2 (G.numV - 1) + 1) ≤
      2 ^ e * (G.numV + 1) ^ e := by
    have hbase : (W + 1) ^ 2 ≤ 2 ^ e :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((W + 1) ^ 2))
    have h1 := Nat.pow_le_pow_left hbase (if G.numV ≤ 1 then 0 else Nat.log 2 (G.numV - 1) + 1)
    have h2 := Nat.pow_le_pow_right (Nat.one_le_two_pow : 1 ≤ 2 ^ e) hsteps_le
    have h3 : (2 ^ e) ^ (Nat.log 2 (G.numV + 1) + 1) =
        2 ^ e * (2 ^ Nat.log 2 (G.numV + 1)) ^ e := by
      rw [Nat.pow_succ, Nat.mul_comm ((2 ^ e) ^ _), ← Nat.pow_mul, Nat.mul_comm e, Nat.pow_mul]
    have h4 : 2 ^ Nat.log 2 (G.numV + 1) ≤ G.numV + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have h5 := Nat.mul_le_mul_left (2 ^ e) (Nat.pow_le_pow_left h4 e)
    exact Nat.le_trans h1 (Nat.le_trans h2 (h3 ▸ h5))
  have hlv_le : t.leaves ≤ L :=
    Nat.le_trans hlv (Nat.mul_le_mul_right (2 ^ D) hpow_le)
  have hsz_le : t.nodeCount ≤ 2 * L := by
    have hnc := t.nodeCount_eq_two_leaves_sub_one; omega
  have hdp_le : t.depth ≤ 2 * (Nat.log 2 (G.numV + 1) + 1) * (Nat.log 2 (W + 1) + 1) + D := by
    have hm := Nat.mul_le_mul_right (Nat.log 2 (W + 1) + 1) (Nat.mul_le_mul_left 2 hsteps_le)
    omega
  exact ⟨⟨t, hv⟩, hdp_le, hlv_le, hsz_le⟩

/-- Concrete `n`-vertex cycle graph `C_n` (`n ≥ 3`), which has max degree `2` and bisection
cutwidth `2`. -/
def cycleGraph (n : Nat) (hn : 3 ≤ n) : TseitinGraph where
  numV := n
  numE := n
  endpoints e := (e, ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
  no_self_loop e h := by
    have hval := congrArg Fin.val h
    dsimp only at hval
    have hlt := e.isLt
    by_cases hlast : e.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have heq : e.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval; omega

/-- Odd vertex charge on `cycleGraph n hn` (charge `1` at vertex `0`, `0` elsewhere). -/
def cycleOddCharge (n : Nat) (hn : 3 ≤ n) : Fin (cycleGraph n hn).numV → Bool :=
  fun v => decide (v.val = 0)

private theorem cycleOddCharge_total (n : Nat) (hn : 3 ≤ n) :
    totalCharge (cycleGraph n hn) (cycleOddCharge n hn) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let f : Fin (m + 1) → Bool := fun v => decide (v.val = 0)
  change xorList f (List.finRange (m + 1)) = true
  have hzero : ∀ (xs : List (Fin (m + 1))), (∀ v ∈ xs, v.val ≠ 0) → xorList f xs = false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [xorList]
        have hx0 : f x = false := decide_eq_false (hxs x List.mem_cons_self)
        rw [hx0, ih (fun v hv => hxs v (List.mem_cons_of_mem _ hv))]; rfl
  rw [List.finRange_succ]
  dsimp only [xorList]
  have htail : xorList f ((List.finRange m).map Fin.succ) = false := by
    apply hzero
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.succ_ne_zero u.val
  have hhead : f (0 : Fin (m + 1)) = true := rfl
  rw [hhead, htail]; rfl

private theorem cycleGraph_deg_le_two (n : Nat) (hn : 3 ≤ n) (v : Fin (cycleGraph n hn).numV) :
    (incEdges (cycleGraph n hn) v).length ≤ 2 := by
  let v' : Fin n := v
  let prev : Fin n := ⟨(v'.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hsub : ∀ e : Fin n, e ∈ incEdges (cycleGraph n hn) v' → e ∈ [v', prev] := by
    intro e he
    dsimp only [incEdges, cycleGraph] at he
    have hcond := of_decide_eq_true (List.mem_filter.mp he).2
    rcases Bool.or_eq_true _ _ |>.mp hcond with h1 | h2
    · have hev : e = v' := of_decide_eq_true h1
      rw [hev]; exact List.mem_cons_self
    · have h2' := congrArg Fin.val (of_decide_eq_true h2)
      dsimp only at h2'
      apply List.mem_cons_of_mem
      rw [List.mem_singleton]
      ext; dsimp only [prev]
      have he_lt : e.val < n := e.isLt
      have hv_lt : v'.val < n := v'.isLt
      by_cases hwrap : e.val + 1 < n
      · rw [Nat.mod_eq_of_lt hwrap] at h2'
        have : v'.val + n - 1 = e.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt he_lt]
      · have he1 : e.val + 1 = n := by omega
        rw [he1, Nat.mod_self] at h2'
        have : v'.val + n - 1 = e.val := by omega
        rw [this, Nat.mod_eq_of_lt he_lt]
  exact nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hsub

private theorem cycleGraph_bisection_cutwidth (n : Nat) (hn : 3 ≤ n) :
    HasBisectionCutwidth (cycleGraph n hn) 2 (List.finRange (cycleGraph n hn).numV) := by
  intro a len hle
  rw [List.length_finRange] at hle
  have hle' : a + len ≤ n := hle
  let S : List (Fin n) := ((List.finRange n).drop a).take len
  have hmemS : ∀ v : Fin n, v ∈ S ↔ a ≤ v.val ∧ v.val < a + len := by
    intro v
    dsimp only [S]
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hi_len : i < len := by
        rw [List.length_take, List.length_drop, List.length_finRange] at hi; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
      omega
    · rintro ⟨h1, h2⟩
      have hlt_len : v.val - a < S.length := by
        dsimp only [S]
        rw [List.length_take, List.length_drop, List.length_finRange]; omega
      have heq : S[v.val - a]'hlt_len = v := by
        dsimp only [S]
        ext
        simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
        omega
      rw [← heq]
      exact List.getElem_mem hlt_len
  change (cutEdges (cycleGraph n hn) S).length ≤ 2
  if hlen0 : len = 0 then
    have hS0 : S = [] := by dsimp only [S]; simp [hlen0]
    have hnil : cutEdges (cycleGraph n hn) S = [] := by
      rw [hS0]; dsimp only [cutEdges]; rw [List.filter_eq_nil_iff]
      intro _ _; exact Bool.false_ne_true
    rw [hnil]; exact Nat.zero_le 2
  else
    let eR : Fin n := ⟨(a + len - 1) % n, Nat.mod_lt _ (by omega)⟩
    let eL : Fin n := ⟨(a + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hsub : ∀ e ∈ cutEdges (cycleGraph n hn) S, e ∈ ([eR, eL] : List (Fin n)) := by
      intro e he
      have he' := mem_cutEdges_iff.mp he
      have h1_iff : memBool e S = true ↔ a ≤ e.val ∧ e.val < a + len :=
        sp_memBool_iff.trans (hmemS e)
      let nxt : Fin n := ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have h2_iff : memBool nxt S = true ↔ a ≤ nxt.val ∧ nxt.val < a + len :=
        sp_memBool_iff.trans (hmemS nxt)
      have he_lt : e.val < n := e.isLt
      cases hm1 : memBool e S with
      | true =>
          cases hm2 : memBool nxt S with
          | true =>
              change xor (memBool e S) (memBool nxt S) = true at he'
              rw [hm1, hm2] at he'; cases he'
          | false =>
              have h1 := h1_iff.mp hm1
              have h2 : ¬ (a ≤ nxt.val ∧ nxt.val < a + len) := fun h => by
                have := h2_iff.mpr h; rw [hm2] at this; cases this
              have he_eq : e = eR := by
                ext; dsimp only [eR, nxt] at h2 ⊢
                by_cases hwrap : e.val + 1 < n
                · rw [Nat.mod_eq_of_lt hwrap] at h2
                  have : e.val = a + len - 1 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
                · have : e.val = n - 1 := by omega
                  have : a + len - 1 = n - 1 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]; omega
              rw [he_eq]; exact List.mem_cons_self
      | false =>
          cases hm2 : memBool nxt S with
          | false =>
              change xor (memBool e S) (memBool nxt S) = true at he'
              rw [hm1, hm2] at he'; cases he'
          | true =>
              have h2 := h2_iff.mp hm2
              have h1 : ¬ (a ≤ e.val ∧ e.val < a + len) := fun h => by
                have := h1_iff.mpr h; rw [hm1] at this; cases this
              have he_eq : e = eL := by
                ext; dsimp only [eL, nxt] at h2 ⊢
                by_cases hwrap : e.val + 1 < n
                · rw [Nat.mod_eq_of_lt hwrap] at h2
                  have hea : e.val + 1 = a := by omega
                  have : a + n - 1 = e.val + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt he_lt]
                · have he1 : e.val + 1 = n := by omega
                  rw [he1, Nat.mod_self] at h2
                  have ha0 : a = 0 := by omega
                  have : a + n - 1 = e.val := by omega
                  rw [this, Nat.mod_eq_of_lt he_lt]
              rw [he_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hsub

/-- **Theorem (`sp_refutes_cycle_tseitin_poly`):**
Concrete polynomial-size, logarithmic-depth Stabbing Planes refutation of odd-charged cycle
Tseitin formulas: for every `n ≥ 3`, `tseitinCNF (cycleGraph n hn) (cycleOddCharge n hn)` admits
an explicit `SP` refutation of size `≤ 128 * (n + 1) ^ 4` and depth `≤ 4 * Nat.log 2 (n + 1) + 6`. -/
theorem sp_refutes_cycle_tseitin_poly (n : Nat) (hn : 3 ≤ n) :
    ∃ π : StabbingPlanesProof (tseitinCNF (cycleGraph n hn) (cycleOddCharge n hn)),
      spDepth π ≤ 4 * Nat.log 2 (n + 1) + 6 ∧
      spSize π ≤ 128 * (n + 1) ^ 4 := by
  obtain ⟨π, hdp, _, hsz⟩ := sp_refutes_tseitin_cutwidth_poly (cycleGraph n hn)
    (cycleOddCharge n hn) (cycleOddCharge_total n hn) 2 2
    (cycleGraph_deg_le_two n hn) (cycleGraph_bisection_cutwidth n hn)
  refine ⟨π, ?_, ?_⟩
  · have hlog3 : Nat.log 2 3 = 1 := by decide
    have hdp' : spDepth π ≤ 2 * (Nat.log 2 (n + 1) + 1) * (Nat.log 2 3 + 1) + 2 := hdp
    rw [hlog3] at hdp'; omega
  · have he : Nat.log 2 ((2 + 1) ^ 2) + 1 = 4 := by decide
    have hsz' : spSize π ≤ 2 * (2 ^ (Nat.log 2 ((2 + 1) ^ 2) + 1) *
        (n + 1) ^ (Nat.log 2 ((2 + 1) ^ 2) + 1) * 2 ^ 2) := hsz
    rw [he] at hsz'
    have h128 : 2 * (2 ^ 4 * (n + 1) ^ 4 * 2 ^ 2) = 128 * (n + 1) ^ 4 := by
      have h16 : 2 ^ 4 = 16 := rfl
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h16, h4]
      calc 2 * (16 * (n + 1) ^ 4 * 4) = (2 * 16 * 4) * (n + 1) ^ 4 := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 128 * (n + 1) ^ 4 := rfl
    rw [h128] at hsz'; exact hsz'

/-! ## Section 4: Unconditional Strict Separations `TreeRes ⊊_p SP` & `DAGRes ⊊_p SP` -/

/-- For every `SP` proof `π`, `spProofSize π ≤ spUnarySize π` (every term contributes `≥ 1` to
`unaryWeight` and every node contributes `≥ 1` to `unarySize`). -/
theorem spProofSize_le_spUnarySize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    spProofSize π ≤ spUnarySize π := by
  suffices ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.nodeCount + t.totalFarkasTerms ≤ t.unarySize ctx from this π.tree []
  intro t
  induction t with
  | leaf cert =>
      intro ctx
      rcases cert with ⟨ts⟩
      have hcw : ∀ xs : List (Nat × SPBaseSource n),
          1 + xs.length ≤ (FarkasCert.mk xs).unaryWeight ctx := by
        intro xs
        induction xs with
        | nil => exact Nat.le_refl 1
        | cons p ps ih =>
            dsimp only [FarkasCert.unaryWeight, List.foldr_cons, List.length_cons] at ih ⊢
            have hge1 : 1 ≤ (p.1 + 1) * (lineqUnaryWeight (p.2.ineq ctx) + 1) :=
              Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
      dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms,
        StabbingPlanesTree.unarySize]
      exact Nat.le_succ_of_le (hcw ts)
  | branch q l r ihl ihr =>
      intro ctx
      dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms,
        StabbingPlanesTree.unarySize]
      have hl := ihl (ctx ++ [q])
      have hr := ihr (ctx ++ [negSlab q])
      omega

private theorem grid4Graph_numE_le_sp (m : Nat) (hm : 2 ≤ m) :
    (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  dsimp only [grid4Graph, grid4NumE]
  have h := Nat.mul_le_mul_left (4 * (m * (m * m))) (Nat.sub_le m 1)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at h ⊢
  exact h

/-- Pure arithmetic bound collapsing the quasipolynomial `gridTseitinCNF` unary `SP` bound into
`2 ^ (1300 * (t + 1) ^ 2)`. -/
private theorem grid_quasipoly_arith (t E V U C : Nat) (ht : 1 ≤ t)
    (hV : V = 2 ^ (4 * t + 24)) (hE : E ≤ 2 ^ (4 * t + 26))
    (hC : C ≤ 2304 * 2 ^ (4 * t + 24))
    (hU : U ≤ 2 * ((2 * E + 1) ^ (Nat.log 2 (V + 1) + 2) * 2 ^ 8) *
      ((((E + 1) * (Nat.log 2 (V + 1) + 2) + 8 + 1) *
        (3 * (2 * E * 8 + 6 * E + 4 * 8 + 8 + 1) + 1) +
        2 * (2 * E * 8 + 6 * E + 4 * 8 + 8) + 2))) :
    U + C + E + 2 ≤ 2 ^ (1300 * (t + 1) ^ 2) := by
  have hleEq : ∀ {a b c : Nat}, a ≤ b → b = c → a ≤ c := fun h1 h2 => h2 ▸ h1
  have heqLe : ∀ {a b c : Nat}, a = b → b ≤ c → a ≤ c := fun h1 h2 => h1 ▸ h2
  have hpm : ∀ (c k a b : Nat), c = 2 ^ k → a + k = b → c * 2 ^ a = 2 ^ b :=
    fun c k a b hc hab => by rw [hc, ← hab, Nat.add_comm, Nat.pow_add]
  have h2E1 : 2 * E + 1 ≤ 2 ^ (4 * t + 28) :=
    hleEq
      ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → 2 * a + 1 ≤ 4 * b from fun _ _ _ _ => by omega)
        E _ hE Nat.one_le_two_pow)
      (hpm 4 2 (4 * t + 26) (4 * t + 28) rfl (by omega))
  have hlogV : Nat.log 2 (V + 1) + 2 ≤ 4 * t + 27 := by
    rw [hV]
    have hge2 : 2 ≤ 2 ^ (4 * t + 24) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 4 * t + 24 by omega)
    have hlt : 2 ^ (4 * t + 24) + 1 < 2 ^ (4 * t + 25) :=
      Nat.lt_of_lt_of_eq
        ((show ∀ x : Nat, 2 ≤ x → x + 1 < 2 * x from fun _ _ => by omega) (2 ^ (4 * t + 24)) hge2)
        (hpm 2 1 (4 * t + 24) (4 * t + 25) rfl (by omega))
    have hlog_le : Nat.log 2 (2 ^ (4 * t + 24) + 1) ≤ 4 * t + 25 := by
      have := Nat.log_mono_right (b := 2) (Nat.le_of_lt hlt)
      rwa [Nat.log_pow (by decide : 1 < 2)] at this
    exact Nat.add_le_add_right hlog_le 2
  have hL_le : (2 * E + 1) ^ (Nat.log 2 (V + 1) + 2) * 2 ^ 8 ≤
      2 ^ ((4 * t + 28) * (4 * t + 27) + 8) := by
    have h1 := Nat.pow_le_pow_left h2E1 (Nat.log 2 (V + 1) + 2)
    have h2 := Nat.pow_le_pow_right (Nat.one_le_two_pow : 1 ≤ 2 ^ (4 * t + 28)) hlogV
    have h12 := Nat.le_trans h1 h2
    rw [← Nat.pow_mul] at h12
    have h3 := Nat.mul_le_mul_right (2 ^ 8) h12
    rwa [← Nat.pow_add] at h3
  have hB_le : 2 * E * 8 + 6 * E + 4 * 8 + 8 ≤ 2 ^ (4 * t + 32) :=
    hleEq
      ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → 2 * a * 8 + 6 * a + 4 * 8 + 8 ≤ 64 * b from
        fun _ _ _ _ => by omega) E _ hE Nat.one_le_two_pow)
      (hpm 64 6 (4 * t + 26) (4 * t + 32) rfl (by omega))
  have hT_le : (E + 1) * (Nat.log 2 (V + 1) + 2) + 8 ≤ 2 ^ (8 * t + 33) := by
    have h512 : ∀ u : Nat, 1 ≤ u → 4 * u + 27 ≤ 2 ^ (4 * u + 5) := by
      intro u hu
      induction u with
      | zero => omega
      | succ u' ih' =>
          if hu0 : u' = 0 then subst hu0; decide
          else
            exact hleEq
              ((show ∀ y : Nat, 4 * u' + 27 ≤ y → 4 * (u' + 1) + 27 ≤ 16 * y from
                fun _ _ => by omega) _ (ih' (by omega)))
              (hpm 16 4 (4 * u' + 5) (4 * (u' + 1) + 5) rfl (by omega))
    have hE1_pow : E + 1 ≤ 2 ^ (4 * t + 27) :=
      hleEq
        ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → a + 1 ≤ 2 * b from fun _ _ _ _ => by omega)
          E _ hE Nat.one_le_two_pow)
        (hpm 2 1 (4 * t + 26) (4 * t + 27) rfl (by omega))
    have hmul := Nat.mul_le_mul hE1_pow (Nat.le_trans hlogV (h512 t ht))
    rw [← Nat.pow_add, show (4 * t + 27) + (4 * t + 5) = 8 * t + 32 by omega] at hmul
    have h1 : 8 ≤ 2 ^ (8 * t + 32) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3 ≤ 8 * t + 32 by omega)
    have h2 : 2 ^ (8 * t + 32) + 2 ^ (8 * t + 32) = 2 ^ (8 * t + 33) := by
      rw [← Nat.two_mul]; exact hpm 2 1 (8 * t + 32) (8 * t + 33) rfl (by omega)
    exact hleEq (Nat.add_le_add hmul h1) h2
  let B0 := 2 * E * 8 + 6 * E + 4 * 8 + 8
  let T0 := (E + 1) * (Nat.log 2 (V + 1) + 2) + 8
  let L0 := (2 * E + 1) ^ (Nat.log 2 (V + 1) + 2) * 2 ^ 8
  have hfac_le : (T0 + 1) * (3 * (B0 + 1) + 1) + 2 * B0 + 2 ≤ 2 ^ (12 * t + 70) := by
    have hT1 : T0 + 1 ≤ 2 ^ (8 * t + 34) :=
      hleEq
        ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → a + 1 ≤ 2 * b from fun _ _ _ _ => by omega)
          T0 _ hT_le Nat.one_le_two_pow)
        (hpm 2 1 (8 * t + 33) (8 * t + 34) rfl (by omega))
    have hB3 : 3 * (B0 + 1) + 1 ≤ 2 ^ (4 * t + 35) :=
      hleEq
        ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → 3 * (a + 1) + 1 ≤ 8 * b from fun _ _ _ _ => by omega)
          B0 _ hB_le Nat.one_le_two_pow)
        (hpm 8 3 (4 * t + 32) (4 * t + 35) rfl (by omega))
    have hprod := Nat.mul_le_mul hT1 hB3
    rw [← Nat.pow_add, show (8 * t + 34) + (4 * t + 35) = 12 * t + 69 by omega] at hprod
    have hB2_1 : 2 * B0 + 2 ≤ 2 ^ (4 * t + 34) :=
      hleEq
        ((show ∀ a b : Nat, a ≤ b → 1 ≤ b → 2 * a + 2 ≤ 4 * b from fun _ _ _ _ => by omega)
          B0 _ hB_le Nat.one_le_two_pow)
        (hpm 4 2 (4 * t + 32) (4 * t + 34) rfl (by omega))
    have hB2 : 2 * B0 + 2 ≤ 2 ^ (12 * t + 69) :=
      Nat.le_trans hB2_1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have h70 : 2 ^ (12 * t + 69) + 2 ^ (12 * t + 69) = 2 ^ (12 * t + 70) := by
      rw [← Nat.two_mul]; exact hpm 2 1 (12 * t + 69) (12 * t + 70) rfl (by omega)
    exact heqLe (Nat.add_assoc _ _ _) (hleEq (Nat.add_le_add hprod hB2) h70)
  have hu_pow : U ≤ 2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 79) := by
    have h2L : 2 * L0 ≤ 2 ^ ((4 * t + 28) * (4 * t + 27) + 9) :=
      hleEq (Nat.mul_le_mul_left 2 hL_le)
        (hpm 2 1 ((4 * t + 28) * (4 * t + 27) + 8) ((4 * t + 28) * (4 * t + 27) + 9) rfl (by omega))
    have hmul := Nat.mul_le_mul h2L hfac_le
    rw [← Nat.pow_add, show ((4 * t + 28) * (4 * t + 27) + 9) + (12 * t + 70) =
      (4 * t + 28) * (4 * t + 27) + 12 * t + 79 by omega] at hmul
    exact Nat.le_trans hU hmul
  have hcnf_pow : C + E + 2 ≤ 2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 79) := by
    have hE4 : E ≤ 4 * 2 ^ (4 * t + 24) :=
      hleEq hE (hpm 4 2 (4 * t + 24) (4 * t + 26) rfl (by omega)).symm
    have hsum1 : C + E + 2 ≤ 2 ^ (4 * t + 37) :=
      hleEq
        ((show ∀ c e p : Nat, c ≤ 2304 * p → e ≤ 4 * p → 1 ≤ p → c + e + 2 ≤ 8192 * p from
          fun _ _ _ _ _ _ => by omega) C E _ hC hE4 Nat.one_le_two_pow)
        (hpm 8192 13 (4 * t + 24) (4 * t + 37) (by decide) (by omega))
    exact Nat.le_trans hsum1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have htot : U + C + E + 2 ≤ 2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 80) := by
    have h80 : 2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 79) +
        2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 79) =
        2 ^ ((4 * t + 28) * (4 * t + 27) + 12 * t + 80) := by
      rw [← Nat.two_mul]
      exact hpm 2 1 ((4 * t + 28) * (4 * t + 27) + 12 * t + 79)
        ((4 * t + 28) * (4 * t + 27) + 12 * t + 80) rfl (by omega)
    exact heqLe (show U + C + E + 2 = U + (C + E + 2) by omega)
      (hleEq (Nat.add_le_add hu_pow hcnf_pow) h80)
  have hexp_le : (4 * t + 28) * (4 * t + 27) + 12 * t + 80 ≤ 1300 * (t + 1) ^ 2 := by
    have hsq : (t + 1) ^ 2 = t * t + 2 * t + 1 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hprod : (4 * t + 28) * (4 * t + 27) = 16 * (t * t) + 220 * t + 756 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : 4 * t * (4 * t) = 16 * (t * t) := by
        calc 4 * t * (4 * t) = 4 * (t * (4 * t)) := Nat.mul_assoc _ _ _
          _ = 4 * (4 * (t * t)) := by rw [Nat.mul_left_comm t 4 t]
          _ = 16 * (t * t) := by rw [← Nat.mul_assoc]
      omega
    rw [hsq, hprod]; omega
  exact Nat.le_trans htot (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le)

/-- **Quasipolynomial Unary-Weight `SP` Refutation of 4D Grid Tseitin (`gridTseitinCNF`):**
At `m = 64 * 2 ^ t` (`t ≥ 1`), `gridTseitinCNF m hm` admits an explicit unary-weight `SP`
refutation whose total size `+ cnfSize + numE + 2` is bounded by `2 ^ (1300 * (t + 1) ^ 2)`. -/
theorem gridTseitin_sp_quasipoly (t : Nat) (ht : 1 ≤ t) :
    let m := 64 * 2 ^ t
    have hm : 2 ≤ m := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
    ∃ π : StabbingPlanesProof (gridTseitinCNF m hm),
      spUnarySize π + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
        2 ^ (1300 * (t + 1) ^ 2) := by
  intro m hm
  have hm_eq : m = 2 ^ (t + 6) := by
    dsimp only [m]; rw [Nat.pow_add, Nat.mul_comm]
  have hm4 : m ^ 4 = 2 ^ (4 * t + 24) := by
    rw [hm_eq, ← Nat.pow_mul]; congr 1; omega
  have hnumE_le : (grid4Graph m hm).numE ≤ 2 ^ (4 * t + 26) := by
    have h1 := grid4Graph_numE_le_sp m hm
    rw [hm4] at h1
    have h2 : 4 * 2 ^ (4 * t + 24) = 2 ^ (4 * t + 26) := by
      have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
    omega
  have hcsz : cnfSize (gridTseitinCNF m hm) ≤ 2304 * 2 ^ (4 * t + 24) := by
    have := cnfSize_gridTseitinCNF_le m hm; rwa [hm4] at this
  obtain ⟨π, _, _, _, hu⟩ := sp_refutes_tseitin_quasipoly (grid4Graph m hm)
    (grid4OddCharge m hm) (grid4OddCharge_total m hm) 8 (grid4_maxDeg_le_8 m hm)
  exact ⟨π, grid_quasipoly_arith t (grid4Graph m hm).numE (grid4Graph m hm).numV
    (spUnarySize π) (cnfSize (gridTseitinCNF m hm)) ht hm4 hnumE_le hcsz hu⟩

/-- **General `DAGRes` cannot `p`-simulate Unary-Weight Stabbing Planes (`Unary-SP`):**
proved unconditionally via `gridTseitinCNF` (`2 ^ (m ^ 2 / 4096)` `DAGRes` lower bound vs
`2 ^ (O(log^2 m))` unary `SP` upper bound). -/
theorem dagRes_cannot_p_simulate_unarySP : ¬ PSimulates dagResSystem unarySPSystem := by
  rintro ⟨c, k, hsim⟩
  let A := c + k * 1300 + 1
  obtain ⟨t, ht2, hbeat⟩ := exp_dominates_poly 2 A
  let m := 64 * 2 ^ t
  have hm : 2 ≤ m := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
  obtain ⟨π_sp, hsp⟩ := gridTseitin_sp_quasipoly t (by omega)
  obtain ⟨π_dag, hdag⟩ := hsim (cnf := gridTseitinCNF m hm) π_sp
  have hlb := gridTseitin_dag_resolution_lower_bound m hm π_dag
  have hc_pow : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_k := Nat.pow_le_pow_left hsp k
  rw [← Nat.pow_mul] at hpow_k
  have hdag_le : π_dag.size ≤ 2 ^ (c + 1300 * (t + 1) ^ 2 * k) := by
    have h1 := Nat.mul_le_mul hc_pow hpow_k
    rw [← Nat.pow_add] at h1
    exact Nat.le_trans hdag h1
  have hexp_lt : c + 1300 * (t + 1) ^ 2 * k < 2 ^ t := by
    have hsq1 : (t + 1) ^ 2 ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsq_ge1 : 1 ≤ (t + 2) ^ 2 := Nat.pow_pos (by omega)
    have hle1 : c ≤ c * (t + 2) ^ 2 := Nat.le_mul_of_pos_right c hsq_ge1
    have hle2 : 1300 * (t + 1) ^ 2 * k ≤ (k * 1300) * (t + 2) ^ 2 := by
      have hcomm : 1300 * (t + 1) ^ 2 * k = (k * 1300) * (t + 1) ^ 2 := by
        rw [Nat.mul_comm _ k, ← Nat.mul_assoc]
      rw [hcomm]; exact Nat.mul_le_mul_left _ hsq1
    have hsum : c + 1300 * (t + 1) ^ 2 * k ≤ A * (t + 2) ^ 2 := by
      dsimp only [A]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_of_le_of_lt hsum hbeat
  have hdiv : m ^ 2 / 4096 = 2 ^ t * 2 ^ t := by
    have hsq : m ^ 2 = 2 ^ t * 2 ^ t * 4096 := by
      dsimp only [m]; rw [Nat.pow_two]
      calc (64 * 2 ^ t) * (64 * 2 ^ t)
          = 2 ^ t * 2 ^ t * (64 * 64) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ t * 2 ^ t * 4096 := rfl
    rw [hsq, Nat.mul_div_cancel _ (by decide : 0 < 4096)]
  have ht_le_sq : 2 ^ t ≤ m ^ 2 / 4096 := by
    rw [hdiv]; exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hstrict : π_dag.size < 2 ^ (m ^ 2 / 4096) :=
    Nat.lt_of_le_of_lt hdag_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.lt_of_lt_of_le hexp_lt ht_le_sq))
  exact absurd hlb (Nat.not_le_of_lt hstrict)

/-- Arbitrary-weight `spSystem` trivially `p`-simulates `unarySPSystem` (`spProofSize ≤ spUnarySize`). -/
theorem sp_p_simulates_unarySP : PSimulates spSystem unarySPSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π, ?_⟩⟩
  have hle := spProofSize_le_spUnarySize π
  show spProofSize π ≤ 1 * (spUnarySize π + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]; omega

/-- **General `DAGRes` cannot `p`-simulate arbitrary-weight Stabbing Planes (`SP`).** -/
theorem dagRes_cannot_p_simulate_sp : ¬ PSimulates dagResSystem spSystem :=
  fun h => dagRes_cannot_p_simulate_unarySP (PSimulates.trans h sp_p_simulates_unarySP)

/-- **Unconditional Strict Separation `DAGRes ⊊_p SP`:**
Stabbing Planes `p`-simulates general DAG Resolution (`sp_p_simulates_dagRes`), whereas general
DAG Resolution cannot `p`-simulate either `spSystem` or `unarySPSystem`. -/
theorem dagRes_strictly_p_dominated_by_sp :
    PSimulates spSystem dagResSystem ∧
    ¬ PSimulates dagResSystem spSystem ∧
    ¬ PSimulates dagResSystem unarySPSystem :=
  ⟨sp_p_simulates_dagRes, dagRes_cannot_p_simulate_sp, dagRes_cannot_p_simulate_unarySP⟩

/-- Stabbing Planes `p`-simulates Tree-Like Resolution (`TreeRes ≤_p DAGRes ≤_p SP`). -/
theorem sp_p_simulates_treeRes : PSimulates spSystem treeResSystem := by
  have htree_dag : PSimulates dagResSystem treeResSystem := by
    refine ⟨1, 1, fun {n cnf} t => ?_⟩
    obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
    refine ⟨π, ?_⟩
    show π.size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega
  exact PSimulates.trans sp_p_simulates_dagRes htree_dag

/-- **Tree-Like Resolution cannot `p`-simulate Stabbing Planes.** -/
theorem treeRes_cannot_p_simulate_sp : ¬ PSimulates treeResSystem spSystem := by
  intro h
  have htree_dag : PSimulates dagResSystem treeResSystem := by
    refine ⟨1, 1, fun {n cnf} t => ?_⟩
    obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
    refine ⟨π, ?_⟩
    show π.size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega
  exact dagRes_cannot_p_simulate_sp (PSimulates.trans htree_dag h)

/-- **Unconditional Strict Separation `TreeRes ⊊_p SP`:**
Stabbing Planes `p`-simulates Tree-Like Resolution, whereas Tree-Like Resolution cannot
`p`-simulate Stabbing Planes. -/
theorem treeRes_strictly_p_dominated_by_sp :
    PSimulates spSystem treeResSystem ∧ ¬ PSimulates treeResSystem spSystem :=
  ⟨sp_p_simulates_treeRes, treeRes_cannot_p_simulate_sp⟩

/-- **Explicit Exponential Separation of `SP` over `TreeRes` on `PHP_n`:**
For every `n`, `phpCNF n` has a balanced `O(n ^ 3)`-size, `O(log n)`-depth `SP` refutation while
every Tree-Like Resolution refutation of `phpCNF n` requires size `≥ 2 ^ n`. -/
theorem sp_exponentially_separates_from_treeRes_on_php (n : Nat) :
    (∃ π : StabbingPlanesProof (phpCNF n),
      spSize π ≤ 2 * (n + 1) ^ 3 ∧
      spProofSize π ≤ 16 * (n + 1) ^ 4 ∧
      spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) :=
  ⟨sp_refutes_php_poly n, fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2⟩

end PNP.StabbingPlanes
