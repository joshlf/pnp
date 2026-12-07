/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FPPRRandomThetaLogNCNFCore
import PNP.SemanticVsSyntacticCuttingPlanes
import PNP.ChvatalGomoryRankCore
import Mathlib.Algebra.BigOperators.Fin

/-!
# Monotone Real-Circuit `UnsatCert` Extraction from Syntactic & Semantic Cutting Planes

This module mechanizes the interpolation half of the Fleming–Pankratov–Pitassi–Robere (FPPR)
Cutting Planes lower bound for random `Θ(log n)`-CNFs (*J. ACM* **69**(3), Article 19, 2022,
`doi:10.1145/3486680`; *FOCS* 2017, `doi:10.1109/focs.2017.19`): a Cutting Planes refutation of
an arbitrary (not necessarily split) CNF `F` over `n₀ + n₁` variables yields a small monotone
real circuit solving the monotone `UnsatCert(F)` separation problem on clause-indicator vectors.

1. **Linear-Form Splitting & Pullback (`Section 1`):**
   - `fppr_line_split`: an inequality `a · x + b · y + c · z ≥ d` holds at `(x, y, z)` iff
     `a · x ≥ d - b · y - c · z`, the identity behind tracking each proof line as a threshold
     on one side of the partition.
   - `pullLineq e l` transports an integer inequality along an arbitrary variable map `e`, with
     exact evaluation `(pullLineq e l).eval a = l.eval (a ∘ e)` (`pullLineq_eval`), so integer
     coefficients of any size are carried verbatim.
2. **Semantic `CP` Bridge Lift (`Section 2`, `fppr_semCP_bridge_lift`):** every 2-premise semantic
   Cutting Planes refutation (`SemCPProof`, Filmus–Hrubeš–Lauria) of `cnf` lifts to a semantic
   refutation of the Hrubeš–Pudlák bridge formula `bridgeSplitCNF cnf` with exactly
   `π.size + 3 * cnf.length` lines (each clause `C_i` is re-derived from `C_i¹ ∨ z_i` and
   `C_i⁰ ∨ ¬z_i` by one semantic resolution step).
3. **Generalized Monotone Real-Circuit Extraction (`Section 3`):**
   - `fppr_semCP_to_monoRealCircuit` (semantic) and `fppr_cp_to_monoRealCircuit` (syntactic, with
     Gomory–Chvátal division): every refutation of size `S` yields an all-binary monotone real
     circuit of size `≤ S + 3 * cnf.length + 2` that is a real `UnsatCert` for `cnf` and whose
     threshold `1 ≤ C(s)` is a monotone Boolean `UnsatCert` separator (`IsUnsatCertSeparator`).
   - `fppr_semCP_size_lb_of_mrc_lb` / `fppr_cp_size_lb_of_mrc_lb` transfer any monotone real
     circuit lower bound for `UnsatCert(cnf)` to both proof systems.
4. **Balanced Threshold Bottleneck Step (`Section 4`, `monoReal_approx_step`):** for every
   monotone binary real gate `g(u, v)` strictly separating finite families `A` and `B`, a median
   threshold cut produces sub-families `A' ⊆ A`, `B' ⊆ B` with `|A| ≤ 2 |A'|`, `|B| ≤ 2 |B'|`,
   strictly separated by one of the two gate inputs `u` or `v`.

## Dependencies

Built on `PNP.FPPRRandomThetaLogNCNFCore`, `PNP.MonotoneUnsatCertificateCore` (bridge formula and
real certificates), `PNP.CuttingPlanesRealInterpolationCore` (syntactic extraction and the
threshold-cut lemma), `PNP.SemanticVsSyntacticCuttingPlanes` (semantic Cutting Planes and its
monotone real interpolation), and `PNP.ChvatalGomoryRankCore` (exact clause encoding).
-/

namespace PNP.FPPRMonotoneRealCircuitInterpolationCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.FPPRRandomThetaLogNCNFCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum)

/-! ## Section 1: Linear-Form Splitting & Pullback -/

/-- **Line Splitting:** `a · x + b · y + c · z ≥ d` holds at `splitAssign x y z` iff the
`x`-part alone clears the residual threshold `d - b · y - c · z`. -/
theorem fppr_line_split {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    l.eval (splitAssign x y z) = true ↔ l.rhs - lhsY l y - lhsZ l z ≤ lhsX l x := by
  rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split]
  omega

/-- A left fold computing a running integer sum equals the initial value plus the list sum. -/
theorem foldl_add_eq_add_sum {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      ring

/-- `intSum l f` is the ordinary list sum of `f` over `l`. -/
theorem intSum_eq_map_sum {α : Type} (l : List α) (f : α → Int) :
    intSum l f = (l.map f).sum := by
  unfold intSum
  rw [foldl_add_eq_add_sum, Int.zero_add]

/-- `intSum` over `List.finRange N` is the `Finset` sum over `Fin N`. -/
theorem intSum_finRange_eq_sum {N : Nat} (f : Fin N → Int) :
    intSum (List.finRange N) f = ∑ i, f i := by
  rw [intSum_eq_map_sum, Fin.sum_univ_def]

/-- Pull back an integer inequality over `N` variables along a variable map
`e : Fin N → Fin M`: the coefficient of `w` collects the coefficients of all `v` with
`e v = w`, while the right-hand side is unchanged. -/
def pullLineq {N M : Nat} (e : Fin N → Fin M) (l : CPLineq N) : CPLineq M where
  coeffs w := ∑ v, if e v = w then l.coeffs v else 0
  rhs := l.rhs

/-- The left-hand side of a pulled-back inequality is the original left-hand side evaluated at
the composed assignment `a ∘ e`. -/
theorem pullLineq_lhs {N M : Nat} (e : Fin N → Fin M) (l : CPLineq N) (a : Assignment M) :
    (pullLineq e l).lhs a = l.lhs (fun v => a (e v)) := by
  simp only [CPLineq.lhs, intSum_finRange_eq_sum, pullLineq]
  calc ∑ w, (if a w = true then ∑ v, (if e v = w then l.coeffs v else 0) else 0)
      = ∑ w, ∑ v, (if e v = w then (if a w = true then l.coeffs v else 0) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        cases a w <;> simp
    _ = ∑ v, ∑ w, (if e v = w then (if a w = true then l.coeffs v else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ v, (if a (e v) = true then l.coeffs v else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_ite_eq]
        simp

/-- **Exact Pullback Semantics:** `(pullLineq e l).eval a = l.eval (a ∘ e)`. -/
theorem pullLineq_eval {N M : Nat} (e : Fin N → Fin M) (l : CPLineq N) (a : Assignment M) :
    (pullLineq e l).eval a = l.eval (fun v => a (e v)) := by
  simp only [CPLineq.eval, pullLineq_lhs]
  rfl

/-- Pulling back the zero inequality yields the zero inequality. -/
theorem pullLineq_zero {N M : Nat} (e : Fin N → Fin M) :
    pullLineq e (CPLineq.zero N) = CPLineq.zero M := by
  simp only [pullLineq, CPLineq.zero, ite_self, Finset.sum_const_zero]

/-- Pulling back preserves syntactic contradictions `0 ≥ d` with `d ≥ 1`. -/
theorem pullLineq_isContradiction {N M : Nat} (e : Fin N → Fin M) {l : CPLineq N}
    (h : l.isContradiction = true) : (pullLineq e l).isContradiction = true := by
  simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  refine ⟨fun w _ => ?_, h.2⟩
  simp only [pullLineq]
  exact Finset.sum_eq_zero fun v _ => by rw [h.1 v (List.mem_finRange v)]; simp

/-- The semantic non-negativity axiom `x_v ≥ 0` holds under every assignment. -/
theorem semAxiomNonneg_eval {N : Nat} (v : Fin N) (b : Assignment N) :
    (SemCPStep.axiomNonneg v).ineq.eval b = true := by
  rw [CPLineq.eval_eq_true_iff]
  simp only [SemCPStep.ineq, CPLineq.lhs, intSum_finRange_eq_sum]
  exact Finset.sum_nonneg fun w _ => by split_ifs <;> omega

/-- The semantic upper-bound axiom `-x_v ≥ -1` holds under every assignment. -/
theorem semAxiomUpper_eval {N : Nat} (v : Fin N) (b : Assignment N) :
    (SemCPStep.axiomUpper v).ineq.eval b = true := by
  rw [CPLineq.eval_eq_true_iff]
  simp only [SemCPStep.ineq, CPLineq.lhs, intSum_finRange_eq_sum]
  rw [Finset.sum_eq_single v]
  · split_ifs <;> omega
  · intro w _ hw
    have hb : (w == v) = false := beq_false_of_ne hw
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-! ## Section 2: Semantic `CP` Bridge Lift -/

/-- Evaluating a clause after renaming its variables along `g` is evaluating the original clause
at the composed assignment. -/
theorem clause_map_rename_eval {p N : Nat} (g : Fin p → Fin N) (d : Clause p)
    (a : Assignment N) :
    Clause.eval (d.map (fun l => (⟨g l.var, l.sign⟩ : Lit N))) a = d.eval (fun v => a (g v)) := by
  induction d with
  | nil => rfl
  | cons l ls ih =>
      rw [List.map_cons, Clause.eval_cons, Clause.eval_cons, ih]
      rfl

/-- A concatenated clause is satisfied iff one of its two pieces is. -/
theorem clause_append_eval {N : Nat} (c₁ c₂ : Clause N) (a : Assignment N) :
    (c₁ ++ c₂).eval a = (c₁.eval a || c₂.eval a) := by
  induction c₁ with
  | nil => simp [Clause.eval_nil]
  | cons l ls ih => simp [Clause.eval_cons, ih, Bool.or_assoc]

/-- Exact semantics of the positive bridge clause `C¹ ∨ z_i` under an arbitrary assignment. -/
theorem bridgeAClause_eval {n₀ n₁ m : Nat} (i : Fin m) (c : Clause (n₀ + n₁))
    (a : Assignment (n₁ + n₀ + m)) :
    (bridgeAClause i c).eval a =
      ((clausePart1 c).eval (fun j => a (splitVarX n₁ n₀ m j)) || a (splitVarZ n₁ n₀ m i)) := by
  dsimp only [bridgeAClause]
  rw [clause_append_eval, clause_map_rename_eval (splitVarX n₁ n₀ m), Clause.eval_cons,
    Clause.eval_nil, Bool.or_false]
  congr 1
  simp only [Lit.eval]
  cases a (splitVarZ n₁ n₀ m i) <;> rfl

/-- Exact semantics of the negative bridge clause `C⁰ ∨ ¬z_i` under an arbitrary assignment. -/
theorem bridgeBClause_eval {n₀ n₁ m : Nat} (i : Fin m) (c : Clause (n₀ + n₁))
    (a : Assignment (n₁ + n₀ + m)) :
    (bridgeBClause i c).eval a =
      ((clausePart0 c).eval (fun j => a (splitVarY n₁ n₀ m j)) || !a (splitVarZ n₁ n₀ m i)) := by
  dsimp only [bridgeBClause]
  rw [clause_append_eval, clause_map_rename_eval (splitVarY n₁ n₀ m), Clause.eval_cons,
    Clause.eval_nil, Bool.or_false]
  congr 1
  simp only [Lit.eval]
  cases a (splitVarZ n₁ n₀ m i) <;> rfl

/-- Composing a bridge assignment with `embedSplitVar` joins its `Y`-block (`X₀`) and its
`X`-block (`X₁`). -/
theorem embedSplitVar_comp {n₀ n₁ m : Nat} (a : Assignment (n₁ + n₀ + m)) :
    (fun v => a (embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := m) v)) =
      joinAssign (fun i => a (splitVarY n₁ n₀ m i)) (fun j => a (splitVarX n₁ n₀ m j)) := by
  funext v
  dsimp only [embedSplitVar, joinAssign]
  split_ifs <;> rfl

/-- **Semantic Resolution on a Bridge Variable:** whenever both bridge clauses `C¹ ∨ z_i` and
`C⁰ ∨ ¬z_i` hold, the original clause `C` holds at the embedded assignment. -/
theorem bridge_resolve_eval {n₀ n₁ m : Nat} (i : Fin m) (c : Clause (n₀ + n₁))
    (a : Assignment (n₁ + n₀ + m))
    (hA : (bridgeAClause i c).eval a = true) (hB : (bridgeBClause i c).eval a = true) :
    c.eval (fun v => a (embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := m) v)) = true := by
  rw [embedSplitVar_comp, clause_eval_joinAssign]
  rw [bridgeAClause_eval] at hA
  rw [bridgeBClause_eval] at hB
  cases hz : a (splitVarZ n₁ n₀ m i)
  · rw [hz, Bool.or_false] at hA
    rw [hA, Bool.or_true]
  · rw [hz, Bool.not_true, Bool.or_false] at hB
    rw [hB, Bool.true_or]

/-- The variable embedding of the original formula into the bridge formula. -/
abbrev bridgeEmbed {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    Fin (n₀ + n₁) → Fin (n₁ + n₀ + cnf.length) :=
  embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := cnf.length)

/-- The inequality base of a semantic refutation of the bridge formula. -/
abbrev bridgeBase {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    List (CPLineq (n₁ + n₀ + cnf.length)) :=
  (bridgeSplitCNF cnf).toCNF.map clauseToCPLineq

/-- The encoding of the positive bridge clause of clause `i` lies in the bridge base. -/
theorem bridgeA_mem_base {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length) :
    clauseToCPLineq (bridgeAClause i (cnf[i.val]'i.isLt)) ∈ bridgeBase cnf :=
  List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩),
    rfl⟩

/-- The encoding of the negative bridge clause of clause `i` lies in the bridge base. -/
theorem bridgeB_mem_base {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length) :
    clauseToCPLineq (bridgeBClause i (cnf[i.val]'i.isLt)) ∈ bridgeBase cnf :=
  List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩),
    rfl⟩

/-- The three lines derived for clause `i` in the bridge prefix: the two bridge axioms and the
pulled-back encoding of the original clause. -/
def bridgeLines {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length) :
    List (CPLineq (n₁ + n₀ + cnf.length)) :=
  [clauseToCPLineq (bridgeAClause i (cnf[i.val]'i.isLt)),
    clauseToCPLineq (bridgeBClause i (cnf[i.val]'i.isLt)),
    pullLineq (bridgeEmbed cnf) (clauseToCPLineq (cnf[i.val]'i.isLt))]

/-- The three semantic steps deriving `bridgeLines cnf i`, starting at line index `p`. -/
def bridgeTriple {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length) (p : Nat) :
    List (SemCPStep (n₁ + n₀ + cnf.length)) :=
  [.axiomIneq (clauseToCPLineq (bridgeAClause i (cnf[i.val]'i.isLt))),
    .axiomIneq (clauseToCPLineq (bridgeBClause i (cnf[i.val]'i.isLt))),
    .semInfer p (p + 1) (pullLineq (bridgeEmbed cnf) (clauseToCPLineq (cnf[i.val]'i.isLt)))]

/-- The bridge prefix: one `bridgeTriple` per listed clause, with line indices starting at `p`. -/
def bridgePrefix {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    Nat → List (Fin cnf.length) → List (SemCPStep (n₁ + n₀ + cnf.length))
  | _, [] => []
  | p, i :: is => bridgeTriple cnf i p ++ bridgePrefix cnf (p + 3) is

/-- Running semantic steps appends exactly their conclusions. -/
theorem semCPRun_eq_append_map {N : Nat} (prev : List (CPLineq N)) (ss : List (SemCPStep N)) :
    semCPRun prev ss = prev ++ ss.map SemCPStep.ineq := by
  induction ss generalizing prev with
  | nil => simp [semCPRun]
  | cons s ss ih => simp [semCPRun, ih]

/-- The conclusions of the bridge prefix are the concatenated `bridgeLines`. -/
theorem bridgePrefix_map_ineq {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    ∀ (p : Nat) (is : List (Fin cnf.length)),
      (bridgePrefix cnf p is).map SemCPStep.ineq = is.flatMap (bridgeLines cnf)
  | _, [] => rfl
  | p, i :: is => by
      rw [bridgePrefix, List.map_append, bridgePrefix_map_ineq cnf (p + 3) is, List.flatMap_cons]
      rfl

/-- The bridge prefix has three steps per listed clause. -/
theorem bridgePrefix_length {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    ∀ (p : Nat) (is : List (Fin cnf.length)), (bridgePrefix cnf p is).length = 3 * is.length
  | _, [] => rfl
  | p, i :: is => by
      rw [bridgePrefix, List.length_append, bridgePrefix_length cnf (p + 3) is, List.length_cons]
      simp only [bridgeTriple, List.length_cons, List.length_nil]
      ring

/-- Two-element extension lookup at the first new position. -/
theorem getD_append_pair_left {α : Type} (prev : List α) (x y d : α) :
    ((prev ++ [x]) ++ [y]).getD prev.length d = x := by
  rw [List.append_assoc]
  simp

/-- Two-element extension lookup at the second new position. -/
theorem getD_append_pair_right {α : Type} (prev : List α) (x y d : α) :
    ((prev ++ [x]) ++ [y]).getD (prev.length + 1) d = y := by
  rw [List.append_assoc]
  simp

/-- Every `bridgeTriple` is a valid semantic derivation from the bridge base. -/
theorem bridgeTriple_valid {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length)
    (prev : List (CPLineq (n₁ + n₀ + cnf.length))) :
    semCPStepsValid (bridgeBase cnf) prev (bridgeTriple cnf i prev.length) := by
  simp only [bridgeTriple, semCPStepsValid, SemCPStep.Valid, SemCPStep.ineq]
  refine ⟨bridgeA_mem_base cnf i, bridgeB_mem_base cnf i, ⟨?_, ?_, ?_⟩, trivial⟩
  · simp
  · simp
  · intro a hA hB
    rw [getD_append_pair_left] at hA
    rw [getD_append_pair_right] at hB
    rw [pullLineq_eval]
    refine clauseToCPLineq_sound _ _ (bridge_resolve_eval i _ a ?_ ?_)
    · exact (PNP.ChvatalGomoryRankCore.clauseToCPLineq_eval_iff _ a).mp hA
    · exact (PNP.ChvatalGomoryRankCore.clauseToCPLineq_eval_iff _ a).mp hB

/-- The whole bridge prefix is a valid semantic derivation from the bridge base. -/
theorem bridgePrefix_valid {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    ∀ (is : List (Fin cnf.length)) (prev : List (CPLineq (n₁ + n₀ + cnf.length))),
      semCPStepsValid (bridgeBase cnf) prev (bridgePrefix cnf prev.length is)
  | [], _ => trivial
  | i :: is, prev => by
      rw [bridgePrefix, semCPStepsValid_append]
      refine ⟨bridgeTriple_valid cnf i prev, ?_⟩
      have hlen : (semCPRun prev (bridgeTriple cnf i prev.length)).length = prev.length + 3 := by
        rw [semCPRun_length]
        simp [bridgeTriple]
      rw [← hlen]
      exact bridgePrefix_valid cnf is _

/-- The lines of the full bridge prefix over all clause indices. -/
def bridgePrefixLines {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    List (CPLineq (n₁ + n₀ + cnf.length)) :=
  (List.finRange cnf.length).flatMap (bridgeLines cnf)

/-- The full bridge prefix has `3 * cnf.length` lines. -/
theorem bridgePrefixLines_length {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    (bridgePrefixLines cnf).length = 3 * cnf.length := by
  rw [bridgePrefixLines, ← bridgePrefix_map_ineq cnf 0, List.length_map, bridgePrefix_length,
    List.length_finRange]

/-- Indexing into a concatenation of length-`3` blocks. -/
theorem flatMap_triple_getElem? {β γ : Type} (F : β → List γ) (hF : ∀ b, (F b).length = 3) :
    ∀ (L : List β) (j : Nat) (hj : j < L.length) (r : Nat), r < 3 →
      getElem? (L.flatMap F) (3 * j + r) = getElem? (F L[j]) r
  | [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | b :: L, 0, _, r, hr => by
      rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
        List.getElem?_append_left (by rw [hF b]; exact hr)]
      rfl
  | b :: L, j + 1, hj, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hF b]; omega), hF b,
        show 3 * (j + 1) + r - 3 = 3 * j + r by omega]
      exact flatMap_triple_getElem? F hF L j (by simp at hj; omega) r hr

/-- Line `3 * i + 2` of the bridge prefix is the pulled-back encoding of clause `i`. -/
theorem bridgePrefixLines_getD {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (i : Fin cnf.length) :
    (bridgePrefixLines cnf).getD (3 * i.val + 2) (CPLineq.zero _) =
      pullLineq (bridgeEmbed cnf) (clauseToCPLineq (cnf[i.val]'i.isLt)) := by
  have hF : ∀ b, (bridgeLines cnf b).length = 3 := fun b => rfl
  rw [List.getD_eq_getElem?_getD, bridgePrefixLines,
    flatMap_triple_getElem? (bridgeLines cnf) hF (List.finRange cnf.length) i.val
      (by rw [List.length_finRange]; exact i.isLt) 2 (by omega)]
  simp [bridgeLines]

/-- Lift one step of a semantic refutation of `cnf` to the bridge formula. Every lifted step is a
semantic inference whose conclusion is the pulled-back original conclusion; premises are shifted
past the `P`-line bridge prefix, and an original axiom `C_i` points to prefix line `3 i + 2`. -/
def liftSemStep {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (P : Nat) :
    SemCPStep (n₀ + n₁) → SemCPStep (n₁ + n₀ + cnf.length)
  | .axiomNonneg v => .semInfer 0 0 (pullLineq (bridgeEmbed cnf) (SemCPStep.axiomNonneg v).ineq)
  | .axiomUpper v => .semInfer 0 0 (pullLineq (bridgeEmbed cnf) (SemCPStep.axiomUpper v).ineq)
  | .axiomIneq l =>
      .semInfer (3 * (cnf.map clauseToCPLineq).idxOf l + 2)
        (3 * (cnf.map clauseToCPLineq).idxOf l + 2) (pullLineq (bridgeEmbed cnf) l)
  | .semInfer i j concl => .semInfer (P + i) (P + j) (pullLineq (bridgeEmbed cnf) concl)

/-- The conclusion of a lifted step is the pulled-back original conclusion. -/
theorem liftSemStep_ineq {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (P : Nat)
    (s : SemCPStep (n₀ + n₁)) :
    (liftSemStep cnf P s).ineq = pullLineq (bridgeEmbed cnf) s.ineq := by
  cases s <;> rfl

/-- Lookup in the lifted line list past the bridge prefix. -/
theorem getD_lifted_right {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (prev : List (CPLineq (n₀ + n₁))) (i : Nat) :
    (bridgePrefixLines cnf ++ prev.map (pullLineq (bridgeEmbed cnf))).getD
        (3 * cnf.length + i) (CPLineq.zero _) =
      pullLineq (bridgeEmbed cnf) (prev.getD i (CPLineq.zero _)) := by
  rw [List.getD_append_right _ _ _ _ (by rw [bridgePrefixLines_length]; omega),
    bridgePrefixLines_length, Nat.add_sub_cancel_left, ← pullLineq_zero (bridgeEmbed cnf),
    List.getD_map]

/-- **Lifted Steps Are Valid:** if `ss` is a valid continuation of a semantic refutation of
`cnf` from lines `prev`, then the lifted steps are a valid continuation of a semantic refutation
of the bridge formula from the bridge prefix followed by the pulled-back `prev`. -/
theorem liftSemSteps_valid {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (hm : 0 < cnf.length) :
    ∀ (ss : List (SemCPStep (n₀ + n₁))) (prev : List (CPLineq (n₀ + n₁))),
      semCPStepsValid (cnf.map clauseToCPLineq) prev ss →
      semCPStepsValid (bridgeBase cnf)
        (bridgePrefixLines cnf ++ prev.map (pullLineq (bridgeEmbed cnf)))
        (ss.map (liftSemStep cnf (3 * cnf.length)))
  | [], _, _ => trivial
  | s :: ss, prev, ⟨hv, hrest⟩ => by
      have hlenP : (bridgePrefixLines cnf).length = 3 * cnf.length :=
        bridgePrefixLines_length cnf
      have hlen : (bridgePrefixLines cnf ++ prev.map (pullLineq (bridgeEmbed cnf))).length =
          3 * cnf.length + prev.length := by
        rw [List.length_append, hlenP, List.length_map]
      rw [List.map_cons]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomNonneg v =>
            refine ⟨by omega, by omega, fun a _ _ => ?_⟩
            rw [pullLineq_eval]
            exact semAxiomNonneg_eval v _
        | axiomUpper v =>
            refine ⟨by omega, by omega, fun a _ _ => ?_⟩
            rw [pullLineq_eval]
            exact semAxiomUpper_eval v _
        | axiomIneq l =>
            have hmem : l ∈ cnf.map clauseToCPLineq := hv
            have hidx : (cnf.map clauseToCPLineq).idxOf l < cnf.length := by
              have := List.idxOf_lt_length_of_mem hmem
              rwa [List.length_map] at this
            have hget : (bridgePrefixLines cnf ++ prev.map (pullLineq (bridgeEmbed cnf))).getD
                (3 * (cnf.map clauseToCPLineq).idxOf l + 2) (CPLineq.zero _) =
                pullLineq (bridgeEmbed cnf) l := by
              rw [List.getD_append _ _ _ _ (by rw [hlenP]; omega)]
              have h := bridgePrefixLines_getD cnf ⟨_, hidx⟩
              simp only at h
              rw [h]
              congr 1
              have hl := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
              rw [List.getElem_map] at hl
              exact hl
            refine ⟨by omega, by omega, fun a ha _ => ?_⟩
            rw [hget] at ha
            exact ha
        | semInfer i j concl =>
            obtain ⟨hi, hj, hsem⟩ := hv
            refine ⟨by omega, by omega, fun a h1 h2 => ?_⟩
            rw [getD_lifted_right, pullLineq_eval] at h1 h2
            rw [pullLineq_eval]
            exact hsem _ h1 h2
      · have heq : (bridgePrefixLines cnf ++ prev.map (pullLineq (bridgeEmbed cnf))) ++
            [(liftSemStep cnf (3 * cnf.length) s).ineq] =
            bridgePrefixLines cnf ++ (prev ++ [s.ineq]).map (pullLineq (bridgeEmbed cnf)) := by
          rw [liftSemStep_ineq, List.map_append, List.map_singleton, List.append_assoc]
        rw [heq]
        exact liftSemSteps_valid cnf hm ss _ hrest

/-- A semantically refutable CNF is nonempty: the empty CNF is satisfied by every assignment. -/
theorem semCP_cnf_length_pos {N : Nat} {cnf : CNF N} (π : SemCPProof cnf) : 0 < cnf.length := by
  rcases Nat.eq_zero_or_pos cnf.length with h | h
  · have hnil : cnf = [] := List.eq_nil_of_length_eq_zero h
    have hu := semCP_sound π (fun _ => false)
    rw [hnil] at hu
    cases hu
  · exact h

/-- The steps of the lifted bridge refutation: the bridge prefix followed by the lifted steps. -/
def liftedSemSteps {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : SemCPProof cnf) :
    List (SemCPStep (n₁ + n₀ + cnf.length)) :=
  bridgePrefix cnf 0 (List.finRange cnf.length) ++ π.steps.map (liftSemStep cnf (3 * cnf.length))

/-- The lines produced by the lifted bridge refutation. -/
theorem semCPRun_liftedSemSteps {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : SemCPProof cnf) :
    semCPRun [] (liftedSemSteps cnf π) =
      bridgePrefixLines cnf ++ (semCPRun [] π.steps).map (pullLineq (bridgeEmbed cnf)) := by
  rw [semCPRun_eq_append_map, semCPRun_eq_append_map, List.nil_append, List.nil_append,
    liftedSemSteps, List.map_append, bridgePrefix_map_ineq, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact liftSemStep_ineq cnf _ s

/-- **Semantic `CP` Bridge Lift (`fppr_semCP_bridge_lift`):** every semantic Cutting Planes
refutation of `cnf` lifts to a semantic Cutting Planes refutation of the Hrubeš–Pudlák bridge
formula `bridgeSplitCNF cnf` with exactly `π.size + 3 * cnf.length` lines. -/
theorem fppr_semCP_bridge_lift {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : SemCPProof cnf) :
    ∃ ρ : SemCPProof (bridgeSplitCNF cnf).toCNF, ρ.size = π.size + 3 * cnf.length := by
  have hm := semCP_cnf_length_pos π
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hvalid : semCPStepsValid (bridgeBase cnf) [] (liftedSemSteps cnf π) := by
    rw [liftedSemSteps, semCPStepsValid_append]
    refine ⟨bridgePrefix_valid cnf (List.finRange cnf.length) [], ?_⟩
    rw [semCPRun_eq_append_map, List.nil_append, bridgePrefix_map_ineq]
    have h := liftSemSteps_valid cnf hm π.steps [] π.valid
    rwa [List.map_nil, List.append_nil] at h
  have hlenL : (liftedSemSteps cnf π).length = 3 * cnf.length + π.steps.length := by
    rw [liftedSemSteps, List.length_append, bridgePrefix_length, List.length_finRange,
      List.length_map]
  have hne : liftedSemSteps cnf π ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hlenL, List.length_nil] at this
    omega
  have hcontra : ((semCPRun [] (liftedSemSteps cnf π)).getD ((liftedSemSteps cnf π).length - 1)
      (CPLineq.zero _)).isContradiction = true := by
    rw [semCPRun_liftedSemSteps, hlenL,
      show 3 * cnf.length + π.steps.length - 1 = 3 * cnf.length + (π.steps.length - 1) by omega,
      getD_lifted_right]
    exact pullLineq_isContradiction _ π.last_contra
  refine ⟨⟨liftedSemSteps cnf π, hvalid, hne, hcontra⟩, ?_⟩
  change (liftedSemSteps cnf π).length = π.steps.length + 3 * cnf.length
  rw [hlenL]
  ring

/-! ## Section 3: Generalized Monotone Real-Circuit Extraction -/

/-- The real threshold `1 ≤ C(s)` of a real `UnsatCert` is a monotone Boolean `UnsatCert`
separator. -/
theorem threshold_unsatCertSeparator {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    {C : MonotoneRealCircuit cnf.length} (hcert : IsRealUnsatCertificate cnf C) :
    IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s)) := by
  have h := (isRealGammaCertificate_iff_vecs cnf _ _ C).mp hcert
  refine ⟨fun s t hst hs => mrc_threshold_monotone_bool C 1 hst hs,
    fun α₁ => decide_eq_true (h.2.1 α₁ trivial), fun α₀ => decide_eq_false ?_⟩
  have h0 := h.2.2 α₀ trivial
  intro h1
  linarith

/-- **Generalized Semantic `CP` → Monotone Real-Circuit `UnsatCert` Extraction
(`fppr_semCP_to_monoRealCircuit`):** every 2-premise semantic Cutting Planes refutation `π` of an
arbitrary CNF over `n₀ + n₁` variables yields an all-binary monotone real circuit of size
`≤ π.size + 3 * cnf.length + 2` that is a real `UnsatCert` for `cnf`, and whose threshold
`1 ≤ C(s)` is a monotone Boolean `UnsatCert` separator. -/
theorem fppr_semCP_to_monoRealCircuit {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (π : SemCPProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.size ≤ π.size + 3 * cnf.length + 2 ∧
      AllBinaryMRC C ∧
      IsRealUnsatCertificate cnf C ∧
      IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s)) := by
  obtain ⟨ρ, hρ⟩ := fppr_semCP_bridge_lift cnf π
  let S := bridgeSplitCNF cnf
  have hinterp := semCP_extracts_monotone_real_interpolant S (bridgeSplitCNF_zPosOnlyInA cnf) ρ
  have hex : ∃ I : MonotoneRealCircuit cnf.length,
      I.WellFormed ∧
      I.size ≤ max 1 (maxZLiterals (nA := n₁) (nB := n₀) (nZ := cnf.length) S.clausesA) *
        ρ.size + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment n₁, S.evalA x z = true)
        (fun z => ∃ y : Assignment n₀, S.evalB y z = true) :=
    ⟨_, hinterp⟩
  obtain ⟨I, hwf, hsz, hsep⟩ := hex
  have hmax1 : max 1 (maxZLiterals (nA := n₁) (nB := n₀) (nZ := cnf.length) S.clausesA) = 1 :=
    Nat.max_eq_left (bridgeSplitCNF_maxZLiterals_le_one cnf)
  rw [hmax1, Nat.one_mul, hρ] at hsz
  obtain ⟨hCsz, hCbin, hCwf, hCeval⟩ := normalizeToBinaryMRC_spec I
  have hcert : IsRealUnsatCertificate cnf (normalizeToBinaryMRC I) := by
    refine (isRealGammaCertificate_iff_vecs cnf _ _ _).mpr ⟨hCwf hwf, fun α₁ _ => ?_,
      fun α₀ _ => ?_⟩
    · rw [hCeval]
      exact hsep.1 _ ⟨α₁, bridgeSplitCNF_evalA_certVec1 cnf α₁⟩
    · rw [hCeval]
      exact hsep.2 _ ⟨α₀, bridgeSplitCNF_evalB_certVec0 cnf α₀⟩
  refine ⟨normalizeToBinaryMRC I, ?_, hCbin, hcert, threshold_unsatCertSeparator hcert⟩
  rw [hCsz]
  omega

/-- **Generalized Syntactic `CP` → Monotone Real-Circuit `UnsatCert` Extraction
(`fppr_cp_to_monoRealCircuit`):** every Cutting Planes refutation `π` (unbounded integer
coefficients, Gomory–Chvátal division) of an arbitrary CNF over `n₀ + n₁` variables yields an
all-binary monotone real circuit of size `≤ π.size + 3 * cnf.length + 2` that is a real
`UnsatCert` for `cnf`, and whose threshold `1 ≤ C(s)` is a monotone Boolean separator. -/
theorem fppr_cp_to_monoRealCircuit {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : CPProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.size ≤ π.size + 3 * cnf.length + 2 ∧
      AllBinaryMRC C ∧
      IsRealUnsatCertificate cnf C ∧
      IsUnsatCertSeparator cnf (fun s => decide ((1 : ℚ) ≤ C.eval s)) := by
  obtain ⟨C, hsz, hbin, hcert⟩ := cp_to_monotone_real_unsatCert cnf π
  exact ⟨C, hsz, hbin, hcert, threshold_unsatCertSeparator hcert⟩

/-- **Semantic `CP` Size Transfer:** any lower bound `s` on the size of all-binary monotone real
`UnsatCert` circuits for `cnf` forces every semantic Cutting Planes refutation to have size
`≥ s - 3 * cnf.length - 2`. -/
theorem fppr_semCP_size_lb_of_mrc_lb {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} {s : Nat}
    (hlb : ∀ C : MonotoneRealCircuit cnf.length,
      AllBinaryMRC C → IsRealUnsatCertificate cnf C → s ≤ C.size)
    (π : SemCPProof cnf) : s ≤ π.size + 3 * cnf.length + 2 := by
  obtain ⟨C, hsz, hbin, hcert, _⟩ := fppr_semCP_to_monoRealCircuit cnf π
  exact le_trans (hlb C hbin hcert) hsz

/-- **Syntactic `CP` Size Transfer:** any lower bound `s` on the size of all-binary monotone real
`UnsatCert` circuits for `cnf` forces every Cutting Planes refutation to have size
`≥ s - 3 * cnf.length - 2`. -/
theorem fppr_cp_size_lb_of_mrc_lb {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} {s : Nat}
    (hlb : ∀ C : MonotoneRealCircuit cnf.length,
      AllBinaryMRC C → IsRealUnsatCertificate cnf C → s ≤ C.size)
    (π : CPProof cnf) : s ≤ π.size + 3 * cnf.length + 2 := by
  obtain ⟨C, hsz, hbin, hcert, _⟩ := fppr_cp_to_monoRealCircuit cnf π
  exact le_trans (hlb C hbin hcert) hsz

/-! ## Section 4: Balanced Threshold Bottleneck Step -/

/-- **Median Threshold:** every finite family `A` with real labels `u` has a threshold `θ`
such that at least half of `A` lies weakly above `θ` and at least half lies weakly below. -/
theorem exists_balanced_threshold {α : Type*} (A : Finset α) (u : α → ℚ) :
    ∃ θ : ℚ, A.card ≤ 2 * (A.filter (fun x => θ ≤ u x)).card ∧
      A.card ≤ 2 * (A.filter (fun x => u x ≤ θ)).card := by
  classical
  rcases A.eq_empty_or_nonempty with hA | hA
  · exact ⟨0, by simp [hA], by simp [hA]⟩
  let T := (A.image u).filter (fun t => A.card ≤ 2 * (A.filter (fun x => u x ≤ t)).card)
  have hT : T.Nonempty := by
    refine ⟨(A.image u).max' (hA.image u), Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hall : A.filter (fun x => u x ≤ (A.image u).max' (hA.image u)) = A :=
      Finset.filter_true_of_mem fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem u hx)
    rw [hall]
    omega
  let θ := T.min' hT
  have hθT : θ ∈ T := Finset.min'_mem T hT
  refine ⟨θ, ?_, (Finset.mem_filter.mp hθT).2⟩
  by_contra hlt
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => θ ≤ u x)
  let Lo := A.filter (fun x => ¬ θ ≤ u x)
  have hLo_card : Lo.card = (A.filter (fun x => ¬ θ ≤ u x)).card := rfl
  have hLo_big : A.card < 2 * Lo.card := by omega
  have hLo_ne : Lo.Nonempty := by
    rcases Lo.eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty] at hLo_big
      omega
    · exact h
  let t' := (Lo.image u).max' (hLo_ne.image u)
  obtain ⟨y, hyLo, hyt⟩ := Finset.mem_image.mp (Finset.max'_mem (Lo.image u) (hLo_ne.image u))
  have hy := Finset.mem_filter.mp hyLo
  have ht'_lt : t' < θ := by
    change (Lo.image u).max' _ < θ
    rw [← hyt]
    exact lt_of_not_ge hy.2
  have hfilter_eq : A.filter (fun x => u x ≤ t') = Lo := by
    ext x
    simp only [Finset.mem_filter, Lo]
    constructor
    · rintro ⟨hx, hxt⟩
      exact ⟨hx, fun h => absurd (lt_of_le_of_lt hxt ht'_lt) (not_lt_of_ge h)⟩
    · rintro ⟨hx, hxθ⟩
      exact ⟨hx, Finset.le_max' _ _ (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨hx, hxθ⟩))⟩
  have ht'T : t' ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy.1, hyt⟩, ?_⟩
    rw [hfilter_eq]
    omega
  have hle := Finset.min'_le T t' ht'T
  exact absurd hle (not_le_of_gt ht'_lt)

/-- **Balanced Monotone Real-Gate Bottleneck Step (`monoReal_approx_step`):** if a monotone
binary real gate `g(u, v)` strictly separates the finite families `A` (above) and `B` (below),
then some sub-families `A' ⊆ A` and `B' ⊆ B`, each keeping at least half of its family, are
strictly separated by one of the two gate inputs `u` or `v`. -/
theorem monoReal_approx_step {α : Type*} [DecidableEq α]
    (g : ℚ → ℚ → ℚ) (hg : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    (u v : α → ℚ) (A B : Finset α)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, g (u y) (v y) < g (u x) (v x)) :
    ∃ A' B' : Finset α, A' ⊆ A ∧ B' ⊆ B ∧ A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧
      ((∀ x ∈ A', ∀ y ∈ B', u y < u x) ∨ (∀ x ∈ A', ∀ y ∈ B', v y < v x)) := by
  obtain ⟨θ, hAL, hAR⟩ := exists_balanced_threshold A u
  obtain ⟨_, hB, _, hsepL, hsepR⟩ := mrc_gate_threshold_cut g hg u v A B hsep θ
  have hBcard : B.card ≤ (B.filter (fun y => u y < θ)).card +
      (B.filter (fun y => θ ≤ u y)).card := by
    calc B.card = (B.filter (fun y => u y < θ) ∪ B.filter (fun y => θ ≤ u y)).card :=
          congrArg Finset.card hB
      _ ≤ _ := Finset.card_union_le _ _
  by_cases hLbig : B.card ≤ 2 * (B.filter (fun y => u y < θ)).card
  · exact ⟨A.filter (fun x => θ ≤ u x), B.filter (fun y => u y < θ), Finset.filter_subset _ _,
      Finset.filter_subset _ _, hAL, hLbig, Or.inl hsepL⟩
  · refine ⟨A.filter (fun x => u x ≤ θ), B.filter (fun y => θ ≤ u y), Finset.filter_subset _ _,
      Finset.filter_subset _ _, hAR, by omega, Or.inr hsepR⟩

end PNP.FPPRMonotoneRealCircuitInterpolationCore
