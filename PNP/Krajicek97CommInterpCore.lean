/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlonBoppanaSunflowerApproxCore
import Mathlib.Data.Nat.Log

/-!
# Krajíček (1997) Semantic Proof System, Communication Cost, and Tree-Centroid Interpolation

This module formalizes the foundational semantic-proof and communication-complexity interpolation
framework of Sections 2–5 of Jan Krajíček, *Interpolation Theorems, Lower Bounds for Proof Systems,
and Independence Results for Bounded Arithmetic*, *The Journal of Symbolic Logic* 62(2):457–486,
1997 (`doi:10.2307/2275541`):

1. **Split Propositional Predicates & General Semantic Proof System (`Section 1`):**
   - `SplitPred n α β` models arbitrary split conjunctions `A(p, q) ∧ B(p, r)` over shared Boolean
     variables `p : Assignment n`, Alice's private input `q : α`, and Bob's private input `r : β`,
     together with `splitCNFToPred` lifting concrete split CNFs.
   - `SemanticProof P` models general DAG semantic proofs (`L_0, …, L_{S-1}` with `axA`, `axB`,
     `unary`, and `binary` sound semantic inferences ending in `False`), and `TreeSemanticProof P`
     models tree-like semantic proofs (`SemTree`).
   - Concrete sound, size-preserving embeddings `dagResToSemanticProof`, `cpToSemanticProof`,
     `treeResToTreeSemanticProof`, and `treeSemanticProofToDAG`.

2. **Two-Party Deterministic Communication Protocols & Line Cost (`Section 2`):**
   - `DetCommProto X Y Ω` represents finite deterministic binary communication trees with exact
     depth (`depth`), internal-node count (`cost`), leaf count (`leafCount`), and `bind`
     composition.
   - `HasCommCost L c` certifies that line `L(p, q, r)` is evaluated in `≤ c` bits by a protocol
     between Alice (holding `q`) and Bob (holding `(p, r)`), automatically implying shared-`p`
     evaluation `HasSharedCommCost L c`.
   - Unconditional concrete bounds:
     * **Resolution clauses (`c ≤ 2` bits):** `clauseSemLine_hasCommCost`.
     * **Small-weight Cutting Planes (`c ≤ Nat.clog 2 (2 * W + 1) + 1`):**
       `cpLineq_hasCommCost_totalWeight` and `cpLineq_hasCommCost_maxWeight`.
     * **Degree-`d` split-monomial polynomial/threshold inequalities (`c = O(log W)`):**
       `SplitPolyIneq` and `splitPolyIneq_hasCommCost`.

3. **Spira/Brent Tree-Centroid Balancing & Theorem 5.1 (`Section 3`):**
   - `SemTreeCtx` and `semTree_centroid_decomp` prove the exact `2/3`-shrinking centroid
     decomposition for every `SemTree` of size `≥ 2`.
   - `krajicek_tree_centroid_find_false_axiom` compiles any size-`S` tree-like semantic proof with
     line communication cost `≤ c` into a deterministic protocol of cost `≤ 4 * c * (log₂ S + 1)`
     finding an `A`-axiom falsified at `(p₁, q, r)`.
   - Corollaries: `krajicek_tree_shared_decision_interp` (shared-`p` decision interpolation) and
     `krajicek_tree_monoKW_interp` (monotone Karchmer–Wigderson protocol of cost
     `≤ 4 * c * (log₂ S + 1) + c_ax`, instantiated cleanly for `SplitCNF` with `zPosOnlyInA`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Krajicek97CommInterpCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_congr
  intSum_add intSum_const)

/-! ## Section 1: Split Propositional Predicates & General Semantic Proof System -/

/-- A split propositional conjunction `A(p, q) ∧ B(p, r)` with shared Boolean variables
`p : Assignment n`, Alice's private input `q : α`, and Bob's private input `r : β`. -/
structure SplitPred (n : Nat) (α β : Type) where
  -- Alice's half `A(p, q)`.
  A : Assignment n → α → Bool
  -- Bob's half `B(p, r)`.
  B : Assignment n → β → Bool

/-- Unsatisfiability of a split conjunction `A(p, q) ∧ B(p, r)`. -/
def SplitPred.Unsat {n : Nat} {α β : Type} (P : SplitPred n α β) : Prop :=
  ∀ (p : Assignment n) (q : α) (r : β), ¬(P.A p q = true ∧ P.B p r = true)

/-- The `A`-satisfiable set of shared assignments `U_A = {p : ∃ q, A(p, q) = true}`. -/
def SplitPred.U {n : Nat} {α β : Type} (P : SplitPred n α β) (p : Assignment n) : Prop :=
  ∃ q : α, P.A p q = true

/-- The `B`-satisfiable set of shared assignments `V_B = {p : ∃ r, B(p, r) = true}`. -/
def SplitPred.V {n : Nat} {α β : Type} (P : SplitPred n α β) (p : Assignment n) : Prop :=
  ∃ r : β, P.B p r = true

/-- Unsatisfiability of `P` is equivalent to disjointness `U_A ∩ V_B = ∅`. -/
theorem SplitPred.unsat_iff_disjoint {n : Nat} {α β : Type} (P : SplitPred n α β) :
    P.Unsat ↔ ∀ p : Assignment n, ¬(P.U p ∧ P.V p) := by
  constructor
  · intro h p ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    exact h p q r ⟨hq, hr⟩
  · intro h p q r ⟨hq, hr⟩
    exact h p ⟨⟨q, hq⟩, ⟨r, hr⟩⟩

/-- Pointwise dominance order on Boolean assignments `p₁ ≤ p₂`. -/
def assignLe {n : Nat} (p₁ p₂ : Assignment n) : Prop :=
  ∀ i : Fin n, p₁ i = true → p₂ i = true

/-- Monotonicity of `P.A` in the shared variables `p`. -/
def SplitPred.MonotoneInP {n : Nat} {α β : Type} (P : SplitPred n α β) : Prop :=
  ∀ (p₁ p₂ : Assignment n) (q : α), assignLe p₁ p₂ → P.A p₁ q = true → P.A p₂ q = true

/-- Antitonicity of `P.B` in the shared variables `p`. -/
def SplitPred.AntitoneInP {n : Nat} {α β : Type} (P : SplitPred n α β) : Prop :=
  ∀ (p₁ p₂ : Assignment n) (r : β), assignLe p₁ p₂ → P.B p₂ r = true → P.B p₁ r = true

/-- If `P` is unsatisfiable and `P.A` is monotone in `p`, every pair `(p₀, q)` satisfying `A` and
`(p₁, r)` satisfying `B` has a witness coordinate `i` with `p₀ i = true` and `p₁ i = false`. -/
theorem SplitPred.exists_mono_witness_of_monotoneInP {n : Nat} {α β : Type} {P : SplitPred n α β}
    (hunsat : P.Unsat) (hmono : P.MonotoneInP)
    {p₀ p₁ : Assignment n} {q : α} {r : β}
    (hA : P.A p₀ q = true) (hB : P.B p₁ r = true) :
    ∃ i : Fin n, p₀ i = true ∧ p₁ i = false := by
  by_contra hno
  have hle : assignLe p₀ p₁ := by
    intro i hi
    cases hp1 : p₁ i with
    | true => rfl
    | false => exact False.elim (hno ⟨i, hi, hp1⟩)
  exact hunsat p₁ q r ⟨hmono p₀ p₁ q hle hA, hB⟩

/-- Lift a `SplitCNF nA nB nZ` into a `SplitPred nZ (Assignment nA) (Assignment nB)`. -/
def splitCNFToPred {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    SplitPred nZ (Assignment nA) (Assignment nB) where
  A p q := S.evalA q p
  B p r := S.evalB r p

/-- Unsatisfiability of `S.toCNF` is equivalent to `(splitCNFToPred S).Unsat`. -/
theorem splitCNFToPred_unsat_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    S.toCNF.Unsatisfiable ↔ (splitCNFToPred S).Unsat := by
  constructor
  · intro h p q r ⟨hA, hB⟩
    exact S.unsat_disjoint h p q hA r hB
  · intro h ρ
    let q : Assignment nA := fun i => ρ (splitVarX nA nB nZ i)
    let r : Assignment nB := fun j => ρ (splitVarY nA nB nZ j)
    let p : Assignment nZ := fun k => ρ (splitVarZ nA nB nZ k)
    have hρ : ρ = splitAssign q r p := by
      funext v
      dsimp only [splitAssign, q, r, p, splitVarX, splitVarY, splitVarZ]
      by_cases hA : v.val < nA
      · simp only [hA, ↓reduceDIte, Fin.eta]
      · by_cases hB : v.val < nA + nB
        · simp only [hA, hB, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        · simp only [hA, hB, ↓reduceDIte]
          congr 1; ext; dsimp; omega
    rw [hρ, S.eval_toCNF]
    cases hA : S.evalA q p with
    | false => rfl
    | true =>
        cases hB : S.evalB r p with
        | false => rfl
        | true => exact False.elim (h p q r ⟨hA, hB⟩)

/-- Shared `z`-variables occurring only positively in `S.clausesA` imply `MonotoneInP`. -/
theorem splitCNFToPred_monotoneInP {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hpos : S.zPosOnlyInA) : (splitCNFToPred S).MonotoneInP := by
  intro p₁ p₂ q hle hA
  dsimp only [splitCNFToPred, SplitCNF.evalA] at hA ⊢
  rw [CNF.eval_eq_true_iff] at hA ⊢
  intro c hc
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp (hA c hc)
  apply (Clause.eval_eq_true_iff c _).mpr
  refine ⟨l, hl, ?_⟩
  by_cases hz : isVarZ nA nB nZ l.var = true
  · have hsign : l.sign = true := hpos c hc l hl hz
    have hge : nA + nB ≤ l.var.val := of_decide_eq_true hz
    have hna : ¬(l.var.val < nA) := by omega
    have hnb : ¬(l.var.val < nA + nB) := by omega
    simp only [Lit.eval, splitAssign, hna, hnb, ↓reduceDIte, hsign, beq_true] at hlev ⊢
    exact hle ⟨l.var.val - (nA + nB), by omega⟩ hlev
  · have hlt : l.var.val < nA + nB := by
      dsimp only [isVarZ] at hz
      cases h : decide (nA + nB ≤ l.var.val) with
      | true => exact False.elim (hz h)
      | false => have := of_decide_eq_false h; omega
    simp only [Lit.eval, splitAssign] at hlev ⊢
    by_cases hA_v : l.var.val < nA
    · simp only [hA_v, ↓reduceDIte] at hlev ⊢; exact hlev
    · simp only [hA_v, hlt, ↓reduceDIte] at hlev ⊢; exact hlev

/-- Negative-only occurrence of shared `z`-variables in `S.clausesB`. -/
def splitCNF_zNegOnlyInB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesB, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = false

/-- Shared `z`-variables occurring only negatively in `S.clausesB` imply `AntitoneInP`. -/
theorem splitCNFToPred_antitoneInP {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hneg : splitCNF_zNegOnlyInB S) : (splitCNFToPred S).AntitoneInP := by
  intro p₁ p₂ r hle hB
  dsimp only [splitCNFToPred, SplitCNF.evalB] at hB ⊢
  rw [CNF.eval_eq_true_iff] at hB ⊢
  intro c hc
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp (hB c hc)
  apply (Clause.eval_eq_true_iff c _).mpr
  refine ⟨l, hl, ?_⟩
  by_cases hz : isVarZ nA nB nZ l.var = true
  · have hsign : l.sign = false := hneg c hc l hl hz
    have hge : nA + nB ≤ l.var.val := of_decide_eq_true hz
    have hna : ¬(l.var.val < nA) := by omega
    have hnb : ¬(l.var.val < nA + nB) := by omega
    simp only [Lit.eval, splitAssign, hna, hnb, ↓reduceDIte, hsign, beq_false] at hlev ⊢
    cases hp1 : p₁ ⟨l.var.val - (nA + nB), by omega⟩ with
    | false => rfl
    | true =>
        have hp2 := hle ⟨l.var.val - (nA + nB), by omega⟩ hp1
        rw [hp2] at hlev; cases hlev
  · have hlt : l.var.val < nA + nB := by
      dsimp only [isVarZ] at hz
      cases h : decide (nA + nB ≤ l.var.val) with
      | true => exact False.elim (hz h)
      | false => have := of_decide_eq_false h; omega
    simp only [Lit.eval, splitAssign] at hlev ⊢
    by_cases hA_v : l.var.val < nA
    · simp only [hA_v, ↓reduceDIte] at hlev ⊢; exact hlev
    · simp only [hA_v, hlt, ↓reduceDIte] at hlev ⊢; exact hlev

/-! ### General Semantic Proof System (DAG & Tree-Like) -/

/-- A semantic proof line is an arbitrary Boolean predicate over `(p, q, r)`. -/
abbrev SemLine (n : Nat) (α β : Type) := Assignment n → α → β → Bool

/-- Constant-false semantic line `⊥`. -/
def semLineFalse (n : Nat) (α β : Type) : SemLine n α β :=
  fun _ _ _ => false

/-- Justification step for a line in a DAG semantic proof. -/
inductive SemStep where
  -- An axiom semantically implied by `A(p, q)`.
  | axA
  -- An axiom semantically implied by `B(p, r)`.
  | axB
  -- A unary sound semantic inference from an earlier line `i`.
  | unary (i : Nat)
  -- A binary sound semantic inference from earlier lines `i` and `j`.
  | binary (i j : Nat)
  deriving DecidableEq, Repr

/-- Semantic validity of step `k` deriving `L_k` from earlier lines in `lines`. -/
def SemStep.Valid {n : Nat} {α β : Type} (P : SplitPred n α β)
    (lines : List (SemLine n α β)) (k : Nat) (L : SemLine n α β) : SemStep → Prop
  | .axA => ∀ p q r, P.A p q = true → L p q r = true
  | .axB => ∀ p q r, P.B p r = true → L p q r = true
  | .unary i =>
      i < k ∧ ∀ (hi : i < lines.length), ∀ p q r, lines[i] p q r = true → L p q r = true
  | .binary i j =>
      i < k ∧ j < k ∧
      ∀ (hi : i < lines.length) (hj : j < lines.length), ∀ p q r,
        lines[i] p q r = true → lines[j] p q r = true → L p q r = true

/-- **Krajíček's General DAG Semantic Proof (`SemanticProof P`):**
A nonempty topologically ordered sequence of arbitrary Boolean semantic lines `L_0, …, L_{S-1}`
where every line is justified from `A(p, q)`, `B(p, r)`, or at most two earlier lines via sound
semantic entailment, and the final sink line is identically `false`. -/
structure SemanticProof {n : Nat} {α β : Type} (P : SplitPred n α β) where
  -- Sequence of semantic lines `L_0, …, L_{S-1}`.
  lines : List (SemLine n α β)
  -- Matching justification steps.
  steps : List SemStep
  -- One step per line.
  len_eq : steps.length = lines.length
  -- Nonempty proof (`size ≥ 1`).
  nonempty : 0 < lines.length
  -- Every step `k < lines.length` is semantically valid.
  valid : ∀ (k : Nat) (hk : k < lines.length),
    (steps[k]'(len_eq.symm ▸ hk)).Valid P lines k (lines[k]'hk)
  -- The sink line `L_{S-1}` is identically `false`.
  sink_false : ∀ p q r, (lines[lines.length - 1]'(Nat.sub_lt nonempty Nat.one_pos)) p q r = false

/-- Number of lines `S` in a `SemanticProof`. -/
def SemanticProof.size {n : Nat} {α β : Type} {P : SplitPred n α β} (π : SemanticProof P) : Nat :=
  π.lines.length

/-- Soundness of every line in a `SemanticProof` under any satisfying `(p, q, r)`. -/
theorem SemanticProof.line_true {n : Nat} {α β : Type} {P : SplitPred n α β}
    (π : SemanticProof P) {p : Assignment n} {q : α} {r : β}
    (hA : P.A p q = true) (hB : P.B p r = true) :
    ∀ (k : Nat) (hk : k < π.lines.length), (π.lines[k]'hk) p q r = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      have hv := π.valid k hk
      cases hs : π.steps[k]'(π.len_eq.symm ▸ hk) with
      | axA => rw [hs] at hv; exact hv p q r hA
      | axB => rw [hs] at hv; exact hv p q r hB
      | unary i =>
          rw [hs] at hv
          have hi_lt : i < π.lines.length := Nat.lt_trans hv.1 hk
          exact hv.2 hi_lt p q r (ih i hv.1 hi_lt)
      | binary i j =>
          rw [hs] at hv
          have hi_lt : i < π.lines.length := Nat.lt_trans hv.1 hk
          have hj_lt : j < π.lines.length := Nat.lt_trans hv.2.1 hk
          exact hv.2.2 hi_lt hj_lt p q r (ih i hv.1 hi_lt) (ih j hv.2.1 hj_lt)

/-- **Soundness of General Semantic Proofs:** any `SemanticProof P` certifies `P.Unsat`. -/
theorem SemanticProof.sound {n : Nat} {α β : Type} {P : SplitPred n α β}
    (π : SemanticProof P) : P.Unsat := by
  intro p q r ⟨hA, hB⟩
  have ht := π.line_true hA hB (π.lines.length - 1) (Nat.sub_lt π.nonempty Nat.one_pos)
  rw [π.sink_false p q r] at ht
  cases ht

/-- **Tree-Like Semantic Proof Tree (`SemTree`):**
Inductive binary proof tree of semantic lines. -/
inductive SemTree (n : Nat) (α β : Type) where
  -- Leaf justified by `A(p, q)`.
  | axA (L : SemLine n α β)
  -- Leaf justified by `B(p, r)`.
  | axB (L : SemLine n α β)
  -- Unary sound semantic inference.
  | unary (L : SemLine n α β) (sub : SemTree n α β)
  -- Binary sound semantic inference.
  | binary (L : SemLine n α β) (left right : SemTree n α β)

/-- Semantic line at the root of a `SemTree`. -/
def SemTree.rootLine {n : Nat} {α β : Type} : SemTree n α β → SemLine n α β
  | .axA L => L
  | .axB L => L
  | .unary L _ => L
  | .binary L _ _ => L

/-- Total number of nodes in a `SemTree` (always `≥ 1`). -/
def SemTree.size {n : Nat} {α β : Type} : SemTree n α β → Nat
  | .axA _ => 1
  | .axB _ => 1
  | .unary _ s => s.size + 1
  | .binary _ l r => l.size + r.size + 1

/-- Every `SemTree` has size at least `1`. -/
theorem SemTree.one_le_size {n : Nat} {α β : Type} : ∀ t : SemTree n α β, 1 ≤ t.size
  | .axA _ => Nat.le_refl 1
  | .axB _ => Nat.le_refl 1
  | .unary _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .binary _ _ _ => Nat.succ_le_succ (Nat.zero_le _)

/-- Height (depth) of a `SemTree`. -/
def SemTree.depth {n : Nat} {α β : Type} : SemTree n α β → Nat
  | .axA _ => 0
  | .axB _ => 0
  | .unary _ s => s.depth + 1
  | .binary _ l r => max l.depth r.depth + 1

/-- Semantic validity of a `SemTree` relative to `P`. -/
def SemTree.Valid {n : Nat} {α β : Type} (P : SplitPred n α β) : SemTree n α β → Prop
  | .axA L => ∀ p q r, P.A p q = true → L p q r = true
  | .axB L => ∀ p q r, P.B p r = true → L p q r = true
  | .unary L s =>
      s.Valid P ∧ ∀ p q r, s.rootLine p q r = true → L p q r = true
  | .binary L l r =>
      l.Valid P ∧ r.Valid P ∧
      ∀ p q s, l.rootLine p q s = true → r.rootLine p q s = true → L p q s = true

/-- Predicate stating that every line appearing in a `SemTree` satisfies `Q`. -/
def SemTree.AllLines {n : Nat} {α β : Type} (Q : SemLine n α β → Prop) : SemTree n α β → Prop
  | .axA L => Q L
  | .axB L => Q L
  | .unary L s => Q L ∧ s.AllLines Q
  | .binary L l r => Q L ∧ l.AllLines Q ∧ r.AllLines Q

/-- Predicate stating that every `axA` leaf of a `SemTree` satisfies `Q`. -/
def SemTree.AllAxA {n : Nat} {α β : Type} (Q : SemLine n α β → Prop) : SemTree n α β → Prop
  | .axA L => Q L
  | .axB _ => True
  | .unary _ s => s.AllAxA Q
  | .binary _ l r => l.AllAxA Q ∧ r.AllAxA Q

/-- A bundled valid tree-like semantic refutation of `P`. -/
structure TreeSemanticProof {n : Nat} {α β : Type} (P : SplitPred n α β) where
  -- Underlying semantic proof tree.
  tree : SemTree n α β
  -- Every inference in `tree` is semantically sound.
  valid : tree.Valid P
  -- Root line is identically `false`.
  root_false : ∀ p q r, tree.rootLine p q r = false

/-- Size of a `TreeSemanticProof`. -/
def TreeSemanticProof.size {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) : Nat :=
  τ.tree.size

/-- Soundness of every `SemTree.Valid` derivation. -/
theorem SemTree.valid_sound {n : Nat} {α β : Type} {P : SplitPred n α β} :
    ∀ {t : SemTree n α β}, t.Valid P →
      ∀ p q r, P.A p q = true → P.B p r = true → t.rootLine p q r = true
  | .axA _, hv, p, q, r, hA, _ => hv p q r hA
  | .axB _, hv, p, q, r, _, hB => hv p q r hB
  | .unary _ _, ⟨hs, himp⟩, p, q, r, hA, hB => himp p q r (valid_sound hs p q r hA hB)
  | .binary _ _ _, ⟨hl, hr, himp⟩, p, q, r, hA, hB =>
      himp p q r (valid_sound hl p q r hA hB) (valid_sound hr p q r hA hB)

/-- Soundness of `TreeSemanticProof`: every tree-like semantic proof certifies `P.Unsat`. -/
theorem TreeSemanticProof.sound {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) : P.Unsat := by
  intro p q r ⟨hA, hB⟩
  have ht := SemTree.valid_sound τ.valid p q r hA hB
  rw [τ.root_false p q r] at ht
  cases ht

/-! ### Concrete Embeddings: Resolution (`DAGRes`, `TreeRes`), Cutting Planes (`CP`), & Flattening -/

/-- Semantic line represented by a clause `c : Clause (nA + nB + nZ)`. -/
def clauseSemLine {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    SemLine nZ (Assignment nA) (Assignment nB) :=
  fun p q r => c.eval (splitAssign q r p)

/-- Semantic line represented by a Cutting Planes inequality `l : CPLineq (nA + nB + nZ)`. -/
def cpLineqSemLine {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) :
    SemLine nZ (Assignment nA) (Assignment nB) :=
  fun p q r => l.eval (splitAssign q r p)

private theorem dagStepsValid_step_at {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (steps[k]'hk).isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | s :: ss, prev, hv, k + 1, hk => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dagStepsValid_step_at ss (prev ++ [s.clause]) hv.2 k (Nat.lt_of_succ_lt_succ hk)
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

private theorem clause_resolve_sound {n : Nat} {v : Fin n} {cL cR c : Clause n}
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    {ρ : Assignment n} (hL : cL.eval ρ = true) (hR : cR.eval ρ = true) :
    c.eval ρ = true := by
  obtain ⟨ltL, hltL, hevL⟩ := (Clause.eval_eq_true_iff cL ρ).mp hL
  obtain ⟨ltR, hltR, hevR⟩ := (Clause.eval_eq_true_iff cR ρ).mp hR
  rcases hsubL ltL hltL with rfl | hmemL
  · rcases hsubR ltR hltR with rfl | hmemR
    · simp only [Lit.eval] at hevL hevR
      cases hρ : ρ v <;> simp [hρ] at hevL hevR
    · exact (Clause.eval_eq_true_iff c ρ).mpr ⟨ltR, hmemR, hevR⟩
  · exact (Clause.eval_eq_true_iff c ρ).mpr ⟨ltL, hmemL, hevL⟩

/-- Embed any `DAGResProof S.toCNF` into a `SemanticProof (splitCNFToPred S)` of the exact same size. -/
def dagResToSemanticProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) : SemanticProof (splitCNFToPred S) where
  lines := π.steps.map (fun s => clauseSemLine s.clause)
  steps := π.steps.map fun
    | .axiomClause c => if decide (c ∈ S.clausesA) then .axA else .axB
    | .weaken idx _ => .unary idx
    | .resolve _ iL iR _ => .binary iL iR
  len_eq := by simp
  nonempty := by simp [List.length_pos_of_ne_nil π.nonempty]
  valid := by
    intro k hk
    have hk' : k < π.steps.length := by simpa using hk
    have hstep := dagStepsValid_step_at π.steps [] π.valid k hk'
    simp only [List.nil_append] at hstep
    simp only [List.getElem_map]
    cases hs : π.steps[k]'hk' with
    | axiomClause c =>
        rw [hs] at hstep
        have hc : c ∈ S.toCNF := of_decide_eq_true hstep
        by_cases hcA : c ∈ S.clausesA
        · simp only [decide_eq_true hcA, ↓reduceIte, SemStep.Valid, clauseSemLine, DAGResStep.clause]
          intro p q r hA
          dsimp only [splitCNFToPred] at hA
          rw [← S.evalA_eq q r p] at hA
          exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
        · have hcB : c ∈ S.clausesB := (List.mem_append.mp hc).resolve_left hcA
          simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, SemStep.Valid,
            clauseSemLine, DAGResStep.clause]
          intro p q r hB
          dsimp only [splitCNFToPred] at hB
          rw [← S.evalB_eq q r p] at hB
          exact (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
    | weaken idx c =>
        rw [hs] at hstep
        dsimp only [DAGResStep.isValid] at hstep
        generalize hprev_eq : List.map DAGResStep.clause (π.steps.take k) = prev at hstep
        rcases hget : prev[idx]? with _ | c₀
        · rw [hget] at hstep; cases hstep
        · rw [hget] at hstep
          have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
          have hidx_k : idx < k := by
            rw [← hprev_eq, List.length_map, List.length_take] at hidx_lt; omega
          have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_k hk')).clause = c₀ := by
            have h1 := (List.getElem?_eq_some_iff.mp hget).2
            simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
          have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
            of_decide_eq_true (List.all_eq_true.mp hstep lt hlt)
          refine ⟨hidx_k, fun hi p q r hprev => ?_⟩
          simp only [List.getElem_map, clauseSemLine] at hprev ⊢
          rw [hc₀_eq] at hprev
          obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff c₀ _).mp hprev
          exact (Clause.eval_eq_true_iff c _).mpr ⟨lt, hsub lt hlt, hlev⟩
    | resolve v iL iR c =>
        rw [hs] at hstep
        dsimp only [DAGResStep.isValid] at hstep
        generalize hprev_eq : List.map DAGResStep.clause (π.steps.take k) = prev at hstep
        rcases hL : prev[iL]? with _ | cL
        · rw [hL] at hstep; cases hstep
        · rcases hR : prev[iR]? with _ | cR
          · rw [hL, hR] at hstep; cases hstep
          · rw [hL, hR] at hstep
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              at hstep
            have hiL_lt : iL < k := by
              have h := (List.getElem?_eq_some_iff.mp hL).1
              rw [← hprev_eq, List.length_map, List.length_take] at h; omega
            have hiR_lt : iR < k := by
              have h := (List.getElem?_eq_some_iff.mp hR).1
              rw [← hprev_eq, List.length_map, List.length_take] at h; omega
            have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL_lt hk')).clause = cL := by
              have h1 := (List.getElem?_eq_some_iff.mp hL).2
              simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
            have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR_lt hk')).clause = cR := by
              have h1 := (List.getElem?_eq_some_iff.mp hR).2
              simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
            refine ⟨hiL_lt, hiR_lt, fun hi hj p q r hpL hpR => ?_⟩
            simp only [List.getElem_map, clauseSemLine] at hpL hpR ⊢
            rw [hcL_eq] at hpL; rw [hcR_eq] at hpR
            exact clause_resolve_sound hstep.1.2 hstep.2 hpL hpR
  sink_false := by
    intro p q r
    simp only [List.length_map, List.getElem_map, clauseSemLine]
    have hlast : (π.steps[π.steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty)
        Nat.one_pos)).clause = [] := by
      rw [← List.getLast_eq_getElem π.nonempty]
      exact π.last_nil
    rw [hlast]; rfl

/-- `dagResToSemanticProof` preserves proof size exactly. -/
theorem dagResToSemanticProof_size {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) :
    (dagResToSemanticProof S π).size = π.size := by
  simp [dagResToSemanticProof, SemanticProof.size, DAGResProof.size]

private theorem cpRun_prefix_exists {n : Nat} :
    ∀ (steps : List (CPStep n)) (prev : List (CPLineq n)),
      ∃ extra, cpRun prev steps = prev ++ extra
  | [], prev => ⟨[], (List.append_nil _).symm⟩
  | s :: ss, prev => by
      obtain ⟨e, he⟩ := cpRun_prefix_exists ss (prev ++ [s.ineq prev])
      exact ⟨s.ineq prev :: e, by simp only [cpRun, he, List.append_assoc, List.singleton_append]⟩

private theorem cpRun_step_spec {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (cpRun prev steps).getD (prev.length + k) (.zero n) =
          (steps[k]'hk).ineq ((cpRun prev steps).take (prev.length + k)) ∧
        (steps[k]'hk).isValid cnf ((cpRun prev steps).take (prev.length + k)) = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | s :: ss, prev, hv, 0, _ => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      obtain ⟨e, he⟩ := cpRun_prefix_exists ss (prev ++ [s.ineq prev])
      have htake : (cpRun prev (s :: ss)).take (prev.length + 0) = prev := by
        simp [cpRun, he]
      have hget : (cpRun prev (s :: ss)).getD (prev.length + 0) (.zero n) = s.ineq prev := by
        simp [cpRun, he, List.getD_eq_getElem?_getD]
      rw [htake]
      exact ⟨hget, hv.1⟩
  | s :: ss, prev, hv, k + 1, hk => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      have ih := cpRun_step_spec ss (prev ++ [s.ineq prev]) hv.2 k (Nat.lt_of_succ_lt_succ hk)
      have hlen : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by
        simp; omega
      rw [cpRun, ← hlen]
      exact ih

/-- Embed any Cutting Planes refutation `CPProof S.toCNF` into a `SemanticProof (splitCNFToPred S)`
of the exact same size. -/
def cpToSemanticProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : CPProof S.toCNF) : SemanticProof (splitCNFToPred S) where
  lines := (cpRun [] π.steps).map cpLineqSemLine
  steps := π.steps.map fun
    | .axiomNonneg _ => .axA
    | .axiomUpper _ => .axA
    | .axiomClause c => if decide (c ∈ S.clausesA) then .axA else .axB
    | .add i j => .binary i j
    | .scale _ i => .unary i
    | .div _ i => .unary i
  len_eq := by simp [cpRun_length]
  nonempty := by
    rw [List.length_map, cpRun_length, List.length_nil, Nat.zero_add]
    exact List.length_pos_of_ne_nil π.nonempty
  valid := by
    intro k hk
    let run := cpRun [] π.steps
    have hrun_len : run.length = π.steps.length := by
      dsimp only [run]; rw [cpRun_length, List.length_nil, Nat.zero_add]
    have hk' : k < π.steps.length := by rwa [List.length_map, hrun_len] at hk
    have hspec := cpRun_step_spec π.steps [] π.valid k hk'
    simp only [List.length_nil, Nat.zero_add] at hspec
    have hget_eq : run[k]'(hrun_len.symm ▸ hk') = run.getD k (.zero _) := by
      simp [List.getD_eq_getElem?_getD, hrun_len.symm ▸ hk']
    have htake_getD : ∀ i (hik : i < k),
        (run.take k).getD i (.zero _) =
          run[i]'(hrun_len.symm ▸ Nat.lt_trans hik hk') := by
      intro i hik
      have hlt_take : i < (run.take k).length := by
        rw [List.length_take]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_take, Option.getD_some,
        List.getElem_take]
    simp only [List.getElem_map]
    change (match π.steps[k]'hk' with
      | .axiomNonneg _ => SemStep.axA
      | .axiomUpper _ => SemStep.axA
      | .axiomClause c => if decide (c ∈ S.clausesA) then SemStep.axA else SemStep.axB
      | .add i j => SemStep.binary i j
      | .scale _ i => SemStep.unary i
      | .div _ i => SemStep.unary i).Valid (splitCNFToPred S)
        (run.map cpLineqSemLine) k (cpLineqSemLine (run[k]'(hrun_len.symm ▸ hk')))
    rw [hget_eq, hspec.1]
    cases hs : π.steps[k]'hk' with
    | axiomNonneg v =>
        simp only [SemStep.Valid, cpLineqSemLine, CPStep.ineq]
        intro p q r _
        rw [CPLineq.eval_eq_true_iff]
        have hnn : ∀ (l : List (Fin (nA + nB + nZ))),
            (0 : Int) ≤ intSum l
              (fun i => if splitAssign q r p i then if i == v then (1 : Int) else 0 else 0) := by
          intro l
          induction l with
          | nil => simp [intSum_nil]
          | cons x xs ih =>
              rw [intSum_cons]
              split_ifs <;> omega
        exact hnn (List.finRange (nA + nB + nZ))
    | axiomUpper v =>
        simp only [SemStep.Valid, cpLineqSemLine, CPStep.ineq]
        intro p q r _
        rw [CPLineq.eval_eq_true_iff]
        dsimp only [CPLineq.lhs]
        have hsum_ge : ∀ (l : List (Fin (nA + nB + nZ))), l.Nodup →
            (-1 : Int) ≤ intSum l
              (fun i => if splitAssign q r p i then if i == v then (-1 : Int) else 0 else 0) := by
          intro l hnd
          induction l with
          | nil => simp [intSum_nil]
          | cons x xs ih =>
              rw [intSum_cons]
              have hnd' := List.nodup_cons.mp hnd
              by_cases hxv : x = v
              · subst hxv
                have hxs0 : intSum xs
                    (fun i => if splitAssign q r p i then if i == x then (-1 : Int) else 0 else 0) =
                    0 := by
                  have h1 : intSum xs
                      (fun i => if splitAssign q r p i then if i == x then (-1 : Int) else 0 else 0) =
                      intSum xs (fun _ => (0 : Int)) := by
                    apply intSum_congr
                    intro w hw
                    have hne : (w == x) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hw))
                    simp [hne]
                  rw [h1, intSum_const, Int.mul_zero]
                rw [hxs0, Int.add_zero]
                split_ifs <;> omega
              · have hne : (x == v) = false := beq_false_of_ne hxv
                simp only [hne, Bool.false_eq_true, ↓reduceIte, ite_self, Int.zero_add]
                exact ih hnd'.2
        exact hsum_ge (List.finRange _) (List.nodup_finRange _)
    | axiomClause c =>
        rw [hs] at hspec
        have hc : c ∈ S.toCNF := of_decide_eq_true hspec.2
        by_cases hcA : c ∈ S.clausesA
        · simp only [decide_eq_true hcA, ↓reduceIte, SemStep.Valid, cpLineqSemLine, CPStep.ineq]
          intro p q r hA
          apply clauseToCPLineq_sound
          dsimp only [splitCNFToPred] at hA
          rw [← S.evalA_eq q r p] at hA
          exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
        · have hcB : c ∈ S.clausesB := (List.mem_append.mp hc).resolve_left hcA
          simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, SemStep.Valid,
            cpLineqSemLine, CPStep.ineq]
          intro p q r hB
          apply clauseToCPLineq_sound
          dsimp only [splitCNFToPred] at hB
          rw [← S.evalB_eq q r p] at hB
          exact (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
    | add i j =>
        rw [hs] at hspec
        have hval := hspec.2
        simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_take] at hval
        have hi_k : i < k := by omega
        have hj_k : j < k := by omega
        refine ⟨hi_k, hj_k, fun hi hj p q r hpI hpJ => ?_⟩
        simp only [List.getElem_map, cpLineqSemLine, CPStep.ineq] at hpI hpJ ⊢
        rw [htake_getD i hi_k, htake_getD j hj_k]
        exact CPLineq.add_sound hpI hpJ
    | scale m i =>
        rw [hs] at hspec
        have hval := hspec.2
        simp only [CPStep.isValid, decide_eq_true_eq, List.length_take] at hval
        have hi_k : i < k := by omega
        refine ⟨hi_k, fun hi p q r hpI => ?_⟩
        simp only [List.getElem_map, cpLineqSemLine, CPStep.ineq] at hpI ⊢
        rw [htake_getD i hi_k]
        exact CPLineq.scale_sound m hpI
    | div d i =>
        rw [hs] at hspec
        have hval := hspec.2
        simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_take,
          List.all_eq_true, beq_iff_eq] at hval
        have hi_k : i < k := by omega
        refine ⟨hi_k, fun hi p q r hpI => ?_⟩
        simp only [List.getElem_map, cpLineqSemLine, CPStep.ineq] at hpI ⊢
        rw [htake_getD i hi_k]
        have hdiv : ∀ v ∈ List.finRange (nA + nB + nZ),
            (run[i]'(hrun_len.symm ▸ Nat.lt_trans hi_k hk')).coeffs v % (d : Int) = 0 := by
          intro v hv
          have := hval.2 v hv
          rwa [htake_getD i hi_k] at this
        exact CPLineq.div_sound hval.1.2 hdiv hpI
  sink_false := by
    intro p q r
    let run := cpRun [] π.steps
    have hrun_len : run.length = π.steps.length := by
      dsimp only [run]; rw [cpRun_length, List.length_nil, Nat.zero_add]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    simp only [List.length_map, List.getElem_map, cpLineqSemLine]
    have hlast_eq : run[run.length - 1]'(Nat.sub_lt (hrun_len ▸ hpos)
        Nat.one_pos) = run.getD (π.steps.length - 1) (.zero _) := by
      have hlt : π.steps.length - 1 < run.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      congr 1; omega
    change (run[run.length - 1]'(Nat.sub_lt (hrun_len ▸ hpos) Nat.one_pos)).eval
      (splitAssign q r p) = false
    rw [hlast_eq]
    exact CPLineq.isContradiction_unsat π.last_contra (splitAssign q r p)

/-- `cpToSemanticProof` preserves proof size exactly. -/
theorem cpToSemanticProof_size {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : CPProof S.toCNF) :
    (cpToSemanticProof S π).size = π.size := by
  simp [cpToSemanticProof, SemanticProof.size, CPProof.size, cpRun_length]

/-- Convert a `TreeResTree` over `S.toCNF` into a `SemTree` over `(splitCNFToPred S)`. -/
def treeResToSemTree {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    TreeResTree (nA + nB + nZ) → SemTree nZ (Assignment nA) (Assignment nB)
  | .leaf c => if decide (c ∈ S.clausesA) then .axA (clauseSemLine c) else .axB (clauseSemLine c)
  | .resolve _ c l r => .binary (clauseSemLine c) (treeResToSemTree S l) (treeResToSemTree S r)

/-- `treeResToSemTree` preserves root line. -/
theorem treeResToSemTree_rootLine {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (t : TreeResTree (nA + nB + nZ)) :
    (treeResToSemTree S t).rootLine = clauseSemLine t.rootClause := by
  cases t with
  | leaf c => dsimp only [treeResToSemTree, TreeResTree.rootClause]; split_ifs <;> rfl
  | resolve _ _ _ _ => rfl

/-- `treeResToSemTree` preserves node count `size` exactly. -/
theorem treeResToSemTree_size {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ t : TreeResTree (nA + nB + nZ), (treeResToSemTree S t).size = t.size
  | .leaf c => by dsimp only [treeResToSemTree, TreeResTree.size]; split_ifs <;> rfl
  | .resolve _ _ l r => by
      simp only [treeResToSemTree, SemTree.size, TreeResTree.size,
        treeResToSemTree_size S l, treeResToSemTree_size S r]
      omega

/-- `treeResToSemTree` preserves validity. -/
theorem treeResToSemTree_valid {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ {t : TreeResTree (nA + nB + nZ)}, t.isValid S.toCNF = true →
      (treeResToSemTree S t).Valid (splitCNFToPred S)
  | .leaf c, hv => by
      have hc : c ∈ S.toCNF := of_decide_eq_true hv
      dsimp only [treeResToSemTree]
      by_cases hcA : c ∈ S.clausesA
      · simp only [decide_eq_true hcA, ↓reduceIte, SemTree.Valid, clauseSemLine]
        intro p q r hA
        dsimp only [splitCNFToPred] at hA
        rw [← S.evalA_eq q r p] at hA
        exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
      · have hcB : c ∈ S.clausesB := (List.mem_append.mp hc).resolve_left hcA
        simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, SemTree.Valid, clauseSemLine]
        intro p q r hB
        dsimp only [splitCNFToPred] at hB
        rw [← S.evalB_eq q r p] at hB
        exact (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
  | .resolve v c l r, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      refine ⟨treeResToSemTree_valid S hv.1.1.1.1.1, treeResToSemTree_valid S hv.1.1.1.1.2, ?_⟩
      intro p q s hL hR
      rw [treeResToSemTree_rootLine] at hL hR
      exact clause_resolve_sound hv.1.2 hv.2 hL hR

/-- Embed any `TreeResProof S.toCNF` into a `TreeSemanticProof (splitCNFToPred S)` of equal size. -/
def treeResToTreeSemanticProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (τ : TreeResProof S.toCNF) : TreeSemanticProof (splitCNFToPred S) where
  tree := treeResToSemTree S τ.tree
  valid := treeResToSemTree_valid S τ.valid
  root_false := fun p q r => by
    rw [treeResToSemTree_rootLine, τ.root_nil]; rfl

/-- Flatten a `SemTree` post-order into `(lines, steps)` starting after `off` existing lines. -/
def semTreeFlatten {n : Nat} {α β : Type} (off : Nat) :
    SemTree n α β → List (SemLine n α β) × List SemStep
  | .axA L => ([L], [.axA])
  | .axB L => ([L], [.axB])
  | .unary L s =>
      let (ls, ss) := semTreeFlatten off s
      (ls ++ [L], ss ++ [.unary (off + ls.length - 1)])
  | .binary L l r =>
      let (ll, sl) := semTreeFlatten off l
      let (lr, sr) := semTreeFlatten (off + ll.length) r
      (ll ++ lr ++ [L], sl ++ sr ++ [.binary (off + ll.length - 1) (off + ll.length + lr.length - 1)])

private theorem semTreeFlatten_lengths {n : Nat} {α β : Type} :
    ∀ (off : Nat) (t : SemTree n α β),
      (semTreeFlatten off t).1.length = t.size ∧
      (semTreeFlatten off t).2.length = t.size := by
  intro off t
  induction t generalizing off with
  | axA _ => exact ⟨rfl, rfl⟩
  | axB _ => exact ⟨rfl, rfl⟩
  | unary L s ih =>
      obtain ⟨h1, h2⟩ := ih off
      dsimp only [semTreeFlatten, SemTree.size]
      exact ⟨by simp [h1], by simp [h2]⟩
  | binary L l r ihl ihr =>
      obtain ⟨hl1, hl2⟩ := ihl off
      dsimp only [semTreeFlatten, SemTree.size]
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_singleton, List.length_singleton, hl1, hl2,
        (ihr (off + l.size)).1, (ihr (off + l.size)).2]
      exact ⟨rfl, rfl⟩

private theorem semTreeFlatten_last {n : Nat} {α β : Type} (off : Nat) (t : SemTree n α β) :
    (semTreeFlatten off t).1.getD (t.size - 1) (semLineFalse n α β) = t.rootLine := by
  cases t with
  | axA L => rfl
  | axB L => rfl
  | unary L s =>
      have h1 := (semTreeFlatten_lengths off s).1
      dsimp only [semTreeFlatten, SemTree.size, SemTree.rootLine]
      rw [Nat.add_sub_cancel, ← h1]
      simp [List.getD_eq_getElem?_getD]
  | binary L l r =>
      have hl1 := (semTreeFlatten_lengths off l).1
      have hr1 := (semTreeFlatten_lengths (off + (semTreeFlatten off l).1.length) r).1
      dsimp only [semTreeFlatten, SemTree.size, SemTree.rootLine]
      rw [Nat.add_sub_cancel, ← hl1, ← hr1]
      simp [List.getD_eq_getElem?_getD, List.length_append]

private theorem semTreeFlatten_valid {n : Nat} {α β : Type} {P : SplitPred n α β} :
    ∀ (t : SemTree n α β), t.Valid P →
      ∀ (pre post : List (SemLine n α β)) (k : Nat)
        (hk : k < (semTreeFlatten pre.length t).1.length),
        ((semTreeFlatten pre.length t).2[k]'(by
          have h := semTreeFlatten_lengths pre.length t
          omega)).Valid P (pre ++ (semTreeFlatten pre.length t).1 ++ post)
            (pre.length + k) ((semTreeFlatten pre.length t).1[k]'hk) := by
  intro t
  induction t with
  | axA L =>
      intro hv pre post k hk
      have hk0 : k = 0 := by simp [semTreeFlatten] at hk; omega
      subst hk0; exact hv
  | axB L =>
      intro hv pre post k hk
      have hk0 : k = 0 := by simp [semTreeFlatten] at hk; omega
      subst hk0; exact hv
  | unary L s ih =>
      rintro ⟨hs, himp⟩ pre post k hk
      dsimp only [semTreeFlatten] at hk ⊢
      obtain ⟨hs1, hs2⟩ := semTreeFlatten_lengths pre.length s
      have hsroot := semTreeFlatten_last pre.length s
      let fs := semTreeFlatten pre.length s
      have hfs1 : fs.1.length = s.size := hs1
      have hfs2 : fs.2.length = s.size := hs2
      let linesU := fs.1 ++ [L]
      let stepsU := fs.2 ++ [SemStep.unary (pre.length + fs.1.length - 1)]
      let fullU := pre ++ linesU ++ post
      have hkU : k < linesU.length := hk
      change (stepsU[k]'(by dsimp only [stepsU, linesU] at hkU ⊢; simp [hfs1, hfs2] at hkU ⊢; exact hkU)).Valid
        P fullU (pre.length + k) (linesU[k]'hkU)
      by_cases hlt : k < fs.1.length
      · have h1 := ih hs pre ([L] ++ post) k hlt
        have hlt2 : k < fs.2.length := by omega
        have hs_eq : stepsU[k]'(by dsimp only [stepsU]; rw [List.length_append]; omega) =
            fs.2[k]'hlt2 := List.getElem_append_left hlt2
        have hl_eq : linesU[k]'hkU = fs.1[k]'hlt := List.getElem_append_left hlt
        have hfull_eq : fullU = pre ++ fs.1 ++ ([L] ++ post) := by
          simp [fullU, linesU, List.append_assoc]
        rw [hs_eq, hl_eq, hfull_eq]
        exact h1
      · have hkeq : k = fs.1.length := by
          have hk' : k < fs.1.length + 1 := by simpa [linesU] using hkU
          omega
        subst hkeq
        have hspos : 1 ≤ s.size := s.one_le_size
        have hstep_eq : stepsU[fs.1.length]'(by dsimp only [stepsU]; simp [hfs1, hfs2]) =
            SemStep.unary (pre.length + fs.1.length - 1) := by
          dsimp only [stepsU]
          rw [List.getElem_append_right (by omega)]
          have hsub : fs.1.length - fs.2.length = 0 := by omega
          simp [hsub]
        have hline_eq : linesU[fs.1.length]'hkU = L := by
          dsimp only [linesU]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp
        rw [hstep_eq, hline_eq]
        refine ⟨by omega, fun hi p q r hprev => ?_⟩
        apply himp p q r
        have hidx_eq : fullU[pre.length + fs.1.length - 1]'hi = s.rootLine := by
          have h1 : pre.length + fs.1.length - 1 = pre.length + (s.size - 1) := by omega
          have hlt2 : pre.length + (s.size - 1) < (pre ++ linesU).length := by
            dsimp only [linesU]; rw [List.length_append, List.length_append, List.length_singleton, hfs1]; omega
          have hget : fullU[pre.length + fs.1.length - 1]'hi =
              fs.1[s.size - 1]'(by omega) := by
            dsimp only [fullU]
            simp only [h1, List.getElem_append_left hlt2]
            rw [List.getElem_append_right (by omega)]
            simp only [Nat.add_sub_cancel_left]
            exact List.getElem_append_left (by omega)
          rw [hget]
          simpa [fs, List.getD_eq_getElem?_getD, hfs1, show s.size - 1 < s.size by omega]
            using hsroot
        rwa [hidx_eq] at hprev
  | binary L l r ihl ihr =>
      rintro ⟨hl, hr, himp⟩ pre post k hk
      dsimp only [semTreeFlatten] at hk ⊢
      let fl := semTreeFlatten pre.length l
      let fr := semTreeFlatten (pre.length + fl.1.length) r
      obtain ⟨hl1, hl2⟩ := semTreeFlatten_lengths pre.length l
      obtain ⟨hr1, hr2⟩ := semTreeFlatten_lengths (pre.length + fl.1.length) r
      have hlroot := semTreeFlatten_last pre.length l
      have hrroot := semTreeFlatten_last (pre.length + fl.1.length) r
      have hfl1 : fl.1.length = l.size := hl1
      have hfl2 : fl.2.length = l.size := hl2
      have hfr1 : fr.1.length = r.size := hr1
      have hfr2 : fr.2.length = r.size := hr2
      have hlpos : 1 ≤ l.size := l.one_le_size
      have hrpos : 1 ≤ r.size := r.one_le_size
      let linesB := fl.1 ++ fr.1 ++ [L]
      let stepsB := fl.2 ++ fr.2 ++
        [SemStep.binary (pre.length + fl.1.length - 1)
          (pre.length + fl.1.length + fr.1.length - 1)]
      let fullB := pre ++ linesB ++ post
      have hkB : k < linesB.length := hk
      change (stepsB[k]'(by
          dsimp only [stepsB, linesB] at hkB ⊢; simp [hfl1, hfl2, hfr1, hfr2] at hkB ⊢; omega)).Valid
        P fullB (pre.length + k) (linesB[k]'hkB)
      by_cases hltL : k < fl.1.length
      · have h1 := ihl hl pre (fr.1 ++ [L] ++ post) k hltL
        have hltL2 : k < fl.2.length := by omega
        have hltL3 : k < (fl.1 ++ fr.1).length := by rw [List.length_append]; omega
        have hltL4 : k < (fl.2 ++ fr.2).length := by rw [List.length_append]; omega
        have hs_eq : stepsB[k]'(by dsimp only [stepsB]; rw [List.length_append]; omega) =
            fl.2[k]'hltL2 := by
          dsimp only [stepsB]
          rw [List.getElem_append_left hltL4, List.getElem_append_left hltL2]
        have hl_eq : linesB[k]'hkB = fl.1[k]'hltL := by
          dsimp only [linesB]
          rw [List.getElem_append_left hltL3, List.getElem_append_left hltL]
        have hfull_eq : fullB = pre ++ fl.1 ++ (fr.1 ++ [L] ++ post) := by
          simp [fullB, linesB, List.append_assoc]
        rw [hs_eq, hl_eq, hfull_eq]
        exact h1
      · by_cases hltR : k < fl.1.length + fr.1.length
        · let k' := k - fl.1.length
          have hk' : k' < fr.1.length := by omega
          have hk'2 : k' < fr.2.length := by omega
          have h1 := ihr hr (pre ++ fl.1) ([L] ++ post) k' (by rw [List.length_append]; exact hk')
          have hpre_len : (pre ++ fl.1).length = pre.length + fl.1.length := List.length_append
          have hk_eq : (pre ++ fl.1).length + k' = pre.length + k := by omega
          have hlt3 : k < (fl.1 ++ fr.1).length := by rw [List.length_append]; omega
          have hlt4 : k < (fl.2 ++ fr.2).length := by rw [List.length_append]; omega
          have hs_eq : stepsB[k]'(by dsimp only [stepsB]; rw [List.length_append]; omega) =
              fr.2[k']'hk'2 := by
            dsimp only [stepsB]
            rw [List.getElem_append_left hlt4, List.getElem_append_right (by omega)]
            congr 1; omega
          have hl_eq : linesB[k]'hkB = fr.1[k']'hk' := by
            dsimp only [linesB]
            rw [List.getElem_append_left hlt3, List.getElem_append_right (by omega)]
          have hfull_eq : fullB = (pre ++ fl.1) ++ fr.1 ++ ([L] ++ post) := by
            simp [fullB, linesB, List.append_assoc]
          rw [hs_eq, hl_eq, hfull_eq, ← hk_eq]
          simpa [fr, hpre_len] using h1
        · have hkeq : k = fl.1.length + fr.1.length := by
            have hk' : k < fl.1.length + fr.1.length + 1 := by
              dsimp only [linesB] at hkB
              rw [List.length_append, List.length_append, List.length_singleton] at hkB
              exact hkB
            omega
          subst hkeq
          have hstep_eq : stepsB[fl.1.length + fr.1.length]'(by
              dsimp only [stepsB]; simp [hfl1, hfl2, hfr1, hfr2]) =
              SemStep.binary (pre.length + fl.1.length - 1)
                (pre.length + fl.1.length + fr.1.length - 1) := by
            dsimp only [stepsB]
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            have hsub : fl.1.length + fr.1.length - (fl.2 ++ fr.2).length = 0 := by
              rw [List.length_append]; omega
            simp [hsub]
          have hline_eq : linesB[fl.1.length + fr.1.length]'hkB = L := by
            dsimp only [linesB]
            rw [List.getElem_append_right (Nat.le_of_eq List.length_append)]
            simp [List.length_append]
          rw [hstep_eq, hline_eq]
          refine ⟨by omega, by omega, fun hi hj p q s hpL hpR => ?_⟩
          apply himp p q s
          · have hL_eq : fullB[pre.length + fl.1.length - 1]'hi = l.rootLine := by
              have h1 : pre.length + fl.1.length - 1 = pre.length + (l.size - 1) := by omega
              have hlt1 : pre.length + (l.size - 1) < (pre ++ linesB).length := by
                dsimp only [linesB]
                rw [List.length_append, List.length_append, List.length_append,
                  List.length_singleton, hfl1, hfr1]; omega
              have hget : fullB[pre.length + fl.1.length - 1]'hi =
                  fl.1[l.size - 1]'(by omega) := by
                dsimp only [fullB]
                simp only [h1, List.getElem_append_left hlt1]
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.add_sub_cancel_left]
                dsimp only [linesB]
                rw [List.getElem_append_left (by simp [hfl1]; omega)]
                exact List.getElem_append_left (by omega)
              rw [hget]
              simpa [fl, List.getD_eq_getElem?_getD, hfl1, show l.size - 1 < l.size by omega]
                using hlroot
            rwa [hL_eq] at hpL
          · have hR_eq : fullB[pre.length + fl.1.length + fr.1.length - 1]'hj = r.rootLine := by
              have h1 : pre.length + fl.1.length + fr.1.length - 1 =
                  pre.length + (fl.1.length + (r.size - 1)) := by omega
              have hlt1 : pre.length + (fl.1.length + (r.size - 1)) < (pre ++ linesB).length := by
                dsimp only [linesB]
                rw [List.length_append, List.length_append, List.length_append,
                  List.length_singleton, hfl1, hfr1]; omega
              have hget : fullB[pre.length + fl.1.length + fr.1.length - 1]'hj =
                  fr.1[r.size - 1]'(by omega) := by
                dsimp only [fullB]
                simp only [h1, List.getElem_append_left hlt1]
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.add_sub_cancel_left]
                dsimp only [linesB]
                rw [List.getElem_append_left (by simp [hfr1]; omega)]
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.add_sub_cancel_left]
              rw [hget]
              simpa [fr, List.getD_eq_getElem?_getD, hfr1, show r.size - 1 < r.size by omega]
                using hrroot
            rwa [hR_eq] at hpR

/-- Flatten any `TreeSemanticProof P` into a DAG `SemanticProof P` of identical size. -/
def treeSemanticProofToDAG {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) : SemanticProof P where
  lines := (semTreeFlatten 0 τ.tree).1
  steps := (semTreeFlatten 0 τ.tree).2
  len_eq := by
    obtain ⟨h1, h2⟩ := semTreeFlatten_lengths 0 τ.tree
    omega
  nonempty := by
    obtain ⟨h1, _⟩ := semTreeFlatten_lengths 0 τ.tree
    have := τ.tree.one_le_size; omega
  valid := by
    intro k hk
    have h := semTreeFlatten_valid τ.tree τ.valid [] [] k hk
    simpa using h
  sink_false := by
    intro p q r
    obtain ⟨h1, _⟩ := semTreeFlatten_lengths 0 τ.tree
    have hroot := semTreeFlatten_last 0 τ.tree
    have hpos : 1 ≤ τ.tree.size := τ.tree.one_le_size
    have hidx : (semTreeFlatten 0 τ.tree).1[(semTreeFlatten 0 τ.tree).1.length - 1]'(by omega) =
        τ.tree.rootLine := by
      have hlt : τ.tree.size - 1 < (semTreeFlatten 0 τ.tree).1.length := by omega
      have h2 : (semTreeFlatten 0 τ.tree).1[τ.tree.size - 1]'hlt = τ.tree.rootLine := by
        simpa [List.getD_eq_getElem?_getD, hlt] using hroot
      simpa [h1] using h2
    rw [hidx]
    exact τ.root_false p q r

/-- `treeSemanticProofToDAG` preserves proof size exactly. -/
theorem treeSemanticProofToDAG_size {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) :
    (treeSemanticProofToDAG τ).size = τ.size :=
  (semTreeFlatten_lengths 0 τ.tree).1

/-! ## Section 2: Deterministic Communication Protocols & Line Cost (`HasCommCost`) -/

/-- Two-party deterministic binary communication protocol between Alice (holding `X`) and Bob
(holding `Y`), outputting a value in `Ω`. -/
inductive DetCommProto (X Y Ω : Type) where
  -- Leaf outputting `ω : Ω`.
  | out (ω : Ω)
  -- Alice sends `bit x` and branches to `onFalse` or `onTrue`.
  | alice (bit : X → Bool) (onFalse onTrue : DetCommProto X Y Ω)
  -- Bob sends `bit y` and branches to `onFalse` or `onTrue`.
  | bob (bit : Y → Bool) (onFalse onTrue : DetCommProto X Y Ω)

/-- Worst-case communication cost (depth in bits) of a `DetCommProto`. -/
def DetCommProto.depth {X Y Ω : Type} : DetCommProto X Y Ω → Nat
  | .out _ => 0
  | .alice _ l r => max l.depth r.depth + 1
  | .bob _ l r => max l.depth r.depth + 1

/-- Number of internal communication nodes of a `DetCommProto`. -/
def DetCommProto.cost {X Y Ω : Type} : DetCommProto X Y Ω → Nat
  | .out _ => 0
  | .alice _ l r => l.cost + r.cost + 1
  | .bob _ l r => l.cost + r.cost + 1

/-- Number of leaves of a `DetCommProto`. -/
def DetCommProto.leafCount {X Y Ω : Type} : DetCommProto X Y Ω → Nat
  | .out _ => 1
  | .alice _ l r => l.leafCount + r.leafCount
  | .bob _ l r => l.leafCount + r.leafCount

/-- Execute a `DetCommProto` on Alice's input `x` and Bob's input `y`. -/
def DetCommProto.run {X Y Ω : Type} : DetCommProto X Y Ω → X → Y → Ω
  | .out ω, _, _ => ω
  | .alice bit l r, x, y => if bit x then r.run x y else l.run x y
  | .bob bit l r, x, y => if bit y then r.run x y else l.run x y

/-- Map output labels of a `DetCommProto` without changing communication cost. -/
def DetCommProto.map {X Y Ω Ω' : Type} (f : Ω → Ω') : DetCommProto X Y Ω → DetCommProto X Y Ω'
  | .out ω => .out (f ω)
  | .alice bit l r => .alice bit (l.map f) (r.map f)
  | .bob bit l r => .bob bit (l.map f) (r.map f)

/-- Sequential composition of deterministic communication protocols. -/
def DetCommProto.bind {X Y Ω Ω' : Type} :
    DetCommProto X Y Ω → (Ω → DetCommProto X Y Ω') → DetCommProto X Y Ω'
  | .out ω, k => k ω
  | .alice bit l r, k => .alice bit (l.bind k) (r.bind k)
  | .bob bit l r, k => .bob bit (l.bind k) (r.bind k)

/-- Pull back a `DetCommProto` along input projections `(fx, fy)`. -/
def DetCommProto.comap {X X' Y Y' Ω : Type} (fx : X' → X) (fy : Y' → Y) :
    DetCommProto X Y Ω → DetCommProto X' Y' Ω
  | .out ω => .out ω
  | .alice bit l r => .alice (fun x' => bit (fx x')) (l.comap fx fy) (r.comap fx fy)
  | .bob bit l r => .bob (fun y' => bit (fy y')) (l.comap fx fy) (r.comap fx fy)

/-- `DetCommProto.run` distributes over `bind`. -/
@[simp] theorem DetCommProto.run_bind {X Y Ω Ω' : Type} (P : DetCommProto X Y Ω)
    (k : Ω → DetCommProto X Y Ω') (x : X) (y : Y) :
    (P.bind k).run x y = (k (P.run x y)).run x y := by
  induction P with
  | out ω => rfl
  | alice bit l r ihl ihr =>
      dsimp only [DetCommProto.bind, DetCommProto.run]
      cases bit x <;> simp [ihl, ihr]
  | bob bit l r ihl ihr =>
      dsimp only [DetCommProto.bind, DetCommProto.run]
      cases bit y <;> simp [ihl, ihr]

/-- Depth bound for `DetCommProto.bind`. -/
theorem DetCommProto.depth_bind_le {X Y Ω Ω' : Type} (P : DetCommProto X Y Ω)
    (k : Ω → DetCommProto X Y Ω') (d : Nat) (hk : ∀ ω, (k ω).depth ≤ d) :
    (P.bind k).depth ≤ P.depth + d := by
  induction P with
  | out ω => simpa [DetCommProto.bind, DetCommProto.depth] using hk ω
  | alice _ l r ihl ihr =>
      simp only [DetCommProto.bind, DetCommProto.depth]
      omega
  | bob _ l r ihl ihr =>
      simp only [DetCommProto.bind, DetCommProto.depth]
      omega

/-- `DetCommProto.comap` preserves depth. -/
@[simp] theorem DetCommProto.depth_comap {X X' Y Y' Ω : Type} (fx : X' → X) (fy : Y' → Y) :
    ∀ P : DetCommProto X Y Ω, (P.comap fx fy).depth = P.depth
  | .out _ => rfl
  | .alice _ l r => by simp [DetCommProto.comap, DetCommProto.depth, depth_comap fx fy l,
      depth_comap fx fy r]
  | .bob _ l r => by simp [DetCommProto.comap, DetCommProto.depth, depth_comap fx fy l,
      depth_comap fx fy r]

/-- `DetCommProto.comap` preserves `run`. -/
@[simp] theorem DetCommProto.run_comap {X X' Y Y' Ω : Type} (fx : X' → X) (fy : Y' → Y)
    (P : DetCommProto X Y Ω) (x' : X') (y' : Y') :
    (P.comap fx fy).run x' y' = P.run (fx x') (fy y') := by
  induction P with
  | out _ => rfl
  | alice bit l r ihl ihr =>
      dsimp only [DetCommProto.comap, DetCommProto.run]
      rw [ihl, ihr]
  | bob bit l r ihl ihr =>
      dsimp only [DetCommProto.comap, DetCommProto.run]
      rw [ihl, ihr]

/-- Every `DetCommProto` satisfies `leafCount = cost + 1`. -/
theorem DetCommProto.leafCount_eq_cost_add_one {X Y Ω : Type} :
    ∀ P : DetCommProto X Y Ω, P.leafCount = P.cost + 1
  | .out _ => rfl
  | .alice _ l r => by
      simp only [DetCommProto.leafCount, DetCommProto.cost, leafCount_eq_cost_add_one l,
        leafCount_eq_cost_add_one r]
      omega
  | .bob _ l r => by
      simp only [DetCommProto.leafCount, DetCommProto.cost, leafCount_eq_cost_add_one l,
        leafCount_eq_cost_add_one r]
      omega

/-- Every `DetCommProto` of depth `d` has `cost + 1 ≤ 2 ^ d` (and `leafCount ≤ 2 ^ d`). -/
theorem DetCommProto.cost_add_one_le {X Y Ω : Type} :
    ∀ P : DetCommProto X Y Ω, P.cost + 1 ≤ 2 ^ P.depth
  | .out _ => Nat.le_refl 1
  | .alice _ l r => by
      have hl := l.cost_add_one_le
      have hr := r.cost_add_one_le
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      simp only [DetCommProto.cost, DetCommProto.depth, Nat.pow_succ]
      omega
  | .bob _ l r => by
      have hl := l.cost_add_one_le
      have hr := r.cost_add_one_le
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      simp only [DetCommProto.cost, DetCommProto.depth, Nat.pow_succ]
      omega

/-- Every `DetCommProto` satisfies `leafCount ≤ 2 ^ depth`. -/
theorem DetCommProto.leafCount_le_two_pow {X Y Ω : Type} (P : DetCommProto X Y Ω) :
    P.leafCount ≤ 2 ^ P.depth := by
  rw [P.leafCount_eq_cost_add_one]
  exact P.cost_add_one_le

/-- Alice transmits a `k`-bit natural number `f x < 2 ^ k` bit by bit (`k` bits) and then
continues with `cont (f x)`. -/
def aliceSendBits {X Y Ω : Type} (f : X → Nat) :
    (k : Nat) → Nat → (Nat → DetCommProto X Y Ω) → DetCommProto X Y Ω
  | 0, acc, cont => cont acc
  | k + 1, acc, cont =>
      .alice (fun x => (f x).testBit k)
        (aliceSendBits f k (2 * acc) cont)
        (aliceSendBits f k (2 * acc + 1) cont)

/-- Depth bound for `aliceSendBits`. -/
theorem aliceSendBits_depth {X Y Ω : Type} (f : X → Nat) (k acc d : Nat)
    (cont : Nat → DetCommProto X Y Ω) (hcont : ∀ v, (cont v).depth ≤ d) :
    (aliceSendBits f k acc cont).depth ≤ k + d := by
  induction k generalizing acc with
  | zero => simpa [aliceSendBits] using hcont acc
  | succ k ih =>
      simp only [aliceSendBits, DetCommProto.depth]
      have h1 := ih (2 * acc)
      have h2 := ih (2 * acc + 1)
      omega

private theorem aliceSendBits_run_aux {X Y Ω : Type} (f : X → Nat) (cont : Nat → DetCommProto X Y Ω)
    (x : X) (y : Y) :
    ∀ (k acc : Nat),
      (aliceSendBits f k acc cont).run x y =
        (cont (acc * 2 ^ k + f x % 2 ^ k)).run x y
  | 0, acc => by simp [aliceSendBits, Nat.mod_one]
  | k + 1, acc => by
      dsimp only [aliceSendBits, DetCommProto.run]
      have hdiv : f x % 2 ^ (k + 1) = (f x / 2 ^ k % 2) * 2 ^ k + f x % 2 ^ k := by
        have hq := Nat.div_add_mod (f x) (2 ^ k)
        have h2 := Nat.div_add_mod (f x / 2 ^ k) 2
        have hmod1 : f x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hmod2 : f x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
        have heq : f x = 2 ^ (k + 1) * (f x / 2 ^ k / 2) +
            ((f x / 2 ^ k % 2) * 2 ^ k + f x % 2 ^ k) := by
          calc f x = 2 ^ k * (f x / 2 ^ k) + f x % 2 ^ k := hq.symm
            _ = 2 ^ k * (2 * (f x / 2 ^ k / 2) + f x / 2 ^ k % 2) + f x % 2 ^ k := by rw [h2]
            _ = 2 ^ (k + 1) * (f x / 2 ^ k / 2) + ((f x / 2 ^ k % 2) * 2 ^ k + f x % 2 ^ k) := by
                rw [Nat.pow_succ]; ring
        have hlt : (f x / 2 ^ k % 2) * 2 ^ k + f x % 2 ^ k < 2 ^ (k + 1) := by
          have hle : f x / 2 ^ k % 2 ≤ 1 := by omega
          have hmul : (f x / 2 ^ k % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hle
          rw [Nat.pow_succ]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hbit : (f x).testBit k = decide (f x / 2 ^ k % 2 = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hmod : f x / 2 ^ k % 2 = 0 ∨ f x / 2 ^ k % 2 = 1 := by omega
        rcases hmod with h | h <;> simp [Nat.and_one_is_mod, h]
      have hmod2 : f x / 2 ^ k % 2 = 0 ∨ f x / 2 ^ k % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp only [hbit, h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_run_aux f cont x y k (2 * acc), hdiv, h0]
        congr 2; rw [Nat.pow_succ]; ring
      · simp only [hbit, h1, decide_true, ↓reduceIte]
        rw [aliceSendBits_run_aux f cont x y k (2 * acc + 1), hdiv, h1]
        congr 2; rw [Nat.pow_succ]; ring

/-- Exact execution of `aliceSendBits` when `f x < 2 ^ k`. -/
theorem aliceSendBits_run {X Y Ω : Type} (f : X → Nat) (k : Nat)
    (cont : Nat → DetCommProto X Y Ω) (x : X) (y : Y) (hfx : f x < 2 ^ k) :
    (aliceSendBits f k 0 cont).run x y = (cont (f x)).run x y := by
  rw [aliceSendBits_run_aux, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hfx]

/-- **Krajíček's `c`-Bit Communication Cost of a Semantic Line (`HasCommCost L c`):**
Line `L(p, q, r)` is computed by a deterministic protocol of cost `≤ c` between Alice (holding `q`)
and Bob (holding `(p, r)`). -/
def HasCommCost {n : Nat} {α β : Type} (L : SemLine n α β) (c : Nat) : Prop :=
  ∃ proto : DetCommProto α (Assignment n × β) Bool,
    proto.depth ≤ c ∧ ∀ p q r, proto.run q (p, r) = L p q r

/-- **Shared-`p` Communication Cost (`HasSharedCommCost L c`):**
Line `L(p, q, r)` is computed in `≤ c` bits when both Alice `(p, q)` and Bob `(p, r)` hold `p`. -/
def HasSharedCommCost {n : Nat} {α β : Type} (L : SemLine n α β) (c : Nat) : Prop :=
  ∃ proto : DetCommProto (Assignment n × α) (Assignment n × β) Bool,
    proto.depth ≤ c ∧ ∀ p q r, proto.run (p, q) (p, r) = L p q r

/-- Any split-`p` `c`-bit line protocol immediately induces a shared-`p` `c`-bit line protocol. -/
theorem HasCommCost.toShared {n : Nat} {α β : Type} {L : SemLine n α β} {c : Nat}
    (h : HasCommCost L c) : HasSharedCommCost L c := by
  obtain ⟨proto, hd, hrun⟩ := h
  refine ⟨proto.comap Prod.snd id, by simpa using hd, fun p q r => ?_⟩
  simpa using hrun p q r

/-- Monotonicity of `HasCommCost` in the bit budget `c`. -/
theorem HasCommCost.mono {n : Nat} {α β : Type} {L : SemLine n α β} {c₁ c₂ : Nat}
    (h : HasCommCost L c₁) (hle : c₁ ≤ c₂) : HasCommCost L c₂ := by
  obtain ⟨proto, hd, hrun⟩ := h
  exact ⟨proto, Nat.le_trans hd hle, hrun⟩

/-! ### Concrete Line Communication Bounds: Resolution, Cutting Planes, & Split Polynomials -/

/-- Alice's portion of clause `c`: true iff some private `q`-literal of `c` is satisfied by `q`. -/
def clauseAlicePart {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) (q : Assignment nA) : Bool :=
  c.any fun l => isVarX nA nB nZ l.var && l.eval (splitAssign q (fun _ => false) (fun _ => false))

/-- Bob's portion of clause `c`: true iff some `(p, r)`-literal of `c` is satisfied by `(p, r)`. -/
def clauseBobPart {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (pr : Assignment nZ × Assignment nB) : Bool :=
  c.any fun l => !isVarX nA nB nZ l.var && l.eval (splitAssign (fun _ => false) pr.2 pr.1)

/-- Exact splitting of clause evaluation into Alice's `q`-part and Bob's `(p, r)`-part. -/
theorem clauseSemLine_eq_or {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (p : Assignment nZ) (q : Assignment nA) (r : Assignment nB) :
    clauseSemLine c p q r = (clauseAlicePart c q || clauseBobPart c (p, r)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hL : clauseSemLine (l :: ls) p q r = (l.eval (splitAssign q r p) || clauseSemLine ls p q r) := by
        simp only [clauseSemLine, Clause.eval_cons]
      have hA_eq : clauseAlicePart (l :: ls) q =
          ((isVarX nA nB nZ l.var && l.eval (splitAssign q (fun _ => false) (fun _ => false))) ||
            clauseAlicePart ls q) := by
        simp only [clauseAlicePart, List.any_cons]
      have hB_eq : clauseBobPart (l :: ls) (p, r) =
          ((!isVarX nA nB nZ l.var && l.eval (splitAssign (fun _ => false) r p)) ||
            clauseBobPart ls (p, r)) := by
        simp only [clauseBobPart, List.any_cons]
      rw [hL, hA_eq, hB_eq, ih]
      by_cases hA : l.var.val < nA
      · have hX : isVarX nA nB nZ l.var = true := decide_eq_true hA
        have hev : l.eval (splitAssign q r p) =
            l.eval (splitAssign q (fun _ => false) (fun _ => false)) := by
          simp only [Lit.eval, splitAssign, hA, ↓reduceDIte]
        rw [hX, hev]
        cases l.eval (splitAssign q (fun _ => false) (fun _ => false)) <;>
          cases clauseAlicePart ls q <;> cases clauseBobPart ls (p, r) <;> rfl
      · have hX : isVarX nA nB nZ l.var = false := decide_eq_false hA
        have hev : l.eval (splitAssign q r p) = l.eval (splitAssign (fun _ => false) r p) := by
          simp only [Lit.eval, splitAssign, hA, ↓reduceDIte]
        rw [hX, hev]
        cases l.eval (splitAssign (fun _ => false) r p) <;>
          cases clauseAlicePart ls q <;> cases clauseBobPart ls (p, r) <;> rfl

/-- **Resolution Clause Communication Cost (`c ≤ 2` bits):**
Every Resolution clause `c` is evaluated by a `2`-bit deterministic protocol (Alice sends
`clauseAlicePart c q`, Bob sends `clauseBobPart c (p, r)`). -/
theorem clauseSemLine_hasCommCost {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    HasCommCost (clauseSemLine c) 2 := by
  refine ⟨.alice (clauseAlicePart c)
      (.bob (clauseBobPart c) (.out false) (.out true))
      (.out true), Nat.le_refl 2, fun p q r => ?_⟩
  rw [clauseSemLine_eq_or]
  dsimp only [DetCommProto.run]
  cases clauseAlicePart c q <;> cases clauseBobPart c (p, r) <;> rfl

/-- Alice's partial sum `∑_{j : Fin nA} b_j q_j` of a Cutting Planes inequality `l`. -/
def cpAliceSum {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (q : Assignment nA) : Int :=
  intSum (List.finRange nA) (fun j => if q j then l.coeffs (splitVarX nA nB nZ j) else 0)

/-- Bob's partial sum `∑ a_i p_i + ∑ c_k r_k` of a Cutting Planes inequality `l`. -/
def cpBobSum {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (pr : Assignment nZ × Assignment nB) : Int :=
  intSum (List.finRange nB) (fun k => if pr.2 k then l.coeffs (splitVarY nA nB nZ k) else 0) +
  intSum (List.finRange nZ) (fun i => if pr.1 i then l.coeffs (splitVarZ nA nB nZ i) else 0)

private theorem finRange_split_sum {nA nB nZ : Nat} (f : Fin (nA + nB + nZ) → Int) :
    intSum (List.finRange (nA + nB + nZ)) f =
      intSum (List.finRange nA) (fun j => f (splitVarX nA nB nZ j)) +
      (intSum (List.finRange nB) (fun k => f (splitVarY nA nB nZ k)) +
       intSum (List.finRange nZ) (fun i => f (splitVarZ nA nB nZ i))) := by
  have hsplit2 : ∀ (m k : Nat) (g : Fin (m + k) → Int),
      intSum (List.finRange (m + k)) g =
        intSum (List.finRange m) (fun i => g ⟨i.val, by omega⟩) +
        intSum (List.finRange k) (fun j => g ⟨m + j.val, by omega⟩) := by
    intro m k g
    have hlist : List.finRange (m + k) =
        (List.finRange m).map (fun i => (⟨i.val, by omega⟩ : Fin (m + k))) ++
        (List.finRange k).map (fun j => (⟨m + j.val, by omega⟩ : Fin (m + k))) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        by_cases hlt : idx < m
        · simp [List.getElem_append_left, hlt]
        · have hle : ((List.finRange m).map (fun i => (⟨i.val, by omega⟩ : Fin (m + k)))).length ≤
              idx := by simp; omega
          rw [List.getElem_append_right hle]
          ext; simp; omega
    rw [hlist, intSum_append]
    congr 1
    · exact PNP.ThresholdAndNaturalProofsFrontier.intSum_map _ _ _
    · exact PNP.ThresholdAndNaturalProofsFrontier.intSum_map _ _ _
  have h1 := hsplit2 (nA + nB) nZ f
  have h2 := hsplit2 nA nB (fun i => f ⟨i.val, by omega⟩)
  rw [h1, h2, Int.add_assoc]
  rfl

/-- Exact additive splitting of `CPLineq.lhs` into `cpAliceSum` and `cpBobSum`. -/
theorem cpLineq_lhs_eq_split {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (p : Assignment nZ) (q : Assignment nA) (r : Assignment nB) :
    l.lhs (splitAssign q r p) = cpAliceSum l q + cpBobSum l (p, r) := by
  dsimp only [CPLineq.lhs, cpAliceSum, cpBobSum]
  rw [finRange_split_sum]
  congr 1
  · exact intSum_congr fun j _ => by rw [splitAssign_varX]
  · congr 1
    · exact intSum_congr fun k _ => by rw [splitAssign_varY]
    · exact intSum_congr fun i _ => by rw [splitAssign_varZ]

/-- General `1`-round threshold communication protocol for any line `L(p, q, r) ↔ f(q) + g(p, r) ≥ d`
with Alice integer partial sum bounded in `[-R, R]`. Cost is `Nat.clog 2 (2 * R + 1) + 1` bits. -/
theorem additive_threshold_hasCommCost {n : Nat} {α β : Type}
    (f : α → Int) (g : Assignment n × β → Int) (d : Int) (R : Nat)
    (hf : ∀ q, -(R : Int) ≤ f q ∧ f q ≤ (R : Int)) :
    HasCommCost (fun p q r => decide (d ≤ f q + g (p, r))) (Nat.clog 2 (2 * R + 1) + 1) := by
  let k := Nat.clog 2 (2 * R + 1)
  let enc : α → Nat := fun q => (f q + (R : Int)).toNat
  let proto : DetCommProto α (Assignment n × β) Bool :=
    aliceSendBits enc k 0 fun m =>
      .bob (fun pr => decide (d ≤ ((m : Int) - (R : Int)) + g pr)) (.out false) (.out true)
  refine ⟨proto, ?_, fun p q r => ?_⟩
  · exact aliceSendBits_depth enc k 0 1 _ (fun _ => Nat.le_refl 1)
  · have hlt : enc q < 2 ^ k := by
      have h1 : enc q < 2 * R + 1 := by
        have ⟨hlo, hhi⟩ := hf q
        dsimp only [enc]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_pow_clog (by decide) (2 * R + 1))
    dsimp only [proto]
    rw [aliceSendBits_run enc k _ q (p, r) hlt]
    have hdec : ((enc q : Int) - (R : Int)) = f q := by
      have ⟨hlo, _⟩ := hf q
      dsimp only [enc]; omega
    dsimp only [DetCommProto.run]
    rw [hdec]
    by_cases hd : decide (d ≤ f q + g (p, r)) = true
    · simp [hd]
    · have hf' : decide (d ≤ f q + g (p, r)) = false := Bool.eq_false_iff.mpr hd
      simp [hf']

/-- **Small-Weight Cutting Planes Communication Cost (Total Alice Weight `W`):**
If `∑_{j < nA} |b_j| ≤ W` (or `|cpAliceSum l q| ≤ W`), then `cpLineqSemLine l` has communication
cost at most `Nat.clog 2 (2 * W + 1) + 1` bits. -/
theorem cpLineq_hasCommCost_totalWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (W : Nat)
    (hW : ∀ q : Assignment nA, -(W : Int) ≤ cpAliceSum l q ∧ cpAliceSum l q ≤ (W : Int)) :
    HasCommCost (cpLineqSemLine l) (Nat.clog 2 (2 * W + 1) + 1) := by
  obtain ⟨proto, hd, hrun⟩ := additive_threshold_hasCommCost (cpAliceSum l) (cpBobSum l) l.rhs W hW
  refine ⟨proto, hd, fun p q r => ?_⟩
  rw [hrun p q r]
  dsimp only [cpLineqSemLine, CPLineq.eval]
  rw [cpLineq_lhs_eq_split]

/-- Bound on `cpAliceSum` from a per-variable coefficient bound `|b_j| ≤ W`. -/
theorem cpAliceSum_bound_of_maxWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (W : Nat)
    (hW : ∀ j : Fin nA,
      -(W : Int) ≤ l.coeffs (splitVarX nA nB nZ j) ∧
      l.coeffs (splitVarX nA nB nZ j) ≤ (W : Int))
    (q : Assignment nA) :
    -((W * nA : Nat) : Int) ≤ cpAliceSum l q ∧ cpAliceSum l q ≤ ((W * nA : Nat) : Int) := by
  dsimp only [cpAliceSum]
  have haux : ∀ (xs : List (Fin nA)),
      -((W * xs.length : Nat) : Int) ≤
        intSum xs (fun j => if q j then l.coeffs (splitVarX nA nB nZ j) else 0) ∧
      intSum xs (fun j => if q j then l.coeffs (splitVarX nA nB nZ j) else 0) ≤
        ((W * xs.length : Nat) : Int) := by
    intro xs
    induction xs with
    | nil => simp [intSum_nil]
    | cons j js ih =>
        rw [intSum_cons, List.length_cons, Nat.mul_succ]
        have ⟨hlo, hhi⟩ := hW j
        cases q j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  simpa [List.length_finRange] using haux (List.finRange nA)

/-- **Small-Weight Cutting Planes Communication Cost (Per-Variable Weight `W`):**
If every Alice coefficient `b_j` satisfies `|b_j| ≤ W`, then `cpLineqSemLine l` has communication
cost at most `Nat.clog 2 (2 * (W * nA) + 1) + 1` bits. -/
theorem cpLineq_hasCommCost_maxWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (W : Nat)
    (hW : ∀ j : Fin nA,
      -(W : Int) ≤ l.coeffs (splitVarX nA nB nZ j) ∧
      l.coeffs (splitVarX nA nB nZ j) ≤ (W : Int)) :
    HasCommCost (cpLineqSemLine l) (Nat.clog 2 (2 * (W * nA) + 1) + 1) :=
  cpLineq_hasCommCost_totalWeight l (W * nA) (cpAliceSum_bound_of_maxWeight l W hW)

/-- A degree-`d` split-monomial polynomial/threshold inequality
`∑ b_m ∏_{j ∈ m} q_j + ∑ c_m ∏_{v ∈ m} (p, r)_v ≥ rhs` over Boolean variables. -/
structure SplitPolyIneq (nA nB nZ d : Nat) where
  -- Alice's pure-`q` weighted monomials `(coeff, vars)`, each of degree `≤ d`.
  aliceTerms : List (Int × List (Fin nA))
  -- Bob's `(p, r)` weighted monomials `(coeff, vars)`, each of degree `≤ d`.
  bobTerms : List (Int × List (Sum (Fin nZ) (Fin nB)))
  -- Degree bound on Alice's monomials.
  aliceDeg : ∀ t ∈ aliceTerms, t.2.length ≤ d
  -- Degree bound on Bob's monomials.
  bobDeg : ∀ t ∈ bobTerms, t.2.length ≤ d
  -- Integer threshold `rhs`.
  rhs : Int

/-- Evaluate Alice's polynomial part `∑ b_m ∏_{j ∈ m} q_j`. -/
def SplitPolyIneq.evalAlice {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d)
    (q : Assignment nA) : Int :=
  intSum P.aliceTerms fun t => if t.2.all q then t.1 else 0

/-- Evaluate Bob's `(p, r)` polynomial part `∑ c_m ∏_{v ∈ m} (p, r)_v`. -/
def SplitPolyIneq.evalBob {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d)
    (pr : Assignment nZ × Assignment nB) : Int :=
  intSum P.bobTerms fun t =>
    if t.2.all (fun v => match v with | .inl i => pr.1 i | .inr k => pr.2 k) then t.1 else 0

/-- Semantic line represented by a `SplitPolyIneq`. -/
def SplitPolyIneq.toSemLine {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d) :
    SemLine nZ (Assignment nA) (Assignment nB) :=
  fun p q r => decide (P.rhs ≤ P.evalAlice q + P.evalBob (p, r))

/-- Total L1 weight `∑ |b_m|` of Alice's monomials in a `SplitPolyIneq`. -/
def SplitPolyIneq.aliceWeight {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d) : Nat :=
  P.aliceTerms.foldl (fun acc t => acc + t.1.natAbs) 0

private theorem foldl_natAbs_shift {nA : Nat} (ts : List (Int × List (Fin nA))) (acc : Nat) :
    ts.foldl (fun a t => a + t.1.natAbs) acc = acc + ts.foldl (fun a t => a + t.1.natAbs) 0 := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + t.1.natAbs), ih t.1.natAbs, Nat.add_assoc]

/-- `evalAlice` is bounded in `[-aliceWeight, aliceWeight]`. -/
theorem SplitPolyIneq.evalAlice_bound {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d)
    (q : Assignment nA) :
    -(P.aliceWeight : Int) ≤ P.evalAlice q ∧ P.evalAlice q ≤ (P.aliceWeight : Int) := by
  suffices ∀ ts : List (Int × List (Fin nA)),
      -((ts.foldl (fun acc t => acc + t.1.natAbs) 0 : Nat) : Int) ≤
        intSum ts (fun t => if t.2.all q then t.1 else 0) ∧
      intSum ts (fun t => if t.2.all q then t.1 else 0) ≤
        ((ts.foldl (fun acc t => acc + t.1.natAbs) 0 : Nat) : Int) from
    this P.aliceTerms
  intro ts
  induction ts with
  | nil => simp [intSum_nil]
  | cons t ts ih =>
      rw [intSum_cons, List.foldl_cons, Nat.zero_add, foldl_natAbs_shift]
      have habs : -(t.1.natAbs : Int) ≤ t.1 ∧ t.1 ≤ (t.1.natAbs : Int) := by omega
      cases t.2.all q <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- **Degree-`d` Split-Monomial Threshold Communication Cost (`c = O(log W)`):**
Every degree-`d` split-monomial polynomial/threshold inequality with Alice L1 weight `≤ W` has
communication cost at most `Nat.clog 2 (2 * W + 1) + 1` bits. -/
theorem splitPolyIneq_hasCommCost {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d) (W : Nat)
    (hW : P.aliceWeight ≤ W) :
    HasCommCost P.toSemLine (Nat.clog 2 (2 * W + 1) + 1) := by
  apply additive_threshold_hasCommCost P.evalAlice P.evalBob P.rhs W
  intro q
  have ⟨hlo, hhi⟩ := P.evalAlice_bound q
  omega

/-! ## Section 3: Spira/Brent Tree-Centroid Balancing & Krajíček Theorem 5.1 (`O(c · log S)`) -/

/-- One-hole context in a `SemTree n α β`, supporting `O(1)` subtree excision and replacement. -/
inductive SemTreeCtx (n : Nat) (α β : Type) where
  -- Empty context `□`.
  | hole
  -- Unary step above a context.
  | unary (L : SemLine n α β) (parent : SemTreeCtx n α β)
  -- Binary step with the hole in the left child.
  | binLeft (L : SemLine n α β) (parent : SemTreeCtx n α β) (right : SemTree n α β)
  -- Binary step with the hole in the right child.
  | binRight (L : SemLine n α β) (parent : SemTreeCtx n α β) (left : SemTree n α β)

/-- Plug a subtree `sub` into a one-hole context `ctx`. -/
def SemTreeCtx.plug {n : Nat} {α β : Type} :
    SemTreeCtx n α β → SemTree n α β → SemTree n α β
  | .hole, sub => sub
  | .unary L p, sub => p.plug (.unary L sub)
  | .binLeft L p r, sub => p.plug (.binary L sub r)
  | .binRight L p l, sub => p.plug (.binary L l sub)

/-- Number of nodes strictly outside the hole of `ctx`. -/
def SemTreeCtx.outerSize {n : Nat} {α β : Type} : SemTreeCtx n α β → Nat
  | .hole => 0
  | .unary _ p => p.outerSize + 1
  | .binLeft _ p r => p.outerSize + r.size + 1
  | .binRight _ p l => p.outerSize + l.size + 1

/-- Plugging `sub` into `ctx` yields size `ctx.outerSize + sub.size`. -/
theorem SemTreeCtx.plug_size {n : Nat} {α β : Type} (ctx : SemTreeCtx n α β) :
    ∀ sub : SemTree n α β, (ctx.plug sub).size = ctx.outerSize + sub.size := by
  induction ctx with
  | hole => intro sub; simp [SemTreeCtx.plug, SemTreeCtx.outerSize]
  | unary L p ih =>
      intro sub
      simp only [SemTreeCtx.plug, SemTreeCtx.outerSize, ih, SemTree.size]
      omega
  | binLeft L p r ih =>
      intro sub
      simp only [SemTreeCtx.plug, SemTreeCtx.outerSize, ih, SemTree.size]
      omega
  | binRight L p l ih =>
      intro sub
      simp only [SemTreeCtx.plug, SemTreeCtx.outerSize, ih, SemTree.size]
      omega

/-- Replacing a subtree `sub` by another tree `sub'` with the same root line preserves
`SemTree.Valid` whenever `sub'.Valid P`. -/
theorem SemTreeCtx.plug_valid {n : Nat} {α β : Type} {P : SplitPred n α β}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub sub' : SemTree n α β},
      (ctx.plug sub).Valid P → sub'.Valid P → sub'.rootLine = sub.rootLine →
      (ctx.plug sub').Valid P := by
  induction ctx with
  | hole => intro _ _ _ hv' _; exact hv'
  | unary L p ih =>
      intro sub sub' hv hv' hroot
      have hun : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β), (c.plug t).Valid P → t.Valid P := by
        intro c
        induction c with
        | hole => intro _ h; exact h
        | unary _ q ihq => intro t h; exact (ihq _ h).1
        | binLeft _ q _ ihq => intro t h; exact (ihq _ h).1
        | binRight _ q _ ihq => intro t h; exact (ihq _ h).2.1
      have horig := hun p (.unary L sub) hv
      exact ih hv ⟨hv', by rw [hroot]; exact horig.2⟩ rfl
  | binLeft L p r ih =>
      intro sub sub' hv hv' hroot
      have hun : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β), (c.plug t).Valid P → t.Valid P := by
        intro c
        induction c with
        | hole => intro _ h; exact h
        | unary _ q ihq => intro t h; exact (ihq _ h).1
        | binLeft _ q _ ihq => intro t h; exact (ihq _ h).1
        | binRight _ q _ ihq => intro t h; exact (ihq _ h).2.1
      have horig := hun p (.binary L sub r) hv
      exact ih hv ⟨hv', horig.2.1, by rw [hroot]; exact horig.2.2⟩ rfl
  | binRight L p l ih =>
      intro sub sub' hv hv' hroot
      have hun : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β), (c.plug t).Valid P → t.Valid P := by
        intro c
        induction c with
        | hole => intro _ h; exact h
        | unary _ q ihq => intro t h; exact (ihq _ h).1
        | binLeft _ q _ ihq => intro t h; exact (ihq _ h).1
        | binRight _ q _ ihq => intro t h; exact (ihq _ h).2.1
      have horig := hun p (.binary L l sub) hv
      exact ih hv ⟨horig.1, hv', by rw [hroot]; exact horig.2.2⟩ rfl

/-- Extracting the validity of the plugged subtree from a valid full tree. -/
theorem SemTreeCtx.valid_of_plug {n : Nat} {α β : Type} {P : SplitPred n α β}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug sub).Valid P → sub.Valid P := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ p ih => intro sub h; exact (ih h).1
  | binLeft _ p _ ih => intro sub h; exact (ih h).1
  | binRight _ p _ ih => intro sub h; exact (ih h).2.1

/-- Plugging preserves `AllLines Q` when replacing a subtree by an `axB` leaf with the same root. -/
theorem SemTreeCtx.plug_allLines {n : Nat} {α β : Type} {Q : SemLine n α β → Prop}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub sub' : SemTree n α β},
      (ctx.plug sub).AllLines Q → sub'.AllLines Q → (ctx.plug sub').AllLines Q := by
  induction ctx with
  | hole => intro _ _ _ h'; exact h'
  | unary L p ih =>
      intro sub sub' h h'
      have hall : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β),
          (c.plug t).AllLines Q → t.AllLines Q := by
        intro c
        induction c with
        | hole => intro _ h0; exact h0
        | unary _ q ihq => intro t h0; exact (ihq _ h0).2
        | binLeft _ q _ ihq => intro t h0; exact (ihq _ h0).2.1
        | binRight _ q _ ihq => intro t h0; exact (ihq _ h0).2.2
      exact ih h ⟨(hall p (.unary L sub) h).1, h'⟩
  | binLeft L p r ih =>
      intro sub sub' h h'
      have hall : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β),
          (c.plug t).AllLines Q → t.AllLines Q := by
        intro c
        induction c with
        | hole => intro _ h0; exact h0
        | unary _ q ihq => intro t h0; exact (ihq _ h0).2
        | binLeft _ q _ ihq => intro t h0; exact (ihq _ h0).2.1
        | binRight _ q _ ihq => intro t h0; exact (ihq _ h0).2.2
      have ho := hall p (.binary L sub r) h
      exact ih h ⟨ho.1, h', ho.2.2⟩
  | binRight L p l ih =>
      intro sub sub' h h'
      have hall : ∀ (c : SemTreeCtx n α β) (t : SemTree n α β),
          (c.plug t).AllLines Q → t.AllLines Q := by
        intro c
        induction c with
        | hole => intro _ h0; exact h0
        | unary _ q ihq => intro t h0; exact (ihq _ h0).2
        | binLeft _ q _ ihq => intro t h0; exact (ihq _ h0).2.1
        | binRight _ q _ ihq => intro t h0; exact (ihq _ h0).2.2
      have ho := hall p (.binary L l sub) h
      exact ih h ⟨ho.1, ho.2.1, h'⟩

/-- Extracting `AllLines Q` for a plugged subtree. -/
theorem SemTreeCtx.allLines_of_plug {n : Nat} {α β : Type} {Q : SemLine n α β → Prop}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug sub).AllLines Q → sub.AllLines Q := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ p ih => intro sub h; exact (ih h).2
  | binLeft _ p _ ih => intro sub h; exact (ih h).2.1
  | binRight _ p _ ih => intro sub h; exact (ih h).2.2

/-- Plugging preserves `AllAxA Q` when replacing a subtree by an `axB` leaf. -/
theorem SemTreeCtx.plug_allAxA_axB {n : Nat} {α β : Type} {Q : SemLine n α β → Prop}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β} (L' : SemLine n α β),
      (ctx.plug sub).AllAxA Q → (ctx.plug (.axB L')).AllAxA Q := by
  have hsub : ∀ (d : SemTreeCtx n α β) (u : SemTree n α β),
      (d.plug u).AllAxA Q → u.AllAxA Q := by
    intro d
    induction d with
    | hole => intro _ hu; exact hu
    | unary L e ihe => intro u hu; exact ihe (.unary L u) hu
    | binLeft L e r0 ihe => intro u hu; exact (ihe (.binary L u r0) hu).1
    | binRight L e l0 ihe => intro u hu; exact (ihe (.binary L l0 u) hu).2
  have hgen : ∀ (c : SemTreeCtx n α β) (t t' : SemTree n α β),
      (c.plug t).AllAxA Q → t'.AllAxA Q → (c.plug t').AllAxA Q := by
    intro c
    induction c with
    | hole => intro _ _ _ ht'; exact ht'
    | unary L q ihq => intro t t' h0 ht'; exact ihq (.unary L t) (.unary L t') h0 ht'
    | binLeft L q r0 ihq =>
        intro t t' h0 ht'
        exact ihq (.binary L t r0) (.binary L t' r0) h0 ⟨ht', (hsub q (.binary L t r0) h0).2⟩
    | binRight L q l0 ihq =>
        intro t t' h0 ht'
        exact ihq (.binary L l0 t) (.binary L l0 t') h0 ⟨(hsub q (.binary L l0 t) h0).1, ht'⟩
  intro sub L' h
  exact hgen ctx sub (.axB L') h trivial

/-- Extracting `AllAxA Q` for a plugged subtree. -/
theorem SemTreeCtx.allAxA_of_plug {n : Nat} {α β : Type} {Q : SemLine n α β → Prop}
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug sub).AllAxA Q → sub.AllAxA Q := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary L p ih => intro sub h; exact ih (sub := .unary L sub) h
  | binLeft L p r0 ih => intro sub h; exact (ih (sub := .binary L sub r0) h).1
  | binRight L p l0 ih => intro sub h; exact (ih (sub := .binary L l0 sub) h).2

/-- If `ctx` is non-empty (not `.hole`), plugging any subtree preserves the root line. -/
theorem SemTreeCtx.plug_rootLine_of_ne_hole {n : Nat} {α β : Type} :
    ∀ (ctx : SemTreeCtx n α β), ctx ≠ .hole →
      ∀ (sub₁ sub₂ : SemTree n α β), (ctx.plug sub₁).rootLine = (ctx.plug sub₂).rootLine
  | .hole, h, _, _ => absurd rfl h
  | .unary L .hole, _, _, _ => rfl
  | .unary L (.unary L' p), _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.unary L' p) (by intro h; cases h) (.unary L sub₁) (.unary L sub₂)
  | .unary L (.binLeft L' p r), _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binLeft L' p r) (by intro h; cases h)
        (.unary L sub₁) (.unary L sub₂)
  | .unary L (.binRight L' p l), _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binRight L' p l) (by intro h; cases h)
        (.unary L sub₁) (.unary L sub₂)
  | .binLeft L .hole r, _, _, _ => rfl
  | .binLeft L (.unary L' p) r, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.unary L' p) (by intro h; cases h)
        (.binary L sub₁ r) (.binary L sub₂ r)
  | .binLeft L (.binLeft L' p r') r, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binLeft L' p r') (by intro h; cases h)
        (.binary L sub₁ r) (.binary L sub₂ r)
  | .binLeft L (.binRight L' p l') r, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binRight L' p l') (by intro h; cases h)
        (.binary L sub₁ r) (.binary L sub₂ r)
  | .binRight L .hole l, _, _, _ => rfl
  | .binRight L (.unary L' p) l, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.unary L' p) (by intro h; cases h)
        (.binary L l sub₁) (.binary L l sub₂)
  | .binRight L (.binLeft L' p r') l, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binLeft L' p r') (by intro h; cases h)
        (.binary L l sub₁) (.binary L l sub₂)
  | .binRight L (.binRight L' p l') l, _, sub₁, sub₂ =>
      plug_rootLine_of_ne_hole (.binRight L' p l') (by intro h; cases h)
        (.binary L l sub₁) (.binary L l sub₂)

/-- Walk down from the root of a `SemTree` of total size `total` to find a centroid subtree `sub`
with `3 * sub.size > 2 * total` whose every immediate child `w` satisfies `3 * w.size ≤ 2 * total`. -/
def findCentroidWalk {n : Nat} {α β : Type} (total : Nat) :
    SemTreeCtx n α β → SemTree n α β → SemTreeCtx n α β × SemTree n α β
  | ctx, .axA L => (ctx, .axA L)
  | ctx, .axB L => (ctx, .axB L)
  | ctx, .unary L s =>
      if 2 * total < 3 * s.size then
        findCentroidWalk total (.unary L ctx) s
      else
        (ctx, .unary L s)
  | ctx, .binary L l r =>
      if 2 * total < 3 * l.size then
        findCentroidWalk total (.binLeft L ctx r) l
      else if 2 * total < 3 * r.size then
        findCentroidWalk total (.binRight L ctx l) r
      else
        (ctx, .binary L l r)

/-- Exact specification of `findCentroidWalk`: preserves the full tree `ctx.plug cur` and stops at
a subtree `sub` with `2 * total < 3 * sub.size` whose immediate children all have size
`≤ (2 * total) / 3`. -/
theorem findCentroidWalk_spec {n : Nat} {α β : Type} (total : Nat) :
    ∀ (ctx : SemTreeCtx n α β) (cur : SemTree n α β),
      2 * total < 3 * cur.size →
      let res := findCentroidWalk total ctx cur
      res.1.plug res.2 = ctx.plug cur ∧
      2 * total < 3 * res.2.size ∧
      (∀ L s, res.2 = .unary L s → 3 * s.size ≤ 2 * total) ∧
      (∀ L l r, res.2 = .binary L l r → 3 * l.size ≤ 2 * total ∧ 3 * r.size ≤ 2 * total) := by
  intro ctx cur
  induction cur generalizing ctx with
  | axA L =>
      intro hbig
      refine ⟨rfl, hbig, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | axB L =>
      intro hbig
      refine ⟨rfl, hbig, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | unary L s ih =>
      intro hbig
      dsimp only [findCentroidWalk]
      by_cases hs : 2 * total < 3 * s.size
      · simp only [hs, ↓reduceIte]
        simpa [SemTreeCtx.plug] using ih (.unary L ctx) hs
      · simp only [hs, ↓reduceIte]
        refine ⟨trivial, hbig, ?_, (fun _ _ _ h => by cases h)⟩
        intro L' s' heq
        injection heq with _ hse
        subst hse; omega
  | binary L l r ihl ihr =>
      intro hbig
      dsimp only [findCentroidWalk]
      by_cases hl : 2 * total < 3 * l.size
      · simp only [hl, ↓reduceIte]
        simpa [SemTreeCtx.plug] using ihl (.binLeft L ctx r) hl
      · by_cases hr : 2 * total < 3 * r.size
        · simp only [hl, hr, ↓reduceIte]
          simpa [SemTreeCtx.plug] using ihr (.binRight L ctx l) hr
        · simp only [hl, hr, ↓reduceIte]
          refine ⟨trivial, hbig, (fun _ _ h => by cases h), ?_⟩
          intro L' l' r' heq
          injection heq with _ hle hre
          subst hle; subst hre; omega

/-- **Spira/Brent Tree-Centroid Decomposition (`semTree_centroid_decomp`):**
For every `SemTree` `t` with `2 ≤ t.size`, `findCentroidWalk t.size .hole t` decomposes
`t = ctx.plug sub` where `sub` is an internal (`unary` or `binary`) node with
`2 * t.size < 3 * sub.size`, every child `w` of `sub` satisfies `3 * w.size ≤ 2 * t.size`, and
when `ctx ≠ .hole` the pruned tree `ctx.plug (.axB sub.rootLine)` also satisfies
`3 * (ctx.plug (.axB sub.rootLine)).size ≤ 2 * t.size`. -/
theorem semTree_centroid_decomp {n : Nat} {α β : Type} (t : SemTree n α β) (hge : 2 ≤ t.size) :
    let res := findCentroidWalk t.size .hole t
    res.1.plug res.2 = t ∧
    2 * t.size < 3 * res.2.size ∧
    (∀ L, res.2 ≠ .axA L) ∧
    (∀ L, res.2 ≠ .axB L) ∧
    (∀ L s, res.2 = .unary L s → 3 * s.size ≤ 2 * t.size) ∧
    (∀ L l r, res.2 = .binary L l r → 3 * l.size ≤ 2 * t.size ∧ 3 * r.size ≤ 2 * t.size) ∧
    (res.1 ≠ .hole → 3 * (res.1.plug (.axB res.2.rootLine)).size ≤ 2 * t.size) := by
  have hspec := findCentroidWalk_spec t.size .hole t (by omega)
  refine ⟨hspec.1, hspec.2.1, ?_, ?_, hspec.2.2.1, hspec.2.2.2, ?_⟩
  · intro L heq; have := hspec.2.1; rw [heq, SemTree.size] at this; omega
  · intro L heq; have := hspec.2.1; rw [heq, SemTree.size] at this; omega
  · intro hne
    have hfull : (findCentroidWalk t.size .hole t).1.outerSize +
        (findCentroidWalk t.size .hole t).2.size = t.size := by
      rw [← SemTreeCtx.plug_size, hspec.1]; rfl
    have hpruned : ((findCentroidWalk t.size .hole t).1.plug
        (.axB (findCentroidWalk t.size .hole t).2.rootLine)).size =
        (findCentroidWalk t.size .hole t).1.outerSize + 1 := by
      rw [SemTreeCtx.plug_size]; rfl
    rw [hpruned]
    have hbig := hspec.2.1
    omega

/-- Constructive Spira/Brent centroid search protocol for a tree-like semantic proof, parameterized
by a line-evaluation protocol oracle `oracle : SemLine n α β → DetCommProto α (Assignment n × β) Bool`
and fuel `fuel`. Given `(q, (p₁, r))` where the root line is `false` and every `B`-axiom is `true`,
returns an original `A`-axiom of `t` falsified at `(p₁, q, r)`. -/
def semTreeCentroidProto {n : Nat} {α β : Type}
    (oracle : SemLine n α β → DetCommProto α (Assignment n × β) Bool) :
    Nat → SemTree n α β → DetCommProto α (Assignment n × β) (SemLine n α β)
  | 0, t => .out t.rootLine
  | fuel + 1, t =>
      if t.size ≤ 1 then .out t.rootLine
      else
        let (ctx, sub) := findCentroidWalk t.size .hole t
        match sub with
        | .axA L => .out L
        | .axB L => .out L
        | .unary L s =>
            (oracle s.rootLine).bind fun b =>
              if b then semTreeCentroidProto oracle fuel (ctx.plug (.axB L))
              else semTreeCentroidProto oracle fuel s
        | .binary L l r =>
            (oracle l.rootLine).bind fun bl =>
              if !bl then semTreeCentroidProto oracle fuel l
              else
                (oracle r.rootLine).bind fun br =>
                  if !br then semTreeCentroidProto oracle fuel r
                  else semTreeCentroidProto oracle fuel (ctx.plug (.axB L))

/-- Depth bound for `semTreeCentroidProto`: at most `2 * c * fuel` bits when every line protocol
has depth `≤ c`. -/
theorem semTreeCentroidProto_depth {n : Nat} {α β : Type}
    (oracle : SemLine n α β → DetCommProto α (Assignment n × β) Bool) (c : Nat)
    (horacle : ∀ L, (oracle L).depth ≤ c) :
    ∀ (fuel : Nat) (t : SemTree n α β),
      (semTreeCentroidProto oracle fuel t).depth ≤ 2 * c * fuel
  | 0, t => by simp [semTreeCentroidProto, DetCommProto.depth]
  | fuel + 1, t => by
      dsimp only [semTreeCentroidProto]
      split_ifs with h1
      · simp [DetCommProto.depth]
      · cases hsub : (findCentroidWalk t.size .hole t).2 with
        | axA L => simp [DetCommProto.depth]
        | axB L => simp [DetCommProto.depth]
        | unary L s =>
            refine Nat.le_trans (DetCommProto.depth_bind_le (oracle s.rootLine) _ (2 * c * fuel)
              (fun b => by
                cases b
                · exact semTreeCentroidProto_depth oracle c horacle fuel s
                · exact semTreeCentroidProto_depth oracle c horacle fuel _)) ?_
            have hc := horacle s.rootLine
            rw [Nat.mul_succ]; omega
        | binary L l r =>
            refine Nat.le_trans (DetCommProto.depth_bind_le (oracle l.rootLine) _ (c + 2 * c * fuel)
              (fun bl => by
                cases bl
                · exact Nat.le_trans (semTreeCentroidProto_depth oracle c horacle fuel l) (by omega)
                · refine Nat.le_trans (DetCommProto.depth_bind_le (oracle r.rootLine) _
                    (2 * c * fuel) (fun br => by
                      cases br
                      · exact semTreeCentroidProto_depth oracle c horacle fuel r
                      · exact semTreeCentroidProto_depth oracle c horacle fuel _)) ?_
                  have hc := horacle r.rootLine; omega)) ?_
            have hc := horacle l.rootLine
            rw [Nat.mul_succ]; omega

/-- Predicate characterizing an `axA` leaf occurring in a `SemTree`. -/
def SemTree.HasAxA {n : Nat} {α β : Type} (L₀ : SemLine n α β) : SemTree n α β → Prop
  | .axA L => L = L₀
  | .axB _ => False
  | .unary _ s => s.HasAxA L₀
  | .binary _ l r => l.HasAxA L₀ ∨ r.HasAxA L₀

private theorem semTree_hasAxA_of_plug {n : Nat} {α β : Type} (L₀ : SemLine n α β)
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, sub.HasAxA L₀ → (ctx.plug sub).HasAxA L₀ := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ p ih => intro sub h; exact ih h
  | binLeft _ p _ ih => intro sub h; exact ih (Or.inl h)
  | binRight _ p _ ih => intro sub h; exact ih (Or.inr h)

private theorem semTree_hasAxA_of_plug_axB {n : Nat} {α β : Type} (L₀ L' : SemLine n α β)
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug (.axB L')).HasAxA L₀ → (ctx.plug sub).HasAxA L₀ := by
  have hgen : ∀ (c : SemTreeCtx n α β) (t t' : SemTree n α β),
      (t.HasAxA L₀ → t'.HasAxA L₀) → (c.plug t).HasAxA L₀ → (c.plug t').HasAxA L₀ := by
    intro c
    induction c with
    | hole => intro _ _ himp h0; exact himp h0
    | unary L q ihq =>
        intro t t' himp h0
        exact ihq (.unary L t) (.unary L t') himp h0
    | binLeft L q r0 ihq =>
        intro t t' himp h0
        exact ihq (.binary L t r0) (.binary L t' r0)
          (fun h1 => h1.elim (fun ha => Or.inl (himp ha)) Or.inr) h0
    | binRight L q l0 ihq =>
        intro t t' himp h0
        exact ihq (.binary L l0 t) (.binary L l0 t')
          (fun h1 => h1.elim Or.inl (fun hb => Or.inr (himp hb))) h0
  intro sub h
  exact hgen ctx (.axB L') sub (fun h0 => False.elim h0) h

/-- Pointwise soundness invariant of a `SemTree` at a single assignment `(p, q, r)`: every `axB`
leaf evaluates to `true` and every internal inference is sound at `(p, q, r)`. -/
def SemTree.PointwiseSound {n : Nat} {α β : Type} (p : Assignment n) (q : α) (r : β) :
    SemTree n α β → Prop
  | .axA _ => True
  | .axB L => L p q r = true
  | .unary L s => s.PointwiseSound p q r ∧ (s.rootLine p q r = true → L p q r = true)
  | .binary L l r' =>
      l.PointwiseSound p q r ∧ r'.PointwiseSound p q r ∧
      (l.rootLine p q r = true → r'.rootLine p q r = true → L p q r = true)

private theorem semTree_pointwiseSound_of_valid {n : Nat} {α β : Type} {P : SplitPred n α β}
    {p : Assignment n} {q : α} {r : β} (hB : P.B p r = true) :
    ∀ {t : SemTree n α β}, t.Valid P → t.PointwiseSound p q r
  | .axA _, _ => trivial
  | .axB _, hv => hv p q r hB
  | .unary _ _, ⟨hs, himp⟩ =>
      ⟨semTree_pointwiseSound_of_valid hB hs, fun h => himp p q r h⟩
  | .binary _ _ _, ⟨hl, hr, himp⟩ =>
      ⟨semTree_pointwiseSound_of_valid hB hl, semTree_pointwiseSound_of_valid hB hr,
       fun h1 h2 => himp p q r h1 h2⟩

private theorem semTreeCtx_pointwiseSound_of_plug {n : Nat} {α β : Type}
    {p : Assignment n} {q : α} {r : β} (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug sub).PointwiseSound p q r → sub.PointwiseSound p q r := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ c ih => intro _ h; exact (ih h).1
  | binLeft _ c _ ih => intro _ h; exact (ih h).1
  | binRight _ c _ ih => intro _ h; exact (ih h).2.1

private theorem semTreeCtx_plug_pointwiseSound {n : Nat} {α β : Type}
    {p : Assignment n} {q : α} {r : β} (ctx : SemTreeCtx n α β) :
    ∀ {sub sub' : SemTree n α β},
      (ctx.plug sub).PointwiseSound p q r →
      sub'.PointwiseSound p q r →
      sub'.rootLine = sub.rootLine →
      (ctx.plug sub').PointwiseSound p q r := by
  induction ctx with
  | hole => intro _ _ _ h' _; exact h'
  | unary L c ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_pointwiseSound_of_plug c h
      exact ih h ⟨h', by rw [hroot]; exact ho.2⟩ rfl
  | binLeft L c r' ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_pointwiseSound_of_plug c h
      exact ih h ⟨h', ho.2.1, by rw [hroot]; exact ho.2.2⟩ rfl
  | binRight L c l' ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_pointwiseSound_of_plug c h
      exact ih h ⟨ho.1, h', by rw [hroot]; exact ho.2.2⟩ rfl

/-- Core correctness of `semTreeCentroidProto`: under the exponential shrinkage invariant
`2 ^ fuel * t.size ≤ 3 ^ fuel`, if `t` is pointwise sound at `(p, q, r)` and `t.rootLine p q r = false`,
the protocol outputs an original `axA` leaf `L` of `t` with `L p q r = false`. -/
theorem semTreeCentroidProto_correct {n : Nat} {α β : Type}
    (oracle : SemLine n α β → DetCommProto α (Assignment n × β) Bool)
    {p : Assignment n} {q : α} {r : β}
    (horacle : ∀ L, (oracle L).run q (p, r) = L p q r) :
    ∀ (fuel : Nat) (t : SemTree n α β),
      2 ^ fuel * t.size ≤ 3 ^ fuel →
      t.PointwiseSound p q r →
      t.rootLine p q r = false →
      let out := (semTreeCentroidProto oracle fuel t).run q (p, r)
      t.HasAxA out ∧ out p q r = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro t hfuel hps hroot
      have hsize : t.size = 1 := by
        have h1 := t.one_le_size
        simp only [Nat.pow_zero, Nat.one_mul] at hfuel; omega
      cases t with
      | axA L => exact ⟨rfl, hroot⟩
      | axB L =>
          dsimp only [SemTree.PointwiseSound, SemTree.rootLine] at hps hroot
          rw [hps] at hroot; cases hroot
      | unary _ s => have := s.one_le_size; simp [SemTree.size] at hsize; omega
      | binary _ l r' =>
          have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at hsize; omega
  | succ fuel ih =>
      intro t hfuel hps hroot
      dsimp only [semTreeCentroidProto]
      by_cases h1 : t.size ≤ 1
      · simp only [h1, ↓reduceIte, DetCommProto.run]
        cases t with
        | axA L => exact ⟨rfl, hroot⟩
        | axB L =>
          dsimp only [SemTree.PointwiseSound, SemTree.rootLine] at hps hroot
          rw [hps] at hroot; cases hroot
        | unary _ s => have := s.one_le_size; simp [SemTree.size] at h1; omega
        | binary _ l r' =>
            have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at h1; omega
      · simp only [h1, ↓reduceIte]
        have hge : 2 ≤ t.size := by omega
        have hdec := semTree_centroid_decomp t hge
        let ctx := (findCentroidWalk t.size .hole t).1
        have hplug : ctx.plug (findCentroidWalk t.size .hole t).2 = t := hdec.1
        have hstep_fuel : ∀ S', 3 * S' ≤ 2 * t.size → 2 ^ fuel * S' ≤ 3 ^ fuel := by
          intro S' hS'
          have hmul : 3 * (2 ^ fuel * S') ≤ 3 * 3 ^ fuel := by
            calc 3 * (2 ^ fuel * S') = 2 ^ fuel * (3 * S') := by ring
              _ ≤ 2 ^ fuel * (2 * t.size) := Nat.mul_le_mul_left _ hS'
              _ = 2 ^ (fuel + 1) * t.size := by rw [Nat.pow_succ]; ring
              _ ≤ 3 ^ (fuel + 1) := hfuel
              _ = 3 * 3 ^ fuel := by rw [Nat.pow_succ]; ring
          omega
        cases hsub : (findCentroidWalk t.size .hole t).2 with
        | axA L => exact False.elim (hdec.2.2.1 L hsub)
        | axB L => exact False.elim (hdec.2.2.2.1 L hsub)
        | unary L s =>
            rw [DetCommProto.run_bind, horacle]
            have hps_sub : (SemTree.unary L s).PointwiseSound p q r := by
              rw [← hsub]
              exact semTreeCtx_pointwiseSound_of_plug ctx (hplug.symm ▸ hps)
            cases hs_val : s.rootLine p q r with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsz_s : 3 * s.size ≤ 2 * t.size := hdec.2.2.2.2.1 L s hsub
                obtain ⟨hhas, hout⟩ := ih s (hstep_fuel s.size hsz_s) hps_sub.1 hs_val
                refine ⟨?_, hout⟩
                rw [← hplug, hsub]
                exact semTree_hasAxA_of_plug _ ctx hhas
            | true =>
                simp only [↓reduceIte]
                have hL_true : L p q r = true := hps_sub.2 hs_val
                have hctx_ne : ctx ≠ .hole := by
                  intro hhole
                  have ht_eq : t = .unary L s := by
                    rw [← hplug, hhole, hsub]; rfl
                  rw [ht_eq, SemTree.rootLine] at hroot
                  rw [hL_true] at hroot; cases hroot
                have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                  have h := hdec.2.2.2.2.2.2 hctx_ne
                  simpa [ctx, hsub, SemTree.rootLine] using h
                have hps_p : (ctx.plug (.axB L)).PointwiseSound p q r :=
                  semTreeCtx_plug_pointwiseSound ctx (hplug.symm ▸ hps) hL_true
                    (by rw [hsub]; rfl)
                have hroot_p : (ctx.plug (.axB L)).rootLine p q r = false := by
                  rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                  exact hroot
                obtain ⟨hhas, hout⟩ := ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hps_p hroot_p
                have hhas' := semTree_hasAxA_of_plug_axB _ L ctx (sub := (findCentroidWalk t.size .hole t).2) hhas
                rw [hplug] at hhas'
                exact ⟨hhas', hout⟩
        | binary L l r' =>
            rw [DetCommProto.run_bind, horacle]
            have hps_sub : (SemTree.binary L l r').PointwiseSound p q r := by
              rw [← hsub]
              exact semTreeCtx_pointwiseSound_of_plug ctx (hplug.symm ▸ hps)
            have ⟨hsz_l, hsz_r⟩ := hdec.2.2.2.2.2.1 L l r' hsub
            cases hl_val : l.rootLine p q r with
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                obtain ⟨hhas, hout⟩ := ih l (hstep_fuel l.size hsz_l) hps_sub.1 hl_val
                refine ⟨?_, hout⟩
                rw [← hplug, hsub]
                exact semTree_hasAxA_of_plug _ ctx (Or.inl hhas)
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [DetCommProto.run_bind, horacle]
                cases hr_val : r'.rootLine p q r with
                | false =>
                    simp only [Bool.not_false, ↓reduceIte]
                    obtain ⟨hhas, hout⟩ := ih r' (hstep_fuel r'.size hsz_r) hps_sub.2.1 hr_val
                    refine ⟨?_, hout⟩
                    rw [← hplug, hsub]
                    exact semTree_hasAxA_of_plug _ ctx (Or.inr hhas)
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hL_true : L p q r = true := hps_sub.2.2 hl_val hr_val
                    have hctx_ne : ctx ≠ .hole := by
                      intro hhole
                      have ht_eq : t = .binary L l r' := by
                        rw [← hplug, hhole, hsub]; rfl
                      rw [ht_eq, SemTree.rootLine] at hroot
                      rw [hL_true] at hroot; cases hroot
                    have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                      have h := hdec.2.2.2.2.2.2 hctx_ne
                      simpa [ctx, hsub, SemTree.rootLine] using h
                    have hps_p : (ctx.plug (.axB L)).PointwiseSound p q r :=
                      semTreeCtx_plug_pointwiseSound ctx (hplug.symm ▸ hps) hL_true
                        (by rw [hsub]; rfl)
                    have hroot_p : (ctx.plug (.axB L)).rootLine p q r = false := by
                      rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                      exact hroot
                    obtain ⟨hhas, hout⟩ := ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hps_p hroot_p
                    have hhas' := semTree_hasAxA_of_plug_axB _ L ctx (sub := (findCentroidWalk t.size .hole t).2) hhas
                    rw [hplug] at hhas'
                    exact ⟨hhas', hout⟩

/-- Arithmetic lemma guaranteeing `fuel = 2 * (Nat.log 2 S + 1)` suffices for Spira `2/3` shrinkage:
`2 ^ (2 * m) * S ≤ 3 ^ (2 * m)` for `m = Nat.log 2 S + 1`. -/
theorem spira_fuel_sufficient (S : Nat) :
    2 ^ (2 * (Nat.log 2 S + 1)) * S ≤ 3 ^ (2 * (Nat.log 2 S + 1)) := by
  let m := Nat.log 2 S + 1
  have hS_le : S ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) S)
  calc 2 ^ (2 * m) * S
      ≤ 2 ^ (2 * m) * 2 ^ m := Nat.mul_le_mul_left _ hS_le
    _ = (2 ^ 2) ^ m * 2 ^ m := by rw [Nat.pow_mul]
    _ = (4 * 2) ^ m := by rw [← Nat.mul_pow]; rfl
    _ ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) m
    _ = (3 ^ 2) ^ m := rfl
    _ = 3 ^ (2 * m) := (Nat.pow_mul 3 2 m).symm

/-- **Krajíček (1997) Theorem 5.1 (Tree-Like Centroid Axiom-Finding Protocol, `O(c · log S)`):**
Every tree-like semantic proof `τ : TreeSemanticProof P` of size `S` in which every line has
communication cost `≤ c` (`HasCommCost L c`) compiles into a deterministic protocol of cost
`≤ 4 * c * (Nat.log 2 S + 1)` that, given Alice's `q` and Bob's `(p₁, r)` with `P.B p₁ r = true`,
finds an original `A`-axiom `L` of `τ` with `L p₁ q r = false`. -/
theorem krajicek_tree_centroid_find_false_axiom {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) (c : Nat)
    (hcomm : τ.tree.AllLines (fun L => HasCommCost L c)) :
    ∃ proto : DetCommProto α (Assignment n × β) (SemLine n α β),
      proto.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) ∧
      ∀ (p₁ : Assignment n) (q : α) (r : β), P.B p₁ r = true →
        let L := proto.run q (p₁, r)
        τ.tree.HasAxA L ∧ L p₁ q r = false := by
  classical
  let oracle : SemLine n α β → DetCommProto α (Assignment n × β) Bool := fun L =>
    if h : HasCommCost L c then Classical.choose h else .out false
  have horacle_depth : ∀ L, (oracle L).depth ≤ c := by
    intro L
    dsimp only [oracle]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact Nat.zero_le c
  -- Restrict correctness to lines actually occurring in `τ.tree`: use a second oracle matching
  -- `L` on every line in `τ.tree`.
  have hmem_oracle : ∀ L, HasCommCost L c → ∀ p q r, (oracle L).run q (p, r) = L p q r := by
    intro L h p q r
    dsimp only [oracle]
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).2 p q r
  -- Define a proof-local version where every line `L` satisfies `HasCommCost L c` on `τ.tree`:
  -- We prove the exact invariant by carrying `t.AllLines (fun L => HasCommCost L c)` along.
  have hmain : ∀ (fuel : Nat) (t : SemTree n α β),
      2 ^ fuel * t.size ≤ 3 ^ fuel →
      t.AllLines (fun L => HasCommCost L c) →
      ∀ (p₁ : Assignment n) (q : α) (r : β),
        t.PointwiseSound p₁ q r →
        t.rootLine p₁ q r = false →
        let L := (semTreeCentroidProto oracle fuel t).run q (p₁, r)
        t.HasAxA L ∧ L p₁ q r = false := by
    intro fuel
    induction fuel with
    | zero =>
        intro t hfuel _ p₁ q r hps hroot
        have hsize : t.size = 1 := by
          have h1 := t.one_le_size
          simp only [Nat.pow_zero, Nat.one_mul] at hfuel; omega
        cases t with
        | axA L => exact ⟨rfl, hroot⟩
        | axB L =>
          dsimp only [SemTree.PointwiseSound, SemTree.rootLine] at hps hroot
          rw [hps] at hroot; cases hroot
        | unary _ s => have := s.one_le_size; simp [SemTree.size] at hsize; omega
        | binary _ l r' =>
            have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at hsize; omega
    | succ fuel ih =>
        intro t hfuel hall p₁ q r hps hroot
        dsimp only [semTreeCentroidProto]
        by_cases h1 : t.size ≤ 1
        · simp only [h1, ↓reduceIte, DetCommProto.run]
          cases t with
          | axA L => exact ⟨rfl, hroot⟩
          | axB L =>
          dsimp only [SemTree.PointwiseSound, SemTree.rootLine] at hps hroot
          rw [hps] at hroot; cases hroot
          | unary _ s => have := s.one_le_size; simp [SemTree.size] at h1; omega
          | binary _ l r' =>
              have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at h1; omega
        · simp only [h1, ↓reduceIte]
          have hge : 2 ≤ t.size := by omega
          have hdec := semTree_centroid_decomp t hge
          let ctx := (findCentroidWalk t.size .hole t).1
          have hplug : ctx.plug (findCentroidWalk t.size .hole t).2 = t := hdec.1
          have hall_sub : (findCentroidWalk t.size .hole t).2.AllLines (fun L => HasCommCost L c) :=
            SemTreeCtx.allLines_of_plug ctx (hplug.symm ▸ hall)
          have hstep_fuel : ∀ S', 3 * S' ≤ 2 * t.size → 2 ^ fuel * S' ≤ 3 ^ fuel := by
            intro S' hS'
            have hmul : 3 * (2 ^ fuel * S') ≤ 3 * 3 ^ fuel := by
              calc 3 * (2 ^ fuel * S') = 2 ^ fuel * (3 * S') := by ring
                _ ≤ 2 ^ fuel * (2 * t.size) := Nat.mul_le_mul_left _ hS'
                _ = 2 ^ (fuel + 1) * t.size := by rw [Nat.pow_succ]; ring
                _ ≤ 3 ^ (fuel + 1) := hfuel
                _ = 3 * 3 ^ fuel := by rw [Nat.pow_succ]; ring
            omega
          have hroot_comm : ∀ u : SemTree n α β,
              u.AllLines (fun L => HasCommCost L c) → HasCommCost u.rootLine c := by
            intro u hu; cases u with
            | axA _ => exact hu
            | axB _ => exact hu
            | unary _ _ => exact hu.1
            | binary _ _ _ => exact hu.1
          cases hsub : (findCentroidWalk t.size .hole t).2 with
          | axA L => exact False.elim (hdec.2.2.1 L hsub)
          | axB L => exact False.elim (hdec.2.2.2.1 L hsub)
          | unary L s =>
              rw [hsub] at hall_sub
              have hs_comm : HasCommCost s.rootLine c := hroot_comm s hall_sub.2
              rw [DetCommProto.run_bind, hmem_oracle s.rootLine hs_comm]
              have hps_sub : (SemTree.unary L s).PointwiseSound p₁ q r := by
                rw [← hsub]
                exact semTreeCtx_pointwiseSound_of_plug ctx (hplug.symm ▸ hps)
              cases hs_val : s.rootLine p₁ q r with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨hhas, hout⟩ := ih s (hstep_fuel s.size (hdec.2.2.2.2.1 L s hsub))
                    hall_sub.2 p₁ q r hps_sub.1 hs_val
                  exact ⟨by rw [← hplug, hsub]; exact semTree_hasAxA_of_plug _ ctx hhas, hout⟩
              | true =>
                  simp only [↓reduceIte]
                  have hL_true : L p₁ q r = true := hps_sub.2 hs_val
                  have hctx_ne : ctx ≠ .hole := by
                    intro hhole
                    have ht_eq : t = .unary L s := by rw [← hplug, hhole, hsub]; rfl
                    rw [ht_eq, SemTree.rootLine] at hroot
                    rw [hL_true] at hroot; cases hroot
                  have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                    simpa [ctx, hsub, SemTree.rootLine] using hdec.2.2.2.2.2.2 hctx_ne
                  have hall_p : (ctx.plug (.axB L)).AllLines (fun L => HasCommCost L c) :=
                    SemTreeCtx.plug_allLines ctx (hplug.symm ▸ hall) (sub' := .axB L)
                      (show (SemTree.axB L).AllLines (fun L => HasCommCost L c) from hall_sub.1)
                  have hps_p : (ctx.plug (.axB L)).PointwiseSound p₁ q r :=
                    semTreeCtx_plug_pointwiseSound ctx (hplug.symm ▸ hps) hL_true
                      (by rw [hsub]; rfl)
                  have hroot_p : (ctx.plug (.axB L)).rootLine p₁ q r = false := by
                    rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                    exact hroot
                  obtain ⟨hhas, hout⟩ :=
                    ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hall_p p₁ q r hps_p hroot_p
                  have hhas' := semTree_hasAxA_of_plug_axB _ L ctx (sub := (findCentroidWalk t.size .hole t).2) hhas
                  rw [hplug] at hhas'
                  exact ⟨hhas', hout⟩
          | binary L l r' =>
              rw [hsub] at hall_sub
              have hl_comm : HasCommCost l.rootLine c := hroot_comm l hall_sub.2.1
              have hr_comm : HasCommCost r'.rootLine c := hroot_comm r' hall_sub.2.2
              rw [DetCommProto.run_bind, hmem_oracle l.rootLine hl_comm]
              have hps_sub : (SemTree.binary L l r').PointwiseSound p₁ q r := by
                rw [← hsub]
                exact semTreeCtx_pointwiseSound_of_plug ctx (hplug.symm ▸ hps)
              have ⟨hsz_l, hsz_r⟩ := hdec.2.2.2.2.2.1 L l r' hsub
              cases hl_val : l.rootLine p₁ q r with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  obtain ⟨hhas, hout⟩ := ih l (hstep_fuel l.size hsz_l) hall_sub.2.1
                    p₁ q r hps_sub.1 hl_val
                  exact ⟨by rw [← hplug, hsub]; exact semTree_hasAxA_of_plug _ ctx (Or.inl hhas),
                    hout⟩
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [DetCommProto.run_bind, hmem_oracle r'.rootLine hr_comm]
                  cases hr_val : r'.rootLine p₁ q r with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      obtain ⟨hhas, hout⟩ := ih r' (hstep_fuel r'.size hsz_r) hall_sub.2.2
                        p₁ q r hps_sub.2.1 hr_val
                      exact ⟨by rw [← hplug, hsub]
                                exact semTree_hasAxA_of_plug _ ctx (Or.inr hhas), hout⟩
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hL_true : L p₁ q r = true := hps_sub.2.2 hl_val hr_val
                      have hctx_ne : ctx ≠ .hole := by
                        intro hhole
                        have ht_eq : t = .binary L l r' := by rw [← hplug, hhole, hsub]; rfl
                        rw [ht_eq, SemTree.rootLine] at hroot
                        rw [hL_true] at hroot; cases hroot
                      have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                        simpa [ctx, hsub, SemTree.rootLine] using hdec.2.2.2.2.2.2 hctx_ne
                      have hall_p : (ctx.plug (.axB L)).AllLines (fun L => HasCommCost L c) :=
                        SemTreeCtx.plug_allLines ctx (hplug.symm ▸ hall) (sub' := .axB L)
                          (show (SemTree.axB L).AllLines (fun L => HasCommCost L c) from hall_sub.1)
                      have hps_p : (ctx.plug (.axB L)).PointwiseSound p₁ q r :=
                        semTreeCtx_plug_pointwiseSound ctx (hplug.symm ▸ hps) hL_true
                          (by rw [hsub]; rfl)
                      have hroot_p : (ctx.plug (.axB L)).rootLine p₁ q r = false := by
                        rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                        exact hroot
                      obtain ⟨hhas, hout⟩ :=
                        ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hall_p p₁ q r hps_p hroot_p
                      have hhas' := semTree_hasAxA_of_plug_axB _ L ctx (sub := (findCentroidWalk t.size .hole t).2) hhas
                      rw [hplug] at hhas'
                      exact ⟨hhas', hout⟩
  let fuel := 2 * (Nat.log 2 τ.size + 1)
  refine ⟨semTreeCentroidProto oracle fuel τ.tree, ?_, fun p₁ q r hB => ?_⟩
  · have hd := semTreeCentroidProto_depth oracle c horacle_depth fuel τ.tree
    dsimp only [fuel] at hd ⊢
    have hmul : 2 * c * (2 * (Nat.log 2 τ.size + 1)) = 4 * c * (Nat.log 2 τ.size + 1) := by ring
    omega
  · exact hmain fuel τ.tree (spira_fuel_sufficient τ.size) hcomm p₁ q r
      (semTree_pointwiseSound_of_valid hB τ.valid) (τ.root_false p₁ q r)

/-- Every `axA` leaf `L` appearing in a valid `SemTree` is semantically implied by `P.A`. -/
theorem SemTree.hasAxA_valid {n : Nat} {α β : Type} {P : SplitPred n α β} :
    ∀ {t : SemTree n α β}, t.Valid P → ∀ {L : SemLine n α β}, t.HasAxA L →
      ∀ p q r, P.A p q = true → L p q r = true
  | .axA _, hv, _, rfl => hv
  | .axB _, _, _, h => False.elim h
  | .unary _ _, ⟨hs, _⟩, _, h => hasAxA_valid hs h
  | .binary _ _ _, ⟨hl, hr, _⟩, _, h =>
      h.elim (hasAxA_valid hl) (hasAxA_valid hr)

/-- Predicate characterizing an `axB` leaf occurring in a `SemTree`. -/
def SemTree.HasAxB {n : Nat} {α β : Type} (L₀ : SemLine n α β) : SemTree n α β → Prop
  | .axA _ => False
  | .axB L => L = L₀
  | .unary _ s => s.HasAxB L₀
  | .binary _ l r => l.HasAxB L₀ ∨ r.HasAxB L₀

/-- Every `axB` leaf `L` appearing in a valid `SemTree` is semantically implied by `P.B`. -/
theorem SemTree.hasAxB_valid {n : Nat} {α β : Type} {P : SplitPred n α β} :
    ∀ {t : SemTree n α β}, t.Valid P → ∀ {L : SemLine n α β}, t.HasAxB L →
      ∀ p q r, P.B p r = true → L p q r = true
  | .axA _, _, _, h => False.elim h
  | .axB _, hv, _, rfl => hv
  | .unary _ _, ⟨hs, _⟩, _, h => hasAxB_valid hs h
  | .binary _ _ _, ⟨hl, hr, _⟩, _, h =>
      h.elim (hasAxB_valid hl) (hasAxB_valid hr)

/-- Internal inference soundness of a `SemTree` at `(p, q, r)` (without assuming `B`-axioms hold). -/
def SemTree.InternalSound {n : Nat} {α β : Type} (p : Assignment n) (q : α) (r : β) :
    SemTree n α β → Prop
  | .axA _ => True
  | .axB _ => True
  | .unary L s => s.InternalSound p q r ∧ (s.rootLine p q r = true → L p q r = true)
  | .binary L l r' =>
      l.InternalSound p q r ∧ r'.InternalSound p q r ∧
      (l.rootLine p q r = true → r'.rootLine p q r = true → L p q r = true)

private theorem semTree_internalSound_of_valid {n : Nat} {α β : Type} {P : SplitPred n α β}
    (p : Assignment n) (q : α) (r : β) :
    ∀ {t : SemTree n α β}, t.Valid P → t.InternalSound p q r
  | .axA _, _ => trivial
  | .axB _, _ => trivial
  | .unary _ _, ⟨hs, himp⟩ =>
      ⟨semTree_internalSound_of_valid p q r hs, fun h => himp p q r h⟩
  | .binary _ _ _, ⟨hl, hr, himp⟩ =>
      ⟨semTree_internalSound_of_valid p q r hl, semTree_internalSound_of_valid p q r hr,
       fun h1 h2 => himp p q r h1 h2⟩

private theorem semTreeCtx_internalSound_of_plug {n : Nat} {α β : Type}
    {p : Assignment n} {q : α} {r : β} (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug sub).InternalSound p q r → sub.InternalSound p q r := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ c ih => intro _ h; exact (ih h).1
  | binLeft _ c _ ih => intro _ h; exact (ih h).1
  | binRight _ c _ ih => intro _ h; exact (ih h).2.1

private theorem semTreeCtx_plug_internalSound {n : Nat} {α β : Type}
    {p : Assignment n} {q : α} {r : β} (ctx : SemTreeCtx n α β) :
    ∀ {sub sub' : SemTree n α β},
      (ctx.plug sub).InternalSound p q r →
      sub'.InternalSound p q r →
      sub'.rootLine = sub.rootLine →
      (ctx.plug sub').InternalSound p q r := by
  induction ctx with
  | hole => intro _ _ _ h' _; exact h'
  | unary L c ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_internalSound_of_plug c h
      exact ih h ⟨h', by rw [hroot]; exact ho.2⟩ rfl
  | binLeft L c r' ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_internalSound_of_plug c h
      exact ih h ⟨h', ho.2.1, by rw [hroot]; exact ho.2.2⟩ rfl
  | binRight L c l' ih =>
      intro sub sub' h h' hroot
      have ho := semTreeCtx_internalSound_of_plug c h
      exact ih h ⟨ho.1, h', by rw [hroot]; exact ho.2.2⟩ rfl

private theorem semTree_hasAxB_of_plug {n : Nat} {α β : Type} (L₀ : SemLine n α β)
    (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, sub.HasAxB L₀ → (ctx.plug sub).HasAxB L₀ := by
  induction ctx with
  | hole => intro _ h; exact h
  | unary _ p ih => intro sub h; exact ih h
  | binLeft _ p _ ih => intro sub h; exact ih (Or.inl h)
  | binRight _ p _ ih => intro sub h; exact ih (Or.inr h)

private theorem semTree_hasAxB_of_plug_axB_ne {n : Nat} {α β : Type} (L₀ L' : SemLine n α β)
    (hne : L' ≠ L₀) (ctx : SemTreeCtx n α β) :
    ∀ {sub : SemTree n α β}, (ctx.plug (.axB L')).HasAxB L₀ → (ctx.plug sub).HasAxB L₀ := by
  have hgen : ∀ (c : SemTreeCtx n α β) (t t' : SemTree n α β),
      (t.HasAxB L₀ → t'.HasAxB L₀) → (c.plug t).HasAxB L₀ → (c.plug t').HasAxB L₀ := by
    intro c
    induction c with
    | hole => intro _ _ himp h0; exact himp h0
    | unary L q ihq =>
        intro t t' himp h0
        exact ihq (.unary L t) (.unary L t') himp h0
    | binLeft L q r0 ihq =>
        intro t t' himp h0
        exact ihq (.binary L t r0) (.binary L t' r0)
          (fun h1 => h1.elim (fun ha => Or.inl (himp ha)) Or.inr) h0
    | binRight L q l0 ihq =>
        intro t t' himp h0
        exact ihq (.binary L l0 t) (.binary L l0 t')
          (fun h1 => h1.elim Or.inl (fun hb => Or.inr (himp hb))) h0
  intro sub h
  exact hgen ctx (.axB L') sub (fun heq => False.elim (hne heq)) h

/-- Shared-`p` Spira centroid search returning `false` when it lands on a falsified `A`-axiom
and `true` when it lands on a falsified `B`-axiom. -/
def semTreeSharedCentroidProto {n : Nat} {α β : Type}
    (oracle : SemLine n α β → DetCommProto (Assignment n × α) (Assignment n × β) Bool) :
    Nat → SemTree n α β → DetCommProto (Assignment n × α) (Assignment n × β) Bool
  | 0, .axA _ => .out false
  | 0, _ => .out true
  | fuel + 1, t =>
      if t.size ≤ 1 then
        match t with
        | .axA _ => .out false
        | _ => .out true
      else
        let (ctx, sub) := findCentroidWalk t.size .hole t
        match sub with
        | .axA _ => .out false
        | .axB _ => .out true
        | .unary L s =>
            (oracle s.rootLine).bind fun b =>
              if b then semTreeSharedCentroidProto oracle fuel (ctx.plug (.axB L))
              else semTreeSharedCentroidProto oracle fuel s
        | .binary L l r =>
            (oracle l.rootLine).bind fun bl =>
              if !bl then semTreeSharedCentroidProto oracle fuel l
              else
                (oracle r.rootLine).bind fun br =>
                  if !br then semTreeSharedCentroidProto oracle fuel r
                  else semTreeSharedCentroidProto oracle fuel (ctx.plug (.axB L))

private theorem semTreeSharedCentroidProto_depth {n : Nat} {α β : Type}
    (oracle : SemLine n α β → DetCommProto (Assignment n × α) (Assignment n × β) Bool) (c : Nat)
    (horacle : ∀ L, (oracle L).depth ≤ c) :
    ∀ (fuel : Nat) (t : SemTree n α β),
      (semTreeSharedCentroidProto oracle fuel t).depth ≤ 2 * c * fuel
  | 0, .axA _ => Nat.zero_le _
  | 0, .axB _ => Nat.zero_le _
  | 0, .unary _ _ => Nat.zero_le _
  | 0, .binary _ _ _ => Nat.zero_le _
  | fuel + 1, t => by
      dsimp only [semTreeSharedCentroidProto]
      split_ifs with h1
      · cases t <;> exact Nat.zero_le _
      · cases hsub : (findCentroidWalk t.size .hole t).2 with
        | axA _ => exact Nat.zero_le _
        | axB _ => exact Nat.zero_le _
        | unary L s =>
            refine Nat.le_trans (DetCommProto.depth_bind_le (oracle s.rootLine) _ (2 * c * fuel)
              (fun b => by
                cases b
                · exact semTreeSharedCentroidProto_depth oracle c horacle fuel s
                · exact semTreeSharedCentroidProto_depth oracle c horacle fuel _)) ?_
            have hc := horacle s.rootLine
            rw [Nat.mul_succ]; omega
        | binary L l r =>
            refine Nat.le_trans (DetCommProto.depth_bind_le (oracle l.rootLine) _ (c + 2 * c * fuel)
              (fun bl => by
                cases bl
                · exact Nat.le_trans (semTreeSharedCentroidProto_depth oracle c horacle fuel l)
                    (by omega)
                · refine Nat.le_trans (DetCommProto.depth_bind_le (oracle r.rootLine) _
                    (2 * c * fuel) (fun br => by
                      cases br
                      · exact semTreeSharedCentroidProto_depth oracle c horacle fuel r
                      · exact semTreeSharedCentroidProto_depth oracle c horacle fuel _)) ?_
                  have hc := horacle r.rootLine; omega)) ?_
            have hc := horacle l.rootLine; rw [Nat.mul_succ]; omega

/-- **Shared-`p` Decision Interpolation for Tree-Like Semantic Proofs (`O(c · log S)`):**
For any size-`S` tree-like semantic proof `τ` with shared-`p` line communication cost `≤ c`
(`HasSharedCommCost L c`, in particular whenever `HasCommCost L c`), there is a deterministic
protocol of cost `≤ 4 * c * (Nat.log 2 S + 1)` between Alice `(p, q)` and Bob `(p, r)` that
decides whether `P.A p q = false` (outputs `false`) or `P.B p r = false` (outputs `true`). -/
theorem krajicek_tree_shared_decision_interp {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) (c : Nat)
    (hcomm : τ.tree.AllLines (fun L => HasSharedCommCost L c)) :
    ∃ proto : DetCommProto (Assignment n × α) (Assignment n × β) Bool,
      proto.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) ∧
      ∀ (p : Assignment n) (q : α) (r : β),
        (proto.run (p, q) (p, r) = false → P.A p q = false) ∧
        (proto.run (p, q) (p, r) = true → P.B p r = false) := by
  classical
  let oracle : SemLine n α β → DetCommProto (Assignment n × α) (Assignment n × β) Bool := fun L =>
    if h : HasSharedCommCost L c then Classical.choose h else .out false
  have horacle_depth : ∀ L, (oracle L).depth ≤ c := by
    intro L; dsimp only [oracle]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact Nat.zero_le c
  have hmem_oracle : ∀ L, HasSharedCommCost L c →
      ∀ p q r, (oracle L).run (p, q) (p, r) = L p q r := by
    intro L h p q r; dsimp only [oracle]; simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).2 p q r
  have hmain : ∀ (fuel : Nat) (t : SemTree n α β),
      2 ^ fuel * t.size ≤ 3 ^ fuel →
      t.AllLines (fun L => HasSharedCommCost L c) →
      ∀ (p : Assignment n) (q : α) (r : β),
        t.InternalSound p q r →
        t.rootLine p q r = false →
        ((semTreeSharedCentroidProto oracle fuel t).run (p, q) (p, r) = false →
          ∃ L, t.HasAxA L ∧ L p q r = false) ∧
        ((semTreeSharedCentroidProto oracle fuel t).run (p, q) (p, r) = true →
          ∃ L, t.HasAxB L ∧ L p q r = false) := by
    intro fuel
    induction fuel with
    | zero =>
        intro t hfuel _ p q r _ hroot
        have hsize : t.size = 1 := by
          have h1 := t.one_le_size
          simp only [Nat.pow_zero, Nat.one_mul] at hfuel; omega
        cases t with
        | axA L => exact ⟨fun _ => ⟨L, rfl, hroot⟩, fun h => False.elim (Bool.noConfusion h)⟩
        | axB L => exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ => ⟨L, rfl, hroot⟩⟩
        | unary _ s => have := s.one_le_size; simp [SemTree.size] at hsize; omega
        | binary _ l r' =>
            have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at hsize; omega
    | succ fuel ih =>
        intro t hfuel hall p q r his hroot
        dsimp only [semTreeSharedCentroidProto]
        by_cases h1 : t.size ≤ 1
        · simp only [h1, ↓reduceIte]
          cases t with
          | axA L => exact ⟨fun _ => ⟨L, rfl, hroot⟩, fun h => False.elim (Bool.noConfusion h)⟩
          | axB L => exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ => ⟨L, rfl, hroot⟩⟩
          | unary _ s => have := s.one_le_size; simp [SemTree.size] at h1; omega
          | binary _ l r' =>
              have := l.one_le_size; have := r'.one_le_size; simp [SemTree.size] at h1; omega
        · simp only [h1, ↓reduceIte]
          have hge : 2 ≤ t.size := by omega
          have hdec := semTree_centroid_decomp t hge
          have hstep_fuel : ∀ S', 3 * S' ≤ 2 * t.size → 2 ^ fuel * S' ≤ 3 ^ fuel := by
            intro S' hS'
            have hmul : 3 * (2 ^ fuel * S') ≤ 3 * 3 ^ fuel := by
              calc 3 * (2 ^ fuel * S') = 2 ^ fuel * (3 * S') := by ring
                _ ≤ 2 ^ fuel * (2 * t.size) := Nat.mul_le_mul_left _ hS'
                _ = 2 ^ (fuel + 1) * t.size := by rw [Nat.pow_succ]; ring
                _ ≤ 3 ^ (fuel + 1) := hfuel
                _ = 3 * 3 ^ fuel := by rw [Nat.pow_succ]; ring
            omega
          have hroot_comm : ∀ u : SemTree n α β,
              u.AllLines (fun L => HasSharedCommCost L c) → HasSharedCommCost u.rootLine c := by
            intro u hu; cases u with
            | axA _ => exact hu
            | axB _ => exact hu
            | unary _ _ => exact hu.1
            | binary _ _ _ => exact hu.1
          let ctx := (findCentroidWalk t.size .hole t).1
          have hplug : ctx.plug (findCentroidWalk t.size .hole t).2 = t := hdec.1
          have hall_sub : (findCentroidWalk t.size .hole t).2.AllLines
              (fun L => HasSharedCommCost L c) :=
            SemTreeCtx.allLines_of_plug ctx (hplug.symm ▸ hall)
          cases hsub : (findCentroidWalk t.size .hole t).2 with
          | axA L => exact False.elim (hdec.2.2.1 L hsub)
          | axB L => exact False.elim (hdec.2.2.2.1 L hsub)
          | unary L s =>
              rw [hsub] at hall_sub
              rw [DetCommProto.run_bind, hmem_oracle s.rootLine (hroot_comm s hall_sub.2)]
              have his_sub : (SemTree.unary L s).InternalSound p q r := by
                rw [← hsub]; exact semTreeCtx_internalSound_of_plug ctx (hplug.symm ▸ his)
              cases hs_val : s.rootLine p q r with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have ⟨hA, hB⟩ := ih s (hstep_fuel s.size (hdec.2.2.2.2.1 L s hsub))
                    hall_sub.2 p q r his_sub.1 hs_val
                  exact ⟨fun h => let ⟨L', h1, h2⟩ := hA h
                      ⟨L', by rw [← hplug, hsub]; exact semTree_hasAxA_of_plug _ ctx h1, h2⟩,
                    fun h => let ⟨L', h1, h2⟩ := hB h
                      ⟨L', by rw [← hplug, hsub]; exact semTree_hasAxB_of_plug _ ctx h1, h2⟩⟩
              | true =>
                  simp only [↓reduceIte]
                  have hL_true : L p q r = true := his_sub.2 hs_val
                  have hctx_ne : ctx ≠ .hole := by
                    intro hhole
                    have ht_eq : t = .unary L s := by rw [← hplug, hhole, hsub]; rfl
                    rw [ht_eq, SemTree.rootLine, hL_true] at hroot; cases hroot
                  have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                    simpa [ctx, hsub, SemTree.rootLine] using hdec.2.2.2.2.2.2 hctx_ne
                  have hall_p := SemTreeCtx.plug_allLines ctx (hplug.symm ▸ hall) (sub' := .axB L)
                    (show (SemTree.axB L).AllLines (fun L => HasSharedCommCost L c) from hall_sub.1)
                  have his_p := semTreeCtx_plug_internalSound ctx (hplug.symm ▸ his)
                    (show (SemTree.axB L).InternalSound p q r from trivial) (by rw [hsub]; rfl)
                  have hroot_p : (ctx.plug (.axB L)).rootLine p q r = false := by
                    rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                    exact hroot
                  have ⟨hA, hB⟩ := ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hall_p
                    p q r his_p hroot_p
                  refine ⟨fun h => let ⟨L', h1, h2⟩ := hA h
                      ⟨L', by rw [← hplug]; exact semTree_hasAxA_of_plug_axB _ L ctx h1, h2⟩,
                    fun h => ?_⟩
                  obtain ⟨L', h1, h2⟩ := hB h
                  have hne : L ≠ L' := by intro heq; subst heq; rw [hL_true] at h2; cases h2
                  exact ⟨L', by rw [← hplug]; exact semTree_hasAxB_of_plug_axB_ne L' L hne ctx h1,
                    h2⟩
          | binary L l r' =>
              rw [hsub] at hall_sub
              rw [DetCommProto.run_bind, hmem_oracle l.rootLine (hroot_comm l hall_sub.2.1)]
              have his_sub : (SemTree.binary L l r').InternalSound p q r := by
                rw [← hsub]; exact semTreeCtx_internalSound_of_plug ctx (hplug.symm ▸ his)
              have ⟨hsz_l, hsz_r⟩ := hdec.2.2.2.2.2.1 L l r' hsub
              cases hl_val : l.rootLine p q r with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  have ⟨hA, hB⟩ := ih l (hstep_fuel l.size hsz_l) hall_sub.2.1
                    p q r his_sub.1 hl_val
                  exact ⟨fun h => let ⟨L', h1, h2⟩ := hA h
                      ⟨L', by rw [← hplug, hsub]; exact semTree_hasAxA_of_plug _ ctx (Or.inl h1),
                        h2⟩,
                    fun h => let ⟨L', h1, h2⟩ := hB h
                      ⟨L', by rw [← hplug, hsub]; exact semTree_hasAxB_of_plug _ ctx (Or.inl h1),
                        h2⟩⟩
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [DetCommProto.run_bind, hmem_oracle r'.rootLine (hroot_comm r' hall_sub.2.2)]
                  cases hr_val : r'.rootLine p q r with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      have ⟨hA, hB⟩ := ih r' (hstep_fuel r'.size hsz_r) hall_sub.2.2
                        p q r his_sub.2.1 hr_val
                      exact ⟨fun h => let ⟨L', h1, h2⟩ := hA h
                          ⟨L', by rw [← hplug, hsub]
                                  exact semTree_hasAxA_of_plug _ ctx (Or.inr h1), h2⟩,
                        fun h => let ⟨L', h1, h2⟩ := hB h
                          ⟨L', by rw [← hplug, hsub]
                                  exact semTree_hasAxB_of_plug _ ctx (Or.inr h1), h2⟩⟩
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hL_true : L p q r = true := his_sub.2.2 hl_val hr_val
                      have hctx_ne : ctx ≠ .hole := by
                        intro hhole
                        have ht_eq : t = .binary L l r' := by rw [← hplug, hhole, hsub]; rfl
                        rw [ht_eq, SemTree.rootLine, hL_true] at hroot; cases hroot
                      have hsz_p : 3 * (ctx.plug (.axB L)).size ≤ 2 * t.size := by
                        simpa [ctx, hsub, SemTree.rootLine] using hdec.2.2.2.2.2.2 hctx_ne
                      have hall_p := SemTreeCtx.plug_allLines ctx (hplug.symm ▸ hall) (sub' := .axB L)
                        (show (SemTree.axB L).AllLines (fun L => HasSharedCommCost L c) from hall_sub.1)
                      have his_p := semTreeCtx_plug_internalSound ctx (hplug.symm ▸ his)
                        (show (SemTree.axB L).InternalSound p q r from trivial)
                        (by rw [hsub]; rfl)
                      have hroot_p : (ctx.plug (.axB L)).rootLine p q r = false := by
                        rw [SemTreeCtx.plug_rootLine_of_ne_hole ctx hctx_ne (.axB L) _, hplug]
                        exact hroot
                      have ⟨hA, hB⟩ := ih (ctx.plug (.axB L)) (hstep_fuel _ hsz_p) hall_p
                        p q r his_p hroot_p
                      refine ⟨fun h => let ⟨L', h1, h2⟩ := hA h
                          ⟨L', by rw [← hplug]; exact semTree_hasAxA_of_plug_axB _ L ctx h1, h2⟩,
                        fun h => ?_⟩
                      obtain ⟨L', h1, h2⟩ := hB h
                      have hne : L ≠ L' := by intro heq; subst heq; rw [hL_true] at h2; cases h2
                      exact ⟨L', by rw [← hplug]
                                    exact semTree_hasAxB_of_plug_axB_ne L' L hne ctx h1, h2⟩
  let fuel := 2 * (Nat.log 2 τ.size + 1)
  refine ⟨semTreeSharedCentroidProto oracle fuel τ.tree, ?_, fun p q r => ?_⟩
  · have hd := semTreeSharedCentroidProto_depth oracle c horacle_depth fuel τ.tree
    dsimp only [fuel] at hd ⊢
    have hmul : 2 * c * (2 * (Nat.log 2 τ.size + 1)) = 4 * c * (Nat.log 2 τ.size + 1) := by ring
    omega
  · have ⟨hA, hB⟩ := hmain fuel τ.tree (spira_fuel_sufficient τ.size) hcomm p q r
      (semTree_internalSound_of_valid p q r τ.valid) (τ.root_false p q r)
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · obtain ⟨L, hhas, hLF⟩ := hA hf
      cases hAp : P.A p q with
      | false => rfl
      | true => rw [SemTree.hasAxA_valid τ.valid hhas p q r hAp] at hLF; cases hLF
    · obtain ⟨L, hhas, hLF⟩ := hB ht
      cases hBp : P.B p r with
      | false => rfl
      | true => rw [SemTree.hasAxB_valid τ.valid hhas p q r hBp] at hLF; cases hLF

/-- A `c_ax`-bit monotone Karchmer–Wigderson resolver for an `A`-axiom `L`: given Alice's `(p₀, q)`
with `P.A p₀ q = true` and Bob's `(p₁, r)` with `P.B p₁ r = true` and `L p₁ q r = false`, outputs a
coordinate `i : Fin n` with `p₀ i = true ∧ p₁ i = false`. -/
def HasMonoKWLeafResolver {n : Nat} {α β : Type} (P : SplitPred n α β)
    (L : SemLine n α β) (c_ax : Nat) : Prop :=
  ∃ proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n),
    proto.depth ≤ c_ax ∧
    ∀ p₀ p₁ q r, P.A p₀ q = true → P.B p₁ r = true → L p₁ q r = false →
      p₀ (proto.run (p₀, q) (p₁, r)) = true ∧ p₁ (proto.run (p₀, q) (p₁, r)) = false

/-- Extract all positive shared `z`-variables appearing in clause `c`. -/
def clausePosZVars {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) : List (Fin nZ) :=
  c.filterMap fun l =>
    if h : nA + nB ≤ l.var.val then
      if l.sign then some ⟨l.var.val - (nA + nB), by omega⟩ else none
    else none

/-- Binary search protocol by Alice choosing a coordinate `i ∈ vs` satisfying `p₀ i = true`
in `Nat.clog 2 vs.length` bits (with `0` bits whenever `vs.length ≤ 1`!). -/
def aliceFindTrueCoord {n : Nat} {α β : Type} (default : Fin n) :
    List (Fin n) → DetCommProto (Assignment n × α) (Assignment n × β) (Fin n)
  | [] => .out default
  | [i] => .out i
  | a :: b :: rest =>
      let vs := a :: b :: rest
      let half := vs.length / 2
      let left := vs.take half
      let right := vs.drop half
      .alice (fun pq => left.any (fun i => pq.1 i))
        (aliceFindTrueCoord default right)
        (aliceFindTrueCoord default left)
termination_by vs => vs.length
decreasing_by
  all_goals
    simp only [List.length_drop, List.length_take, List.length_cons]
    omega

/-- Depth of `aliceFindTrueCoord` is at most `Nat.clog 2 vs.length`. -/
theorem aliceFindTrueCoord_depth {n : Nat} {α β : Type} (default : Fin n) (vs : List (Fin n)) :
    (aliceFindTrueCoord (α := α) (β := β) default vs).depth ≤ Nat.clog 2 vs.length := by
  induction hn : vs.length using Nat.strongRecOn generalizing vs with
  | ind m ih =>
      match vs with
      | [] => simp [aliceFindTrueCoord, DetCommProto.depth]
      | [i] => simp [aliceFindTrueCoord, DetCommProto.depth]
      | a :: b :: rest =>
          have hlen : (a :: b :: rest).length = rest.length + 2 := rfl
          rw [aliceFindTrueCoord]
          dsimp only [DetCommProto.depth]
          let half := (a :: b :: rest).length / 2
          let left := (a :: b :: rest).take half
          let right := (a :: b :: rest).drop half
          have hll : left.length < m := by
            dsimp only [left, half]; rw [List.length_take]; omega
          have hrl : right.length < m := by
            dsimp only [right, half]; rw [List.length_drop]; omega
          have h1 := ih left.length hll left rfl
          have h2 := ih right.length hrl right rfl
          have hclog : ∀ k, 2 ≤ m → k ≤ (m + 1) / 2 → Nat.clog 2 k + 1 ≤ Nat.clog 2 m := by
            intro k hm hk
            have hm1 : 1 < m := by omega
            rw [Nat.clog_of_one_lt (by decide) hm1]
            exact Nat.succ_le_succ (Nat.clog_mono_right 2 hk)
          have hl_le : left.length ≤ (m + 1) / 2 := by
            dsimp only [left, half]; rw [List.length_take]; omega
          have hr_le : right.length ≤ (m + 1) / 2 := by
            dsimp only [right, half]; rw [List.length_drop]; omega
          have hm2 : 2 ≤ m := by omega
          have hc1 := Nat.le_trans (Nat.succ_le_succ h1) (hclog _ hm2 hl_le)
          have hc2 := Nat.le_trans (Nat.succ_le_succ h2) (hclog _ hm2 hr_le)
          have hmax : max (aliceFindTrueCoord (α := α) (β := β) default right).depth
              (aliceFindTrueCoord (α := α) (β := β) default left).depth + 1 ≤ Nat.clog 2 m := by
            omega
          exact hmax

/-- Whenever some coordinate in `vs` is `true` under `p₀`, `aliceFindTrueCoord` returns a
coordinate `i ∈ vs` with `p₀ i = true`. -/
theorem aliceFindTrueCoord_spec {n : Nat} {α β : Type} (default : Fin n)
    (p₀ : Assignment n) (q : α) (pr : Assignment n × β) :
    ∀ (vs : List (Fin n)), (∃ i ∈ vs, p₀ i = true) →
      let out := (aliceFindTrueCoord (α := α) (β := β) default vs).run (p₀, q) pr
      out ∈ vs ∧ p₀ out = true := by
  intro vs
  induction hn : vs.length using Nat.strongRecOn generalizing vs with
  | ind m ih =>
      intro hex
      match vs with
      | [] => obtain ⟨_, h, _⟩ := hex; cases h
      | [i] =>
          obtain ⟨j, hj, hjp⟩ := hex
          obtain rfl := List.mem_singleton.mp hj
          rw [aliceFindTrueCoord]
          exact ⟨List.mem_singleton_self j, hjp⟩
      | a :: b :: rest =>
          let xs := a :: b :: rest
          have hxm : xs.length = m := hn
          have hxs2 : 2 ≤ xs.length := by simp [xs]
          let half := xs.length / 2
          let left := xs.take half
          let right := xs.drop half
          have hll : left.length < m := by
            dsimp only [left, half]; rw [List.length_take]; omega
          have hrl : right.length < m := by
            dsimp only [right, half]; rw [List.length_drop]; omega
          rw [aliceFindTrueCoord]
          dsimp only [DetCommProto.run]
          by_cases hany : left.any (fun i => p₀ i) = true
          · have hany' : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).any (fun i => p₀ i) =
                true := hany
            simp only [hany', ↓reduceIte]
            obtain ⟨i, hi, hip⟩ := List.any_eq_true.mp hany
            obtain ⟨hmem, htrue⟩ := ih left.length hll left rfl ⟨i, hi, hip⟩
            exact ⟨List.mem_of_mem_take hmem, htrue⟩
          · have hany' : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).any (fun i => p₀ i) =
                false := Bool.eq_false_iff.mpr hany
            simp only [hany', Bool.false_eq_true, ↓reduceIte]
            obtain ⟨i, hi, hip⟩ := hex
            have hi_r : i ∈ right := by
              have hsplit : a :: b :: rest = left ++ right := (List.take_append_drop half xs).symm
              rw [hsplit] at hi
              rcases List.mem_append.mp hi with hL | hR
              · have hfalse := List.any_eq_false.mp hany' i hL
                rw [hip] at hfalse; exact False.elim (hfalse rfl)
              · exact hR
            obtain ⟨hmem, htrue⟩ := ih right.length hrl right rfl ⟨i, hi_r, hip⟩
            exact ⟨List.mem_of_mem_drop hmem, htrue⟩

/-- Every `A`-clause `c` of a monotone `SplitCNF` (`S.zPosOnlyInA`) has a monotone KW leaf resolver
of depth `Nat.clog 2 (clausePosZVars c).length` (`0` bits when `c` has at most one `z`-literal!). -/
theorem splitCNF_clause_hasMonoKWLeafResolver {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (hnZ : 0 < nZ) {c : Clause (nA + nB + nZ)} (hc : c ∈ S.clausesA) :
    HasMonoKWLeafResolver (splitCNFToPred S) (clauseSemLine c)
      (Nat.clog 2 (clausePosZVars c).length) := by
  let vs := clausePosZVars c
  refine ⟨aliceFindTrueCoord ⟨0, hnZ⟩ vs, aliceFindTrueCoord_depth _ vs,
    fun p₀ p₁ q r hA _ hcF => ?_⟩
  have hcT : c.eval (splitAssign q r p₀) = true := by
    dsimp only [splitCNFToPred] at hA
    rw [← S.evalA_eq q r p₀] at hA
    exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hc
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp hcT
  have hcl_false : ∀ l' ∈ c, l'.eval (splitAssign q r p₁) = false :=
    fun l' hl' => Bool.eq_false_iff.mpr (List.any_eq_false.mp hcF l' hl')
  have hl_z : nA + nB ≤ l.var.val := by
    by_contra hlt
    have hny : isVarY nA nB nZ l.var = false := by
      have hAc := S.onlyXZ c hc
      have := List.all_eq_true.mp hAc l hl
      simpa using this
    have hltA : l.var.val < nA := by
      dsimp only [isVarY] at hny
      have : l.var.val < nA + nB := by omega
      simp only [decide_eq_true this, Bool.and_true, decide_eq_false_iff_not] at hny
      omega
    have heq : l.eval (splitAssign q r p₀) = l.eval (splitAssign q r p₁) := by
      simp only [Lit.eval, splitAssign, hltA, ↓reduceDIte]
    rw [heq, hcl_false l hl] at hlev; cases hlev
  have hl_sign : l.sign = true := hpos c hc l hl (decide_eq_true hl_z)
  let i₀ : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
  have hi₀_mem : i₀ ∈ vs := by
    dsimp only [vs, clausePosZVars]
    rw [List.mem_filterMap]
    exact ⟨l, hl, by simp [hl_z, hl_sign, i₀]⟩
  have hi₀_true : p₀ i₀ = true := by
    have hna : ¬(l.var.val < nA) := by omega
    have hnb : ¬(l.var.val < nA + nB) := by omega
    simpa [Lit.eval, splitAssign, hna, hnb, hl_sign, i₀] using hlev
  obtain ⟨hmem, htrue⟩ := aliceFindTrueCoord_spec ⟨0, hnZ⟩ p₀ q (p₁, r) vs ⟨i₀, hi₀_mem, hi₀_true⟩
  refine ⟨htrue, ?_⟩
  dsimp only [vs, clausePosZVars] at hmem ⊢
  rw [List.mem_filterMap] at hmem
  obtain ⟨l', hl', hsome⟩ := hmem
  split_ifs at hsome with hz' hs'
  · injection hsome with hi_eq
    have hf' := hcl_false l' hl'
    have hna : ¬(l'.var.val < nA) := by omega
    have hnb : ¬(l'.var.val < nA + nB) := by omega
    rw [← hi_eq]
    simpa [Lit.eval, splitAssign, hna, hnb, hs'] using hf'

/-- **Krajíček (1997) Theorem 5.1 (Monotone Karchmer–Wigderson Interpolation for Tree-Like
Semantic Proofs, `O(c · log S + c_ax)`):**
Every size-`S` tree-like semantic proof `τ` with line communication cost `≤ c` and `c_ax`-bit
monotone KW resolvers on its `A`-axioms compiles unconditionally into a deterministic protocol
solving the monotone Karchmer–Wigderson game `KW_m(U_A, V_B)` in at most
`4 * c * (Nat.log 2 S + 1) + c_ax` bits. -/
theorem krajicek_tree_monoKW_interp {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) (c c_ax : Nat)
    (hcomm : τ.tree.AllLines (fun L => HasCommCost L c))
    (hax : τ.tree.AllAxA (fun L => HasMonoKWLeafResolver P L c_ax))
    (hn : 0 < n) :
    ∃ proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n),
      proto.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) + c_ax ∧
      ∀ (p₀ p₁ : Assignment n) (q : α) (r : β),
        P.A p₀ q = true → P.B p₁ r = true →
        let i := proto.run (p₀, q) (p₁, r)
        p₀ i = true ∧ p₁ i = false := by
  classical
  obtain ⟨proto_ax, hd_ax, hfind⟩ := krajicek_tree_centroid_find_false_axiom τ c hcomm
  have hhas_axA : ∀ L, τ.tree.HasAxA L → HasMonoKWLeafResolver P L c_ax := by
    suffices ∀ t : SemTree n α β, t.AllAxA (fun L => HasMonoKWLeafResolver P L c_ax) →
        ∀ L, t.HasAxA L → HasMonoKWLeafResolver P L c_ax from this τ.tree hax
    intro t
    induction t with
    | axA L => intro h _ rfl; exact h
    | axB _ => intro _ _ h; cases h
    | unary _ s ih => intro h L hL; exact ih h L hL
    | binary _ l r ihl ihr =>
        intro ⟨hl, hr⟩ L hL
        exact hL.elim (ihl hl L) (ihr hr L)
  let resolve : SemLine n α β → DetCommProto (Assignment n × α) (Assignment n × β) (Fin n) :=
    fun L =>
      if h : HasMonoKWLeafResolver P L c_ax then Classical.choose h else .out ⟨0, hn⟩
  have hres_depth : ∀ L, (resolve L).depth ≤ c_ax := by
    intro L; dsimp only [resolve]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact Nat.zero_le c_ax
  let proto := (proto_ax.comap Prod.snd id).bind resolve
  refine ⟨proto, ?_, fun p₀ p₁ q r hA hB => ?_⟩
  · have h1 := DetCommProto.depth_bind_le (proto_ax.comap Prod.snd id) resolve c_ax hres_depth
    rw [DetCommProto.depth_comap] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right hd_ax c_ax)
  · dsimp only [proto]
    rw [DetCommProto.run_bind, DetCommProto.run_comap]
    dsimp only [id_eq]
    obtain ⟨hhas, hfalse⟩ := hfind p₁ q r hB
    have hres := hhas_axA _ hhas
    dsimp only [resolve]
    split_ifs
    exact (Classical.choose_spec hres).2 p₀ p₁ q r hA hB hfalse

end PNP.Krajicek97CommInterpCore
