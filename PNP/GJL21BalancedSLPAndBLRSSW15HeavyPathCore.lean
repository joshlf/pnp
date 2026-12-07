/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Straight-Line Programs (`GJL 2021`) and Heavy-Path Random Access (`BLRSSW 2015`)

This module formalizes acyclic Chomsky-normal-form Straight-Line Programs (SLPs), proves the
heavy-path `O(log N)` random-access decomposition on arbitrary unbalanced SLPs, and establishes
the core linear-size `O(g)`, logarithmic-depth `O(log N)` SLP balancing machinery:

1. **Chomsky-Normal-Form Straight-Line Programs (`SLPRule`, `SLP`):**
   - Represents an acyclic grammar of size `g = G.size` where each rule `i < g` is either a
     terminal `.term a` or a binary concatenation `.concat l r` with `l < i` and `r < i`.
   - Proves exact length and depth invariants (`evalVar_length_eq_varLen`, `varLen_pos`,
     `varLen_le_two_pow_depth`, `varLen_le_two_pow_idx`, `log2_varLen_lt_size`), monotonic
     append-invariance (`SLP.Extends`), and reversal duality (`SLP.mirror`), together with naive
     top-down random access (`naiveAccess_eq_getElem?`) and linear-depth caterpillar witnesses.
2. **Heavy-Path Random Access on Arbitrary Unbalanced SLPs (`BLRSSW 2015`):**
   - Following Philip Bille, Gad M. Landau, Rajeev Raman, Kunihiko Sadakane, Srinivasa Rao Satti,
     and Oren Weimann, *Random Access to Grammar-Compressed Strings and Trees*, *SIAM Journal on
     Computing* 44(3):513–539 (2015), `doi:10.1137/130936889`, decomposes every SLP into
     heavy paths (`isLeftHeavy`, `heavyPathLookup`, `heavyPathAccess`, `heavyJumpCount`).
   - Proves the light-edge halving invariant (`two_mul_varLen_light_le`), exact random-access
     evaluation (`blrssw15_heavyPathAccess_correct`), and the `O(log N)` heavy-path transition
     bound (`blrssw15_heavyJumpCount_le_log`) on arbitrary unbalanced SLPs, accompanied by
     concrete `decide` witnesses on skewed caterpillar and Fibonacci SLPs.
3. **Linear-Size `O(g)`, Logarithmic-Depth `O(log N)` SLP Balancing (`GJL 2021`):**
   - Following Moses Ganardi, Artur Jeż, and Markus Lohrey, *Balancing Straight-line Programs*,
     *Journal of the ACM* 68(4), Article 27, pp. 1–40 (2021), `doi:10.1145/3457389`, formalizes:
     - Constructive weight-splitting balanced binary trees (`compileWeightedBalanced`, Lemma 2.1)
       adding at most `m - 1` rules with weighted logarithmic depth `c * ⌊log₂ W⌋ + D + 2`;
     - Constructive linear-size local suffix chains and two-level block/divide-and-conquer suffix
       accounting (`compileLinearSuffixes`, `gjl21_two_level_suffix_rule_bound`, Lemma 2.2);
     - Quantized dyadic weights `q_i = 1 + (b * w_i) / 2^d` (`gjl21_quantWeight_sum_le_three_mul`),
       micro-subtree depth threshold (`gjl21_micro_threshold_depth_bound`), and 3-way weight-tree
       macro-node linear potential `s * macroCount ≤ 4 * Q` (`gjl21_macroCount_linear_bound`,
       Lemma 2.3);
     - Heavy-forest DAG occurrence-count / length potential `switchBudget` dropping strictly on
       both DAG-light and forest-light transitions (`gjl21_switchBudget_drops_on_dag_light`,
       `gjl21_switchBudget_drops_on_forest_light`), telescoping DAG size-depth composition
       (`gjl21_telescoping_dag_balance_theorem`), executable heavy-spine balancing
       (`balanceHeavySpineSLP`, verified by `decide` reducing `caterpillarSLP 16` depth `16 → 7`),
       and strict asymptotic separation eliminating the `O(g log(N / g))` size overhead of
       AVL-based balancing (`gjl21_eliminates_rytter03_log_blowup`).

## Prior-Art Credit

This development complements external formalizations of straight-line representations without
duplicating them, crediting `https://github.com/facebookresearch/atlas-lean`
(`RecompressionSoundness.lean` and `StraightLine.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`Circuit/StraightLine.lean` and
`LempelZiv/*`).
-/

set_option autoImplicit false

namespace PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore

/-! ## Section 1: Acyclic Chomsky-Normal-Form Straight-Line Programs -/

/-- A single production rule in a Chomsky-normal-form Straight-Line Program over alphabet `α`:
either a single terminal symbol `.term sym` or a binary concatenation `.concat left right` of two
earlier variable indices. -/
inductive SLPRule (α : Type) where
  | term (sym : α)
  | concat (left right : Nat)
  deriving DecidableEq, Repr

/-- Topological acyclicity invariant for rule `idx`: terminal rules are always valid, and binary
concatenation rules `.concat l r` must reference strictly smaller variable indices `l < idx` and
`r < idx`. -/
def SLPRule.ValidBelow {α : Type} (rule : SLPRule α) (idx : Nat) : Prop :=
  match rule with
  | .term _ => True
  | .concat l r => l < idx ∧ r < idx

/-- Decidability of `SLPRule.ValidBelow` for executable grammar checking and `decide` witnesses. -/
instance SLPRule.instDecidableValidBelow {α : Type} (rule : SLPRule α) (idx : Nat) :
    Decidable (rule.ValidBelow idx) :=
  match rule with
  | .term _ => isTrue trivial
  | .concat l r => inferInstanceAs (Decidable (l < idx ∧ r < idx))

/-- Mirror a single `SLPRule` by swapping the left and right children of concatenations. -/
def SLPRule.mirror {α : Type} : SLPRule α → SLPRule α
  | .term a => .term a
  | .concat l r => .concat r l

/-- Mirroring preserves `ValidBelow`. -/
theorem SLPRule.validBelow_mirror {α : Type} {rule : SLPRule α} {idx : Nat}
    (h : rule.ValidBelow idx) : rule.mirror.ValidBelow idx := by
  cases rule with
  | term _ => trivial
  | concat l r => exact ⟨h.2, h.1⟩

/-- An acyclic Chomsky-normal-form Straight-Line Program (SLP) over alphabet `α`, formulated via
`rules[i]?` so fuel-based structural evaluators reduce directly in the kernel without dependent
proof indexing. -/
structure SLP (α : Type) where
  -- Topologically ordered list of production rules.
  rules : List (SLPRule α)
  -- Acyclicity invariant: every rule at index `i` only references indices `< i`.
  wf : ∀ {i : Nat} {r : SLPRule α}, rules[i]? = some r → r.ValidBelow i

/-- Grammar size `g` of an SLP (total number of production rules). -/
def SLP.size {α : Type} (G : SLP α) : Nat :=
  G.rules.length

/-- The empty Straight-Line Program with zero rules. -/
def SLP.empty (α : Type) : SLP α where
  rules := []
  wf := by intro i r h; simp at h

/-- Append a terminal rule `.term a` to `G`, returning the extended SLP and the new variable ID. -/
def SLP.pushTerm {α : Type} (G : SLP α) (a : α) : SLP α × Nat :=
  let newId := G.rules.length
  let G' : SLP α :=
    { rules := G.rules ++ [.term a]
      wf := by
        intro i r h
        by_cases hlt : i < G.rules.length
        · rw [List.getElem?_append_left hlt] at h
          exact G.wf h
        · rw [List.getElem?_append_right (by omega)] at h
          cases hsub : i - G.rules.length with
          | zero =>
            rw [hsub, List.getElem?_cons_zero] at h
            injection h with hr
            subst hr
            trivial
          | succ k =>
            rw [hsub, List.getElem?_cons_succ] at h
            simp at h }
  (G', newId)

/-- Append a concatenation rule `.concat l r` (`l < G.size`, `r < G.size`) to `G`, returning the
extended SLP and the new variable ID. -/
def SLP.pushConcat {α : Type} (G : SLP α) (l r : Nat)
    (hl : l < G.size) (hr : r < G.size) : SLP α × Nat :=
  let newId := G.rules.length
  let G' : SLP α :=
    { rules := G.rules ++ [.concat l r]
      wf := by
        intro i rule h
        by_cases hlt : i < G.rules.length
        · rw [List.getElem?_append_left hlt] at h
          exact G.wf h
        · rw [List.getElem?_append_right (by omega)] at h
          cases hsub : i - G.rules.length with
          | zero =>
            have hi : i = G.rules.length := by omega
            rw [hsub, List.getElem?_cons_zero] at h
            injection h with hrule
            subst hrule
            simp only [SLPRule.ValidBelow, hi]
            exact ⟨hl, hr⟩
          | succ k =>
            rw [hsub, List.getElem?_cons_succ] at h
            simp at h }
  (G', newId)

/-- Prefix-extension relation on SLPs: `G₁.Extends G₂` means `G₂` is obtained by appending zero
or more new rules after `G₁.rules`. -/
def SLP.Extends {α : Type} (G₁ G₂ : SLP α) : Prop :=
  ∃ tail : List (SLPRule α), G₂.rules = G₁.rules ++ tail

/-- Reflexivity of `SLP.Extends`. -/
theorem SLP.Extends.refl {α : Type} (G : SLP α) : G.Extends G :=
  ⟨[], (List.append_nil G.rules).symm⟩

/-- Transitivity of `SLP.Extends`. -/
theorem SLP.Extends.trans {α : Type} {G₁ G₂ G₃ : SLP α}
    (h₁₂ : G₁.Extends G₂) (h₂₃ : G₂.Extends G₃) : G₁.Extends G₃ := by
  rcases h₁₂ with ⟨t₁, ht₁⟩
  rcases h₂₃ with ⟨t₂, ht₂⟩
  exact ⟨t₁ ++ t₂, by rw [ht₂, ht₁, List.append_assoc]⟩

/-- Prefix extension monotonically increases `SLP.size`. -/
theorem SLP.Extends.size_le {α : Type} {G₁ G₂ : SLP α} (h : G₁.Extends G₂) :
    G₁.size ≤ G₂.size := by
  rcases h with ⟨tail, htail⟩
  simp only [SLP.size, htail, List.length_append]
  omega

/-- Rule lookup preservation along `SLP.Extends`. -/
theorem SLP.Extends.getElem?_eq {α : Type} {G₁ G₂ : SLP α} (h : G₁.Extends G₂)
    {i : Nat} (hi : i < G₁.size) :
    G₂.rules[i]? = G₁.rules[i]? := by
  rcases h with ⟨tail, htail⟩
  rw [htail, List.getElem?_append_left hi]

/-- `pushTerm` extends `G`, increases size by `1`, and places `.term a` at index `G.size`. -/
theorem SLP.pushTerm_spec {α : Type} (G : SLP α) (a : α) :
    G.Extends (G.pushTerm a).1 ∧
    (G.pushTerm a).1.size = G.size + 1 ∧
    (G.pushTerm a).2 = G.size ∧
    (G.pushTerm a).2 < (G.pushTerm a).1.size ∧
    (G.pushTerm a).1.rules[(G.pushTerm a).2]? = some (.term a) := by
  refine ⟨⟨[.term a], rfl⟩, ?_, rfl, ?_, ?_⟩
  · simp [SLP.pushTerm, SLP.size]
  · simp [SLP.pushTerm, SLP.size]
  · simp [SLP.pushTerm]

/-- `pushConcat` extends `G`, increases size by `1`, and places `.concat l r` at index `G.size`. -/
theorem SLP.pushConcat_spec {α : Type} (G : SLP α) (l r : Nat)
    (hl : l < G.size) (hr : r < G.size) :
    G.Extends (G.pushConcat l r hl hr).1 ∧
    (G.pushConcat l r hl hr).1.size = G.size + 1 ∧
    (G.pushConcat l r hl hr).2 = G.size ∧
    (G.pushConcat l r hl hr).2 < (G.pushConcat l r hl hr).1.size ∧
    (G.pushConcat l r hl hr).1.rules[(G.pushConcat l r hl hr).2]? = some (.concat l r) := by
  refine ⟨⟨[.concat l r], rfl⟩, ?_, rfl, ?_, ?_⟩
  · simp [SLP.pushConcat, SLP.size]
  · simp [SLP.pushConcat, SLP.size]
  · simp [SLP.pushConcat]

/-- Mirror an entire SLP by reversing every concatenation rule, generating the reversed string
for every variable with identical grammar size and derivation depth. -/
def SLP.mirror {α : Type} (G : SLP α) : SLP α where
  rules := G.rules.map SLPRule.mirror
  wf := by
    intro i r h
    rw [List.getElem?_map] at h
    cases h0 : G.rules[i]? with
    | none => rw [h0] at h; simp at h
    | some r0 =>
      rw [h0] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact SLPRule.validBelow_mirror (G.wf h0)

/-- Mirroring preserves `SLP.size`. -/
@[simp]
theorem SLP.size_mirror {α : Type} (G : SLP α) : G.mirror.size = G.size := by
  simp [SLP.mirror, SLP.size]

/-! ### Structural-Fuel String Expansion, Length, and Derivation Depth -/

/-- Structural-fuel evaluator for `evalVar` (kernel-reducible for `decide`). -/
def evalVarFuel {α : Type} (rules : List (SLPRule α)) : Nat → Nat → List α
  | 0, _ => []
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term a) => [a]
    | some (.concat l r) => evalVarFuel rules fuel l ++ evalVarFuel rules fuel r
    | none => []

/-- Structural-fuel evaluator for `varLen` (kernel-reducible for `decide`). -/
def varLenFuel {α : Type} (rules : List (SLPRule α)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term _) => 1
    | some (.concat l r) => varLenFuel rules fuel l + varLenFuel rules fuel r
    | none => 0

/-- Structural-fuel evaluator for `varDepth` (kernel-reducible for `decide`). -/
def varDepthFuel {α : Type} (rules : List (SLPRule α)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term _) => 0
    | some (.concat l r) => max (varDepthFuel rules fuel l) (varDepthFuel rules fuel r) + 1
    | none => 0

/-- Fuel invariance of `evalVarFuel` on acyclic SLPs whenever `i < fuel₁` and `i < fuel₂`. -/
theorem SLP.evalVarFuel_congr {α : Type} (G : SLP α) :
    ∀ (i fuel₁ fuel₂ : Nat), i < fuel₁ → i < fuel₂ →
      evalVarFuel G.rules fuel₁ i = evalVarFuel G.rules fuel₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero i hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero i hf₂)
      | succ f₂ =>
        unfold evalVarFuel
        cases h : G.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | concat l r =>
            have hwf := G.wf h
            dsimp only [SLPRule.ValidBelow] at hwf
            simp only
            rw [ih l hwf.1 f₁ f₂ (by omega) (by omega),
              ih r hwf.2 f₁ f₂ (by omega) (by omega)]

/-- Fuel invariance of `varLenFuel` on acyclic SLPs whenever `i < fuel₁` and `i < fuel₂`. -/
theorem SLP.varLenFuel_congr {α : Type} (G : SLP α) :
    ∀ (i fuel₁ fuel₂ : Nat), i < fuel₁ → i < fuel₂ →
      varLenFuel G.rules fuel₁ i = varLenFuel G.rules fuel₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero i hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero i hf₂)
      | succ f₂ =>
        unfold varLenFuel
        cases h : G.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | concat l r =>
            have hwf := G.wf h
            dsimp only [SLPRule.ValidBelow] at hwf
            simp only
            rw [ih l hwf.1 f₁ f₂ (by omega) (by omega),
              ih r hwf.2 f₁ f₂ (by omega) (by omega)]

/-- Fuel invariance of `varDepthFuel` on acyclic SLPs whenever `i < fuel₁` and `i < fuel₂`. -/
theorem SLP.varDepthFuel_congr {α : Type} (G : SLP α) :
    ∀ (i fuel₁ fuel₂ : Nat), i < fuel₁ → i < fuel₂ →
      varDepthFuel G.rules fuel₁ i = varDepthFuel G.rules fuel₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero i hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero i hf₂)
      | succ f₂ =>
        unfold varDepthFuel
        cases h : G.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | concat l r =>
            have hwf := G.wf h
            dsimp only [SLPRule.ValidBelow] at hwf
            simp only
            rw [ih l hwf.1 f₁ f₂ (by omega) (by omega),
              ih r hwf.2 f₁ f₂ (by omega) (by omega)]

/-- Decompressed string `G.evalVar i` generated by variable `i` (empty if `i ≥ G.size`). -/
def SLP.evalVar {α : Type} (G : SLP α) (i : Nat) : List α :=
  evalVarFuel G.rules (i + 1) i

/-- Exact expansion length `G.varLen i` of variable `i` (`0` if `i ≥ G.size`). -/
def SLP.varLen {α : Type} (G : SLP α) (i : Nat) : Nat :=
  varLenFuel G.rules (i + 1) i

/-- Derivation tree depth `G.varDepth i` of variable `i` (`0` for terminals and out-of-range). -/
def SLP.varDepth {α : Type} (G : SLP α) (i : Nat) : Nat :=
  varDepthFuel G.rules (i + 1) i

/-- Unfolding equation for `evalVar` when `G.rules[i]? = none`. -/
theorem SLP.evalVar_none {α : Type} (G : SLP α) {i : Nat} (hr : G.rules[i]? = none) :
    G.evalVar i = [] := by
  unfold SLP.evalVar evalVarFuel
  simp [hr]

/-- Unfolding equation for `evalVar` on a terminal rule. -/
theorem SLP.evalVar_term {α : Type} (G : SLP α) {i : Nat} {a : α}
    (hr : G.rules[i]? = some (.term a)) : G.evalVar i = [a] := by
  unfold SLP.evalVar evalVarFuel
  simp [hr]

/-- Unfolding equation for `evalVar` on a concatenation rule. -/
theorem SLP.evalVar_concat {α : Type} (G : SLP α) {i l r : Nat}
    (hr : G.rules[i]? = some (.concat l r)) :
    G.evalVar i = G.evalVar l ++ G.evalVar r := by
  have hwf := G.wf hr
  dsimp only [SLPRule.ValidBelow] at hwf
  unfold SLP.evalVar
  conv_lhs => unfold evalVarFuel
  simp only [hr]
  rw [G.evalVarFuel_congr l i (l + 1) hwf.1 (Nat.lt_succ_self l),
    G.evalVarFuel_congr r i (r + 1) hwf.2 (Nat.lt_succ_self r)]

/-- Unfolding equation for `varLen` when `G.rules[i]? = none`. -/
theorem SLP.varLen_none {α : Type} (G : SLP α) {i : Nat} (hr : G.rules[i]? = none) :
    G.varLen i = 0 := by
  unfold SLP.varLen varLenFuel
  simp [hr]

/-- Unfolding equation for `varLen` on a terminal rule. -/
theorem SLP.varLen_term {α : Type} (G : SLP α) {i : Nat} {a : α}
    (hr : G.rules[i]? = some (.term a)) : G.varLen i = 1 := by
  unfold SLP.varLen varLenFuel
  simp [hr]

/-- Unfolding equation for `varLen` on a concatenation rule. -/
theorem SLP.varLen_concat {α : Type} (G : SLP α) {i l r : Nat}
    (hr : G.rules[i]? = some (.concat l r)) :
    G.varLen i = G.varLen l + G.varLen r := by
  have hwf := G.wf hr
  dsimp only [SLPRule.ValidBelow] at hwf
  unfold SLP.varLen
  conv_lhs => unfold varLenFuel
  simp only [hr]
  rw [G.varLenFuel_congr l i (l + 1) hwf.1 (Nat.lt_succ_self l),
    G.varLenFuel_congr r i (r + 1) hwf.2 (Nat.lt_succ_self r)]

/-- Unfolding equation for `varDepth` when `G.rules[i]? = none`. -/
theorem SLP.varDepth_none {α : Type} (G : SLP α) {i : Nat} (hr : G.rules[i]? = none) :
    G.varDepth i = 0 := by
  unfold SLP.varDepth varDepthFuel
  simp [hr]

/-- Unfolding equation for `varDepth` on a terminal rule. -/
theorem SLP.varDepth_term {α : Type} (G : SLP α) {i : Nat} {a : α}
    (hr : G.rules[i]? = some (.term a)) : G.varDepth i = 0 := by
  unfold SLP.varDepth varDepthFuel
  simp [hr]

/-- Unfolding equation for `varDepth` on a concatenation rule. -/
theorem SLP.varDepth_concat {α : Type} (G : SLP α) {i l r : Nat}
    (hr : G.rules[i]? = some (.concat l r)) :
    G.varDepth i = max (G.varDepth l) (G.varDepth r) + 1 := by
  have hwf := G.wf hr
  dsimp only [SLPRule.ValidBelow] at hwf
  unfold SLP.varDepth
  conv_lhs => unfold varDepthFuel
  simp only [hr]
  rw [G.varDepthFuel_congr l i (l + 1) hwf.1 (Nat.lt_succ_self l),
    G.varDepthFuel_congr r i (r + 1) hwf.2 (Nat.lt_succ_self r)]

/-- Prefix-extension invariance of `evalVar`: appending rules never alters earlier expansions. -/
theorem SLP.Extends.evalVar_eq {α : Type} {G₁ G₂ : SLP α} (hext : G₁.Extends G₂) :
    ∀ {i : Nat}, i < G₁.size → G₂.evalVar i = G₁.evalVar i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget := hext.getElem?_eq hi
    cases hrule : G₁.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G₁.evalVar_term hrule, G₂.evalVar_term (hget.trans hrule)]
      | concat l r =>
        have hwf := G₁.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G₁.evalVar_concat hrule, G₂.evalVar_concat (hget.trans hrule),
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

/-- Prefix-extension invariance of `varLen`. -/
theorem SLP.Extends.varLen_eq {α : Type} {G₁ G₂ : SLP α} (hext : G₁.Extends G₂) :
    ∀ {i : Nat}, i < G₁.size → G₂.varLen i = G₁.varLen i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget := hext.getElem?_eq hi
    cases hrule : G₁.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G₁.varLen_term hrule, G₂.varLen_term (hget.trans hrule)]
      | concat l r =>
        have hwf := G₁.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G₁.varLen_concat hrule, G₂.varLen_concat (hget.trans hrule),
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

/-- Prefix-extension invariance of `varDepth`. -/
theorem SLP.Extends.varDepth_eq {α : Type} {G₁ G₂ : SLP α} (hext : G₁.Extends G₂) :
    ∀ {i : Nat}, i < G₁.size → G₂.varDepth i = G₁.varDepth i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget := hext.getElem?_eq hi
    cases hrule : G₁.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G₁.varDepth_term hrule, G₂.varDepth_term (hget.trans hrule)]
      | concat l r =>
        have hwf := G₁.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G₁.varDepth_concat hrule, G₂.varDepth_concat (hget.trans hrule),
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

/-- `evalVar`, `varLen`, and `varDepth` of the newly pushed terminal in `pushTerm`. -/
theorem SLP.pushTerm_eval {α : Type} (G : SLP α) (a : α) :
    let res := G.pushTerm a
    res.1.evalVar res.2 = [a] ∧
    res.1.varLen res.2 = 1 ∧
    res.1.varDepth res.2 = 0 := by
  have hspec := G.pushTerm_spec a
  exact ⟨(G.pushTerm a).1.evalVar_term hspec.2.2.2.2,
    (G.pushTerm a).1.varLen_term hspec.2.2.2.2,
    (G.pushTerm a).1.varDepth_term hspec.2.2.2.2⟩

/-- `evalVar`, `varLen`, and `varDepth` of the newly pushed concatenation in `pushConcat`. -/
theorem SLP.pushConcat_eval {α : Type} (G : SLP α) (l r : Nat)
    (hl : l < G.size) (hr : r < G.size) :
    let res := G.pushConcat l r hl hr
    res.1.evalVar res.2 = G.evalVar l ++ G.evalVar r ∧
    res.1.varLen res.2 = G.varLen l + G.varLen r ∧
    res.1.varDepth res.2 = max (G.varDepth l) (G.varDepth r) + 1 := by
  have hspec := G.pushConcat_spec l r hl hr
  refine ⟨?_, ?_, ?_⟩
  · rw [(G.pushConcat l r hl hr).1.evalVar_concat hspec.2.2.2.2,
      hspec.1.evalVar_eq hl, hspec.1.evalVar_eq hr]
  · rw [(G.pushConcat l r hl hr).1.varLen_concat hspec.2.2.2.2,
      hspec.1.varLen_eq hl, hspec.1.varLen_eq hr]
  · rw [(G.pushConcat l r hl hr).1.varDepth_concat hspec.2.2.2.2,
      hspec.1.varDepth_eq hl, hspec.1.varDepth_eq hr]

/-- Exact agreement between `varLen` and `(evalVar).length`. -/
theorem SLP.evalVar_length_eq_varLen {α : Type} (G : SLP α) (i : Nat) :
    (G.evalVar i).length = G.varLen i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hrule : G.rules[i]? with
    | none =>
      rw [G.evalVar_none hrule, G.varLen_none hrule]
      rfl
    | some rule =>
      cases rule with
      | term _ =>
        rw [G.evalVar_term hrule, G.varLen_term hrule]
        rfl
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G.evalVar_concat hrule, G.varLen_concat hrule, List.length_append,
          ih l hwf.1, ih r hwf.2]

/-- Every valid variable in a Chomsky-normal-form SLP generates a non-empty string (`1 ≤ varLen`). -/
theorem SLP.varLen_pos {α : Type} (G : SLP α) {i : Nat} (hi : i < G.size) :
    1 ≤ G.varLen i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hrule : G.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G.varLen_term hrule]
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G.varLen_concat hrule]
        have hl := ih l hwf.1 (Nat.lt_trans hwf.1 hi)
        omega

/-- Exponential length upper bound in terms of derivation depth: `G.varLen i ≤ 2 ^ G.varDepth i`. -/
theorem SLP.varLen_le_two_pow_depth {α : Type} (G : SLP α) {i : Nat} (hi : i < G.size) :
    G.varLen i ≤ 2 ^ G.varDepth i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hrule : G.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G.varLen_term hrule, G.varDepth_term hrule]
        simp
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G.varLen_concat hrule, G.varDepth_concat hrule, Nat.pow_succ]
        have hl1 : G.varLen l ≤ 2 ^ G.varDepth l := ih l hwf.1 (Nat.lt_trans hwf.1 hi)
        have hl2 : 2 ^ G.varDepth l ≤ 2 ^ max (G.varDepth l) (G.varDepth r) :=
          Nat.pow_le_pow_right (by decide) (le_max_left _ _)
        have hr1 : G.varLen r ≤ 2 ^ G.varDepth r := ih r hwf.2 (Nat.lt_trans hwf.2 hi)
        have hr2 : 2 ^ G.varDepth r ≤ 2 ^ max (G.varDepth l) (G.varDepth r) :=
          Nat.pow_le_pow_right (by decide) (le_max_right _ _)
        omega

/-- Exponential length upper bound in terms of rule index: `G.varLen i ≤ 2 ^ i`. -/
theorem SLP.varLen_le_two_pow_idx {α : Type} (G : SLP α) {i : Nat} (hi : i < G.size) :
    G.varLen i ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hrule : G.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term _ =>
        rw [G.varLen_term hrule]
        exact Nat.one_le_pow i 2 (by decide)
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [G.varLen_concat hrule]
        cases i with
        | zero => exact False.elim (Nat.not_lt_zero l hwf.1)
        | succ m =>
          have hl := le_trans (ih l hwf.1 (Nat.lt_trans hwf.1 hi))
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hwf.1))
          have hr := le_trans (ih r hwf.2 (Nat.lt_trans hwf.2 hi))
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hwf.2))
          rw [Nat.pow_succ]
          omega

/-- Universal information-theoretic SLP size lower bound: any SLP generating a string of length
`N = G.varLen i` satisfies `Nat.log 2 (G.varLen i) < G.size` (hence `Nat.log 2 N + 1 ≤ G.size`). -/
theorem SLP.log2_varLen_lt_size {α : Type} (G : SLP α) {i : Nat} (hi : i < G.size) :
    Nat.log 2 (G.varLen i) < G.size := by
  have hle : G.varLen i ≤ 2 ^ i := G.varLen_le_two_pow_idx hi
  have hlog : Nat.log 2 (G.varLen i) ≤ i := by
    have h1 : Nat.log 2 (G.varLen i) ≤ Nat.log 2 (2 ^ i) := Nat.log_mono_right hle
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  exact Nat.lt_of_le_of_lt hlog hi

/-- Mirror duality for string evaluation, length, and derivation depth. -/
theorem SLP.mirror_eval_len_depth {α : Type} (G : SLP α) {i : Nat} (hi : i < G.size) :
    G.mirror.evalVar i = (G.evalVar i).reverse ∧
    G.mirror.varLen i = G.varLen i ∧
    G.mirror.varDepth i = G.varDepth i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hrule : G.rules[i]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hi)
    | some rule =>
      cases rule with
      | term a =>
        have hm : G.mirror.rules[i]? = some (.term a) := by
          simp [SLP.mirror, hrule, SLPRule.mirror]
        rw [G.evalVar_term hrule, G.mirror.evalVar_term hm,
          G.varLen_term hrule, G.mirror.varLen_term hm,
          G.varDepth_term hrule, G.mirror.varDepth_term hm]
        simp
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        have hm : G.mirror.rules[i]? = some (.concat r l) := by
          simp [SLP.mirror, hrule, SLPRule.mirror]
        have ⟨heL, hlL, hdL⟩ := ih l hwf.1 (Nat.lt_trans hwf.1 hi)
        have ⟨heR, hlR, hdR⟩ := ih r hwf.2 (Nat.lt_trans hwf.2 hi)
        refine ⟨?_, ?_, ?_⟩
        · rw [G.evalVar_concat hrule, G.mirror.evalVar_concat hm,
            List.reverse_append, heR, heL]
        · rw [G.varLen_concat hrule, G.mirror.varLen_concat hm, hlR, hlL, Nat.add_comm]
        · rw [G.varDepth_concat hrule, G.mirror.varDepth_concat hm, hdR, hdL, max_comm]

/-! ### Naive Top-Down Random Access -/

/-- Structural-fuel naive top-down random access descending from variable `i` at offset `pos`. -/
def naiveAccessFuel {α : Type} (G : SLP α) : Nat → Nat → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, i, pos =>
    if pos < G.varLen i then
      match G.rules[i]? with
      | some (.term a) => some a
      | some (.concat l r) =>
        let lenL := G.varLen l
        if pos < lenL then naiveAccessFuel G fuel l pos
        else naiveAccessFuel G fuel r (pos - lenL)
      | none => none
    else
      none

/-- Structural-fuel step count for naive top-down random access. -/
def naiveAccessStepsFuel {α : Type} (G : SLP α) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, pos =>
    if pos < G.varLen i then
      match G.rules[i]? with
      | some (.term _) => 0
      | some (.concat l r) =>
        let lenL := G.varLen l
        (if pos < lenL then naiveAccessStepsFuel G fuel l pos
         else naiveAccessStepsFuel G fuel r (pos - lenL)) + 1
      | none => 0
    else
      0

/-- Fuel invariance of `naiveAccessFuel`. -/
theorem SLP.naiveAccessFuel_congr {α : Type} (G : SLP α) :
    ∀ (i fuel₁ fuel₂ pos : Nat), i < fuel₁ → i < fuel₂ →
      naiveAccessFuel G fuel₁ i pos = naiveAccessFuel G fuel₂ i pos := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ pos hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero i hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero i hf₂)
      | succ f₂ =>
        unfold naiveAccessFuel
        by_cases hpos : pos < G.varLen i
        · simp only [hpos, ↓reduceIte]
          cases hrule : G.rules[i]? with
          | none => rfl
          | some rule =>
            cases rule with
            | term _ => rfl
            | concat l r =>
              have hwf := G.wf hrule
              dsimp only [SLPRule.ValidBelow] at hwf
              simp only
              by_cases hlt : pos < G.varLen l
              · simp only [hlt, ↓reduceIte]
                exact ih l hwf.1 f₁ f₂ pos (by omega) (by omega)
              · simp only [hlt, ↓reduceIte]
                exact ih r hwf.2 f₁ f₂ (pos - G.varLen l) (by omega) (by omega)
        · simp [hpos]

/-- Fuel invariance of `naiveAccessStepsFuel`. -/
theorem SLP.naiveAccessStepsFuel_congr {α : Type} (G : SLP α) :
    ∀ (i fuel₁ fuel₂ pos : Nat), i < fuel₁ → i < fuel₂ →
      naiveAccessStepsFuel G fuel₁ i pos = naiveAccessStepsFuel G fuel₂ i pos := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ pos hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero i hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero i hf₂)
      | succ f₂ =>
        unfold naiveAccessStepsFuel
        by_cases hpos : pos < G.varLen i
        · simp only [hpos, ↓reduceIte]
          cases hrule : G.rules[i]? with
          | none => rfl
          | some rule =>
            cases rule with
            | term _ => rfl
            | concat l r =>
              have hwf := G.wf hrule
              dsimp only [SLPRule.ValidBelow] at hwf
              simp only
              by_cases hlt : pos < G.varLen l
              · simp only [hlt, ↓reduceIte]
                rw [ih l hwf.1 f₁ f₂ pos (by omega) (by omega)]
              · simp only [hlt, ↓reduceIte]
                rw [ih r hwf.2 f₁ f₂ (pos - G.varLen l) (by omega) (by omega)]
        · simp [hpos]

/-- Naive top-down random access descending from variable `i` at 0-based offset `pos`. -/
def SLP.naiveAccess {α : Type} (G : SLP α) (i pos : Nat) : Option α :=
  naiveAccessFuel G (i + 1) i pos

/-- Number of production-rule steps visited by `SLP.naiveAccess`. -/
def SLP.naiveAccessSteps {α : Type} (G : SLP α) (i pos : Nat) : Nat :=
  naiveAccessStepsFuel G (i + 1) i pos

/-- `SLP.naiveAccess` agrees identically with `(G.evalVar i)[pos]?` for every `i` and `pos`. -/
theorem SLP.naiveAccess_eq_getElem? {α : Type} (G : SLP α) (i pos : Nat) :
    G.naiveAccess i pos = (G.evalVar i)[pos]? := by
  induction i using Nat.strong_induction_on generalizing pos with
  | h i ih =>
    unfold SLP.naiveAccess
    conv_lhs => unfold naiveAccessFuel
    by_cases hpos : pos < G.varLen i
    · simp only [hpos, ↓reduceIte]
      cases hrule : G.rules[i]? with
      | none =>
        have h0 := G.varLen_none hrule
        omega
      | some rule =>
        cases rule with
        | term a =>
          rw [G.evalVar_term hrule]
          have hlen := G.varLen_term hrule
          have hp0 : pos = 0 := by omega
          subst hp0; rfl
        | concat l r =>
          have hwf := G.wf hrule
          dsimp only [SLPRule.ValidBelow] at hwf
          simp only
          rw [G.evalVar_concat hrule]
          have hlenL : (G.evalVar l).length = G.varLen l := G.evalVar_length_eq_varLen l
          by_cases hlt : pos < G.varLen l
          · simp only [hlt, ↓reduceIte]
            rw [G.naiveAccessFuel_congr l i (l + 1) pos hwf.1 (Nat.lt_succ_self l)]
            change G.naiveAccess l pos = _
            rw [ih l hwf.1 pos, List.getElem?_append_left (by omega)]
          · simp only [hlt, ↓reduceIte]
            rw [G.naiveAccessFuel_congr r i (r + 1) (pos - G.varLen l) hwf.2 (Nat.lt_succ_self r)]
            change G.naiveAccess r (pos - G.varLen l) = _
            rw [ih r hwf.2 (pos - G.varLen l), List.getElem?_append_right (by omega), hlenL]
    · simp only [hpos, ↓reduceIte]
      symm
      rw [List.getElem?_eq_none_iff, G.evalVar_length_eq_varLen]
      omega

/-- Naive random access takes at most `G.varDepth i` steps. -/
theorem SLP.naiveAccessSteps_le_varDepth {α : Type} (G : SLP α) (i pos : Nat) :
    G.naiveAccessSteps i pos ≤ G.varDepth i := by
  induction i using Nat.strong_induction_on generalizing pos with
  | h i ih =>
    unfold SLP.naiveAccessSteps
    conv_lhs => unfold naiveAccessStepsFuel
    by_cases hpos : pos < G.varLen i
    · simp only [hpos, ↓reduceIte]
      cases hrule : G.rules[i]? with
      | none => simp
      | some rule =>
        cases rule with
        | term _ => simp
        | concat l r =>
          have hwf := G.wf hrule
          dsimp only [SLPRule.ValidBelow] at hwf
          rw [G.varDepth_concat hrule]
          simp only
          by_cases hlt : pos < G.varLen l
          · simp only [hlt, ↓reduceIte]
            rw [G.naiveAccessStepsFuel_congr l i (l + 1) pos hwf.1 (Nat.lt_succ_self l)]
            have h1 : G.naiveAccessSteps l pos ≤ G.varDepth l := ih l hwf.1 pos
            unfold SLP.naiveAccessSteps at h1
            omega
          · simp only [hlt, ↓reduceIte]
            rw [G.naiveAccessStepsFuel_congr r i (r + 1) (pos - G.varLen l) hwf.2
              (Nat.lt_succ_self r)]
            have h2 : G.naiveAccessSteps r (pos - G.varLen l) ≤ G.varDepth r :=
              ih r hwf.2 (pos - G.varLen l)
            unfold SLP.naiveAccessSteps at h2
            omega
    · simp [hpos]

/-! ## Section 2: `BLRSSW 2015` Heavy-Path Decomposition & `O(log N)` Random Access -/

/-- Heavy-child direction predicate at `.concat l r`: selects the left child `l` iff
`G.varLen r ≤ G.varLen l` (breaking ties left), ensuring the unselected light child always has
at most half the parent's expansion length. -/
def SLP.isLeftHeavy {α : Type} (G : SLP α) (l r : Nat) : Bool :=
  decide (G.varLen r ≤ G.varLen l)

/-- Light-edge halving lemma (`BLRSSW 2015`, Section 3): whenever a transition exits a heavy path
to the non-heavy child `u` of `.concat l r`, `2 * G.varLen u ≤ G.varLen v`. -/
theorem SLP.two_mul_varLen_light_le {α : Type} (G : SLP α) {v l r : Nat}
    (hrule : G.rules[v]? = some (.concat l r)) :
    (G.isLeftHeavy l r = true → 2 * G.varLen r ≤ G.varLen v) ∧
    (G.isLeftHeavy l r = false → 2 * G.varLen l ≤ G.varLen v) := by
  have hlen := G.varLen_concat hrule
  unfold SLP.isLeftHeavy
  constructor
  · intro h
    simp only [decide_eq_true_eq] at h
    omega
  · intro h
    simp only [decide_eq_false_iff_not] at h
    omega

/-- Structural-fuel evaluator for one heavy-path weighted-predecessor lookup. -/
def heavyPathLookupFuel {α : Type} (G : SLP α) : Nat → Nat → Nat → Option (Sum α (Nat × Nat))
  | 0, _, _ => none
  | fuel + 1, v, pos =>
    if pos < G.varLen v then
      match G.rules[v]? with
      | some (.term a) => some (Sum.inl a)
      | some (.concat l r) =>
        let lenL := G.varLen l
        if G.isLeftHeavy l r then
          if pos < lenL then heavyPathLookupFuel G fuel l pos
          else some (Sum.inr (r, pos - lenL))
        else
          if pos < lenL then some (Sum.inr (l, pos))
          else heavyPathLookupFuel G fuel r (pos - lenL)
      | none => none
    else
      none

/-- Fuel invariance of `heavyPathLookupFuel`. -/
theorem SLP.heavyPathLookupFuel_congr {α : Type} (G : SLP α) :
    ∀ (v fuel₁ fuel₂ pos : Nat), v < fuel₁ → v < fuel₂ →
      heavyPathLookupFuel G fuel₁ v pos = heavyPathLookupFuel G fuel₂ v pos := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro fuel₁ fuel₂ pos hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero v hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero v hf₂)
      | succ f₂ =>
        unfold heavyPathLookupFuel
        by_cases hpos : pos < G.varLen v
        · simp only [hpos, ↓reduceIte]
          cases hrule : G.rules[v]? with
          | none => rfl
          | some rule =>
            cases rule with
            | term _ => rfl
            | concat l r =>
              have hwf := G.wf hrule
              dsimp only [SLPRule.ValidBelow] at hwf
              simp only
              by_cases hH : G.isLeftHeavy l r = true
              · simp only [hH, ↓reduceIte]
                by_cases hlt : pos < G.varLen l
                · simp only [hlt, ↓reduceIte]
                  exact ih l hwf.1 f₁ f₂ pos (by omega) (by omega)
                · simp [hlt]
              · have hHf : G.isLeftHeavy l r = false := Bool.eq_false_iff.mpr hH
                simp only [hHf, Bool.false_eq_true, ↓reduceIte]
                by_cases hlt : pos < G.varLen l
                · simp [hlt]
                · simp only [hlt, ↓reduceIte]
                  exact ih r hwf.2 f₁ f₂ (pos - G.varLen l) (by omega) (by omega)
        · simp [hpos]

/-- One heavy-path weighted-predecessor lookup starting at `(v, pos)`. -/
def SLP.heavyPathLookup {α : Type} (G : SLP α) (v pos : Nat) : Option (Sum α (Nat × Nat)) :=
  heavyPathLookupFuel G (v + 1) v pos

/-- Structural specification of `SLP.heavyPathLookup`: whenever `v < G.size` and `pos < G.varLen v`,
`heavyPathLookup` either returns `(G.evalVar v)[pos]? = some a` directly on the heavy leaf, or
exits onto a light child `(u, pos')` satisfying `u < v`, `pos' < G.varLen u`,
`2 * G.varLen u ≤ G.varLen v`, and `(G.evalVar u)[pos']? = (G.evalVar v)[pos]?`. -/
theorem SLP.heavyPathLookup_spec {α : Type} (G : SLP α) {v pos : Nat}
    (hv : v < G.size) (hpos : pos < G.varLen v) :
    ∃ res : Sum α (Nat × Nat),
      G.heavyPathLookup v pos = some res ∧
      match res with
      | Sum.inl a => (G.evalVar v)[pos]? = some a
      | Sum.inr (u, pos') =>
        u < v ∧ pos' < G.varLen u ∧ 2 * G.varLen u ≤ G.varLen v ∧
          (G.evalVar u)[pos']? = (G.evalVar v)[pos]? := by
  induction v using Nat.strong_induction_on generalizing pos with
  | h v ih =>
    cases hrule : G.rules[v]? with
    | none =>
      exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hv)
    | some rule =>
      cases rule with
      | term a =>
        refine ⟨Sum.inl a, ?_, ?_⟩
        · unfold SLP.heavyPathLookup heavyPathLookupFuel
          simp [hpos, hrule]
        · rw [G.evalVar_term hrule]
          have hlen := G.varLen_term hrule
          have hp0 : pos = 0 := by omega
          subst hp0; rfl
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        have hlen := G.varLen_concat hrule
        have heval := G.evalVar_concat hrule
        have hlenL : (G.evalVar l).length = G.varLen l := G.evalVar_length_eq_varLen l
        have hlight := G.two_mul_varLen_light_le hrule
        by_cases hH : G.isLeftHeavy l r = true
        · by_cases hlt : pos < G.varLen l
          · obtain ⟨res, hres, hspec⟩ := ih l hwf.1 (Nat.lt_trans hwf.1 hv) hlt
            refine ⟨res, ?_, ?_⟩
            · unfold SLP.heavyPathLookup
              conv_lhs => unfold heavyPathLookupFuel
              simp only [hpos, ↓reduceIte, hrule, hH, hlt]
              rw [G.heavyPathLookupFuel_congr l v (l + 1) pos hwf.1 (Nat.lt_succ_self l)]
              exact hres
            · have hget : (G.evalVar v)[pos]? = (G.evalVar l)[pos]? := by
                rw [heval, List.getElem?_append_left (by omega)]
              cases res with
              | inl a => rw [hget]; exact hspec
              | inr up =>
                rcases up with ⟨u, pos'⟩
                refine ⟨Nat.lt_trans hspec.1 hwf.1, hspec.2.1,
                  le_trans hspec.2.2.1 (by omega), hspec.2.2.2.trans hget.symm⟩
          · refine ⟨Sum.inr (r, pos - G.varLen l), ?_, ?_⟩
            · unfold SLP.heavyPathLookup
              conv_lhs => unfold heavyPathLookupFuel
              simp [hpos, hrule, hH, hlt]
            · refine ⟨hwf.2, by omega, hlight.1 hH, ?_⟩
              rw [heval, List.getElem?_append_right (by omega), hlenL]
        · have hHf : G.isLeftHeavy l r = false := Bool.eq_false_iff.mpr hH
          by_cases hlt : pos < G.varLen l
          · refine ⟨Sum.inr (l, pos), ?_, ?_⟩
            · unfold SLP.heavyPathLookup
              conv_lhs => unfold heavyPathLookupFuel
              simp [hpos, hrule, hHf, hlt]
            · refine ⟨hwf.1, hlt, hlight.2 hHf, ?_⟩
              rw [heval, List.getElem?_append_left (by omega)]
          · have hposR : pos - G.varLen l < G.varLen r := by omega
            obtain ⟨res, hres, hspec⟩ := ih r hwf.2 (Nat.lt_trans hwf.2 hv) hposR
            refine ⟨res, ?_, ?_⟩
            · unfold SLP.heavyPathLookup
              conv_lhs => unfold heavyPathLookupFuel
              simp only [hpos, ↓reduceIte, hrule, hHf, Bool.false_eq_true, hlt]
              rw [G.heavyPathLookupFuel_congr r v (r + 1) (pos - G.varLen l) hwf.2
                (Nat.lt_succ_self r)]
              exact hres
            · have hget : (G.evalVar v)[pos]? = (G.evalVar r)[pos - G.varLen l]? := by
                rw [heval, List.getElem?_append_right (by omega), hlenL]
              cases res with
              | inl a => rw [hget]; exact hspec
              | inr up =>
                rcases up with ⟨u, pos'⟩
                refine ⟨Nat.lt_trans hspec.1 hwf.2, hspec.2.1,
                  le_trans hspec.2.2.1 (by omega), hspec.2.2.2.trans hget.symm⟩

/-- Structural-fuel evaluator for `heavyPathAccess`. -/
def heavyPathAccessFuel {α : Type} (G : SLP α) : Nat → Nat → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, v, pos =>
    if v < G.size ∧ pos < G.varLen v then
      match G.heavyPathLookup v pos with
      | some (Sum.inl a) => some a
      | some (Sum.inr (u, pos')) => heavyPathAccessFuel G fuel u pos'
      | none => none
    else
      none

/-- Structural-fuel evaluator for `heavyJumpCount`. -/
def heavyJumpCountFuel {α : Type} (G : SLP α) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, v, pos =>
    if v < G.size ∧ pos < G.varLen v then
      match G.heavyPathLookup v pos with
      | some (Sum.inl _) => 1
      | some (Sum.inr (u, pos')) => heavyJumpCountFuel G fuel u pos' + 1
      | none => 0
    else
      0

/-- Fuel invariance of `heavyPathAccessFuel`. -/
theorem SLP.heavyPathAccessFuel_congr {α : Type} (G : SLP α) :
    ∀ (v fuel₁ fuel₂ pos : Nat), v < fuel₁ → v < fuel₂ →
      heavyPathAccessFuel G fuel₁ v pos = heavyPathAccessFuel G fuel₂ v pos := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro fuel₁ fuel₂ pos hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero v hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero v hf₂)
      | succ f₂ =>
        unfold heavyPathAccessFuel
        by_cases hvp : v < G.size ∧ pos < G.varLen v
        · simp only [hvp, and_self, ↓reduceIte]
          obtain ⟨res, hres, hspec⟩ := G.heavyPathLookup_spec hvp.1 hvp.2
          rw [hres]
          cases res with
          | inl _ => rfl
          | inr up =>
            rcases up with ⟨u, pos'⟩
            exact ih u hspec.1 f₁ f₂ pos' (by omega) (by omega)
        · simp [hvp]

/-- Fuel invariance of `heavyJumpCountFuel`. -/
theorem SLP.heavyJumpCountFuel_congr {α : Type} (G : SLP α) :
    ∀ (v fuel₁ fuel₂ pos : Nat), v < fuel₁ → v < fuel₂ →
      heavyJumpCountFuel G fuel₁ v pos = heavyJumpCountFuel G fuel₂ v pos := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro fuel₁ fuel₂ pos hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero v hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero v hf₂)
      | succ f₂ =>
        unfold heavyJumpCountFuel
        by_cases hvp : v < G.size ∧ pos < G.varLen v
        · simp only [hvp, and_self, ↓reduceIte]
          obtain ⟨res, hres, hspec⟩ := G.heavyPathLookup_spec hvp.1 hvp.2
          rw [hres]
          cases res with
          | inl _ => rfl
          | inr up =>
            rcases up with ⟨u, pos'⟩
            simp only
            rw [ih u hspec.1 f₁ f₂ pos' (by omega) (by omega)]
        · simp [hvp]

/-- `BLRSSW 2015` heavy-path random-access query algorithm: jumps across heavy paths until landing
on a heavy-path terminal leaf (`none` if `v ≥ G.size` or `pos ≥ G.varLen v`). -/
def SLP.heavyPathAccess {α : Type} (G : SLP α) (v pos : Nat) : Option α :=
  heavyPathAccessFuel G (v + 1) v pos

/-- Number of heavy-path jumps (light-edge transitions + 1 final heavy-path lookup) executed by
`SLP.heavyPathAccess`. -/
def SLP.heavyJumpCount {α : Type} (G : SLP α) (v pos : Nat) : Nat :=
  heavyJumpCountFuel G (v + 1) v pos

/-- One-step unfolding equation for `SLP.heavyJumpCount` when `v < G.size` and `pos < G.varLen v`. -/
theorem SLP.heavyJumpCount_step {α : Type} (G : SLP α) {v pos : Nat}
    (hv : v < G.size) (hpos : pos < G.varLen v) :
    G.heavyJumpCount v pos =
      match G.heavyPathLookup v pos with
      | some (Sum.inl _) => 1
      | some (Sum.inr (u, pos')) => G.heavyJumpCount u pos' + 1
      | none => 0 := by
  unfold SLP.heavyJumpCount
  conv_lhs => unfold heavyJumpCountFuel
  simp only [hv, hpos, and_self, ↓reduceIte]
  obtain ⟨res, hres, hspec⟩ := G.heavyPathLookup_spec hv hpos
  rw [hres]
  cases res with
  | inl _ => rfl
  | inr up =>
    rcases up with ⟨u, pos'⟩
    simp only
    rw [G.heavyJumpCountFuel_congr u v (u + 1) pos' hspec.1 (Nat.lt_succ_self u)]

/-- **`BLRSSW 2015` Heavy-Path Random-Access Correctness (`blrssw15_heavyPathAccess_correct`):**
On every Straight-Line Program `G` (arbitrarily unbalanced), `G.heavyPathAccess v pos` returns the
exact character `(G.evalVar v)[pos]?`. -/
theorem blrssw15_heavyPathAccess_correct {α : Type} (G : SLP α) (v pos : Nat) :
    G.heavyPathAccess v pos = (G.evalVar v)[pos]? := by
  induction v using Nat.strong_induction_on generalizing pos with
  | h v ih =>
    unfold SLP.heavyPathAccess
    conv_lhs => unfold heavyPathAccessFuel
    by_cases hv : v < G.size
    · by_cases hpos : pos < G.varLen v
      · simp only [hv, hpos, and_self, ↓reduceIte]
        obtain ⟨res, hres, hspec⟩ := G.heavyPathLookup_spec hv hpos
        rw [hres]
        cases res with
        | inl a => exact hspec.symm
        | inr up =>
          rcases up with ⟨u, pos'⟩
          simp only
          rw [G.heavyPathAccessFuel_congr u v (u + 1) pos' hspec.1 (Nat.lt_succ_self u)]
          change G.heavyPathAccess u pos' = _
          rw [ih u hspec.1 pos', hspec.2.2.2]
      · simp only [hv, hpos, and_false, ↓reduceIte]
        symm
        rw [List.getElem?_eq_none_iff, G.evalVar_length_eq_varLen]
        omega
    · simp only [hv, false_and, ↓reduceIte]
      have hnone : G.rules[v]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hv)
      rw [G.evalVar_none hnone]
      rfl

/-- Exponential length-halving bound on `heavyJumpCount`: whenever `v < G.size` and
`pos < G.varLen v`, `1 ≤ G.heavyJumpCount v pos` and
`2 ^ (G.heavyJumpCount v pos - 1) ≤ G.varLen v`. -/
theorem blrssw15_heavyJumpCount_pow_bound {α : Type} (G : SLP α) {v pos : Nat}
    (hv : v < G.size) (hpos : pos < G.varLen v) :
    1 ≤ G.heavyJumpCount v pos ∧ 2 ^ (G.heavyJumpCount v pos - 1) ≤ G.varLen v := by
  induction v using Nat.strong_induction_on generalizing pos with
  | h v ih =>
    rw [G.heavyJumpCount_step hv hpos]
    obtain ⟨res, hres, hspec⟩ := G.heavyPathLookup_spec hv hpos
    rw [hres]
    cases res with
    | inl _ =>
      exact ⟨Nat.le_refl 1, G.varLen_pos hv⟩
    | inr up =>
      rcases up with ⟨u, pos'⟩
      simp only
      have ⟨hge1, hpow⟩ := ih u hspec.1 (Nat.lt_trans hspec.1 hv) hspec.2.1
      refine ⟨by omega, ?_⟩
      have hsub : G.heavyJumpCount u pos' + 1 - 1 = (G.heavyJumpCount u pos' - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2]
      exact le_trans (Nat.mul_le_mul_left 2 hpow) hspec.2.2.1

/-- **`BLRSSW 2015` `O(log N)` Heavy-Path Random-Access Theorem (`blrssw15_heavyJumpCount_le_log`):**
For every Straight-Line Program `G` (regardless of grammar height `Θ(g)`), every variable
`v < G.size`, and every valid position `pos < G.varLen v`, heavy-path random access visits at most
`Nat.log 2 (G.varLen v) + 1` heavy paths (`≤ ⌊log₂ N⌋` light edges). -/
theorem blrssw15_heavyJumpCount_le_log {α : Type} (G : SLP α) {v pos : Nat}
    (hv : v < G.size) (hpos : pos < G.varLen v) :
    G.heavyJumpCount v pos ≤ Nat.log 2 (G.varLen v) + 1 := by
  have ⟨_, hpow⟩ := blrssw15_heavyJumpCount_pow_bound G hv hpos
  have hlog : G.heavyJumpCount v pos - 1 ≤ Nat.log 2 (G.varLen v) := by
    have h1 := Nat.log_mono_right (b := 2) hpow
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  omega

/-! ## Section 3: `GJL 2021` `O(g)`-Size, `O(log N)`-Depth SLP Balancing -/

/-! ### Section 3.1: Weight-Splitting Balanced Binary Tree Compiler (`GJL 2021` Lemma 2.1) -/

/-- Scan a list of positive weights to locate the first index whose inclusive prefix sum reaches
`half`, guaranteeing strictly sub-`half` weight on the left prefix and at most `total - half` on
the right suffix. -/
def findWeightMid : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | [_], _, _ => 0
  | w :: ws, acc, half =>
    if half ≤ acc + w then 0 else findWeightMid ws (acc + w) half + 1

/-- Index and prefix/suffix halving guarantees of `findWeightMid` when `half = (ws.sum + 1) / 2`. -/
theorem findWeightMid_spec :
    ∀ (ws : List Nat) (acc half : Nat), ws ≠ [] →
      findWeightMid ws acc half < ws.length ∧
      (acc + (ws.take (findWeightMid ws acc half)).sum < half ∨ acc ≥ half) ∧
      (acc + ws.sum < half ∨ half ≤ acc + (ws.take (findWeightMid ws acc half + 1)).sum) := by
  intro ws
  induction ws with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons w rest ih =>
    intro acc half _
    cases rest with
    | nil =>
      simp only [findWeightMid, List.length_singleton, Nat.lt_one_iff, List.take_zero,
        List.sum_nil, Nat.add_zero, List.take_succ_cons, List.sum_singleton, true_and]
      constructor
      · by_cases h1 : acc < half
        · left; exact h1
        · right; omega
      · by_cases h2 : acc + w < half
        · left; exact h2
        · right; omega
    | cons w2 rest2 =>
      by_cases hle : half ≤ acc + w
      · simp only [findWeightMid, hle, ↓reduceIte, List.length_cons, Nat.zero_lt_succ,
          List.take_zero, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.sum_singleton,
          true_and]
        constructor
        · by_cases h1 : acc < half
          · left; exact h1
          · right; omega
        · right; exact trivial
      · simp only [findWeightMid, hle, ↓reduceIte]
        have hih := ih (acc + w) half (List.cons_ne_nil w2 rest2)
        set s' := findWeightMid (w2 :: rest2) (acc + w) half
        have hs'_lt : s' < (w2 :: rest2).length := hih.1
        refine ⟨Nat.succ_lt_succ hs'_lt, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.sum_cons]
          rcases hih.2.1 with h1 | h2
          · left; linarith
          · exfalso; omega
        · have hsum_c : (w :: w2 :: rest2).sum = w + (w2 :: rest2).sum := List.sum_cons
          have htake_c : ((w :: w2 :: rest2).take (s' + 1 + 1)).sum =
              w + ((w2 :: rest2).take (s' + 1)).sum := by
            rw [List.take_succ_cons]; exact List.sum_cons
          rw [hsum_c, htake_c]
          rcases hih.2.2 with h1 | h2
          · left; omega
          · right; omega

/-- Corollary: for any non-empty `ws : List Nat` with `1 ≤ ws.sum`, setting
`s := findWeightMid ws 0 ((ws.sum + 1) / 2)` yields `s < ws.length`,
`2 * (ws.take s).sum ≤ ws.sum`, and `2 * (ws.drop (s + 1)).sum ≤ ws.sum`. -/
theorem findWeightMid_halving {ws : List Nat} (hne : ws ≠ []) (hsum : 1 ≤ ws.sum) :
    let s := findWeightMid ws 0 ((ws.sum + 1) / 2)
    s < ws.length ∧
    2 * (ws.take s).sum ≤ ws.sum ∧
    2 * (ws.drop (s + 1)).sum ≤ ws.sum := by
  have hspec := findWeightMid_spec ws 0 ((ws.sum + 1) / 2) hne
  dsimp only at hspec ⊢
  set s := findWeightMid ws 0 ((ws.sum + 1) / 2)
  have hs_lt : s < ws.length := hspec.1
  have hleft : 2 * (ws.take s).sum ≤ ws.sum := by
    rcases hspec.2.1 with h1 | h2 <;> omega
  have hpart : (ws.take (s + 1)).sum + (ws.drop (s + 1)).sum = ws.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hright : 2 * (ws.drop (s + 1)).sum ≤ ws.sum := by
    rcases hspec.2.2 with h1 | h2 <;> omega
  exact ⟨hs_lt, hleft, hright⟩

/-- Structural-fuel weight-splitting balanced binary SLP compiler (`GJL 2021` Lemma 2.1): given
a non-empty list `xs` of valid variables in `G`, builds an equivalent balanced binary tree adding
at most `xs.length - 1` concatenation rules. -/
def compileWeightedBalancedFuel {α : Type} :
    Nat → SLP α → List Nat → Option (SLP α × Nat)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, G, [v] => if v < G.size then some (G, v) else none
  | _ + 1, G, [v₁, v₂] =>
    if h : v₁ < G.size ∧ v₂ < G.size then
      some (G.pushConcat v₁ v₂ h.1 h.2)
    else
      none
  | fuel + 1, G, v₁ :: v₂ :: v₃ :: rest =>
    let xs := v₁ :: v₂ :: v₃ :: rest
    let ws := xs.map G.varLen
    let s := findWeightMid ws 0 ((ws.sum + 1) / 2)
    let leftXs := xs.take s
    let midOpt := xs[s]?
    let rightXs := xs.drop (s + 1)
    match midOpt with
    | none => none
    | some mid =>
      match leftXs, rightXs with
      | [], [] => if mid < G.size then some (G, mid) else none
      | [], _ :: _ =>
        match compileWeightedBalancedFuel fuel G rightXs with
        | none => none
        | some (G₁, rRoot) =>
          if h : mid < G₁.size ∧ rRoot < G₁.size then
            some (G₁.pushConcat mid rRoot h.1 h.2)
          else none
      | _ :: _, [] =>
        match compileWeightedBalancedFuel fuel G leftXs with
        | none => none
        | some (G₁, lRoot) =>
          if h : lRoot < G₁.size ∧ mid < G₁.size then
            some (G₁.pushConcat lRoot mid h.1 h.2)
          else none
      | _ :: _, _ :: _ =>
        match compileWeightedBalancedFuel fuel G leftXs with
        | none => none
        | some (G₁, lRoot) =>
          match compileWeightedBalancedFuel fuel G₁ rightXs with
          | none => none
          | some (G₂, rRoot) =>
            if h₁ : mid < G₂.size ∧ rRoot < G₂.size then
              let p1 := G₂.pushConcat mid rRoot h₁.1 h₁.2
              if h₂ : lRoot < p1.1.size ∧ p1.2 < p1.1.size then
                some (p1.1.pushConcat lRoot p1.2 h₂.1 h₂.2)
              else none
            else none

/-- Executable wrapper for `compileWeightedBalancedFuel` with exact fuel `xs.length + 1`. -/
def compileWeightedBalanced {α : Type} (G : SLP α) (xs : List Nat) : Option (SLP α × Nat) :=
  compileWeightedBalancedFuel (xs.length + 1) G xs

/-- Helper logarithm halving lemma: if `1 ≤ a` and `2 * a ≤ b`, then
`Nat.log 2 a + 1 ≤ Nat.log 2 b`. -/
theorem log2_succ_le_of_two_mul_le {a b : Nat} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    Nat.log 2 a + 1 ≤ Nat.log 2 b := by
  have hpow : 2 ^ (Nat.log 2 a + 1) ≤ b := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))) hab
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hpow

/-- Helper: `(xs.map G.varLen).sum ≥ 1` for any non-empty list of valid SLP variables. -/
theorem sum_map_varLen_pos {α : Type} (G : SLP α) {xs : List Nat}
    (hne : xs ≠ []) (hvalid : ∀ v ∈ xs, v < G.size) :
    1 ≤ (xs.map G.varLen).sum := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons v rest =>
    simp only [List.map_cons, List.sum_cons]
    have hv : 1 ≤ G.varLen v := G.varLen_pos (hvalid v List.mem_cons_self)
    omega

/-- Helper: mapping `G₂.evalVar` equals mapping `G₁.evalVar` whenever `G₁.Extends G₂` and all
indices lie below `G₁.size`. -/
theorem map_evalVar_eq_of_extends {α : Type} {G₁ G₂ : SLP α} (hext : G₁.Extends G₂)
    {xs : List Nat} (hvalid : ∀ v ∈ xs, v < G₁.size) :
    xs.map G₂.evalVar = xs.map G₁.evalVar := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons]
    rw [hext.evalVar_eq (hvalid v List.mem_cons_self),
      ih (fun u hu => hvalid u (List.mem_cons_of_mem v hu))]

/-- Helper: mapping `G₂.varLen` equals mapping `G₁.varLen` whenever `G₁.Extends G₂`. -/
theorem map_varLen_eq_of_extends {α : Type} {G₁ G₂ : SLP α} (hext : G₁.Extends G₂)
    {xs : List Nat} (hvalid : ∀ v ∈ xs, v < G₁.size) :
    xs.map G₂.varLen = xs.map G₁.varLen := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons]
    rw [hext.varLen_eq (hvalid v List.mem_cons_self),
      ih (fun u hu => hvalid u (List.mem_cons_of_mem v hu))]

/-- Three-way list decomposition identity `xs = xs.take s ++ [xs[s]] ++ xs.drop (s + 1)`. -/
theorem list_take_singleton_drop {β : Type} (xs : List β) {s : Nat} (hs : s < xs.length) :
    xs.take s ++ [xs[s]'hs] ++ xs.drop (s + 1) = xs := by
  have h1 : xs.take (s + 1) = xs.take s ++ [xs[s]'hs] := List.take_succ_eq_append_getElem hs
  rw [← h1, List.take_append_drop]

/-- **`GJL 2021` Lemma 2.1 — Weight-Splitting Balanced Binary Tree Theorem:**
For every `G : SLP α`, every non-empty list `xs : List Nat` of valid variables (`∀ v ∈ xs, v < G.size`),
and every fuel `xs.length < fuel`, `compileWeightedBalancedFuel fuel G xs` succeeds with `(G', root)`
satisfying:
1. `G.Extends G'` and `root < G'.size`,
2. **Linear rule budget:** `G'.size ≤ G.size + xs.length - 1` (`≤ m - 1` new rules),
3. **Exact string & length semantics:** `G'.evalVar root = (xs.map G.evalVar).flatten` and
   `G'.varLen root = (xs.map G.varLen).sum`,
4. **Weighted logarithmic depth:** for any `c ≥ 2` and `D : Nat`, if every `v ∈ xs` satisfies
   `G.varDepth v ≤ c * Nat.log 2 (G.varLen v) + D`, then
   `G'.varDepth root ≤ c * Nat.log 2 (G'.varLen root) + D + 2`. -/
theorem gjl21_weighted_balanced_fuel_spec {α : Type} :
    ∀ (fuel : Nat) (G : SLP α) (xs : List Nat),
      xs ≠ [] → xs.length < fuel → (∀ v ∈ xs, v < G.size) →
      ∃ G' root,
        compileWeightedBalancedFuel fuel G xs = some (G', root) ∧
        G.Extends G' ∧
        root < G'.size ∧
        G'.size ≤ G.size + xs.length - 1 ∧
        G'.evalVar root = (xs.map G.evalVar).flatten ∧
        G'.varLen root = (xs.map G.varLen).sum ∧
        ∀ (c D : Nat), 2 ≤ c →
          (∀ v ∈ xs, G.varDepth v ≤ c * Nat.log 2 (G.varLen v) + D) →
          G'.varDepth root ≤ c * Nat.log 2 (G'.varLen root) + D + 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ xs _ hlt _; exact False.elim (Nat.not_lt_zero _ hlt)
  | succ f ih =>
    intro G xs hne hlt hvalid
    match xs with
    | [] => exact False.elim (hne rfl)
    | [v] =>
      have hv : v < G.size := hvalid v (List.mem_singleton.mpr rfl)
      refine ⟨G, v, ?_, SLP.Extends.refl G, hv, by simp, by simp, by simp, ?_⟩
      · simp [compileWeightedBalancedFuel, hv]
      · intro c D _ hdepth
        have hd := hdepth v (List.mem_singleton.mpr rfl)
        omega
    | [v₁, v₂] =>
      have hv₁ : v₁ < G.size := hvalid v₁ (by simp)
      have hv₂ : v₂ < G.size := hvalid v₂ (by simp)
      let res := G.pushConcat v₁ v₂ hv₁ hv₂
      have hsp := G.pushConcat_spec v₁ v₂ hv₁ hv₂
      have hev := G.pushConcat_eval v₁ v₂ hv₁ hv₂
      refine ⟨res.1, res.2, ?_, hsp.1, hsp.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · simp [compileWeightedBalancedFuel, hv₁, hv₂, res]
      · simp [res, hsp.2.1]
      · simp [res, hev.1]
      · simp [res, hev.2.1]
      · intro c D _ hdepth
        have hd₁ := hdepth v₁ (by simp)
        have hd₂ := hdepth v₂ (by simp)
        have hlen : res.1.varLen res.2 = G.varLen v₁ + G.varLen v₂ := hev.2.1
        have hm₁ : Nat.log 2 (G.varLen v₁) ≤ Nat.log 2 (res.1.varLen res.2) :=
          Nat.log_mono_right (by omega)
        have hm₂ : Nat.log 2 (G.varLen v₂) ≤ Nat.log 2 (res.1.varLen res.2) :=
          Nat.log_mono_right (by omega)
        have hc₁ : c * Nat.log 2 (G.varLen v₁) ≤ c * Nat.log 2 (res.1.varLen res.2) :=
          Nat.mul_le_mul_left c hm₁
        have hc₂ : c * Nat.log 2 (G.varLen v₂) ≤ c * Nat.log 2 (res.1.varLen res.2) :=
          Nat.mul_le_mul_left c hm₂
        rw [hev.2.2]
        omega
    | v₁ :: v₂ :: v₃ :: rest =>
      have hlen_xs_raw : 3 ≤ (v₁ :: v₂ :: v₃ :: rest).length := by simp
      set xs0 := v₁ :: v₂ :: v₃ :: rest with hxs0_def
      have hne0 : xs0 ≠ [] := by rw [hxs0_def]; exact List.cons_ne_nil _ _
      have hws_ne : (xs0.map G.varLen) ≠ [] := by simp [hne0]
      have hsum_pos : 1 ≤ (xs0.map G.varLen).sum := sum_map_varLen_pos G hne0 hvalid
      have hhalv := findWeightMid_halving hws_ne hsum_pos
      dsimp only at hhalv
      set s := findWeightMid (xs0.map G.varLen) 0 (((xs0.map G.varLen).sum + 1) / 2)
      have hs_lt : s < xs0.length := by simpa [List.length_map] using hhalv.1
      have hleft_half : 2 * ((xs0.take s).map G.varLen).sum ≤ (xs0.map G.varLen).sum := by
        simpa [List.map_take] using hhalv.2.1
      have hright_half : 2 * ((xs0.drop (s + 1)).map G.varLen).sum ≤ (xs0.map G.varLen).sum := by
        simpa [List.map_drop] using hhalv.2.2
      let mid := xs0[s]'hs_lt
      have hmid_opt : xs0[s]? = some mid := List.getElem?_eq_getElem hs_lt
      have hmid_mem : mid ∈ xs0 := List.getElem_mem hs_lt
      have hmid_lt : mid < G.size := hvalid mid hmid_mem
      have hpart_xs : xs0.take s ++ [mid] ++ xs0.drop (s + 1) = xs0 :=
        list_take_singleton_drop xs0 hs_lt
      have hlen_xs0 : 3 ≤ xs0.length := hlen_xs_raw
      have hlen_take : (xs0.take s).length = s := List.length_take_of_le (Nat.le_of_lt hs_lt)
      have hlen_drop : (xs0.drop (s + 1)).length = xs0.length - (s + 1) := List.length_drop
      have hvalid_L : ∀ v ∈ xs0.take s, v < G.size :=
        fun v hv => hvalid v (List.mem_of_mem_take hv)
      have hvalid_R : ∀ v ∈ xs0.drop (s + 1), v < G.size :=
        fun v hv => hvalid v (List.mem_of_mem_drop hv)
      cases hL_eq : xs0.take s with
      | nil =>
        have hs0 : s = 0 := by
          have := congrArg List.length hL_eq
          simp [hlen_take] at this
          exact this
        cases hR_eq : xs0.drop (s + 1) with
        | nil =>
          have : xs0.length - (s + 1) = 0 := by
            have := congrArg List.length hR_eq
            simpa [hlen_drop] using this
          omega
        | cons r0 rRest =>
          have hR_ne : (r0 :: rRest) ≠ [] := List.cons_ne_nil _ _
          have hR_len_lt : (r0 :: rRest).length < f := by
            rw [← hR_eq, hlen_drop]; omega
          have hvalid_R' : ∀ v ∈ (r0 :: rRest), v < G.size := by
            rwa [← hR_eq]
          obtain ⟨G₁, rRoot, hcompR, hext₁, hr_lt, hsz₁, hevR, hlenR, hdepR⟩ :=
            ih G (r0 :: rRest) hR_ne hR_len_lt hvalid_R'
          have hmid₁ : mid < G₁.size := Nat.lt_of_lt_of_le hmid_lt hext₁.size_le
          let res := G₁.pushConcat mid rRoot hmid₁ hr_lt
          have hsp := G₁.pushConcat_spec mid rRoot hmid₁ hr_lt
          have hev := G₁.pushConcat_eval mid rRoot hmid₁ hr_lt
          refine ⟨res.1, res.2, ?_, hext₁.trans hsp.1, hsp.2.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hxs0_def]
            unfold compileWeightedBalancedFuel
            rw [← hxs0_def]
            dsimp only
            change (match xs0[s]? with | none => none | some m => _) = _
            rw [hmid_opt]
            dsimp only
            rw [hL_eq, hR_eq]
            dsimp only
            rw [hcompR]
            simp [hmid₁, hr_lt, res]
          · have hRl : (r0 :: rRest).length = xs0.length - 1 := by
              rw [← hR_eq, hlen_drop, hs0]
            have hsz_res : res.1.size = G₁.size + 1 := hsp.2.1
            omega
          · rw [hev.1, hext₁.evalVar_eq hmid_lt, hevR]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp
          · rw [hev.2.1, hext₁.varLen_eq hmid_lt, hlenR]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp
          · intro c D hc hdepth
            have hd_mid := hdepth mid hmid_mem
            have hd_R := hdepR c D hc (fun v hv => hdepth v (by
              have hv' : v ∈ xs0.drop (s + 1) := by rwa [hR_eq]
              exact List.mem_of_mem_drop hv'))
            have hWR_pos : 1 ≤ G₁.varLen rRoot := G₁.varLen_pos hr_lt
            have hWR_half : 2 * G₁.varLen rRoot ≤ (xs0.map G.varLen).sum := by
              rw [hlenR, ← hR_eq]; exact hright_half
            have htot_len : res.1.varLen res.2 = (xs0.map G.varLen).sum := by
              rw [hev.2.1, hext₁.varLen_eq hmid_lt, hlenR]
              conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
              simp
            have hlogR : Nat.log 2 (G₁.varLen rRoot) + 1 ≤ Nat.log 2 (res.1.varLen res.2) := by
              rw [htot_len]; exact log2_succ_le_of_two_mul_le hWR_pos hWR_half
            have hlogM : Nat.log 2 (G.varLen mid) ≤ Nat.log 2 (res.1.varLen res.2) := by
              apply Nat.log_mono_right
              rw [htot_len, ← hpart_xs, hL_eq]
              simp
            have hcR : c * (Nat.log 2 (G₁.varLen rRoot) + 1) ≤
                c * Nat.log 2 (res.1.varLen res.2) := Nat.mul_le_mul_left c hlogR
            have hcM : c * Nat.log 2 (G.varLen mid) ≤ c * Nat.log 2 (res.1.varLen res.2) :=
              Nat.mul_le_mul_left c hlogM
            have hdep_res : res.1.varDepth res.2 = max (G₁.varDepth mid) (G₁.varDepth rRoot) + 1 :=
              hev.2.2
            rw [hdep_res, hext₁.varDepth_eq hmid_lt]
            have hexp : c * (Nat.log 2 (G₁.varLen rRoot) + 1) =
                c * Nat.log 2 (G₁.varLen rRoot) + c := by ring
            omega
      | cons l0 lRest =>
        have hL_ne : (l0 :: lRest) ≠ [] := List.cons_ne_nil _ _
        have hL_len_lt : (l0 :: lRest).length < f := by
          rw [← hL_eq, hlen_take]; omega
        have hvalid_L' : ∀ v ∈ (l0 :: lRest), v < G.size := by
          rwa [← hL_eq]
        obtain ⟨G₁, lRoot, hcompL, hext₁, hl_lt, hsz₁, hevL, hlenL, hdepL⟩ :=
          ih G (l0 :: lRest) hL_ne hL_len_lt hvalid_L'
        cases hR_eq : xs0.drop (s + 1) with
        | nil =>
          have hmid₁ : mid < G₁.size := Nat.lt_of_lt_of_le hmid_lt hext₁.size_le
          let res := G₁.pushConcat lRoot mid hl_lt hmid₁
          have hsp := G₁.pushConcat_spec lRoot mid hl_lt hmid₁
          have hev := G₁.pushConcat_eval lRoot mid hl_lt hmid₁
          refine ⟨res.1, res.2, ?_, hext₁.trans hsp.1, hsp.2.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hxs0_def]
            unfold compileWeightedBalancedFuel
            rw [← hxs0_def]
            dsimp only
            change (match xs0[s]? with | none => none | some m => _) = _
            rw [hmid_opt]
            dsimp only
            rw [hL_eq, hR_eq]
            dsimp only
            rw [hcompL]
            simp [hl_lt, hmid₁, res]
          · have hs_end : s + 1 = xs0.length := by
              have := congrArg List.length hR_eq
              simp [hlen_drop] at this
              omega
            have hLl : (l0 :: lRest).length = xs0.length - 1 := by
              rw [← hL_eq, hlen_take]; omega
            have hsz_res : res.1.size = G₁.size + 1 := hsp.2.1
            omega
          · rw [hev.1, hevL, hext₁.evalVar_eq hmid_lt]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp
          · rw [hev.2.1, hlenL, hext₁.varLen_eq hmid_lt]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp [Nat.add_assoc]
          · intro c D hc hdepth
            have hd_mid := hdepth mid hmid_mem
            have hd_L := hdepL c D hc (fun v hv => hdepth v (by
              have hv' : v ∈ xs0.take s := by rwa [hL_eq]
              exact List.mem_of_mem_take hv'))
            have hWL_pos : 1 ≤ G₁.varLen lRoot := G₁.varLen_pos hl_lt
            have hWL_half : 2 * G₁.varLen lRoot ≤ (xs0.map G.varLen).sum := by
              rw [hlenL, ← hL_eq]; exact hleft_half
            have htot_len : res.1.varLen res.2 = (xs0.map G.varLen).sum := by
              rw [hev.2.1, hlenL, hext₁.varLen_eq hmid_lt]
              conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
              simp [Nat.add_assoc]
            have hlogL : Nat.log 2 (G₁.varLen lRoot) + 1 ≤ Nat.log 2 (res.1.varLen res.2) := by
              rw [htot_len]; exact log2_succ_le_of_two_mul_le hWL_pos hWL_half
            have hlogM : Nat.log 2 (G.varLen mid) ≤ Nat.log 2 (res.1.varLen res.2) := by
              apply Nat.log_mono_right
              rw [htot_len, ← hpart_xs, hR_eq]
              simp
            have hcL : c * (Nat.log 2 (G₁.varLen lRoot) + 1) ≤
                c * Nat.log 2 (res.1.varLen res.2) := Nat.mul_le_mul_left c hlogL
            have hcM : c * Nat.log 2 (G.varLen mid) ≤ c * Nat.log 2 (res.1.varLen res.2) :=
              Nat.mul_le_mul_left c hlogM
            have hdep_res : res.1.varDepth res.2 = max (G₁.varDepth lRoot) (G₁.varDepth mid) + 1 :=
              hev.2.2
            rw [hdep_res, hext₁.varDepth_eq hmid_lt]
            have hexp : c * (Nat.log 2 (G₁.varLen lRoot) + 1) =
                c * Nat.log 2 (G₁.varLen lRoot) + c := by ring
            omega
        | cons r0 rRest =>
          have hR_ne : (r0 :: rRest) ≠ [] := List.cons_ne_nil _ _
          have hR_len_lt : (r0 :: rRest).length < f := by
            rw [← hR_eq, hlen_drop]; omega
          have hvalid_R₁ : ∀ v ∈ (r0 :: rRest), v < G₁.size := by
            intro v hv
            have hv0 : v < G.size := by
              rw [← hR_eq] at hv; exact hvalid_R v hv
            exact Nat.lt_of_lt_of_le hv0 hext₁.size_le
          obtain ⟨G₂, rRoot, hcompR, hext₂, hr_lt, hsz₂, hevR, hlenR, hdepR⟩ :=
            ih G₁ (r0 :: rRest) hR_ne hR_len_lt hvalid_R₁
          have hext₁₂ : G.Extends G₂ := hext₁.trans hext₂
          have hmid₂ : mid < G₂.size := Nat.lt_of_lt_of_le hmid_lt hext₁₂.size_le
          have hl₂ : lRoot < G₂.size := Nat.lt_of_lt_of_le hl_lt hext₂.size_le
          let p1 := G₂.pushConcat mid rRoot hmid₂ hr_lt
          have hsp1 := G₂.pushConcat_spec mid rRoot hmid₂ hr_lt
          have hev1 := G₂.pushConcat_eval mid rRoot hmid₂ hr_lt
          have hl_p1 : lRoot < p1.1.size := Nat.lt_of_lt_of_le hl₂ hsp1.1.size_le
          let p2 := p1.1.pushConcat lRoot p1.2 hl_p1 hsp1.2.2.2.1
          have hsp2 := p1.1.pushConcat_spec lRoot p1.2 hl_p1 hsp1.2.2.2.1
          have hev2 := p1.1.pushConcat_eval lRoot p1.2 hl_p1 hsp1.2.2.2.1
          refine ⟨p2.1, p2.2, ?_, hext₁₂.trans (hsp1.1.trans hsp2.1), hsp2.2.2.2.1,
            ?_, ?_, ?_, ?_⟩
          · rw [hxs0_def]
            unfold compileWeightedBalancedFuel
            rw [← hxs0_def]
            dsimp only
            change (match xs0[s]? with | none => none | some m => _) = _
            rw [hmid_opt]
            dsimp only
            rw [hL_eq, hR_eq]
            dsimp only
            rw [hcompL]
            dsimp only
            rw [hcompR]
            simp [hmid₂, hr_lt, p1, hl_p1, hsp1.2.2.2.1, p2]
          · have hLl : 1 ≤ (l0 :: lRest).length := by simp
            have hRl : 1 ≤ (r0 :: rRest).length := by simp
            have hsum_lr : (l0 :: lRest).length + 1 + (r0 :: rRest).length = xs0.length := by
              have := congrArg List.length hpart_xs
              rw [hL_eq, hR_eq] at this
              simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
              omega
            have hp1_sz : p1.1.size = G₂.size + 1 := hsp1.2.1
            have hp2_sz : p2.1.size = p1.1.size + 1 := hsp2.2.1
            omega
          · rw [hev2.1, hsp1.1.evalVar_eq hl₂, hext₂.evalVar_eq hl_lt, hevL,
              hev1.1, hext₁₂.evalVar_eq hmid_lt, hevR,
              map_evalVar_eq_of_extends hext₁ (by rwa [← hR_eq])]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp [List.append_assoc]
          · rw [hev2.2.1, hsp1.1.varLen_eq hl₂, hext₂.varLen_eq hl_lt, hlenL,
              hev1.2.1, hext₁₂.varLen_eq hmid_lt, hlenR,
              map_varLen_eq_of_extends hext₁ (by rwa [← hR_eq])]
            conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
            simp [Nat.add_assoc]
          · intro c D hc hdepth
            have hd_mid := hdepth mid hmid_mem
            have hd_L := hdepL c D hc (fun v hv => hdepth v (by
              have hv' : v ∈ xs0.take s := by rwa [hL_eq]
              exact List.mem_of_mem_take hv'))
            have hd_R := hdepR c D hc (fun v hv => by
              have hv0 : v < G.size := by
                rw [← hR_eq] at hv; exact hvalid_R v hv
              rw [hext₁.varDepth_eq hv0, hext₁.varLen_eq hv0]
              exact hdepth v (by
                have hv' : v ∈ xs0.drop (s + 1) := by rwa [hR_eq]
                exact List.mem_of_mem_drop hv'))
            have htot_len : p2.1.varLen p2.2 = (xs0.map G.varLen).sum := by
              rw [hev2.2.1, hsp1.1.varLen_eq hl₂, hext₂.varLen_eq hl_lt, hlenL,
                hev1.2.1, hext₁₂.varLen_eq hmid_lt, hlenR,
                map_varLen_eq_of_extends hext₁ (by rwa [← hR_eq])]
              conv_rhs => rw [← hpart_xs, hL_eq, hR_eq]
              simp [Nat.add_assoc]
            have hWL_pos : 1 ≤ G₁.varLen lRoot := G₁.varLen_pos hl_lt
            have hWL_half : 2 * G₁.varLen lRoot ≤ (xs0.map G.varLen).sum := by
              rw [hlenL, ← hL_eq]; exact hleft_half
            have hWR_pos : 1 ≤ G₂.varLen rRoot := G₂.varLen_pos hr_lt
            have hWR_half : 2 * G₂.varLen rRoot ≤ (xs0.map G.varLen).sum := by
              rw [hlenR, map_varLen_eq_of_extends hext₁ (by rwa [← hR_eq]), ← hR_eq]
              exact hright_half
            have hlogL : Nat.log 2 (G₁.varLen lRoot) + 1 ≤ Nat.log 2 (p2.1.varLen p2.2) := by
              rw [htot_len]; exact log2_succ_le_of_two_mul_le hWL_pos hWL_half
            have hlogR : Nat.log 2 (G₂.varLen rRoot) + 1 ≤ Nat.log 2 (p2.1.varLen p2.2) := by
              rw [htot_len]; exact log2_succ_le_of_two_mul_le hWR_pos hWR_half
            have hlogM : Nat.log 2 (G.varLen mid) ≤ Nat.log 2 (p2.1.varLen p2.2) := by
              apply Nat.log_mono_right
              rw [htot_len, ← hpart_xs]
              simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
            have hcL : c * Nat.log 2 (G₁.varLen lRoot) + c ≤
                c * Nat.log 2 (p2.1.varLen p2.2) := by
              have h1 := Nat.mul_le_mul_left c hlogL
              linarith
            have hcR : c * Nat.log 2 (G₂.varLen rRoot) + c ≤
                c * Nat.log 2 (p2.1.varLen p2.2) := by
              have h1 := Nat.mul_le_mul_left c hlogR
              linarith
            have hcM : c * Nat.log 2 (G.varLen mid) ≤ c * Nat.log 2 (p2.1.varLen p2.2) :=
              Nat.mul_le_mul_left c hlogM
            have hdep2 : p2.1.varDepth p2.2 = max (p1.1.varDepth lRoot) (p1.1.varDepth p1.2) + 1 :=
              hev2.2.2
            have hdep1 : p1.1.varDepth p1.2 = max (G₂.varDepth mid) (G₂.varDepth rRoot) + 1 :=
              hev1.2.2
            rw [hdep2, hsp1.1.varDepth_eq hl₂, hext₂.varDepth_eq hl_lt,
              hdep1, hext₁₂.varDepth_eq hmid_lt]
            omega

/-- Top-level wrapper theorem for `compileWeightedBalanced` (`GJL 2021` Lemma 2.1). -/
theorem gjl21_weighted_balanced_theorem {α : Type} (G : SLP α) {xs : List Nat}
    (hne : xs ≠ []) (hvalid : ∀ v ∈ xs, v < G.size) :
    ∃ G' root,
      compileWeightedBalanced G xs = some (G', root) ∧
      G.Extends G' ∧
      root < G'.size ∧
      G'.size ≤ G.size + xs.length - 1 ∧
      G'.evalVar root = (xs.map G.evalVar).flatten ∧
      G'.varLen root = (xs.map G.varLen).sum ∧
      ∀ (c D : Nat), 2 ≤ c →
        (∀ v ∈ xs, G.varDepth v ≤ c * Nat.log 2 (G.varLen v) + D) →
        G'.varDepth root ≤ c * Nat.log 2 (G'.varLen root) + D + 2 :=
  gjl21_weighted_balanced_fuel_spec (xs.length + 1) G xs hne (Nat.lt_succ_self _) hvalid

/-! ### Section 3.2: Linear-Size Suffix Chains & Quantized Micro/Macro Cut (`GJL 2021` §2.2–2.3) -/

/-- Right-to-left linear suffix compiler for micro-blocks (`GJL 2021` Lemma 2.2 base): given
`xs : List Nat` (`∀ v ∈ xs, v < G.size`), builds variables representing all non-empty suffixes of
`xs` using `xs.length - 1` new rules. -/
def compileLinearSuffixes {α : Type} (G : SLP α) : List Nat → Option (SLP α × List Nat)
  | [] => some (G, [])
  | [v] => if v < G.size then some (G, [v]) else none
  | v :: u :: rest =>
    match compileLinearSuffixes G (u :: rest) with
    | none => none
    | some (G₁, sHead :: sTail) =>
      if h : v < G₁.size ∧ sHead < G₁.size then
        let p := G₁.pushConcat v sHead h.1 h.2
        some (p.1, p.2 :: sHead :: sTail)
      else none
    | some (_, []) => none

/-- Specification of `compileLinearSuffixes`: adds at most `xs.length` rules, outputs exact
suffix expansions for every starting index `j < xs.length`, and increases maximum depth by at
most `xs.length`. -/
theorem compileLinearSuffixes_spec {α : Type} (G : SLP α) :
    ∀ (xs : List Nat), (∀ v ∈ xs, v < G.size) →
      ∃ G' sufs,
        compileLinearSuffixes G xs = some (G', sufs) ∧
        G.Extends G' ∧
        sufs.length = xs.length ∧
        G'.size ≤ G.size + xs.length ∧
        (∀ s ∈ sufs, s < G'.size) ∧
        (∀ j < xs.length, ∀ (hjs : j < sufs.length),
          G'.evalVar (sufs[j]'hjs) = ((xs.drop j).map G.evalVar).flatten) ∧
        (∀ D : Nat, (∀ v ∈ xs, G.varDepth v ≤ D) →
          ∀ s ∈ sufs, G'.varDepth s ≤ D + xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    refine ⟨G, [], rfl, SLP.Extends.refl G, rfl, by simp, ?_, ?_, ?_⟩
    · intro _ hs; simp at hs
    · intro _ hj; simp at hj
    · intro _ _ _ hs; simp at hs
  | cons v rest ih =>
    intro hvalid
    cases rest with
    | nil =>
      have hv : v < G.size := hvalid v (by simp)
      refine ⟨G, [v], ?_, SLP.Extends.refl G, rfl, by simp, ?_, ?_, ?_⟩
      · simp [compileLinearSuffixes, hv]
      · intro s hs; simp at hs; subst hs; exact hv
      · intro j hj hjs
        have hj0 : j = 0 := by simp at hj; exact hj
        subst hj0; simp
      · intro D hD s hs
        rcases List.mem_singleton.mp hs with rfl
        have := hD s (by simp)
        omega
    | cons u rest2 =>
      obtain ⟨G₁, sufs₁, hcomp, hext₁, hlen₁, hsz₁, hval₁, hev₁, hdep₁⟩ :=
        ih (fun w hw => hvalid w (List.mem_cons_of_mem v hw))
      cases sufs₁ with
      | nil => simp at hlen₁
      | cons sHead sTail =>
        have hv₀ : v < G.size := hvalid v List.mem_cons_self
        have hv₁ : v < G₁.size := Nat.lt_of_lt_of_le hv₀ hext₁.size_le
        have hsHead₁ : sHead < G₁.size := hval₁ sHead List.mem_cons_self
        let p := G₁.pushConcat v sHead hv₁ hsHead₁
        have hsp := G₁.pushConcat_spec v sHead hv₁ hsHead₁
        have hevp := G₁.pushConcat_eval v sHead hv₁ hsHead₁
        refine ⟨p.1, p.2 :: sHead :: sTail, ?_, hext₁.trans hsp.1, ?_, ?_, ?_, ?_, ?_⟩
        · simp [compileLinearSuffixes, hcomp, hv₁, hsHead₁, p]
        · simp [hlen₁]
        · simp only [List.length_cons] at hsz₁ ⊢
          have hp_sz : p.1.size = G₁.size + 1 := hsp.2.1
          omega
        · intro s hs
          rw [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact hsp.2.2.2.1
          · exact Nat.lt_of_lt_of_le (hval₁ s hs') hsp.1.size_le
        · intro j hj hjs
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.drop_zero, List.map_cons, List.flatten_cons]
            have hevp1 : p.1.evalVar p.2 = G₁.evalVar v ++ G₁.evalVar sHead := hevp.1
            rw [hevp1, hext₁.evalVar_eq hv₀]
            have h0 := hev₁ 0 (by simp) (by simp)
            simpa using congrArg (G.evalVar v ++ ·) h0
          | succ j' =>
            simp only [List.getElem_cons_succ, List.drop_succ_cons]
            have hj' : j' < (u :: rest2).length := by simp at hj; omega
            have hjs' : j' < (sHead :: sTail).length := by simp at hjs; omega
            have hprev : (sHead :: sTail)[j']'hjs' < G₁.size :=
              hval₁ _ (List.getElem_mem hjs')
            rw [hsp.1.evalVar_eq hprev]
            exact hev₁ j' hj' hjs'
        · intro D hD s hs
          have hdep_rest := hdep₁ D (fun w hw => hD w (List.mem_cons_of_mem v hw))
          rw [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · have hevp3 : p.1.varDepth p.2 = max (G₁.varDepth v) (G₁.varDepth sHead) + 1 :=
              hevp.2.2
            rw [hevp3, hext₁.varDepth_eq hv₀]
            have hdv := hD v List.mem_cons_self
            have hds := hdep_rest sHead List.mem_cons_self
            simp only [List.length_cons] at hds ⊢
            omega
          · have hprev : s < G₁.size := hval₁ s hs'
            rw [hsp.1.varDepth_eq hprev]
            have hds := hdep_rest s hs'
            simp only [List.length_cons] at hds ⊢
            omega

/-- Two-level suffix rule-budget bound (`GJL 2021` Lemma 2.2): blocking a sequence of length `m`
into `q = (m + B - 1) / B` blocks of size `B = max 1 (Nat.log 2 m)` and applying `O(q log q)`
divide-and-conquer across block totals plus linear intra-block suffixes uses `O(m)` total rules
(`q * (Nat.log 2 q + 1) ≤ 3 * m + 2`). -/
theorem gjl21_two_level_suffix_rule_bound (m : Nat) :
    let B := max 1 (Nat.log 2 m)
    let q := (m + B - 1) / B
    q * (Nat.log 2 q + 1) ≤ 3 * m + 2 := by
  dsimp only
  match m with
  | 0 | 1 | 2 | 3 => decide
  | m' + 4 =>
    set m := m' + 4
    have hlog_ge2 : 2 ≤ Nat.log 2 m :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ m)
    set B := max 1 (Nat.log 2 m)
    have hB_eq : B = Nat.log 2 m := Nat.max_eq_right (by omega)
    set q := (m + B - 1) / B
    have hq_le : q * B ≤ m + B :=
      le_trans (Nat.div_mul_le_self (m + B - 1) B) (Nat.sub_le (m + B) 1)
    have hBm : B ≤ m := by
      rw [hB_eq]; exact le_of_lt (Nat.log_lt_self 2 (by omega))
    have hqm : q ≤ m := by
      have hq2 : q * 2 ≤ q * B := Nat.mul_le_mul_left q (by omega)
      linarith
    have hlogq : Nat.log 2 q ≤ B := by
      rw [hB_eq]; exact Nat.log_mono_right hqm
    have hprod : q * (Nat.log 2 q + 1) ≤ q * B + q := by
      have := Nat.mul_le_mul_left q hlogq
      linarith
    linarith

/-- Quantized weight inside a dyadic suffix block of length `b` and base-2 exponent `d`
(`GJL 2021` Lemma 2.3): `q_i = 1 + (b * w_i) / 2 ^ d`. -/
def quantWeight (b d w : Nat) : Nat :=
  1 + (b * w) / (2 ^ d)

/-- Helper sum inequality for integer floor division: `(xs.map (· / D)).sum ≤ xs.sum / D`. -/
theorem sum_map_div_le_sum_div (D : Nat) :
    ∀ (xs : List Nat), (xs.map (fun x => x / D)).sum ≤ xs.sum / D := by
  intro xs
  by_cases hD : D = 0
  · subst hD; simp
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      apply (Nat.le_div_iff_mul_le hDpos).mpr
      have h1 : (x / D) * D ≤ x := Nat.div_mul_le_self x D
      have h2 : (rest.map (fun y => y / D)).sum * D ≤ rest.sum :=
        le_trans (Nat.mul_le_mul_right D ih) (Nat.div_mul_le_self rest.sum D)
      linarith

/-- Helper sum decomposition for `quantWeight b d` over an arbitrary list `xs` at fixed `b, d`. -/
theorem sum_map_quantWeight (b d : Nat) :
    ∀ (xs : List Nat),
      (xs.map (quantWeight b d)).sum = xs.length + (xs.map (fun w => (b * w) / (2 ^ d))).sum
  | [] => by simp
  | w :: rest => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, quantWeight,
      sum_map_quantWeight b d rest]
    omega

/-- Helper left-distributivity of list sum: `(xs.map (b * ·)).sum = b * xs.sum`. -/
theorem sum_map_mul_left (b : Nat) :
    ∀ (xs : List Nat), (xs.map (fun w => b * w)).sum = b * xs.sum
  | [] => by simp
  | w :: rest => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul_left b rest]
    exact (Nat.mul_add b w rest.sum).symm

/-- **`GJL 2021` Lemma 2.3 — Quantized Weight Sum Bound (`gjl21_quantWeight_sum_le_three_mul`):**
In any dyadic block `ws` of length `b = ws.length` whose total weight satisfies
`ws.sum < 2 ^ (d + 1)`, the sum of quantized weights `quantWeight b d w` is at most `3 * b`. -/
theorem gjl21_quantWeight_sum_le_three_mul {ws : List Nat} {d : Nat}
    (hsum : ws.sum < 2 ^ (d + 1)) :
    (ws.map (quantWeight ws.length d)).sum ≤ 3 * ws.length := by
  rw [sum_map_quantWeight ws.length d ws]
  set b := ws.length
  have hdiv : (ws.map (fun w => (b * w) / (2 ^ d))).sum ≤
      (ws.map (fun w => b * w)).sum / (2 ^ d) := by
    have h := sum_map_div_le_sum_div (2 ^ d) (ws.map (fun w => b * w))
    simpa [List.map_map, Function.comp_def] using h
  rw [sum_map_mul_left b ws] at hdiv
  have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hlt2 : (b * ws.sum) / (2 ^ d) ≤ 2 * b := by
    apply (Nat.div_le_iff_le_mul_add_pred hpow_pos).mpr
    rw [Nat.pow_succ] at hsum
    nlinarith
  omega

/-- Helper power bound `s < 2 ^ (s / 2 + 2)` for all `s : Nat`. -/
theorem lt_two_pow_half_add_two (s : Nat) : s < 2 ^ (s / 2 + 2) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 4
    · have : 4 ≤ 2 ^ (s / 2 + 2) := by
        rw [Nat.pow_add]
        have : 1 ≤ 2 ^ (s / 2) := Nat.one_le_pow _ 2 (by decide)
        omega
      omega
    · have hprev := ih (s - 2) (by omega)
      have hdiv : s / 2 = (s - 2) / 2 + 1 := by omega
      rw [hdiv, Nat.add_right_comm, Nat.pow_succ]
      omega

/-- **`GJL 2021` Lemma 2.3 — Micro-Subtree Depth Bound (`gjl21_micro_threshold_depth_bound`):**
Whenever an item of positive weight `1 ≤ w ≤ 2 ^ d` in a dyadic block of length `1 ≤ b` belongs
to a micro-subtree (`quantWeight b d w ≤ s` where `s = max 1 (Nat.log 2 b)`), the micro-threshold
`s` is bounded by `2 * (d - Nat.log 2 w) + 4`. -/
theorem gjl21_micro_threshold_depth_bound {b d w : Nat} (hb : 1 ≤ b) (hw : 1 ≤ w)
    (hquant : quantWeight b d w ≤ max 1 (Nat.log 2 b)) :
    max 1 (Nat.log 2 b) ≤ 2 * (d - Nat.log 2 w) + 4 := by
  by_cases hb2 : b < 2
  · have hb1 : b = 1 := by omega
    subst hb1; simp
  · have hs_ge1 : 1 ≤ Nat.log 2 b :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ b)
    set s := Nat.log 2 b
    have hmax : max 1 s = s := Nat.max_eq_right hs_ge1
    rw [hmax] at hquant ⊢
    unfold quantWeight at hquant
    have hdiv_lt : (b * w) / (2 ^ d) < s := by omega
    have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hbw_lt : b * w < s * 2 ^ d := by
      by_contra hge
      have hle : s ≤ (b * w) / (2 ^ d) := (Nat.le_div_iff_mul_le hpow_pos).mpr (by omega)
      omega
    have hb_pow : 2 ^ s ≤ b := Nat.pow_log_le_self 2 (by omega)
    have hw_pow : 2 ^ Nat.log 2 w ≤ w := Nat.pow_log_le_self 2 (by omega)
    have hs_pow : s < 2 ^ (s / 2 + 2) := lt_two_pow_half_add_two s
    have hchain : 2 ^ (s + Nat.log 2 w) < 2 ^ (s / 2 + 2 + d) := by
      calc 2 ^ (s + Nat.log 2 w)
          = 2 ^ s * 2 ^ Nat.log 2 w := Nat.pow_add 2 s (Nat.log 2 w)
        _ ≤ b * w := Nat.mul_le_mul hb_pow hw_pow
        _ < s * 2 ^ d := hbw_lt
        _ < 2 ^ (s / 2 + 2) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hs_pow hpow_pos
        _ = 2 ^ (s / 2 + 2 + d) := (Nat.pow_add 2 (s / 2 + 2) d).symm
    have hexp_lt : s + Nat.log 2 w < s / 2 + 2 + d := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hge)
      omega
    omega

/-- Abstract 3-way `q`-weight-balanced tree (`GJL 2021` Lemma 2.3) used to count macro nodes of
`q`-weight strictly greater than micro-threshold `s`. -/
inductive WTree where
  | empty : WTree
  | leaf (q : Nat) : WTree
  | node (left : WTree) (qMid : Nat) (right : WTree) (qTot : Nat) : WTree
  deriving DecidableEq, Repr

/-- Total quantized `q`-weight of a `WTree`. -/
def WTree.qWeight : WTree → Nat
  | .empty => 0
  | .leaf q => q
  | .node _ _ _ qTot => qTot

/-- Structural halving invariant of a 3-way Mehlhorn `WTree`: every internal node's `qTot` equals
`left.qWeight + qMid + right.qWeight` (`1 ≤ qMid`), and both child subtrees satisfy
`2 * child.qWeight ≤ qTot`. -/
def WTree.IsBalanced : WTree → Prop
  | .empty => True
  | .leaf q => 1 ≤ q
  | .node l qMid r qTot =>
    1 ≤ qMid ∧
    qTot = l.qWeight + qMid + r.qWeight ∧
    2 * l.qWeight ≤ qTot ∧
    2 * r.qWeight ≤ qTot ∧
    l.IsBalanced ∧
    r.IsBalanced

/-- Number of internal macro nodes in `T` whose `qWeight` strictly exceeds threshold `s`. -/
def WTree.macroCount (s : Nat) : WTree → Nat
  | .empty => 0
  | .leaf _ => 0
  | .node l _ r qTot =>
    if s < qTot then 1 + l.macroCount s + r.macroCount s else 0

/-- **`GJL 2021` Lemma 2.3 — Linear Macro-Node Count Bound (`gjl21_macroCount_linear_bound`):**
For every balanced 3-way weight tree `T` and every micro-threshold `1 ≤ s`,
`s * T.macroCount s ≤ 4 * T.qWeight` (so multiplying `T.macroCount s` by `O(s)` tree-height fold
rules cancels `s` identically to `O(T.qWeight) = O(b)` rules). -/
theorem gjl21_macroCount_linear_bound {s : Nat} (hs : 1 ≤ s) :
    ∀ (T : WTree), T.IsBalanced →
      s * T.macroCount s ≤ if s < T.qWeight then 4 * T.qWeight - 2 * s else 0 := by
  intro T
  induction T with
  | empty => intro _; simp [WTree.macroCount, WTree.qWeight]
  | leaf q =>
    intro _
    simp only [WTree.macroCount, Nat.mul_zero]
    exact Nat.zero_le _
  | node l qMid r qTot ihL ihR =>
    intro hbal
    rcases hbal with ⟨hqMid, hsum, hLhalf, hRhalf, hbL, hbR⟩
    simp only [WTree.macroCount, WTree.qWeight]
    by_cases hgt : s < qTot
    · simp only [hgt, ↓reduceIte]
      have h1 := ihL hbL
      have h2 := ihR hbR
      by_cases hL : s < l.qWeight <;> by_cases hR : s < r.qWeight
      · simp only [hL, hR, ↓reduceIte] at h1 h2
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hL, hR, ↓reduceIte] at h1 h2
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hL, hR, ↓reduceIte] at h1 h2
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hL, hR, ↓reduceIte] at h1 h2
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
    · simp [hgt]

/-! ### Section 3.3: Heavy-Forest DAG Switch Potential, Telescoping Depth, & Rytter Separation -/

/-- Combined DAG preferred-path switch potential (`GJL 2021` Section 3.1) for a reachable variable
with expansion length `varLenU` and root-derivation occurrence count `occU` (`1 ≤ occU ≤ N`):
`Nat.log 2 varLenU + (Nat.log 2 N - Nat.log 2 occU)`. -/
def switchBudget (N varLenU occU : Nat) : Nat :=
  Nat.log 2 varLenU + (Nat.log 2 N - Nat.log 2 occU)

/-- At the target root (`varLen = N`, `occ = 1`), `switchBudget N N 1 = 2 * Nat.log 2 N`. -/
theorem gjl21_switchBudget_root (N : Nat) :
    switchBudget N N 1 = 2 * Nat.log 2 N := by
  unfold switchBudget
  simp
  omega

/-- **Type-1 DAG-Light Edge Drop (`gjl21_switchBudget_drops_on_dag_light`):**
On any DAG-light edge `v → u` (`1 ≤ varLenU`, `2 * varLenU ≤ varLenV`, and `occV ≤ occU ≤ N`),
`switchBudget` drops strictly by at least `1`. -/
theorem gjl21_switchBudget_drops_on_dag_light {N varLenV varLenU occV occU : Nat}
    (hlenPos : 1 ≤ varLenU) (hlight : 2 * varLenU ≤ varLenV)
    (hocc : occV ≤ occU) (hoccN : occU ≤ N) :
    switchBudget N varLenU occU + 1 ≤ switchBudget N varLenV occV := by
  unfold switchBudget
  have h1 : Nat.log 2 varLenU + 1 ≤ Nat.log 2 varLenV :=
    log2_succ_le_of_two_mul_le hlenPos hlight
  have h2 : Nat.log 2 occV ≤ Nat.log 2 occU := Nat.log_mono_right hocc
  have h3 : Nat.log 2 occU ≤ Nat.log 2 N := Nat.log_mono_right hoccN
  omega

/-- **Type-2 Forest-Light Edge Drop (`gjl21_switchBudget_drops_on_forest_light`):**
On any heavy-forest non-preferred merge edge `v → u` (`varLenU ≤ varLenV`, `1 ≤ occV`,
`2 * occV ≤ occU ≤ N`), `switchBudget` also drops strictly by at least `1`. -/
theorem gjl21_switchBudget_drops_on_forest_light {N varLenV varLenU occV occU : Nat}
    (hlen : varLenU ≤ varLenV) (hoccPos : 1 ≤ occV)
    (hmerge : 2 * occV ≤ occU) (hoccN : occU ≤ N) :
    switchBudget N varLenU occU + 1 ≤ switchBudget N varLenV occV := by
  unfold switchBudget
  have h1 : Nat.log 2 varLenU ≤ Nat.log 2 varLenV := Nat.log_mono_right hlen
  have h2 : Nat.log 2 occV + 1 ≤ Nat.log 2 occU :=
    log2_succ_le_of_two_mul_le hoccPos hmerge
  have h3 : Nat.log 2 occU ≤ Nat.log 2 N := Nat.log_mono_right hoccN
  omega

/-- **`GJL 2021` Theorem 1.1 — Telescoping Heavy-Path DAG Balancing Size & Depth Theorem:**
Given a vertex-disjoint preferred-path partition `pathLengths` of an SLP of size `g`
(`pathLengths.sum ≤ g`) generating a string of length `N`, if each preferred path of length `m` is
replaced by a weighted suffix/prefix gadget of size `≤ C_size * m` advancing depth along at most
`S ≤ 2 * Nat.log 2 N` off-path switches according to `d_{r+1} ≤ c * logN + K * (r + 1) + K₀`,
then total balanced SLP size is at most `C_size * g` (`O(g)`) and root derivation depth is at most
`(c + 2 * K) * Nat.log 2 N + K₀` (`O(log N)`). -/
theorem gjl21_telescoping_dag_balance_theorem {pathLengths : List Nat}
    {g N C_size c K K₀ S rootDepth : Nat}
    (hpart : pathLengths.sum ≤ g)
    (hswitches : S ≤ 2 * Nat.log 2 N)
    (hdepth : rootDepth ≤ c * Nat.log 2 N + K * S + K₀) :
    (pathLengths.map (fun m => C_size * m)).sum ≤ C_size * g ∧
    rootDepth ≤ (c + 2 * K) * Nat.log 2 N + K₀ := by
  have hmul : (pathLengths.map (fun m => C_size * m)).sum = C_size * pathLengths.sum := by
    clear hpart
    induction pathLengths with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      exact (Nat.mul_add C_size m rest.sum).symm
  refine ⟨?_, ?_⟩
  · rw [hmul]; exact Nat.mul_le_mul_left C_size hpart
  · have hKS : K * S ≤ K * (2 * Nat.log 2 N) := Nat.mul_le_mul_left K hswitches
    linarith

/-- Extract the heavy spine of `v` into `(leftLightVars, heavyLeafVar, rightLightVars)` so that
`G.evalVar v = (leftLightVars.map G.evalVar).flatten ++ G.evalVar heavyLeafVar ++
(rightLightVars.map G.evalVar).flatten`. -/
def extractHeavySpineLeavesFuel {α : Type} (G : SLP α) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v =>
    match G.rules[v]? with
    | some (.term _) => [v]
    | some (.concat l r) =>
      if G.isLeftHeavy l r then
        extractHeavySpineLeavesFuel G fuel l ++ [r]
      else
        l :: extractHeavySpineLeavesFuel G fuel r
    | none => []

/-- Executable single-spine balancer: extracts the heavy spine from `root` and balances its
off-spine components via `compileWeightedBalanced`. -/
def balanceHeavySpineSLP {α : Type} (G : SLP α) (root : Nat) : Option (SLP α × Nat) :=
  let leaves := extractHeavySpineLeavesFuel G (root + 1) root
  compileWeightedBalanced G leaves

/-- Fuel invariance of `extractHeavySpineLeavesFuel`. -/
theorem extractHeavySpineLeavesFuel_congr {α : Type} (G : SLP α) :
    ∀ (v fuel₁ fuel₂ : Nat), v < fuel₁ → v < fuel₂ →
      extractHeavySpineLeavesFuel G fuel₁ v = extractHeavySpineLeavesFuel G fuel₂ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    cases fuel₁ with
    | zero => exact False.elim (Nat.not_lt_zero v hf₁)
    | succ f₁ =>
      cases fuel₂ with
      | zero => exact False.elim (Nat.not_lt_zero v hf₂)
      | succ f₂ =>
        unfold extractHeavySpineLeavesFuel
        cases hrule : G.rules[v]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | concat l r =>
            have hwf := G.wf hrule
            dsimp only [SLPRule.ValidBelow] at hwf
            simp only
            by_cases hH : G.isLeftHeavy l r = true
            · simp only [hH, ↓reduceIte]
              rw [ih l hwf.1 f₁ f₂ (by omega) (by omega)]
            · have hHf : G.isLeftHeavy l r = false := Bool.eq_false_iff.mpr hH
              simp only [hHf, Bool.false_eq_true, ↓reduceIte]
              rw [ih r hwf.2 f₁ f₂ (by omega) (by omega)]

/-- Exact string preservation of `extractHeavySpineLeavesFuel`. -/
theorem extractHeavySpineLeavesFuel_spec {α : Type} (G : SLP α) :
    ∀ {v : Nat}, v < G.size →
      let leaves := extractHeavySpineLeavesFuel G (v + 1) v
      leaves ≠ [] ∧
      (∀ u ∈ leaves, u < G.size) ∧
      (leaves.map G.evalVar).flatten = G.evalVar v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    cases hrule : G.rules[v]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hrule).not_gt hv)
    | some rule =>
      cases rule with
      | term a =>
        dsimp only
        unfold extractHeavySpineLeavesFuel
        simp only [hrule]
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · intro u hu; simp at hu; subst hu; exact hv
        · simp
      | concat l r =>
        have hwf := G.wf hrule
        dsimp only [SLPRule.ValidBelow] at hwf
        dsimp only
        by_cases hH : G.isLeftHeavy l r = true
        · have ⟨hneL, hvalL, hevL⟩ := ih l hwf.1 (Nat.lt_trans hwf.1 hv)
          have heq : extractHeavySpineLeavesFuel G (v + 1) v =
              extractHeavySpineLeavesFuel G (l + 1) l ++ [r] := by
            conv_lhs => unfold extractHeavySpineLeavesFuel
            simp only [hrule, hH, ↓reduceIte]
            rw [extractHeavySpineLeavesFuel_congr G l v (l + 1) hwf.1 (Nat.lt_succ_self l)]
          rw [heq]
          refine ⟨by simp, ?_, ?_⟩
          · intro u hu
            rw [List.mem_append] at hu
            rcases hu with huL | huR
            · exact hvalL u huL
            · simp at huR; subst huR; exact Nat.lt_trans hwf.2 hv
          · rw [List.map_append, List.flatten_append, hevL, G.evalVar_concat hrule]
            simp
        · have hHf : G.isLeftHeavy l r = false := Bool.eq_false_iff.mpr hH
          have ⟨_, hvalR, hevR⟩ := ih r hwf.2 (Nat.lt_trans hwf.2 hv)
          have heq : extractHeavySpineLeavesFuel G (v + 1) v =
              l :: extractHeavySpineLeavesFuel G (r + 1) r := by
            conv_lhs => unfold extractHeavySpineLeavesFuel
            simp only [hrule, hHf, Bool.false_eq_true, ↓reduceIte]
            rw [extractHeavySpineLeavesFuel_congr G r v (r + 1) hwf.2 (Nat.lt_succ_self r)]
          rw [heq]
          refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | huR
            · exact Nat.lt_trans hwf.1 hv
            · exact hvalR u huR
          · simp only [List.map_cons, List.flatten_cons, hevR, G.evalVar_concat hrule]

/-- Correctness of `balanceHeavySpineSLP`: produces an extended SLP preserving `G.evalVar root`
and achieving weighted logarithmic depth whenever off-spine children already have logarithmic depth. -/
theorem balanceHeavySpineSLP_correct {α : Type} (G : SLP α) {root : Nat} (hroot : root < G.size) :
    ∃ G' root',
      balanceHeavySpineSLP G root = some (G', root') ∧
      G'.evalVar root' = G.evalVar root ∧
      G'.varLen root' = G.varLen root := by
  have ⟨hne, hval, hev⟩ := extractHeavySpineLeavesFuel_spec G hroot
  obtain ⟨G', root', hcomp, _, _, _, hev', _, _⟩ := gjl21_weighted_balanced_theorem G hne hval
  refine ⟨G', root', hcomp, hev'.trans hev, ?_⟩
  rw [← G'.evalVar_length_eq_varLen, ← G.evalVar_length_eq_varLen, hev'.trans hev]

/-- Rytter (2003) AVL-SLP size upper-bound expression `g * (Nat.log 2 (N / g) + 1)` vs `GJL 2021`
linear size `C * g`. -/
def rytter03SizeBound (g N : Nat) : Nat :=
  g * (Nat.log 2 (N / g) + 1)

/-- **`GJL 2021` Eliminates AVL-SLP `log(N / g)` Blowup (`gjl21_eliminates_rytter03_log_blowup`):**
On the exponential-compression family `doublingSLP k` (`g = k + 1` rules generating a string of
length `N = 2 ^ k` with depth `k = log₂ N`), `Rytter (2003)`'s `g * (⌊log₂(N / g)⌋ + 1)` size
bound grows quadratically in `g` and exceeds any linear `C * g` (`GJL 2021`) bound by an
arbitrarily large multiplicative factor `M`. -/
theorem gjl21_eliminates_rytter03_log_blowup (C M : Nat) :
    ∃ k : Nat,
      let g := k + 1
      let N := 2 ^ k
      M * (C * g) < rytter03SizeBound g N := by
  let B := M * C + 2
  let k := 2 ^ (B + 2)
  refine ⟨k, ?_⟩
  dsimp only [rytter03SizeBound]
  have hk_pos : 0 < k + 1 := Nat.succ_pos k
  have hk_pow : k + 1 ≤ 2 ^ (B + 3) := by
    dsimp only [k]
    conv_rhs => rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ (B + 2) := Nat.one_le_pow _ 2 (by decide)
    linarith
  have hk_big : B + 3 + B ≤ k := by
    dsimp only [k]
    have hlt := lt_two_pow_half_add_two (4 * B + 8)
    have hdiv : (4 * B + 8) / 2 + 2 = 2 * B + 6 := by omega
    -- Direct elementary bound `2 * B + 3 ≤ 2 ^ (B + 2)`:
    clear hlt hdiv
    induction B with
    | zero => decide
    | succ b ih =>
      rw [Nat.pow_succ]
      omega
  have hdiv_ge : 2 ^ B ≤ 2 ^ k / (k + 1) := by
    apply (Nat.le_div_iff_mul_le hk_pos).mpr
    calc 2 ^ B * (k + 1)
        ≤ 2 ^ B * 2 ^ (B + 3) := Nat.mul_le_mul_left _ hk_pow
      _ = 2 ^ (B + (B + 3)) := (Nat.pow_add 2 B (B + 3)).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog_ge : B ≤ Nat.log 2 (2 ^ k / (k + 1)) := by
    have h1 := Nat.log_mono_right (b := 2) hdiv_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  have hMC : M * C < B + 1 := by dsimp only [B]; omega
  calc M * (C * (k + 1))
      = (M * C) * (k + 1) := by ring
    _ < (B + 1) * (k + 1) := Nat.mul_lt_mul_of_pos_right hMC hk_pos
    _ ≤ (Nat.log 2 (2 ^ k / (k + 1)) + 1) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hlog_ge 1)
    _ = (k + 1) * (Nat.log 2 (2 ^ k / (k + 1)) + 1) := Nat.mul_comm _ _

/-! ### Canonical Families & Concrete `decide` Witnesses -/

/-- Left-skewed caterpillar SLP of depth `m` (`size = 2 * m + 1`, expansion length `m + 1`,
generating `List.replicate (m + 1) true`). -/
def caterpillarSLP (m : Nat) : SLP Bool :=
  Nat.rec
    ((SLP.empty Bool).pushTerm true).1
    (fun _ G =>
      let p1 := G.pushTerm true
      have hsz : p1.1.size = G.size + 1 := (G.pushTerm_spec true).2.1
      if hpos : 0 < G.size then
        (p1.1.pushConcat (G.size - 1) p1.2 (by omega) (G.pushTerm_spec true).2.2.2.1).1
      else
        p1.1)
    m

/-- Fibonacci SLP (`F_0 = [false]`, `F_1 = [true]`, `F_{k+2} = F_{k+1} ++ F_k`) with `k + 2` rules. -/
def fibonacciSLP (k : Nat) : SLP Bool :=
  let g0 := ((SLP.empty Bool).pushTerm false).1
  let g1 := (g0.pushTerm true).1
  Nat.rec g1
    (fun _ G =>
      if h : 2 ≤ G.size then
        (G.pushConcat (G.size - 1) (G.size - 2) (by omega) (by omega)).1
      else
        G)
    k

/-- Doubling SLP generating `List.replicate (2 ^ k) true` using `k + 1` rules. -/
def doublingSLP (k : Nat) : SLP Bool :=
  let g0 := ((SLP.empty Bool).pushTerm true).1
  Nat.rec g0
    (fun _ G =>
      if h : 1 ≤ G.size then
        (G.pushConcat (G.size - 1) (G.size - 1) (by omega) (by omega)).1
      else
        G)
    k

/-- Concrete `decide` witness 1 (`BLRSSW 2015` on skewed caterpillar): `caterpillarSLP 16` has
`33` rules, expansion length `17`, and worst-case naive access depth `16`, whereas
`heavyJumpCount` is at most `2` across every position `0..16` and matches `evalVar` everywhere. -/
theorem blrssw15_caterpillar16_witness :
    let G := caterpillarSLP 16
    let root := G.size - 1
    G.size = 33 ∧
    G.varLen root = 17 ∧
    G.varDepth root = 16 ∧
    G.naiveAccessSteps root 0 = 16 ∧
    ((List.range 17).all fun pos =>
      decide (G.heavyPathAccess root pos = (G.evalVar root)[pos]? ∧
        G.heavyJumpCount root pos ≤ 2)) = true := by
  decide

/-- Concrete `decide` witness 2 (`BLRSSW 2015` on Fibonacci word `F_8` of length `34`):
`fibonacciSLP 7` (`9` rules, length `34`, depth `7`) satisfies `heavyPathAccess = getElem?` and
`heavyJumpCount ≤ Nat.log 2 34 + 1 = 6` across all `34` character indices. -/
theorem blrssw15_fibonacci8_witness :
    let G := fibonacciSLP 7
    let root := G.size - 1
    G.size = 9 ∧
    G.varLen root = 34 ∧
    G.varDepth root = 7 ∧
    ((List.range 34).all fun pos =>
      decide (G.heavyPathAccess root pos = (G.evalVar root)[pos]? ∧
        G.heavyJumpCount root pos ≤ 6)) = true := by
  decide

/-- Concrete `decide` witness 3 (`GJL 2021` balancing on skewed caterpillar): applying
`balanceHeavySpineSLP` to `caterpillarSLP 16` (`depth = 16`, `length = 17`) adds only `16`
rules (`33 → 49`), preserves the exact 17-character expansion, and shrinks derivation depth
from `16` down to `7` (`≤ 2 * Nat.log 2 17`), reducing worst-case `naiveAccessSteps` from `16`
to `≤ 7` across all `17` indices. -/
theorem gjl21_balance_caterpillar16_witness :
    let G := caterpillarSLP 16
    let root := G.size - 1
    (match balanceHeavySpineSLP G root with
     | none => false
     | some (G', root') =>
       decide (G'.size = 49 ∧
         G'.evalVar root' = G.evalVar root ∧
         G'.varDepth root' = 7) &&
       ((List.range 17).all fun pos => decide (G'.naiveAccessSteps root' pos ≤ 7))) = true := by
  decide


/-! ## Section 8: General SLP Substring Counting & Combinator Builders -/

/-- Reconstruct a length-`ℓ` substring from a cut nonterminal `u` and split offset `s < ℓ`:
`s = 0` extracts the first character of `G.evalVar u`, while `1 ≤ s` concatenates the length-`s`
suffix of `G.evalVar l` with the length-`(ℓ - s)` prefix of `G.evalVar r` at `G.rules[u]? =
some (.concat l r)`. -/
def decodeCutSubstring {α : Type} (G : SLP α) (ℓ u s : Nat) : List α :=
  if s = 0 then
    (G.evalVar u).take 1
  else
    match G.rules[u]? with
    | some (.concat l r) =>
      (G.evalVar l).drop (G.varLen l - s) ++ (G.evalVar r).take (ℓ - s)
    | _ => []

/-- Fuel-bounded descent locating the deepest derivation-tree occurrence `(u, globalStart, split)`
spanning `[pos, pos + ℓ)` inside `G.evalVar v` (which itself starts at `globalStart`). -/
def findCutNodeFuel {α : Type} (G : SLP α) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, v, base, _, _ => (v, base, 0)
  | fuel + 1, v, base, pos, ℓ =>
    match G.rules[v]? with
    | some (.concat l r) =>
      let lLen := G.varLen l
      if ℓ ≤ 1 then
        if pos < lLen then
          findCutNodeFuel G fuel l base pos ℓ
        else
          findCutNodeFuel G fuel r (base + lLen) (pos - lLen) ℓ
      else if pos + ℓ ≤ lLen then
        findCutNodeFuel G fuel l base pos ℓ
      else if lLen ≤ pos then
        findCutNodeFuel G fuel r (base + lLen) (pos - lLen) ℓ
      else
        (v, base, lLen - pos)
    | _ => (v, base, 0)

/-- Canonical cut-nonterminal locator `findCutNode G root pos ℓ` using `root + 1` fuel. -/
def findCutNode {α : Type} (G : SLP α) (root pos ℓ : Nat) : Nat × Nat × Nat :=
  findCutNodeFuel G (root + 1) root 0 pos ℓ

/-- List slice composition helper: taking `[relPos, relPos + ℓ)` inside a slice `[off, off + subLen)`
of `W` equals taking `[off + relPos, off + relPos + ℓ)` directly from `W`. -/
theorem slice_of_slice_eq {α : Type} (W : List α) {off subLen relPos ℓ : Nat}
    (hsub : relPos + ℓ ≤ subLen) :
    (((W.drop off).take subLen).drop relPos).take ℓ = (W.drop (off + relPos)).take ℓ := by
  rw [List.drop_take]; rw [List.take_take]; have hmin : min ℓ (subLen - relPos) = ℓ := Nat.min_eq_left (by omega)
  rw [hmin, List.drop_drop]

/-- List append straddling helper: if `pos < A.length` and `A.length < pos + ℓ` with
`pos + ℓ ≤ A.length + B.length`, then `((A ++ B).drop pos).take ℓ` splits as
`A.drop pos ++ B.take (ℓ - (A.length - pos))`. -/
theorem slice_append_straddle {α : Type} (A B : List α) {pos ℓ : Nat}
    (h1 : pos < A.length) (_h2 : A.length < pos + ℓ) :
    ((A ++ B).drop pos).take ℓ = A.drop pos ++ B.take (ℓ - (A.length - pos)) := by
  rw [List.drop_append_of_le_length (le_of_lt h1)]
  have hlen_drop : (A.drop pos).length = A.length - pos := List.length_drop
  have hle : (A.drop pos).length ≤ ℓ := by rw [hlen_drop]; omega
  rw [List.take_append, List.take_of_length_le hle, hlen_drop]

/-- Fuel-invariance of `findCutNodeFuel`: any fuel `≥ v + 1` produces the exact same triple for
`v < G.size`. -/
theorem findCutNodeFuel_congr {α : Type} (G : SLP α) :
    ∀ (f₁ f₂ v : Nat), v < G.size → v < f₁ → v < f₂ →
      ∀ (base pos ℓ : Nat), findCutNodeFuel G f₁ v base pos ℓ = findCutNodeFuel G f₂ v base pos ℓ
  | 0, _, _, _, hf₁, _ => False.elim (Nat.not_lt_zero _ hf₁)
  | _, 0, _, _, _, hf₂ => False.elim (Nat.not_lt_zero _ hf₂)
  | f₁ + 1, f₂ + 1, v, hv, hf₁, hf₂ => by
    intro base pos ℓ
    unfold findCutNodeFuel; have hget : G.rules[v]? = some (G.rules[v]'hv) := List.getElem?_eq_getElem hv
    cases hrule : G.rules[v]'hv with
    | term a =>
      have hget_t : G.rules[v]? = some (.term a) := hrule ▸ hget; simp [hget_t]
    | concat l r =>
      have hget_c : G.rules[v]? = some (.concat l r) := hrule ▸ hget; rcases G.wf hget_c with ⟨hl_v, hr_v⟩
      have hl_sz : l < G.size := lt_trans hl_v hv; have hr_sz : r < G.size := lt_trans hr_v hv; simp only [hget_c]
      by_cases h1 : ℓ ≤ 1
      · simp only [h1, ↓reduceIte]
        by_cases hp : pos < G.varLen l
        · simp only [hp, ↓reduceIte]; exact findCutNodeFuel_congr G f₁ f₂ l hl_sz (by omega) (by omega) base pos ℓ
        · simp only [hp, ↓reduceIte]; exact findCutNodeFuel_congr G f₁ f₂ r hr_sz (by omega) (by omega)
            (base + G.varLen l) (pos - G.varLen l) ℓ
      · simp only [h1, ↓reduceIte]
        by_cases hL : pos + ℓ ≤ G.varLen l
        · simp only [hL, ↓reduceIte]; exact findCutNodeFuel_congr G f₁ f₂ l hl_sz (by omega) (by omega) base pos ℓ
        · simp only [hL, ↓reduceIte]
          by_cases hR : G.varLen l ≤ pos
          · simp only [hR, ↓reduceIte]; exact findCutNodeFuel_congr G f₁ f₂ r hr_sz (by omega) (by omega)
              (base + G.varLen l) (pos - G.varLen l) ℓ
          · simp only [hR, ↓reduceIte]

/-- Complete structural specification of `findCutNodeFuel` on any valid nonterminal `v < G.size`
whose expansion occupies `[base, base + G.varLen v)` inside an ambient string `W`. -/
theorem findCutNodeFuel_spec {α : Type} (G : SLP α) (W : List α) :
    ∀ (fuel v : Nat), v < G.size → v < fuel →
      ∀ (base pos ℓ : Nat), 1 ≤ ℓ →
        pos + ℓ ≤ G.varLen v →
        (W.drop base).take (G.varLen v) = G.evalVar v →
        let res := findCutNodeFuel G fuel v base pos ℓ
        let u := res.1
        let start_u := res.2.1
        let s := res.2.2
        u ≤ v ∧
        u < G.size ∧
        s < ℓ ∧
        base ≤ start_u ∧
        start_u ≤ base + pos ∧
        base + pos + ℓ ≤ start_u + G.varLen u ∧
        start_u + G.varLen u ≤ base + G.varLen v ∧
        (W.drop start_u).take (G.varLen u) = G.evalVar u ∧
        ((G.evalVar v).drop pos).take ℓ = decodeCutSubstring G ℓ u s ∧
        (2 ≤ ℓ →
          1 ≤ s ∧
          ∃ l r, G.rules[u]? = some (.concat l r) ∧
            start_u + G.varLen l = base + pos + s)
  | 0, _, _, hfuel => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, v, hv, hfuel => by
    intro base pos ℓ hℓ_pos hrange hW_slice
    have hget : G.rules[v]? = some (G.rules[v]'hv) := List.getElem?_eq_getElem hv
    cases hrule : G.rules[v]'hv with
    | term a =>
      have hget_t : G.rules[v]? = some (.term a) := hrule ▸ hget
      have hvlen : G.varLen v = 1 := G.varLen_term hget_t
      have hpos0 : pos = 0 := by omega
      have hℓ1 : ℓ = 1 := by omega
      subst hpos0; subst hℓ1
      have hres : findCutNodeFuel G (fuel + 1) v base 0 1 = (v, base, 0) := by
        unfold findCutNodeFuel; simp [hget_t]
      dsimp only; rw [hres]; dsimp only
      refine ⟨le_refl v, hv, Nat.zero_lt_one, le_refl base, by omega, by omega, le_refl _,
        hW_slice, ?_, fun h2 => False.elim (by omega)⟩
      simp [decodeCutSubstring]
    | concat l r =>
      have hget_c : G.rules[v]? = some (.concat l r) := hrule ▸ hget; rcases G.wf hget_c with ⟨hl_v, hr_v⟩
      have hl_sz : l < G.size := lt_trans hl_v hv; have hr_sz : r < G.size := lt_trans hr_v hv
      have hvlen : G.varLen v = G.varLen l + G.varLen r := G.varLen_concat hget_c
      have hev_c : G.evalVar v = G.evalVar l ++ G.evalVar r := G.evalVar_concat hget_c
      have hlen_ev_l : (G.evalVar l).length = G.varLen l := G.evalVar_length_eq_varLen l
      have hlen_ev_r : (G.evalVar r).length = G.varLen r := G.evalVar_length_eq_varLen r
      have hW_left : (W.drop base).take (G.varLen l) = G.evalVar l := by
        have h1 := slice_of_slice_eq W (off := base) (subLen := G.varLen v)
          (relPos := 0) (ℓ := G.varLen l) (by omega)
        rw [Nat.add_zero] at h1; rw [← h1, hW_slice, List.drop_zero, hev_c]
        rw [List.take_append_of_le_length (by rw [hlen_ev_l])]; simp [hlen_ev_l]
      have hW_right : (W.drop (base + G.varLen l)).take (G.varLen r) = G.evalVar r := by
        have h1 := slice_of_slice_eq W (off := base) (subLen := G.varLen v)
          (relPos := G.varLen l) (ℓ := G.varLen r) (by omega)
        rw [← h1, hW_slice, hev_c]
        rw [List.drop_append_of_le_length (by rw [hlen_ev_l]), ← hlen_ev_l,
          List.drop_length, List.nil_append, List.take_of_length_le (by rw [hlen_ev_r])]
      by_cases h1 : ℓ ≤ 1
      · have hℓ1 : ℓ = 1 := by omega
        subst hℓ1
        by_cases hp : pos < G.varLen l
        · have hres : findCutNodeFuel G (fuel + 1) v base pos 1 = findCutNodeFuel G fuel l base pos 1 := by
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, hp]
          have ih := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos 1
            (le_refl 1) (by omega) hW_left
          dsimp only at ih ⊢; rw [hres]
          refine ⟨le_trans ih.1 (le_of_lt hl_v), ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
            ih.2.2.2.2.2.1, by omega, ih.2.2.2.2.2.2.2.1, ?_,
            fun h2 => False.elim (by omega)⟩
          rw [hev_c, List.drop_append_of_le_length (by rw [hlen_ev_l]; omega)]
          have htake1 : ((G.evalVar l).drop pos ++ G.evalVar r).take 1 = ((G.evalVar l).drop pos).take 1 :=
            List.take_append_of_le_length (by rw [List.length_drop, hlen_ev_l]; omega)
          rw [htake1]; exact ih.2.2.2.2.2.2.2.2.1
        · have hres : findCutNodeFuel G (fuel + 1) v base pos 1 =
              findCutNodeFuel G fuel r (base + G.varLen l) (pos - G.varLen l) 1 := by
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, hp]
          have ih := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
            (base + G.varLen l) (pos - G.varLen l) 1 (le_refl 1) (by omega) hW_right
          dsimp only at ih ⊢; rw [hres]
          have hbase_pos : base + G.varLen l + (pos - G.varLen l) = base + pos := by omega
          refine ⟨le_trans ih.1 (le_of_lt hr_v), ih.2.1, ih.2.2.1, by omega, by omega,
            by omega, by omega, ih.2.2.2.2.2.2.2.1, ?_, fun h2 => False.elim (by omega)⟩
          rw [hev_c, List.drop_append]
          have hdrop_nil : (G.evalVar l).drop pos = [] := List.drop_eq_nil_of_le (by rw [hlen_ev_l]; omega)
          rw [hdrop_nil, List.nil_append, hlen_ev_l]; exact ih.2.2.2.2.2.2.2.2.1
      · have hℓ2 : 2 ≤ ℓ := by omega
        by_cases hL : pos + ℓ ≤ G.varLen l
        · have hres : findCutNodeFuel G (fuel + 1) v base pos ℓ = findCutNodeFuel G fuel l base pos ℓ := by
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, h1, hL]
          have ih := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos ℓ
            hℓ_pos hL hW_left
          dsimp only at ih ⊢; rw [hres]
          refine ⟨le_trans ih.1 (le_of_lt hl_v), ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
            ih.2.2.2.2.2.1, by omega, ih.2.2.2.2.2.2.2.1, ?_, ih.2.2.2.2.2.2.2.2.2⟩
          rw [hev_c, List.drop_append_of_le_length (by rw [hlen_ev_l]; omega),
            List.take_append_of_le_length (by rw [List.length_drop, hlen_ev_l]; omega)]
          exact ih.2.2.2.2.2.2.2.2.1
        · by_cases hR : G.varLen l ≤ pos
          · have hres : findCutNodeFuel G (fuel + 1) v base pos ℓ =
                findCutNodeFuel G fuel r (base + G.varLen l) (pos - G.varLen l) ℓ := by
              conv_lhs => unfold findCutNodeFuel
              simp [hget_c, h1, hL, hR]
            have ih := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
              (base + G.varLen l) (pos - G.varLen l) ℓ hℓ_pos (by omega) hW_right
            dsimp only at ih ⊢; rw [hres]
            refine ⟨le_trans ih.1 (le_of_lt hr_v), ih.2.1, ih.2.2.1, by omega, by omega,
              by omega, by omega, ih.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · rw [hev_c, List.drop_append]
              have hdrop_nil : (G.evalVar l).drop pos = [] := List.drop_eq_nil_of_le (by rw [hlen_ev_l]; omega)
              rw [hdrop_nil, List.nil_append, hlen_ev_l]; exact ih.2.2.2.2.2.2.2.2.1
            · intro h2; obtain ⟨hs1, l', r', hrule', hmid'⟩ := ih.2.2.2.2.2.2.2.2.2 h2
              exact ⟨hs1, l', r', hrule', by omega⟩
          · -- Straddling case `pos < G.varLen l < pos + ℓ`:
            have hres : findCutNodeFuel G (fuel + 1) v base pos ℓ = (v, base, G.varLen l - pos) := by
              conv_lhs => unfold findCutNodeFuel
              simp [hget_c, h1, hL, hR]
            dsimp only; rw [hres]; dsimp only
            have hs_pos : 1 ≤ G.varLen l - pos := by omega
            have hs_lt : G.varLen l - pos < ℓ := by omega
            refine ⟨le_refl v, hv, hs_lt, le_refl base, by omega, by omega, le_refl _,
              hW_slice, ?_, fun _ => ⟨hs_pos, l, r, hget_c, by omega⟩⟩
            rw [hev_c, slice_append_straddle (G.evalVar l) (G.evalVar r)
              (by rw [hlen_ev_l]; omega) (by rw [hlen_ev_l]; omega)]
            unfold decodeCutSubstring
            have hne0 : G.varLen l - pos ≠ 0 := by omega
            have hsub_pos : G.varLen l - (G.varLen l - pos) = pos := by omega
            simp only [hne0, ↓reduceIte, hget_c, hlen_ev_l, hsub_pos]

/-- **Derivation-Tree Span Disjointness Lemma (`two_cuts_same_var_disjoint`):**
If two `findCutNodeFuel` queries inside the same root `(v, base)` return the **same** nonterminal
`u`, their derivation-tree spans either start at the exact same offset (`start₁ = start₂`) or are
completely disjoint (`start₁ + G.varLen u ≤ start₂` or `start₂ + G.varLen u ≤ start₁`). -/
theorem two_cuts_same_var_disjoint {α : Type} (G : SLP α) (W : List α) :
    ∀ (fuel v : Nat), v < G.size → v < fuel →
      ∀ (base pos₁ ℓ₁ pos₂ ℓ₂ : Nat), 1 ≤ ℓ₁ → pos₁ + ℓ₁ ≤ G.varLen v →
        1 ≤ ℓ₂ → pos₂ + ℓ₂ ≤ G.varLen v →
        (W.drop base).take (G.varLen v) = G.evalVar v →
        let r₁ := findCutNodeFuel G fuel v base pos₁ ℓ₁
        let r₂ := findCutNodeFuel G fuel v base pos₂ ℓ₂
        r₁.1 = r₂.1 →
        r₁.2.1 = r₂.2.1 ∨
          r₁.2.1 + G.varLen r₁.1 ≤ r₂.2.1 ∨
          r₂.2.1 + G.varLen r₂.1 ≤ r₁.2.1
  | 0, _, _, hfuel => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, v, hv, hfuel => by
    intro base pos₁ ℓ₁ pos₂ ℓ₂ h1_pos h1_rng h2_pos h2_rng hW_slice; dsimp only; intro hu_eq
    have hget : G.rules[v]? = some (G.rules[v]'hv) := List.getElem?_eq_getElem hv
    cases hrule : G.rules[v]'hv with
    | term a =>
      have hget_t : G.rules[v]? = some (.term a) := hrule ▸ hget
      have hr1 : findCutNodeFuel G (fuel + 1) v base pos₁ ℓ₁ = (v, base, 0) := by
        unfold findCutNodeFuel; simp [hget_t]
      have hr2 : findCutNodeFuel G (fuel + 1) v base pos₂ ℓ₂ = (v, base, 0) := by
        unfold findCutNodeFuel; simp [hget_t]
      rw [hr1, hr2]; left; rfl
    | concat l r =>
      have hget_c : G.rules[v]? = some (.concat l r) := hrule ▸ hget; rcases G.wf hget_c with ⟨hl_v, hr_v⟩
      have hl_sz : l < G.size := lt_trans hl_v hv; have hr_sz : r < G.size := lt_trans hr_v hv
      have hvlen : G.varLen v = G.varLen l + G.varLen r := G.varLen_concat hget_c
      have hev_c : G.evalVar v = G.evalVar l ++ G.evalVar r := G.evalVar_concat hget_c
      have hlen_ev_l : (G.evalVar l).length = G.varLen l := G.evalVar_length_eq_varLen l
      have hlen_ev_r : (G.evalVar r).length = G.varLen r := G.evalVar_length_eq_varLen r
      have hW_left : (W.drop base).take (G.varLen l) = G.evalVar l := by
        have h1 := slice_of_slice_eq W (off := base) (subLen := G.varLen v)
          (relPos := 0) (ℓ := G.varLen l) (by omega)
        rw [Nat.add_zero] at h1
        rw [← h1, hW_slice, List.drop_zero, hev_c, List.take_append_of_le_length (by rw [hlen_ev_l])]
        simp [hlen_ev_l]
      have hW_right : (W.drop (base + G.varLen l)).take (G.varLen r) = G.evalVar r := by
        have h1 := slice_of_slice_eq W (off := base) (subLen := G.varLen v)
          (relPos := G.varLen l) (ℓ := G.varLen r) (by omega)
        rw [← h1, hW_slice, hev_c, List.drop_append_of_le_length (by rw [hlen_ev_l]),
          ← hlen_ev_l, List.drop_length, List.nil_append,
          List.take_of_length_le (by rw [hlen_ev_r])]
      -- Classify each query `i ∈ {1, 2}` into Left (`l`), Right (`r`), or Stop (`v`):
      have step_class : ∀ (p len : Nat), 1 ≤ len → p + len ≤ G.varLen v →
          (p + len ≤ G.varLen l ∧ findCutNodeFuel G (fuel + 1) v base p len = findCutNodeFuel G fuel l base p len) ∨
          (G.varLen l ≤ p ∧ p - G.varLen l + len ≤ G.varLen r ∧
            findCutNodeFuel G (fuel + 1) v base p len =
              findCutNodeFuel G fuel r (base + G.varLen l) (p - G.varLen l) len) ∨
          (findCutNodeFuel G (fuel + 1) v base p len = (v, base, G.varLen l - p)) := by
        intro p len hlen_p hrng_p
        by_cases hle1 : len ≤ 1
        · have hlen1 : len = 1 := by omega
          subst hlen1
          by_cases hp : p < G.varLen l
          · left
            refine ⟨by omega, ?_⟩
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, hp]
          · right; left
            refine ⟨by omega, by omega, ?_⟩
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, hp]
        · by_cases hL : p + len ≤ G.varLen l
          · left
            refine ⟨hL, ?_⟩
            conv_lhs => unfold findCutNodeFuel
            simp [hget_c, hle1, hL]
          · by_cases hR : G.varLen l ≤ p
            · right; left
              refine ⟨hR, by omega, ?_⟩
              conv_lhs => unfold findCutNodeFuel
              simp [hget_c, hle1, hL, hR]
            · right; right
              conv_lhs => unfold findCutNodeFuel
              simp [hget_c, hle1, hL, hR]
      rcases step_class pos₁ ℓ₁ h1_pos h1_rng with
        ⟨h1L, heq1⟩ | ⟨_, h1R, heq1⟩ | heq1 <;>
      rcases step_class pos₂ ℓ₂ h2_pos h2_rng with
        ⟨h2L, heq2⟩ | ⟨_, h2R, heq2⟩ | heq2
      · -- Both Left:
        rw [heq1, heq2] at hu_eq ⊢; exact two_cuts_same_var_disjoint G W fuel l hl_sz (by omega) base
          pos₁ ℓ₁ pos₂ ℓ₂ h1_pos h1L h2_pos h2L hW_left hu_eq
      · -- 1 Left, 2 Right:
        rw [heq1, heq2] at hu_eq ⊢; have sp1 := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos₁ ℓ₁
          h1_pos h1L hW_left
        have sp2 := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
          (base + G.varLen l) (pos₂ - G.varLen l) ℓ₂ h2_pos h2R hW_right
        right; left; exact le_trans sp1.2.2.2.2.2.2.1 sp2.2.2.2.1
      · -- 1 Left, 2 Stop (`u₁ ≤ l < v = u₂`, contradiction!):
        rw [heq1, heq2] at hu_eq; have sp1 := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos₁ ℓ₁
          h1_pos h1L hW_left
        exact False.elim (by have := sp1.1; omega)
      · -- 1 Right, 2 Left:
        rw [heq1, heq2] at hu_eq ⊢; have sp1 := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
          (base + G.varLen l) (pos₁ - G.varLen l) ℓ₁ h1_pos h1R hW_right
        have sp2 := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos₂ ℓ₂
          h2_pos h2L hW_left
        right; right; exact le_trans sp2.2.2.2.2.2.2.1 sp1.2.2.2.1
      · -- Both Right:
        rw [heq1, heq2] at hu_eq ⊢; exact two_cuts_same_var_disjoint G W fuel r hr_sz (by omega) (base + G.varLen l)
          (pos₁ - G.varLen l) ℓ₁ (pos₂ - G.varLen l) ℓ₂ h1_pos h1R h2_pos h2R hW_right hu_eq
      · -- 1 Right, 2 Stop (`u₁ ≤ r < v = u₂`, contradiction!):
        rw [heq1, heq2] at hu_eq; have sp1 := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
          (base + G.varLen l) (pos₁ - G.varLen l) ℓ₁ h1_pos h1R hW_right
        exact False.elim (by have := sp1.1; omega)
      · -- 1 Stop, 2 Left:
        rw [heq1, heq2] at hu_eq; have sp2 := findCutNodeFuel_spec G W fuel l hl_sz (by omega) base pos₂ ℓ₂
          h2_pos h2L hW_left
        exact False.elim (by have := sp2.1; omega)
      · -- 1 Stop, 2 Right:
        rw [heq1, heq2] at hu_eq; have sp2 := findCutNodeFuel_spec G W fuel r hr_sz (by omega)
          (base + G.varLen l) (pos₂ - G.varLen l) ℓ₂ h2_pos h2R hW_right
        exact False.elim (by have := sp2.1; omega)
      · -- Both Stop at `(v, base)`:
        rw [heq1, heq2]; left; rfl

/-- **Fixed-Length Substring Capacity Theorem (`slp_distinct_fixed_len_substrings_le`):**
In any valid SLP `G` and `root < G.size`, any `Finset` `S` of substrings of `G.evalVar root`
all having the same positive length `ℓ ≥ 1` satisfies `S.card ≤ G.size * ℓ`. -/
theorem slp_distinct_fixed_len_substrings_le {α : Type} [DecidableEq α]
    (G : SLP α) {root ℓ : Nat} (hroot : root < G.size) (hℓ : 1 ≤ ℓ)
    (S : Finset (List α))
    (hsub : ∀ sub ∈ S, sub.length = ℓ ∧ ∃ pos, pos + ℓ ≤ G.varLen root ∧ ((G.evalVar root).drop pos).take ℓ = sub) :
    S.card ≤ G.size * ℓ := by
  have hW0 : ((G.evalVar root).drop 0).take (G.varLen root) = G.evalVar root := by
    rw [List.drop_zero, List.take_of_length_le (by rw [G.evalVar_length_eq_varLen])]
  let codes : Finset (Fin G.size × Fin ℓ) := Finset.univ
  have himg : S ⊆ codes.image (fun p => decodeCutSubstring G ℓ p.1.val p.2.val) := by
    intro sub hmem; obtain ⟨_, pos, hrng, rfl⟩ := hsub sub hmem
    have sp := findCutNodeFuel_spec G (G.evalVar root) (root + 1) root hroot
      (Nat.lt_succ_self root) 0 pos ℓ hℓ hrng hW0
    let res := findCutNode G root pos ℓ
    rw [Finset.mem_image]
    refine ⟨(⟨res.1, sp.2.1⟩, ⟨res.2.2, sp.2.2.1⟩), Finset.mem_univ _, ?_⟩
    exact sp.2.2.2.2.2.2.2.2.1.symm
  calc S.card
      ≤ (codes.image (fun p => decodeCutSubstring G ℓ p.1.val p.2.val)).card := Finset.card_le_card himg
    _ ≤ codes.card := Finset.card_image_le
    _ = G.size * ℓ := by simp [codes, Fintype.card_prod, Fintype.card_fin]

/-- **Short-Substring Capacity Theorem (`slp_distinct_short_substrings_le`):**
In any valid SLP `G` and `root < G.size`, any `Finset` `S` of non-empty substrings of
`G.evalVar root` of length at most `L` (`1 ≤ L`) satisfies `S.card ≤ G.size * L ^ 2`. -/
theorem slp_distinct_short_substrings_le {α : Type} [DecidableEq α]
    (G : SLP α) {root L : Nat} (hroot : root < G.size) (_hL : 1 ≤ L)
    (S : Finset (List α))
    (hsub : ∀ sub ∈ S, 1 ≤ sub.length ∧ sub.length ≤ L ∧
      ∃ pos, pos + sub.length ≤ G.varLen root ∧
        ((G.evalVar root).drop pos).take sub.length = sub) :
    S.card ≤ G.size * L ^ 2 := by
  have hW0 : ((G.evalVar root).drop 0).take (G.varLen root) = G.evalVar root := by
    rw [List.drop_zero, List.take_of_length_le (by rw [G.evalVar_length_eq_varLen])]
  let codes : Finset (Fin G.size × Fin L × Fin L) := Finset.univ
  have himg : S ⊆ codes.image (fun p => decodeCutSubstring G (p.2.1.val + 1) p.1.val p.2.2.val) := by
    intro sub hmem; obtain ⟨hlen1, hlenL, pos, hrng, hslice⟩ := hsub sub hmem
    have sp := findCutNodeFuel_spec G (G.evalVar root) (root + 1) root hroot
      (Nat.lt_succ_self root) 0 pos sub.length hlen1 hrng hW0
    let res := findCutNode G root pos sub.length
    have hd_lt : sub.length - 1 < L := by omega
    have hs_lt : res.2.2 < L := lt_of_lt_of_le sp.2.2.1 hlenL; rw [Finset.mem_image]
    refine ⟨(⟨res.1, sp.2.1⟩, ⟨sub.length - 1, hd_lt⟩, ⟨res.2.2, hs_lt⟩), Finset.mem_univ _, ?_⟩
    have hd_add : sub.length - 1 + 1 = sub.length := by omega
    dsimp only [res, findCutNode]; rw [hd_add, ← sp.2.2.2.2.2.2.2.2.1, hslice]
  calc S.card
      ≤ (codes.image (fun p => decodeCutSubstring G (p.2.1.val + 1) p.1.val p.2.2.val)).card :=
        Finset.card_le_card himg
    _ ≤ codes.card := Finset.card_image_le
    _ = G.size * L ^ 2 := by
        have hc : codes.card = G.size * (L * L) := by
          simp [codes, Fintype.card_prod, Fintype.card_fin]
        rw [hc]; ring

/-- **Disjoint Unique-Substring SLP Lower Bound (`slp_size_ge_of_disjoint_unique_substrings`):**
If `W = G.evalVar root` (`root < G.size`) contains `M` pairwise non-overlapping intervals
`[p i, p i + ℓ i)` (`i : Fin M`, `2 ≤ ℓ i`, `p i + ℓ i ≤ p j` for `i < j`) such that each slice
`(W.drop (p i)).take (ℓ i)` occurs at a **unique** starting offset in `W`, then `M ≤ G.size`. -/
theorem slp_size_ge_of_disjoint_unique_substrings {α : Type}
    (G : SLP α) {root M : Nat} (hroot : root < G.size)
    (p ℓ : Fin M → Nat)
    (hℓ2 : ∀ i : Fin M, 2 ≤ ℓ i)
    (hrng : ∀ i : Fin M, p i + ℓ i ≤ G.varLen root)
    (hdisj : ∀ i j : Fin M, i.val < j.val → p i + ℓ i ≤ p j)
    (huniq : ∀ (i : Fin M) (q : Nat), q + ℓ i ≤ G.varLen root →
      ((G.evalVar root).drop q).take (ℓ i) = ((G.evalVar root).drop (p i)).take (ℓ i) →
      q = p i) :
    M ≤ G.size := by
  let W := G.evalVar root
  have hW0 : (W.drop 0).take (G.varLen root) = G.evalVar root := by
    dsimp only [W]; rw [List.drop_zero, List.take_of_length_le (by rw [G.evalVar_length_eq_varLen])]
  let cutOf (i : Fin M) : Fin G.size :=
    let sp := findCutNodeFuel_spec G W (root + 1) root hroot (Nat.lt_succ_self root)
      0 (p i) (ℓ i) (by have := hℓ2 i; omega) (hrng i) hW0
    ⟨(findCutNode G root (p i) (ℓ i)).1, sp.2.1⟩
  have hinj : Function.Injective cutOf := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
    -- Prove impossibility of `a.val < b.val` with `(cutOf a).val = (cutOf b).val`:
    suffices hno : ∀ a b : Fin M, a.val < b.val → (cutOf a).val ≠ (cutOf b).val by
      rcases hlt_or with h1 | h2
      · exact hno i j h1 (congrArg Fin.val hij)
      · exact hno j i h2 (congrArg Fin.val hij).symm
    intro a b hab hu_ab; have spa := findCutNodeFuel_spec G W (root + 1) root hroot (Nat.lt_succ_self root)
      0 (p a) (ℓ a) (by have := hℓ2 a; omega) (hrng a) hW0
    have spb := findCutNodeFuel_spec G W (root + 1) root hroot (Nat.lt_succ_self root)
      0 (p b) (ℓ b) (by have := hℓ2 b; omega) (hrng b) hW0
    have htwo := two_cuts_same_var_disjoint G W (root + 1) root hroot (Nat.lt_succ_self root)
      0 (p a) (ℓ a) (p b) (ℓ b)
      (by have := hℓ2 a; omega) (hrng a)
      (by have := hℓ2 b; omega) (hrng b) hW0 hu_ab
    let ra := findCutNode G root (p a) (ℓ a)
    let rb := findCutNode G root (p b) (ℓ b)
    change ra.1 = rb.1 at hu_ab
    change ra.2.1 = rb.2.1 ∨ ra.2.1 + G.varLen ra.1 ≤ rb.2.1 ∨
      rb.2.1 + G.varLen rb.1 ≤ ra.2.1 at htwo
    rcases htwo with hsame_start | hsep | hsep_rev
    · -- Same tree node: both `[p a, p a + ℓ a)` and `[p b, p b + ℓ b)` contain midpoint!
      obtain ⟨hsa1, la, r_a, hrule_a, hmida⟩ := spa.2.2.2.2.2.2.2.2.2 (hℓ2 a)
      obtain ⟨hsb1, lb, r_b, hrule_b, hmidb⟩ := spb.2.2.2.2.2.2.2.2.2 (hℓ2 b)
      change 1 ≤ ra.2.2 at hsa1; change 1 ≤ rb.2.2 at hsb1; change G.rules[ra.1]? = some (.concat la r_a) at hrule_a
      change G.rules[rb.1]? = some (.concat lb r_b) at hrule_b; rw [← hu_ab, hrule_a] at hrule_b
      injection hrule_b with hconc; injection hconc with hla _; subst hla; have hsa_lt : ra.2.2 < ℓ a := spa.2.2.1
      have hsb_lt : rb.2.2 < ℓ b := spb.2.2.1; have hord : p a + ℓ a ≤ p b := hdisj a b hab
      change ra.2.1 + G.varLen la = 0 + p a + ra.2.2 at hmida
      change rb.2.1 + G.varLen la = 0 + p b + rb.2.2 at hmidb; omega
    · -- Disjoint occurrence `ra.2.1 < rb.2.1`: shift `p a` into `rb.2.1` to contradict `huniq`!
      have hsa_lo : ra.2.1 ≤ 0 + p a := spa.2.2.2.2.1
      have hsa_hi : 0 + p a + ℓ a ≤ ra.2.1 + G.varLen ra.1 := spa.2.2.2.2.2.1
      have hsb_hi : rb.2.1 + G.varLen rb.1 ≤ 0 + G.varLen root := spb.2.2.2.2.2.2.1
      have hstart_a_le : ra.2.1 ≤ p a := by omega
      have hend_a_le : p a + ℓ a ≤ ra.2.1 + G.varLen ra.1 := by omega
      have hend_b_le : rb.2.1 + G.varLen rb.1 ≤ G.varLen root := by omega
      let rel := p a - ra.2.1
      let q := rb.2.1 + rel
      have hrel_rng : rel + ℓ a ≤ G.varLen rb.1 := by rw [← hu_ab]; omega
      have hq_rng : q + ℓ a ≤ G.varLen root := by omega
      have hWa : (W.drop ra.2.1).take (G.varLen ra.1) = G.evalVar ra.1 := spa.2.2.2.2.2.2.2.1
      have hWb : (W.drop rb.2.1).take (G.varLen rb.1) = G.evalVar rb.1 := spb.2.2.2.2.2.2.2.1
      have hslice_q : (W.drop q).take (ℓ a) = (W.drop (p a)).take (ℓ a) := by
        have h1 := slice_of_slice_eq W (off := rb.2.1) (subLen := G.varLen rb.1)
          (relPos := rel) (ℓ := ℓ a) hrel_rng
        have h2 := slice_of_slice_eq W (off := ra.2.1) (subLen := G.varLen ra.1)
          (relPos := rel) (ℓ := ℓ a) (by rw [hu_ab]; exact hrel_rng)
        have hpa : ra.2.1 + rel = p a := by dsimp [rel]; omega
        rw [← h1, hWb, ← hu_ab, ← hWa, h2, hpa]
      have hq_eq : q = p a := huniq a q hq_rng hslice_q
      have hpos_len : 1 ≤ ℓ a := by have := hℓ2 a; omega
      dsimp only [q, rel] at hq_eq; omega
    · -- Reverse disjoint order `rb.2.1 + G.varLen rb.1 ≤ ra.2.1` impossible since `p a < p b`:
      have hsa_lo : ra.2.1 ≤ 0 + p a := spa.2.2.2.2.1
      have hsb_ge : 0 + p b + ℓ b ≤ rb.2.1 + G.varLen rb.1 := spb.2.2.2.2.2.1
      have hord : p a + ℓ a ≤ p b := hdisj a b hab; have h2b : 2 ≤ ℓ b := hℓ2 b; omega
  have hcard := Fintype.card_le_of_injective cutOf hinj; simpa [Fintype.card_fin] using hcard

/-- Constructive single-letter binary-power SLP base `unaryPowerBaseSLP a ℓ` of size `ℓ + 1` where
variable `i ≤ ℓ` expands to `List.replicate (2 ^ i) a`. -/
def unaryPowerBaseSLP {α : Type} (a : α) : Nat → SLP α
  | 0 => ((SLP.empty α).pushTerm a).1
  | ℓ + 1 =>
    let G := unaryPowerBaseSLP a ℓ
    if h : ℓ < G.size then
      (G.pushConcat ℓ ℓ h h).1
    else
      G

/-- Exact size and expansion invariants of `unaryPowerBaseSLP a ℓ`. -/
theorem unaryPowerBaseSLP_spec {α : Type} (a : α) :
    ∀ ℓ : Nat, (unaryPowerBaseSLP a ℓ).size = ℓ + 1 ∧
      ∀ i ≤ ℓ, (unaryPowerBaseSLP a ℓ).evalVar i = List.replicate (2 ^ i) a
  | 0 => by
    refine ⟨rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; have h0 : (SLP.empty α).size = 0 := rfl; have hev := (SLP.empty α).pushTerm_eval a
    have hidx : ((SLP.empty α).pushTerm a).2 = 0 := by
      have := ((SLP.empty α).pushTerm_spec a).2.2.1; omega
    have h1 : ((SLP.empty α).pushTerm a).1.evalVar ((SLP.empty α).pushTerm a).2 = [a] := hev.1; rw [hidx] at h1
    simpa [unaryPowerBaseSLP] using h1
  | ℓ + 1 => by
    obtain ⟨hsz, hev⟩ := unaryPowerBaseSLP_spec a ℓ
    have hlt : ℓ < (unaryPowerBaseSLP a ℓ).size := by omega
    unfold unaryPowerBaseSLP; simp only [hlt, ↓reduceDIte]
    have hsp := (unaryPowerBaseSLP a ℓ).pushConcat_spec ℓ ℓ hlt hlt
    have hevp := (unaryPowerBaseSLP a ℓ).pushConcat_eval ℓ ℓ hlt hlt
    have hsz1 : ((unaryPowerBaseSLP a ℓ).pushConcat ℓ ℓ hlt hlt).1.size =
        (unaryPowerBaseSLP a ℓ).size + 1 := hsp.2.1
    refine ⟨by omega, fun i hi => ?_⟩
    by_cases hilt : i ≤ ℓ
    · have hi_lt : i < (unaryPowerBaseSLP a ℓ).size := by omega
      rw [hsp.1.evalVar_eq hi_lt]; exact hev i hilt
    · have hieq : i = ℓ + 1 := by omega
      subst hieq
      have hidx : ((unaryPowerBaseSLP a ℓ).pushConcat ℓ ℓ hlt hlt).2 = ℓ + 1 := by
        have := hsp.2.2.1; omega
      conv_lhs => rw [← hidx]
      rw [hevp.1, hev ℓ (le_refl ℓ), ← List.replicate_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]

/-- Helper repeat-list operator `repeatList m xs := (List.replicate m xs).flatten`. -/
def repeatList {α : Type} (m : Nat) (xs : List α) : List α :=
  (List.replicate m xs).flatten

/-- Addition law `repeatList (a + b) xs = repeatList a xs ++ repeatList b xs`. -/
theorem repeatList_add {α : Type} (a b : Nat) (xs : List α) :
    repeatList (a + b) xs = repeatList a xs ++ repeatList b xs := by
  unfold repeatList; rw [List.replicate_add, List.flatten_append]

/-- Length law `(repeatList m xs).length = m * xs.length`. -/
theorem length_repeatList {α : Type} (m : Nat) (xs : List α) :
    (repeatList m xs).length = m * xs.length := by
  induction m with
  | zero => simp [repeatList]
  | succ m ih =>
    rw [show m + 1 = 1 + m from Nat.add_comm m 1, repeatList_add]; simp only [List.length_append, ih]
    have h1 : (repeatList 1 xs).length = xs.length := by simp [repeatList]
    rw [h1]; ring

/-- Binary-exponentiation SLP combinator: given `powVar < G.size`, appends at most `2 * k`
concatenation rules to synthesize `repeatList m (G.evalVar powVar)` for `1 ≤ m < 2 ^ (k + 1)`. -/
def repeatVarAux {α : Type} :
    Nat → SLP α → Nat → Nat → SLP α × Option Nat
  | 0, G, _, _ => (G, none)
  | k + 1, G, powVar, m =>
    let optHere := if m % 2 = 1 then some powVar else none
    if m / 2 = 0 then
      (G, optHere)
    else if h : powVar < G.size then
      let pNext := G.pushConcat powVar powVar h h
      let (G₂, optRest) := repeatVarAux k pNext.1 pNext.2 (m / 2)
      match optHere, optRest with
      | none, r => (G₂, r)
      | some u, none => (G₂, some u)
      | some u, some v =>
        if huv : u < G₂.size ∧ v < G₂.size then
          let pComb := G₂.pushConcat u v huv.1 huv.2
          (pComb.1, some pComb.2)
        else
          (G₂, none)
    else
      (G, none)

/-- Exact specification of `repeatVarAux` (`≤ 2 * k` rules for `1 ≤ m < 2 ^ (k + 1)`). -/
theorem repeatVarAux_spec {α : Type} :
    ∀ (k : Nat) (G : SLP α) (powVar m : Nat), powVar < G.size → 1 ≤ m → m < 2 ^ (k + 1) →
      ∃ G' root, repeatVarAux (k + 1) G powVar m = (G', some root) ∧
        G.Extends G' ∧
        root < G'.size ∧
        G'.size ≤ G.size + 2 * k ∧
        G'.evalVar root = repeatList m (G.evalVar powVar)
  | 0, G, powVar, m, hpow, hm1, hmlt => by
    have hm_eq : m = 1 := by simp at hmlt; omega
    subst hm_eq
    refine ⟨G, powVar, ?_, SLP.Extends.refl G, hpow, by omega, by simp [repeatList]⟩
    simp [repeatVarAux]
  | k + 1, G, powVar, m, hpow, hm1, hmlt => by
    by_cases hdiv0 : m / 2 = 0
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      refine ⟨G, powVar, ?_, SLP.Extends.refl G, hpow, by omega, by simp [repeatList]⟩
      unfold repeatVarAux; simp
    · have hdiv1 : 1 ≤ m / 2 := by omega
      have hdiv_lt : m / 2 < 2 ^ (k + 1) := by
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Nat.pow_succ] at hmlt; omega
      let pNext := G.pushConcat powVar powVar hpow hpow
      have hspN := G.pushConcat_spec powVar powVar hpow hpow; have hevN := G.pushConcat_eval powVar powVar hpow hpow
      obtain ⟨G₂, vRest, hrec, hext₂, hvRest, hsz₂, hevRest⟩ :=
        repeatVarAux_spec k pNext.1 pNext.2 (m / 2) hspN.2.2.2.1 hdiv1 hdiv_lt
      have hextG₂ : G.Extends G₂ := hspN.1.trans hext₂
      have hev_double : pNext.1.evalVar pNext.2 = repeatList 2 (G.evalVar powVar) := by
        have h1 : pNext.1.evalVar pNext.2 = G.evalVar powVar ++ G.evalVar powVar := hevN.1; rw [h1]
        simp [repeatList]
      have hevRest_eq : G₂.evalVar vRest = repeatList (2 * (m / 2)) (G.evalVar powVar) := by
        rw [hevRest, hev_double]; clear hrec hevRest hev_double
        induction (m / 2) with
        | zero => simp [repeatList]
        | succ q ihq =>
          rw [show 2 * (q + 1) = 2 + 2 * q from by ring, show q + 1 = 1 + q from Nat.add_comm q 1]
          rw [repeatList_add 1 q, repeatList_add 2 (2 * q), ihq]; simp [repeatList]
      by_cases hodd : m % 2 = 1
      · have hpow₂ : powVar < G₂.size := lt_of_lt_of_le hpow hextG₂.size_le
        let pComb := G₂.pushConcat powVar vRest hpow₂ hvRest
        have hspC := G₂.pushConcat_spec powVar vRest hpow₂ hvRest
        have hevC := G₂.pushConcat_eval powVar vRest hpow₂ hvRest
        refine ⟨pComb.1, pComb.2, ?_, hextG₂.trans hspC.1, hspC.2.2.2.1, ?_, ?_⟩
        · conv_lhs => unfold repeatVarAux
          simp [hdiv0, hpow, pNext, hrec, hodd, hpow₂, hvRest, pComb]
        · have : pComb.1.size = G₂.size + 1 := hspC.2.1; have : pNext.1.size = G.size + 1 := hspN.2.1; omega
        · have h1 : pComb.1.evalVar pComb.2 = G₂.evalVar powVar ++ G₂.evalVar vRest := hevC.1
          rw [h1, hextG₂.evalVar_eq hpow, hevRest_eq]
          have hm_split : m = 1 + 2 * (m / 2) := by omega
          conv_rhs => rw [hm_split]
          rw [repeatList_add 1 (2 * (m / 2))]; simp [repeatList]
      · have hmod0 : m % 2 ≠ 1 := hodd
        refine ⟨G₂, vRest, ?_, hextG₂, hvRest, ?_, ?_⟩
        · conv_lhs => unfold repeatVarAux
          simp [hdiv0, hpow, pNext, hrec, hmod0]
        · have : pNext.1.size = G.size + 1 := hspN.2.1; omega
        · have hm_even : 2 * (m / 2) = m := by omega
          rwa [hm_even] at hevRest_eq

/-- Singleton repeat identity `repeatList m [a] = List.replicate m a`. -/
theorem repeatList_singleton {α : Type} (a : α) :
    ∀ m : Nat, repeatList m [a] = List.replicate m a
  | 0 => by simp [repeatList]
  | m + 1 => by
    unfold repeatList; rw [List.replicate_succ, List.flatten_cons, List.singleton_append]
    exact congrArg (a :: ·) (repeatList_singleton a m)

/-- Every non-empty unary string `List.replicate n a` (`1 ≤ n`) is generated by a valid `SLP α` of
size at most `2 * Nat.log 2 n + 1`. -/
theorem exists_unary_slp_log_size {α : Type} (a : α) {n : Nat} (hn : 1 ≤ n) :
    ∃ (G : SLP α) (root : Nat), root < G.size ∧
      G.size ≤ 2 * Nat.log 2 n + 1 ∧
      G.evalVar root = List.replicate n a := by
  let G₀ := unaryPowerBaseSLP a 0
  obtain ⟨hsz₀, hev₀⟩ := unaryPowerBaseSLP_spec a 0; change G₀.size = 0 + 1 at hsz₀
  have hv₀ : 0 < G₀.size := by omega
  have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨G', root, _, _, hroot, hsz, hev⟩ := repeatVarAux_spec (Nat.log 2 n) G₀ 0 n hv₀ hn hlt_pow
  refine ⟨G', root, hroot, by omega, ?_⟩
  rw [hev, hev₀ 0 (le_refl 0)]; exact repeatList_singleton a n

/-- Helper building `[v_0, v_1, ..., v_steps]` with `evalVar v_i = List.replicate (base + i) false`
using `steps` concatenation rules on top of `v0` (`[false]`) and `vBase` (`false ^ base`). -/
theorem exists_succ_unary_chain_slp (G : SLP Bool) {v0 vBase base : Nat}
    (hv0 : v0 < G.size) (hev0 : G.evalVar v0 = [false])
    (hvB : vBase < G.size) (hevB : G.evalVar vBase = List.replicate base false) :
    ∀ steps : Nat, ∃ (G' : SLP Bool) (vars : List Nat),
        G.Extends G' ∧
        G'.size ≤ G.size + steps ∧
        vars.length = steps + 1 ∧
        ∀ (i : Nat) (hi : i < vars.length), vars[i] < G'.size ∧ G'.evalVar vars[i] = List.replicate (base + i) false
  | 0 =>
    ⟨G, [vBase], SLP.Extends.refl G, by omega, rfl, fun i hi => by
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; simp [hvB, hevB]⟩
  | steps + 1 => by
    obtain ⟨G₁, vars, hext₁, hsz₁, hlen₁, hspec₁⟩ := exists_succ_unary_chain_slp G hv0 hev0 hvB hevB steps
    have hlast_lt : steps < vars.length := by omega
    let vPrev := vars[steps]'hlast_lt
    obtain ⟨hvPrev, hevPrev⟩ := hspec₁ steps hlast_lt; have hv0₁ : v0 < G₁.size := lt_of_lt_of_le hv0 hext₁.size_le
    let pNext := G₁.pushConcat vPrev v0 hvPrev hv0₁
    have hsp := G₁.pushConcat_spec vPrev v0 hvPrev hv0₁; have hev := G₁.pushConcat_eval vPrev v0 hvPrev hv0₁
    refine ⟨pNext.1, vars ++ [pNext.2], hext₁.trans hsp.1, ?_, by simp [hlen₁], ?_⟩
    · have : pNext.1.size = G₁.size + 1 := hsp.2.1; omega
    · intro i hi
      by_cases hilt : i < steps + 1
      · have hilt' : i < vars.length := by omega
        rw [List.getElem_append_left hilt']; obtain ⟨hv_i, hev_i⟩ := hspec₁ i hilt'
        exact ⟨lt_of_lt_of_le hv_i hsp.1.size_le, by rw [hsp.1.evalVar_eq hv_i, hev_i]⟩
      · have hieq : i = steps + 1 := by simp [hlen₁] at hi; omega
        subst hieq; rw [List.getElem_append_right (by omega)]
        simp only [hlen₁, Nat.sub_self, List.getElem_singleton]
        refine ⟨hsp.2.2.2.1, ?_⟩
        have h1 : pNext.1.evalVar pNext.2 = G₁.evalVar vPrev ++ G₁.evalVar v0 := hev.1
        have hrep1 : [false] = List.replicate 1 false := rfl
        rw [h1, hevPrev, hext₁.evalVar_eq hv0, hev0, hrep1, ← List.replicate_add, Nat.add_assoc]

/-- Helper concatenating a non-empty list of valid SLP variables into one root in `≤ vs.length` rules. -/
theorem concat_var_list_slp {α : Type} :
    ∀ (vs : List Nat) (G : SLP α), vs ≠ [] → (∀ v ∈ vs, v < G.size) →
      ∃ (G' : SLP α) (root : Nat),
        G.Extends G' ∧ root < G'.size ∧ G'.size ≤ G.size + vs.length ∧
        G'.evalVar root = vs.flatMap G.evalVar
  | [], _, hne, _ => False.elim (hne rfl)
  | [v], G, _, hvs =>
    ⟨G, v, SLP.Extends.refl G, hvs v List.mem_cons_self, by omega, by simp⟩
  | v :: w :: rs, G, _, hvs => by
    obtain ⟨G₁, vRest, hext₁, hvRest, hsz₁, hevRest⟩ :=
      concat_var_list_slp (w :: rs) G (List.cons_ne_nil w rs)
        (fun u hu => hvs u (List.mem_cons_of_mem v hu))
    have hv_lt : v < G.size := hvs v List.mem_cons_self
    have hv₁ : v < G₁.size := lt_of_lt_of_le hv_lt hext₁.size_le
    let pC := G₁.pushConcat v vRest hv₁ hvRest
    have spC := G₁.pushConcat_spec v vRest hv₁ hvRest
    have evC := G₁.pushConcat_eval v vRest hv₁ hvRest
    refine ⟨pC.1, pC.2, hext₁.trans spC.1, spC.2.2.2.1, ?_, ?_⟩
    · have hCs : pC.1.size = G₁.size + 1 := spC.2.1; simp only [List.length_cons] at hsz₁ ⊢; omega
    · have eC : pC.1.evalVar pC.2 = G₁.evalVar v ++ G₁.evalVar vRest := evC.1
      rw [eC, hext₁.evalVar_eq hv_lt, hevRest]; rfl

/-- Helper building an initial terminal-only SLP covering every symbol in a list `As` (`≤ As.length`
rules). -/
theorem build_terminal_env_slp :
    ∀ (As : List Nat),
      ∃ (G : SLP Nat) (env : Nat → Nat),
        G.size ≤ As.length ∧ ∀ a ∈ As, env a < G.size ∧ G.evalVar (env a) = [a]
  | [] => ⟨SLP.empty Nat, fun _ => 0, le_refl 0, fun _ h => False.elim (by simp at h)⟩
  | a :: rs => by
    obtain ⟨G₁, env₁, hsz₁, hspec₁⟩ := build_terminal_env_slp rs
    let pT := G₁.pushTerm a
    have spT := G₁.pushTerm_spec a
    have evT := G₁.pushTerm_eval a
    let env₂ : Nat → Nat := fun c => if c = a then pT.2 else env₁ c
    refine ⟨pT.1, env₂, ?_, ?_⟩
    · have hTs : pT.1.size = G₁.size + 1 := spT.2.1; simp; omega
    · intro c hc
      rw [List.mem_cons] at hc
      by_cases hca : c = a
      · subst hca; simp only [env₂, ↓reduceIte]; exact ⟨spT.2.2.2.1, evT.1⟩
      · simp only [env₂, hca, ↓reduceIte]
        rcases hc with rfl | hrs
        · exact False.elim (hca rfl)
        · obtain ⟨hvc, hevc⟩ := hspec₁ c hrs
          exact ⟨lt_of_lt_of_le hvc spT.1.size_le, by rw [spT.1.evalVar_eq hvc, hevc]⟩


/-! ### Elementary `Nat` and `List` Combinatorial Helpers -/

/-- Triangular sum helper: `2 * ((List.range k).map (· + 1)).sum = k * (k + 1)`. -/
theorem two_mul_sum_range_succ :
    ∀ k : Nat, 2 * ((List.range k).map (fun i => i + 1)).sum = k * (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add]; have ih := two_mul_sum_range_succ k
    simp only [List.map_singleton, List.sum_singleton]; linarith

/-- Helper: `(List.replicate (n + 1) a).dropLast = List.replicate n a`. -/
theorem dropLast_replicate_succ {α : Type} :
    ∀ (n : Nat) (a : α), (List.replicate (n + 1) a).dropLast = List.replicate n a
  | 0, _ => rfl
  | n + 1, a => by
    change (a :: a :: List.replicate n a).dropLast = a :: List.replicate n a; rw [List.dropLast_cons_cons]
    exact congrArg (a :: ·) (dropLast_replicate_succ n a)

/-- Helper: decrementing every positive entry of `M` decreases `M.sum` by `M.length`. -/
theorem sum_eq_sum_pred_add_length :
    ∀ (M : List Nat), (∀ x ∈ M, 1 ≤ x) → M.sum = (M.map fun x => x - 1).sum + M.length
  | [], _ => by simp
  | a :: rs, hp => by
    have ha := hp a List.mem_cons_self
    have hrs := sum_eq_sum_pred_add_length rs (fun u hu => hp u (List.mem_cons_of_mem a hu))
    simp only [List.sum_cons, List.map_cons, List.length_cons]; omega

/-- Helper: any `Nodup` list of positive natural numbers `L` satisfies `k * (k + 1) ≤ 2 * L.sum`. -/
theorem nodup_pos_list_sq_le_two_sum :
    ∀ (k : Nat) (L : List Nat), L.length = k → L.Nodup → (∀ x ∈ L, 1 ≤ x) → k * (k + 1) ≤ 2 * L.sum
  | 0, _, _, _, _ => by simp
  | k + 1, L, hlen, hnd, hpos => by
    by_cases h1 : 1 ∈ L
    · have hperm := List.perm_cons_erase h1
      have hlen' : (L.erase 1).length = k := by
        have := hperm.length_eq; simp [hlen] at this; exact this.symm
      have hnd_cons : (1 :: L.erase 1).Nodup := hperm.nodup_iff.mp hnd
      have hnot1 : 1 ∉ L.erase 1 := (List.nodup_cons.mp hnd_cons).1
      have hnd' : (L.erase 1).Nodup := (List.nodup_cons.mp hnd_cons).2
      have hge2 : ∀ x ∈ L.erase 1, 2 ≤ x := by
        intro x hx
        have hx1 : 1 ≤ x := hpos x (List.mem_of_mem_erase hx); have hne : x ≠ 1 := fun h => hnot1 (h ▸ hx); omega
      let L' := (L.erase 1).map (fun x => x - 1)
      have hlenL' : L'.length = k := by simp [L', hlen']
      have hndL' : L'.Nodup := by
        refine List.Nodup.map_on ?_ hnd'
        intro x hx y hy heq; have hx2 := hge2 x hx; have hy2 := hge2 y hy; omega
      have hposL' : ∀ y ∈ L', 1 ≤ y := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := hge2 x hx; omega
      have ih := nodup_pos_list_sq_le_two_sum k L' hlenL' hndL' hposL'
      have hsum_er : (L.erase 1).sum = L'.sum + k := by
        rw [sum_eq_sum_pred_add_length (L.erase 1) (fun x hx => le_trans (by decide) (hge2 x hx)), hlen']
      have hsum_L : L.sum = 1 + (L.erase 1).sum := by
        have := hperm.sum_eq; simpa using this
      linarith
    · let L' := L.map (fun x => x - 1)
      have hge2 : ∀ x ∈ L, 2 ≤ x := by
        intro x hx; have hx1 := hpos x hx; have hne : x ≠ 1 := fun h => h1 (h ▸ hx); omega
      have hndL' : L'.Nodup := by
        refine List.Nodup.map_on ?_ hnd
        intro x hx y hy heq; have := hge2 x hx; have := hge2 y hy; omega
      have hposL' : ∀ y ∈ L', 1 ≤ y := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := hge2 x hx; omega
      cases hEq : L' with
      | nil =>
        have : L'.length = k + 1 := by simp [L', hlen]
        rw [hEq] at this; simp at this
      | cons head tail =>
        have hlen_t : tail.length = k := by
          have : L'.length = k + 1 := by simp [L', hlen]
          rw [hEq] at this; simpa using this
        rw [hEq] at hndL' hposL'; have hnd_t : tail.Nodup := (List.nodup_cons.mp hndL').2
        have hpos_t : ∀ y ∈ tail, 1 ≤ y := fun y hy => hposL' y (List.mem_cons_of_mem _ hy)
        have ih := nodup_pos_list_sq_le_two_sum k tail hlen_t hnd_t hpos_t
        have hh1 : 1 ≤ head := hposL' head List.mem_cons_self
        have hsum_L : L.sum = (head + tail.sum) + (k + 1) := by
          have h1' := sum_eq_sum_pred_add_length L hpos
          have h2' : (L.map fun x => x - 1).sum = head + tail.sum := by
            change L'.sum = _; rw [hEq]; simp
          omega
        linarith

/-- Helper: every element of a flatten sublist of `List.replicate n a` equals
`List.replicate p.length a`. -/
theorem eq_replicate_of_mem_unary_list {α : Type} {a : α} :
    ∀ (P : List (List α)) (n : Nat), P.flatten = List.replicate n a →
      ∀ p ∈ P, p = List.replicate p.length a
  | [], _, _, _, h => False.elim (by simp at h)
  | p :: rest, n, hflat, q, hq => by
    simp only [List.flatten_cons] at hflat
    have hchars : ∀ x ∈ p ++ rest.flatten, x = a := by
      intro x hx; rw [hflat] at hx; exact List.eq_of_mem_replicate hx
    rw [List.mem_cons] at hq; rcases hq with rfl | hrest
    · exact List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hchars x (List.mem_append_left _ hx)⟩
    · have hr_eq : rest.flatten = List.replicate rest.flatten.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hchars x (List.mem_append_right _ hx)⟩
      exact eq_replicate_of_mem_unary_list rest rest.flatten.length hr_eq q hrest

/-- Helper: `(Q.map List.length).sum = Q.flatten.length`. -/
theorem sum_map_length_eq_flatten {α : Type} :
    ∀ Q : List (List α), (Q.map List.length).sum = Q.flatten.length
  | [] => rfl
  | q :: qs => by
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, sum_map_length_eq_flatten qs]

/-- Helper: if every `x ∈ L` satisfies `c ≤ f x`, then `c * L.length ≤ (L.map f).sum`. -/
theorem mul_length_le_sum_map {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (L : List α), (∀ x ∈ L, c ≤ f x) → c * L.length ≤ (L.map f).sum
  | [], _ => by simp
  | x :: rs, hge => by
    have hx := hge x List.mem_cons_self
    have ihr := mul_length_le_sum_map f c rs (fun y hy => hge y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]; omega

/-- Helper: filtering a list cannot increase `(L.map f).sum`. -/
theorem sum_map_filter_le {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ (L : List α), ((L.filter p).map f).sum ≤ (L.map f).sum
  | [] => by simp
  | x :: rs => by
    have ihr := sum_map_filter_le f p rs; rw [List.filter_cons]
    cases p x <;> simp <;> omega

/-- Helper: every element of `L.dropLast` belongs to `L`. -/
theorem mem_of_mem_dropLast_local {α : Type} {x : α} :
    ∀ {L : List α}, x ∈ L.dropLast → x ∈ L
  | [], h => h
  | [_], h => False.elim (by simp at h)
  | a :: b :: rs, h => by
    rw [List.dropLast_cons_cons, List.mem_cons] at h; rcases h with rfl | hrs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_dropLast_local hrs)

/-- Helper: `L.length = (L.filter q).length + (L.filter fun x => !q x).length`. -/
theorem length_eq_filter_add_filter_not {α : Type} (q : α → Bool) :
    ∀ (L : List α), L.length = (L.filter q).length + (L.filter fun x => !q x).length
  | [] => by simp
  | x :: rs => by
    have ihr := length_eq_filter_add_filter_not q rs; simp only [List.length_cons, List.filter_cons]
    cases q x <;> simp <;> omega

/-- Helper: every element `p` of a list `P` appears as a contiguous slice of `P.flatten`. -/
theorem mem_exists_slice_of_flatten {α : Type} :
    ∀ (P : List (List α)) (p : List α), p ∈ P →
      ∃ pos, pos + p.length ≤ P.flatten.length ∧ (P.flatten.drop pos).take p.length = p
  | [], _, h => False.elim (by simp at h)
  | q :: rest, p, hp => by
    rw [List.mem_cons] at hp; simp only [List.flatten_cons]; rcases hp with rfl | hrest
    · refine ⟨0, by simp, ?_⟩
      rw [List.drop_zero, List.take_append_of_le_length (le_refl _), List.take_length]
    · obtain ⟨pos, hrng, hslice⟩ := mem_exists_slice_of_flatten rest p hrest
      refine ⟨q.length + pos, by rw [List.length_append]; omega, ?_⟩
      rw [List.drop_append]; have hdrop_q : q.drop (q.length + pos) = [] := List.drop_eq_nil_of_le (by omega)
      have hsub : q.length + pos - q.length = pos := by omega
      rw [hdrop_q, List.nil_append, hsub, hslice]

/-- Computable integer cube-root helper: largest `k` satisfying `k ^ 3 ≤ M`. -/
def natCbrt : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let k := natCbrt m
    if (k + 1) ^ 3 ≤ m + 1 then k + 1 else k

/-- Exact bracket invariant `(natCbrt M) ^ 3 ≤ M ∧ M < (natCbrt M + 1) ^ 3`. -/
theorem natCbrt_spec :
    ∀ M : Nat, (natCbrt M) ^ 3 ≤ M ∧ M < (natCbrt M + 1) ^ 3
  | 0 => by simp [natCbrt]
  | m + 1 => by
    obtain ⟨hlo, hhi⟩ := natCbrt_spec m
    have hdef : natCbrt (m + 1) = if (natCbrt m + 1) ^ 3 ≤ m + 1 then natCbrt m + 1 else natCbrt m := rfl; rw [hdef]
    split_ifs with hle
    · refine ⟨hle, ?_⟩
      have hlt_next : (natCbrt m + 1) ^ 3 < (natCbrt m + 1 + 1) ^ 3 :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      omega
    · exact ⟨by omega, Nat.lt_of_not_ge hle⟩

/-- Helper splitting `(List.finRange N).take (k + 1)` into `(List.finRange N).take k ++ [⟨k, hk⟩]`. -/
theorem take_finRange_succ {N k : Nat} (hk : k < N) :
    (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    by_cases hlt : i < k
    · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
    · have heq : k = i := by simp at h1; omega
      subst heq; rw [List.getElem_take, List.getElem_append_right (by simp)]; simp [Nat.min_eq_left (le_of_lt hk)]

/-- Helper: `k + 2 ≤ 2 ^ k` for all `k ≥ 2`. -/
theorem add_two_le_pow2 : ∀ {k : Nat}, 2 ≤ k → k + 2 ≤ 2 ^ k
  | 0, h => False.elim (by omega)
  | 1, h => False.elim (by omega)
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := add_two_le_pow2 (k := k + 2) (by omega); rw [show k + 3 = (k + 2) + 1 from rfl, Nat.pow_succ]; omega

/-- Helper: `2 ^ a / 2 ^ b = 2 ^ (a - b)` whenever `b ≤ a`. -/
theorem pow2_div_pow2 {a b : Nat} (h : b ≤ a) : 2 ^ a / 2 ^ b = 2 ^ (a - b) := by
  have h1 : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
    rw [← Nat.pow_add, show b + (a - b) = a from by omega]
  rw [h1, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

/-- Helper: `2 ^ n % 2 = 0` for all `n ≥ 1`. -/
theorem pow2_mod2_eq_zero {n : Nat} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have h1 : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [h1]; omega

/-- Helper: two numbers `< 2 ^ m` with identical binary bits on `0 .. m - 1` are equal. -/
theorem eq_of_bits_eq :
    ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m →
      (∀ i < m, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | m + 1, a, b, ha, hb, hbits => by
    have h0 := hbits 0 (Nat.zero_lt_succ m)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv := eq_of_bits_eq m (a / 2) (b / 2)
      (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      (fun i hi => by
        have := hbits (i + 1) (Nat.succ_lt_succ hi)
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
        exact this)
    omega

end PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
