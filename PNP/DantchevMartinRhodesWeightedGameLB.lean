/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic
import PNP.ParameterizedProofSystemsCore
import PNP.AsymmetricProverDelayerCore
import PNP.PigeonholeTreeResolution
import PNP.BoundedDepthFregeAndInterpolation
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Weighted Prover-Delayer Games and Parameterized PHP Lower Bounds

Formalizes weighted Prover-Delayer lower-bound games, reusable constructive
Cutting Planes cardinality derivations, and the unconditional parameterized
tree-resolution vs. Cutting Planes separation from:

- Stefan Dantchev, Barnaby Martin, and Stefan Szeider (*FOCS 2007*,
  `doi:10.1109/FOCS.2007.53`; *Comput. Complex.* 20(1):51–85, 2011,
  `doi:10.1007/s00037-011-0005-5`), *Parameterized Proof Complexity*;
- Stefan Dantchev, Barnaby Martin, and Mark Rhodes (*Theoret. Comput. Sci.*
  410(21–23):2054–2066, 2009, `doi:10.1016/j.tcs.2009.01.002`),
  *Tight rank lower bounds for the Sherali–Adams proof system*.

## Main Results

- **Section 1**: `DMRWeightedDelayer` and `DMRWeightedScoreGame` embed
  weight-bounded Prover-Delayer strategies into `NatMassDelayer` and
  `FracAsymDelayer` over `F ++ weightAtMostKAxioms n k` (as well as `F`),
  yielding generic `WeightedTreeResProof`, `WeightedDPLLRefutation`, and
  `TreeResProof` size lower bounds.
- **Section 2**: Public list-product splitting/bounding lemmas (`listProdNat`)
  and constructive Cutting Planes cardinality derivations
  (`cpDeriveAtMostOne`, deriving `sum_{w in S} (-x_w) >= -1` in
  `<= 4 * S.length ^ 2` steps).
- **Section 3**: Pure parameterized weight-`k` block totality contradictions
  `blockTotalCNF k m` (satisfiable at weight `k + 1`, requiring `m ^ (k + 1)`
  leaves in `WeightedTreeResProof` vs. `2 * k + 3` steps in `WeightCPProof`),
  establishing `StrictlyFPTDominates fptCPSystem fptTreeResSystem`.
- **Section 4**: Parameterized pigeonhole principle `paramPHP n k` (`k` slots,
  `n` pigeons, `k - 1` holes), proving `(n / k) ^ (k / 2)` lower bounds in
  both `TreeResProof` and `WeightedTreeResProof`, an `O(k^3 * n^2)` upper
  bound in `CPProof` and `WeightCPProof`, and a second separation witness
  `paramPHPFam` in `InFPTCP` \ `InFPTTreeRes`.
-/

namespace PNP.DantchevMartinRhodesWeightedGameLB

open PNP.ParameterizedProofSystemsCore
open PNP.AsymmetricProverDelayerCore
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.BussFregePHP

/-! ## Section 1: Weighted Prover-Delayer Games -/

/-- The total assignment induced by assigning `true` precisely to variables
set to `some true` in a partial assignment. -/
def partialTrueAssign {n : Nat} (ρ : PartialAssign n) : FiniteSearch.Assignment n :=
  fun v => decide (ρ v = some true)

/-- A literal falsified by a partial assignment `ρ` evaluates to `false` under
`partialTrueAssign ρ`. -/
theorem lit_falsifiedBy_implies_eval_false {n : Nat} {ρ : PartialAssign n} {l : Lit n}
    (hf : Lit.falsifiedBy ρ l = true) :
    l.eval (partialTrueAssign ρ) = false := by
  simp only [Lit.falsifiedBy, beq_iff_eq] at hf
  cases hs : l.sign <;> simp [Lit.eval, partialTrueAssign, hs, hf]

/-- A clause falsified by a partial assignment `ρ` evaluates to `false` under
`partialTrueAssign ρ`. -/
theorem clause_falsifiedBy_implies_eval_false {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    (hf : Clause.falsifiedBy ρ c = true) :
    c.eval (partialTrueAssign ρ) = false := by
  rw [Clause.eval, Bool.eq_false_iff, ne_eq, List.any_eq_true]
  rintro ⟨l, hl, hev⟩
  have hf' : Lit.falsifiedBy ρ l = true := by
    rw [Clause.falsifiedBy, List.all_eq_true] at hf
    exact hf l hl
  have hevf := lit_falsifiedBy_implies_eval_false hf'
  rw [hevf] at hev
  cases hev

/-- If at most `k` variables are set to `some true` in `ρ`, then no clause of
`weightAtMostKAxioms n k` is falsified by `ρ`. -/
theorem weightAtMostKAxioms_no_falsified_of_listWeight {n k : Nat} {ρ : PartialAssign n}
    (hw : listWeight (partialTrueAssign ρ) ≤ k) :
    CNF.hasFalsifiedClause ρ (weightAtMostKAxioms n k) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  rw [CNF.hasFalsifiedClause, List.any_eq_true] at h
  rcases h with ⟨c, hcMem, hcFal⟩
  have hevalTrue : (weightAtMostKAxioms n k).eval (partialTrueAssign ρ) = true :=
    (weightAtMostKAxioms_eval_true_iff (partialTrueAssign ρ)).2 hw
  rw [CNF.eval_eq_true_iff] at hevalTrue
  have hcEval := hevalTrue c hcMem
  have hcFalse := clause_falsifiedBy_implies_eval_false hcFal
  rw [hcFalse] at hcEval
  cases hcEval

/-- Distributivity of `CNF.hasFalsifiedClause` over list append. -/
theorem cnf_hasFalsifiedClause_append {n : Nat} (ρ : PartialAssign n) (F₁ F₂ : CNF n) :
    CNF.hasFalsifiedClause ρ (F₁ ++ F₂) =
      (CNF.hasFalsifiedClause ρ F₁ || CNF.hasFalsifiedClause ρ F₂) := by
  simp [CNF.hasFalsifiedClause, List.any_append]

/-- Weighted Prover-Delayer mass game for weight-`k` bounded contradictions.
In addition to avoiding falsifying clauses of `F`, the Delayer keeps at most
`k` variables set to `true` whenever `scale < mass s`. -/
structure DMRWeightedDelayer {n : Nat} (F : CNF n) (k scale : Nat) where
  -- State space of the game.
  State : Type
  -- Partial assignment corresponding to a state.
  assignOf : State → PartialAssign n
  -- Integral Delayer mass associated with a state.
  mass : State → Nat
  -- Delayer invariant preserving weight and consistency.
  Inv : State → Prop
  -- Strict positivity of the leaf normalization scale.
  scale_pos : 0 < scale
  -- No clause of `F` is falsified while mass strictly exceeds `scale`.
  no_falsified : ∀ s, Inv s → scale < mass s → CNF.hasFalsifiedClause (assignOf s) F = false
  -- At most `k` variables are `true` while mass strictly exceeds `scale`.
  weight_ok : ∀ s, Inv s → scale < mass s → listWeight (partialTrueAssign (assignOf s)) ≤ k
  -- Every query on an unassigned variable admits a mass-preserving split.
  move : ∀ s, Inv s → scale < mass s → ∀ v : Fin n, assignOf s v = none →
    (∃ s₀, Inv s₀ ∧ assignOf s₀ = assignSet (assignOf s) v false ∧ mass s ≤ mass s₀) ∨
    (∃ s₁, Inv s₁ ∧ assignOf s₁ = assignSet (assignOf s) v true ∧ mass s ≤ mass s₁) ∨
    (∃ s₀ s₁, Inv s₀ ∧ Inv s₁ ∧
      assignOf s₀ = assignSet (assignOf s) v false ∧
      assignOf s₁ = assignSet (assignOf s) v true ∧
      mass s ≤ mass s₀ + mass s₁)

/-- Embed a `DMRWeightedDelayer` on `F` with weight bound `k` into a
`NatMassDelayer` on `F ++ weightAtMostKAxioms n k`. -/
def DMRWeightedDelayer.toNatMassDelayer {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) :
    NatMassDelayer (F ++ weightAtMostKAxioms n k) scale where
  State := D.State
  assignOf := D.assignOf
  mass := D.mass
  Inv := D.Inv
  scale_pos := D.scale_pos
  no_falsified := by
    intro s hs hgt
    rw [cnf_hasFalsifiedClause_append, D.no_falsified s hs hgt,
      weightAtMostKAxioms_no_falsified_of_listWeight (D.weight_ok s hs hgt)]
    rfl
  move := D.move

/-- Embed a `DMRWeightedDelayer` directly into a `NatMassDelayer` on the base
formula `F` without weight axioms. -/
def DMRWeightedDelayer.toBaseNatMassDelayer {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) :
    NatMassDelayer F scale where
  State := D.State
  assignOf := D.assignOf
  mass := D.mass
  Inv := D.Inv
  scale_pos := D.scale_pos
  no_falsified := D.no_falsified
  move := D.move

/-- Weighted Tree-Resolution leaf and size lower bound from a `DMRWeightedDelayer`. -/
theorem DMRWeightedDelayer.weightedTreeRes_lower_bound {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) (t : WeightedTreeResProof F k)
    (s : D.State) (W : Nat)
    (hinv : D.Inv s) (hinit : D.assignOf s = emptyAssign n) (hmass : W * scale ≤ D.mass s) :
    W ≤ t.tree.leaves ∧ W ≤ t.tree.size :=
  natMassDelayer_treeRes_lower_bound D.toNatMassDelayer t.toTreeResProof s W hinv hinit hmass

/-- Plain Tree-Resolution leaf and size lower bound from a `DMRWeightedDelayer`. -/
theorem DMRWeightedDelayer.treeRes_lower_bound {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) (t : TreeResProof F)
    (s : D.State) (W : Nat)
    (hinv : D.Inv s) (hinit : D.assignOf s = emptyAssign n) (hmass : W * scale ≤ D.mass s) :
    W ≤ t.tree.leaves ∧ W ≤ t.tree.size :=
  natMassDelayer_treeRes_lower_bound D.toBaseNatMassDelayer t s W hinv hinit hmass

/-- Weighted DPLL leaf lower bound from a `DMRWeightedDelayer`. -/
theorem DMRWeightedDelayer.weightedDPLL_lower_bound {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) (d : WeightedDPLLRefutation F k)
    (s : D.State) (hinv : D.Inv s) (hinit : D.assignOf s = emptyAssign n) :
    D.mass s ≤ d.tree.leaves * scale := by
  have hv := d.valid
  rw [← hinit] at hv
  exact natMassDelayer_dpll_lower_bound D.toNatMassDelayer d.tree s hinv hv

/-- Plain DPLL leaf lower bound from a `DMRWeightedDelayer`. -/
theorem DMRWeightedDelayer.dpll_lower_bound {n : Nat} {F : CNF n} {k scale : Nat}
    (D : DMRWeightedDelayer F k scale) (t : DPLLTree n)
    (s : D.State) (hinv : D.Inv s) (hv : DPLLTree.isValid F (D.assignOf s) t = true) :
    D.mass s ≤ t.leaves * scale :=
  natMassDelayer_dpll_lower_bound D.toBaseNatMassDelayer t s hinv hv

/-- Asymmetric rational Prover-Delayer game for weight-`k` bounded formulas,
wrapping `FracAsymDelayer` with an invariant capping `true`-weight at `k`. -/
structure DMRWeightedScoreGame {n : Nat} (F : CNF n) (k target : Nat) where
  -- State space of the fractional game.
  State : Type
  -- Partial assignment associated with a state.
  assignOf : State → PartialAssign n
  -- Numerator of state credit.
  num : State → Nat
  -- Denominator of state credit.
  den : State → Nat
  -- Positivity of state denominator.
  den_pos : ∀ s, 0 < den s
  -- Game invariant preserving weight and consistency.
  Inv : State → Prop
  -- No clause of `F` is falsified while credit exceeds `1 / target`.
  no_falsified : ∀ s, Inv s → den s < target * num s →
    CNF.hasFalsifiedClause (assignOf s) F = false
  -- At most `k` variables are `true` while credit exceeds `1 / target`.
  weight_ok : ∀ s, Inv s → den s < target * num s →
    listWeight (partialTrueAssign (assignOf s)) ≤ k
  -- Asymmetric Delayer branching move on any unassigned variable.
  move : ∀ s, Inv s → den s < target * num s → ∀ v : Fin n, assignOf s v = none →
    (∃ s₀, Inv s₀ ∧ assignOf s₀ = assignSet (assignOf s) v false ∧
      num s * den s₀ ≤ num s₀ * den s) ∨
    (∃ s₁, Inv s₁ ∧ assignOf s₁ = assignSet (assignOf s) v true ∧
      num s * den s₁ ≤ num s₁ * den s) ∨
    (∃ s₀, ∃ s₁, ∃ p₀ : PosFrac, ∃ p₁ : PosFrac, Inv s₀ ∧ Inv s₁ ∧
      assignOf s₀ = assignSet (assignOf s) v false ∧
      assignOf s₁ = assignSet (assignOf s) v true ∧
      p₀.den * p₁.den ≤ p₀.num * p₁.den + p₁.num * p₀.den ∧
      p₀.num * num s * den s₀ ≤ p₀.den * num s₀ * den s ∧
      p₁.num * num s * den s₁ ≤ p₁.den * num s₁ * den s)

/-- Embed a `DMRWeightedScoreGame` into a `FracAsymDelayer` on
`F ++ weightAtMostKAxioms n k`. -/
def DMRWeightedScoreGame.toFracAsymDelayer {n : Nat} {F : CNF n} {k target : Nat}
    (G : DMRWeightedScoreGame F k target) :
    FracAsymDelayer (F ++ weightAtMostKAxioms n k) target where
  State := G.State
  assignOf := G.assignOf
  num := G.num
  den := G.den
  den_pos := G.den_pos
  Inv := G.Inv
  no_falsified := by
    intro s hs hgt
    rw [cnf_hasFalsifiedClause_append, G.no_falsified s hs hgt,
      weightAtMostKAxioms_no_falsified_of_listWeight (G.weight_ok s hs hgt)]
    rfl
  move := G.move

/-- Embed a `DMRWeightedScoreGame` into a `FracAsymDelayer` on the base
formula `F` without weight axioms. -/
def DMRWeightedScoreGame.toBaseFracAsymDelayer {n : Nat} {F : CNF n} {k target : Nat}
    (G : DMRWeightedScoreGame F k target) :
    FracAsymDelayer F target where
  State := G.State
  assignOf := G.assignOf
  num := G.num
  den := G.den
  den_pos := G.den_pos
  Inv := G.Inv
  no_falsified := G.no_falsified
  move := G.move

/-- Weighted Tree-Resolution lower bound from an asymmetric `DMRWeightedScoreGame`. -/
theorem DMRWeightedScoreGame.weightedTreeRes_lower_bound
    {n : Nat} {F : CNF n} {k target : Nat}
    (G : DMRWeightedScoreGame F k target) (t : WeightedTreeResProof F k) (s : G.State)
    (hinv : G.Inv s) (hinit : G.assignOf s = emptyAssign n) (hunit : G.den s ≤ G.num s) :
    target ≤ t.tree.leaves ∧ target ≤ t.tree.size :=
  fracAsymDelayer_treeRes_lower_bound G.toFracAsymDelayer t.toTreeResProof s hinv hinit hunit

/-- Plain Tree-Resolution lower bound from an asymmetric `DMRWeightedScoreGame`. -/
theorem DMRWeightedScoreGame.treeRes_lower_bound
    {n : Nat} {F : CNF n} {k target : Nat}
    (G : DMRWeightedScoreGame F k target) (t : TreeResProof F) (s : G.State)
    (hinv : G.Inv s) (hinit : G.assignOf s = emptyAssign n) (hunit : G.den s ≤ G.num s) :
    target ≤ t.tree.leaves ∧ target ≤ t.tree.size :=
  fracAsymDelayer_treeRes_lower_bound G.toBaseFracAsymDelayer t s hinv hinit hunit

/-! ## Section 2: Public List-Product Helpers and Cutting Planes Derivations -/

/-- Product of a list of natural numbers (`1` on `[]`). -/
def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

/-- `listProdNat [] = 1`. -/
@[simp] theorem listProdNat_nil : listProdNat [] = 1 := rfl

/-- `listProdNat (x :: xs) = x * listProdNat xs`. -/
@[simp] theorem listProdNat_cons (x : Nat) (xs : List Nat) :
    listProdNat (x :: xs) = x * listProdNat xs := rfl

/-- Multiplicativity of `listProdNat` over append. -/
theorem listProdNat_append (xs ys : List Nat) :
    listProdNat (xs ++ ys) = listProdNat xs * listProdNat ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_assoc]

/-- Positivity of `listProdNat` when every entry is strictly positive. -/
theorem listProdNat_pos {L : List Nat} (h : ∀ x ∈ L, 0 < x) : 0 < listProdNat L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [listProdNat_cons]
    exact Nat.mul_pos (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Product of mapped constants `c` over `L` equals `c ^ L.length`. -/
theorem listProdNat_map_const {α : Type*} (L : List α) (c : Nat) :
    listProdNat (L.map fun _ => c) = c ^ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, listProdNat_cons, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- Pointwise monotonicity of `listProdNat` over mapped functions. -/
theorem listProdNat_map_le {α : Type*} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    listProdNat (L.map f) ≤ listProdNat (L.map g) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listProdNat_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Pointwise split lemma for `listProdNat`: if `f` splits linearly at a unique
coordinate `a ∈ L` (`L.Nodup`) and increases pointwise elsewhere in `L`, then
the product over `L` splits subadditively. -/
theorem listProdNat_split_pointwise {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (a : α) (ha : a ∈ L) (f f₀ f₁ : α → Nat)
    (hsplit : f a ≤ f₀ a + f₁ a)
    (hrest : ∀ b ∈ L, b ≠ a → f b ≤ f₀ b ∧ f b ≤ f₁ b) :
    listProdNat (L.map f) ≤ listProdNat (L.map f₀) + listProdNat (L.map f₁) := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNotMem, hxsNodup⟩
    simp only [List.map_cons, listProdNat_cons]
    by_cases hxa : x = a
    · subst hxa
      have h0 : listProdNat (xs.map f) ≤ listProdNat (xs.map f₀) :=
        listProdNat_map_le xs f f₀ fun b hb =>
          (hrest b (by simp [hb]) (fun hbx => hxNotMem (hbx ▸ hb))).1
      have h1 : listProdNat (xs.map f) ≤ listProdNat (xs.map f₁) :=
        listProdNat_map_le xs f f₁ fun b hb =>
          (hrest b (by simp [hb]) (fun hbx => hxNotMem (hbx ▸ hb))).2
      calc
        f x * listProdNat (xs.map f)
          ≤ (f₀ x + f₁ x) * listProdNat (xs.map f) := Nat.mul_le_mul_right _ hsplit
        _ = f₀ x * listProdNat (xs.map f) + f₁ x * listProdNat (xs.map f) := Nat.add_mul _ _ _
        _ ≤ f₀ x * listProdNat (xs.map f₀) + f₁ x * listProdNat (xs.map f₁) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ h1)
    · have haXs : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hxa
        · exact h
      have hxb := hrest x (by simp) hxa
      have hih := ih hxsNodup haXs fun b hb hba => hrest b (by simp [hb]) hba
      calc
        f x * listProdNat (xs.map f)
          ≤ f x * (listProdNat (xs.map f₀) + listProdNat (xs.map f₁)) := Nat.mul_le_mul_left _ hih
        _ = f x * listProdNat (xs.map f₀) + f x * listProdNat (xs.map f₁) := Nat.mul_add _ _ _
        _ ≤ f₀ x * listProdNat (xs.map f₀) + f₁ x * listProdNat (xs.map f₁) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hxb.1) (Nat.mul_le_mul_right _ hxb.2)

/-- Product bound counting coordinates where `p x = false`: if `f x ≤ 1` when
`p x = true` and `f x ≤ bound` everywhere (`1 ≤ bound`), then `listProdNat (L.map f)`
is at most `bound ^ (L.countP fun x => !p x)`. -/
theorem listProdNat_le_pow_of_count {α : Type*} (L : List α) (p : α → Bool)
    (f : α → Nat) (bound : Nat)
    (hle : ∀ x ∈ L, f x ≤ bound) (hone : ∀ x ∈ L, p x = true → f x ≤ 1) :
    listProdNat (L.map f) ≤ bound ^ (L.countP fun x => !p x) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hih := ih (fun y hy => hle y (by simp [hy])) (fun y hy hp => hone y (by simp [hy]) hp)
    simp only [List.map_cons, listProdNat_cons, List.countP_cons]
    cases hp : p x
    · simp only [Bool.not_false]
      have hfx : f x ≤ bound := hle x (by simp)
      calc
        f x * listProdNat (xs.map f)
          ≤ bound * bound ^ (xs.countP fun y => !p y) := Nat.mul_le_mul hfx hih
        _ = bound ^ (xs.countP (fun y => !p y) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        _ = bound ^ (xs.countP (fun y => !p y) + 1) := rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hfx : f x ≤ 1 := hone x (by simp) hp
      calc
        f x * listProdNat (xs.map f)
          ≤ 1 * bound ^ (xs.countP fun y => !p y) := Nat.mul_le_mul hfx hih
        _ = bound ^ (xs.countP fun y => !p y) := Nat.one_mul _

/-- If `f` vanishes at some coordinate `a ∈ L`, then `listProdNat (L.map f) = 0`. -/
theorem listProdNat_eq_zero_of_mem {α : Type*} (L : List α) (f : α → Nat)
    {a : α} (ha : a ∈ L) (hz : f a = 0) :
    listProdNat (L.map f) = 0 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, listProdNat_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h
      simp [hz]
    · simp [ih h]

/-- If `0 < listProdNat (L.map f)`, then `0 < f x` for every `x ∈ L`. -/
theorem pos_of_listProdNat_map_pos {α : Type*} (L : List α) (f : α → Nat)
    (hpos : 0 < listProdNat (L.map f)) {x : α} (hx : x ∈ L) :
    0 < f x := by
  by_contra h0
  have hzero : f x = 0 := Nat.eq_zero_of_not_pos h0
  rw [listProdNat_eq_zero_of_mem L f hx hzero] at hpos
  omega

/-- Counting injection lemma: if `g` maps `{x ∈ L₁ | p₁ x = true}` injectively
into `{y ∈ L₂ | p₂ y = true}` and `L₁.Nodup`, then `L₁.countP p₁ ≤ L₂.countP p₂`. -/
theorem countP_le_of_inj_image {α β : Type} [DecidableEq α] [DecidableEq β]
    (L₁ : List α) (L₂ : List β) (p₁ : α → Bool) (p₂ : β → Bool) (g : α → β)
    (hnd : L₁.Nodup)
    (himg : ∀ x ∈ L₁, p₁ x = true → g x ∈ L₂ ∧ p₂ (g x) = true)
    (hinj : ∀ x₁ ∈ L₁, p₁ x₁ = true → ∀ x₂ ∈ L₁, p₁ x₂ = true → g x₁ = g x₂ → x₁ = x₂) :
    L₁.countP p₁ ≤ L₂.countP p₂ := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hfnd : (L₁.filter p₁).Nodup := hnd.filter p₁
  have hgnd : ((L₁.filter p₁).map g).Nodup := by
    rw [List.nodup_map_iff_inj_on hfnd]
    intro x₁ hx₁ x₂ hx₂ heq
    rw [List.mem_filter] at hx₁ hx₂
    exact hinj x₁ hx₁.1 hx₁.2 x₂ hx₂.1 hx₂.2 heq
  have hsub : ∀ y ∈ (L₁.filter p₁).map g, y ∈ L₂.filter p₂ := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [List.mem_filter] at hx
    rw [List.mem_filter]
    exact himg x hx.1 hx.2
  have hle := nodup_length_le_of_subset ((L₁.filter p₁).map g) (L₂.filter p₂) hgnd hsub
  simpa using hle

/-- Valid Cutting Planes derivation trace over `cnf`. -/
structure CPDerivation {n : Nat} (cnf : CNF n) where
  -- Sequence of Cutting Planes derivation steps.
  steps : List (CPStep n)
  -- Validity certificate starting from the empty proof context.
  valid : cpStepsValid cnf [] steps = true

/-- Output inequalities generated by a `CPDerivation`. -/
def CPDerivation.out {n : Nat} {cnf : CNF n} (d : CPDerivation cnf) : List (CPLineq n) :=
  cpRun [] d.steps

/-- Length of `cpRun prev ss` equals `prev.length + ss.length`. -/
theorem cpRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n)) :
    (cpRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => simp [cpRun]
  | cons s ss ih =>
    have hstep : cpRun prev (s :: ss) = cpRun (prev ++ [CPStep.ineq prev s]) ss := rfl
    rw [hstep, ih]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- `d.out.length = d.steps.length`. -/
@[simp] theorem CPDerivation.out_length {n : Nat} {cnf : CNF n} (d : CPDerivation cnf) :
    d.out.length = d.steps.length := by
  simpa [CPDerivation.out] using cpRun_length (n := n) [] d.steps

/-- Append a validated batch of steps onto an existing `CPDerivation`. -/
def CPDerivation.append {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (extra : List (CPStep n)) (hex : cpStepsValid cnf d.out extra = true) :
    CPDerivation cnf where
  steps := d.steps ++ extra
  valid := by
    rw [cpStepsValid_append, d.valid]
    exact hex

/-- Output of `d.append` equals `cpRun d.out extra`. -/
theorem CPDerivation.append_out {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (extra : List (CPStep n)) (hex : cpStepsValid cnf d.out extra = true) :
    (d.append extra hex).out = cpRun d.out extra := by
  simp [CPDerivation.append, CPDerivation.out, cpRun_append]

/-- Every index in `d.out` is preserved by `d.append`. -/
theorem CPDerivation.append_getD_old {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (extra : List (CPStep n)) (hex : cpStepsValid cnf d.out extra = true)
    {i : Nat} (hi : i < d.steps.length) :
    (d.append extra hex).out.getD i (CPLineq.zero n) = d.out.getD i (CPLineq.zero n) := by
  rw [d.append_out extra hex]
  exact cpRun_prefix_getD d.out extra (by simpa using hi)

/-- Push a single validated step onto an existing `CPDerivation`. -/
def CPDerivation.push {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (s : CPStep n) (hs : CPStep.isValid cnf d.out s = true) :
    CPDerivation cnf :=
  d.append [s] (by
    have hv : cpStepsValid cnf d.out [s] = (CPStep.isValid cnf d.out s && true) := rfl
    rw [hv, hs]
    rfl)

/-- Length after pushing one step increases by `1`. -/
@[simp] theorem CPDerivation.push_length {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (s : CPStep n) (hs : CPStep.isValid cnf d.out s = true) :
    (d.push s hs).steps.length = d.steps.length + 1 := by
  simp [CPDerivation.push, CPDerivation.append]

/-- The newly pushed line sits at index `d.steps.length`. -/
theorem CPDerivation.push_getD_new {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (s : CPStep n) (hs : CPStep.isValid cnf d.out s = true) :
    (d.push s hs).out.getD d.steps.length (CPLineq.zero n) = CPStep.ineq d.out s := by
  have hout : (d.push s hs).out = d.out ++ [CPStep.ineq d.out s] := by
    simp [CPDerivation.push, CPDerivation.append_out]
    rfl
  rw [hout]
  have hlen : d.out.length = d.steps.length := d.out_length
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

/-- All earlier indices are preserved by `push`. -/
theorem CPDerivation.push_getD_old {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (s : CPStep n) (hs : CPStep.isValid cnf d.out s = true)
    {i : Nat} (hi : i < d.steps.length) :
    (d.push s hs).out.getD i (CPLineq.zero n) = d.out.getD i (CPLineq.zero n) :=
  d.append_getD_old [s] _ hi

/-- Addition step equation for `CPStep.ineq` preserving `List.getD`. -/
theorem cpStep_ineq_add {n : Nat} (prev : List (CPLineq n)) (i j : Nat) :
    CPStep.ineq prev (.add i j) =
      (prev.getD i (CPLineq.zero n)).add (prev.getD j (CPLineq.zero n)) := rfl

/-- Scaling step equation for `CPStep.ineq` preserving `List.getD`. -/
theorem cpStep_ineq_scale {n : Nat} (prev : List (CPLineq n)) (m i : Nat) :
    CPStep.ineq prev (.scale m i) = CPLineq.scale m (prev.getD i (CPLineq.zero n)) := rfl

/-- Division step equation for `CPStep.ineq` preserving `List.getD`. -/
theorem cpStep_ineq_div {n : Nat} (prev : List (CPLineq n)) (d i : Nat) :
    CPStep.ineq prev (.div d i) = CPLineq.div d (prev.getD i (CPLineq.zero n)) := rfl

/-- Construct a `CPProof cnf` from any nonempty `CPDerivation` whose last line
satisfies `CPLineq.isContradiction`. -/
def CPDerivation.toCPProof {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (hne : d.steps ≠ [])
    (hcontra : (d.out.getD (d.steps.length - 1) (CPLineq.zero n)).isContradiction = true) :
    CPProof cnf where
  steps := d.steps
  valid := d.valid
  nonempty := hne
  last_contra := hcontra

/-- At-most-one linear inequality `sum_{v in S} (-x_v) >= -1`. -/
def atMostOneLineq {n : Nat} (S : List (Fin n)) : CPLineq n where
  coeffs := fun w => if w ∈ S then -1 else 0
  rhs := -1

/-- Binary negative clause `not x_u \/ not x_v`. -/
def negPairClause {n : Nat} (u v : Fin n) : Clause n :=
  [Lit.mk u false, Lit.mk v false]

/-- Cutting Planes linear translation of `negPairClause u v` when `u != v`. -/
theorem clauseToCPLineq_negPair {n : Nat} {u v : Fin n} (hne : u ≠ v) :
    clauseToCPLineq (negPairClause u v) =
      ⟨fun w => (if w = u then -1 else 0) + (if w = v then -1 else 0), -1⟩ := by
  apply cpLineq_eq_of
  · intro w
    simp only [clauseToCPLineq, negPairClause, intSum_cons, intSum_nil, beq_iff_eq]
    by_cases hwu : w = u
    · subst hwu; simp [hne, Ne.symm hne]
    · by_cases hwv : w = v
      · subst hwv; simp [hne, Ne.symm hne]
      · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
  · simp [clauseToCPLineq, negPairClause, intSum_cons, intSum_nil]

/-- Star inequality `-T.length * x_u - sum_{v in T} x_v >= -T.length`. -/
def negStarLineq {n : Nat} (u : Fin n) (T : List (Fin n)) : CPLineq n where
  coeffs := fun w => if w = u then -(T.length : Int) else if w ∈ T then -1 else 0
  rhs := -(T.length : Int)

/-- Ceiling division identity `ceilDiv (-(2 * m + 1)) (m + 1) = -1`. -/
theorem ceilDiv_neg_two_mul_add_one (m : Nat) :
    ceilDiv (-(2 * (m : Int) + 1)) (m + 1) = -1 := by
  unfold ceilDiv
  have hnat : (2 * m + 1) / (m + 1) = 1 := by
    rw [show 2 * m + 1 = m + 1 * (m + 1) by ring,
      Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (Nat.lt_succ_self m)]
  have hneg : -(-(2 * (m : Int) + 1)) = ((2 * m + 1 : Nat) : Int) := by push_cast; ring
  rw [hneg]
  norm_cast
  rw [hnat]
  rfl

/-- Derives `negStarLineq u T` from pairwise negative clauses `{negPairClause u v | v in T}`
in at most `2 * T.length` Cutting Planes steps, preserving all prior lines. -/
def cpDeriveNegStar {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (u : Fin n) (T : List (Fin n)) (hnd : T.Nodup) (hu : u ∉ T) (hne : T ≠ [])
    (hmem : ∀ v ∈ T, negPairClause u v ∈ cnf) :
    { d' : CPDerivation cnf //
      d'.steps.length ≤ d.steps.length + 2 * T.length ∧
      d.steps.length < d'.steps.length ∧
      d'.out.getD (d'.steps.length - 1) (CPLineq.zero n) = negStarLineq u T ∧
      ∀ i < d.steps.length, d'.out.getD i (CPLineq.zero n) = d.out.getD i (CPLineq.zero n) } := by
  induction T generalizing d with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
    have hvne : u ≠ v := fun heq => hu (heq ▸ List.mem_cons_self)
    have hvMem : negPairClause u v ∈ cnf := hmem v (by simp)
    let d1 := d.push (.axiomClause (negPairClause u v)) (by simp [CPStep.isValid, hvMem])
    have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
    have hd1Line : d1.out.getD d.steps.length (CPLineq.zero n) =
        clauseToCPLineq (negPairClause u v) := d.push_getD_new _ _
    cases vs with
    | nil =>
      refine ⟨d1, ?_, ?_, ?_, ?_⟩
      · simp [hd1Len]
      · simp [hd1Len]
      · rw [hd1Len, Nat.add_sub_cancel, hd1Line, clauseToCPLineq_negPair hvne]
        apply cpLineq_eq_of
        · intro w
          simp only [negStarLineq, List.length_singleton, Nat.cast_one]
          by_cases hwu : w = u
          · subst hwu; simp [hvne]
          · by_cases hwv : w = v
            · subst hwv; simp [Ne.symm hvne]
            · simp [hwu, hwv]
        · simp [negStarLineq]
      · intro i hi
        exact d.push_getD_old _ _ hi
    | cons v' vs' =>
      have hvsNe : v' :: vs' ≠ [] := by simp
      have hndVs : (v' :: vs').Nodup := (List.nodup_cons.mp hnd).2
      have hvNotVs : v ∉ v' :: vs' := (List.nodup_cons.mp hnd).1
      have huVs : u ∉ v' :: vs' := fun h => hu (by simp [h])
      have hmemVs : ∀ w ∈ v' :: vs', negPairClause u w ∈ cnf :=
        fun w hw => hmem w (by simp [hw])
      rcases ih d1 hndVs huVs hvsNe hmemVs with ⟨d2, hd2Len, hd2Lt, hd2Last, hd2Old⟩
      let idx1 := d.steps.length
      let idx2 := d2.steps.length - 1
      have hidx1Lt : idx1 < d1.steps.length := by omega
      have hidx1Lt2 : idx1 < d2.steps.length := Nat.lt_trans hidx1Lt hd2Lt
      have hidx2Lt2 : idx2 < d2.steps.length := Nat.sub_lt (by omega) (by omega)
      have hvAdd : CPStep.isValid cnf d2.out (.add idx1 idx2) = true := by
        simp [CPStep.isValid, d2.out_length, hidx1Lt2, hidx2Lt2]
      let d3 := d2.push (.add idx1 idx2) hvAdd
      refine ⟨d3, ?_, ?_, ?_, ?_⟩
      · have hd3 : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
        simp only [List.length_cons] at hd2Len ⊢
        omega
      · have hd3 : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
        omega
      · have hd3Len : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
        rw [hd3Len, Nat.add_sub_cancel, d2.push_getD_new]
        have hline1 : d2.out.getD idx1 (CPLineq.zero n) = clauseToCPLineq (negPairClause u v) := by
          rw [hd2Old idx1 hidx1Lt]
          exact hd1Line
        have hstep : CPStep.ineq d2.out (.add idx1 idx2) =
            (d2.out.getD idx1 (CPLineq.zero n)).add (d2.out.getD idx2 (CPLineq.zero n)) := rfl
        rw [hstep, hline1, hd2Last, clauseToCPLineq_negPair hvne]
        apply cpLineq_eq_of
        · intro w
          simp only [CPLineq.add, negStarLineq, List.length_cons, Nat.cast_add, Nat.cast_one]
          by_cases hwu : w = u
          · subst hwu
            simp [hvne]
          · by_cases hwv : w = v
            · subst hwv
              simp [Ne.symm hvne, hvNotVs]
            · by_cases hwm : w ∈ v' :: vs'
              · simp [hwu, hwv, hwm]
              · simp [hwu, hwv, hwm]
        · simp only [CPLineq.add, negStarLineq, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
      · intro i hi
        have hid1 : i < d1.steps.length := by omega
        have hid2 : i < d2.steps.length := Nat.lt_trans hid1 hd2Lt
        rw [d2.push_getD_old _ _ hid2, hd2Old i hid1]
        exact d.push_getD_old _ _ hi

/-- Derive the at-most-one inequality `atMostOneLineq S` (`sum_{w in S} (-x_w) >= -1`)
from all pairwise negative clauses `{negPairClause u v | u, v in S, u != v}`
in at most `4 * S.length ^ 2` Cutting Planes steps, preserving all prior lines. -/
def cpDeriveAtMostOne {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (S : List (Fin n)) (hnd : S.Nodup) (hne : S ≠ [])
    (hmem : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → negPairClause u v ∈ cnf) :
    { d' : CPDerivation cnf //
      d'.steps.length ≤ d.steps.length + 4 * S.length ^ 2 ∧
      d.steps.length < d'.steps.length ∧
      d'.out.getD (d'.steps.length - 1) (CPLineq.zero n) = atMostOneLineq S ∧
      ∀ i < d.steps.length, d'.out.getD i (CPLineq.zero n) = d.out.getD i (CPLineq.zero n) } := by
  induction S generalizing d with
  | nil => exact absurd rfl hne
  | cons u us ih =>
    cases us with
    | nil =>
      have hvU : CPStep.isValid cnf d.out (.axiomUpper u) = true := rfl
      let d1 := d.push (.axiomUpper u) hvU
      have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
      refine ⟨d1, ?_, ?_, ?_, ?_⟩
      · simp [hd1Len]
      · omega
      · rw [hd1Len, Nat.add_sub_cancel]
        dsimp only [d1]
        rw [d.push_getD_new (.axiomUpper u) hvU]
        apply cpLineq_eq_of
        · intro w
          have hstep : (CPStep.ineq d.out (.axiomUpper u)).coeffs w =
              (if (w == u) = true then -1 else 0) := rfl
          rw [hstep]
          simp only [atMostOneLineq, List.mem_singleton]
          by_cases hwu : w = u
          · subst hwu; simp
          · have hbeq : (w == u) = false := beq_false_of_ne hwu
            simp [hwu, hbeq]
        · rfl
      · intro i hi
        exact d.push_getD_old _ _ hi
    | cons u' us' =>
      have hndUs : (u' :: us').Nodup := (List.nodup_cons.mp hnd).2
      have huNotUs : u ∉ u' :: us' := (List.nodup_cons.mp hnd).1
      have husNe : u' :: us' ≠ [] := by simp
      have hmemUs : ∀ a ∈ u' :: us', ∀ b ∈ u' :: us', a ≠ b → negPairClause a b ∈ cnf :=
        fun a ha b hb hab => hmem a (by simp [ha]) b (by simp [hb]) hab
      rcases ih d hndUs husNe hmemUs with ⟨d1, hd1Len, hd1Lt, hd1Last, hd1Old⟩
      have hmemStar : ∀ v ∈ u' :: us', negPairClause u v ∈ cnf :=
        fun v hv => hmem u (by simp) v (by simp [hv]) (fun heq => huNotUs (heq ▸ hv))
      rcases cpDeriveNegStar d1 u (u' :: us') hndUs huNotUs husNe hmemStar with
        ⟨d2, hd2Len, hd2Lt, hd2Last, hd2Old⟩
      let idxPrev := d1.steps.length - 1
      let idxStar := d2.steps.length - 1
      have hidxPrev1 : idxPrev < d1.steps.length := Nat.sub_lt (by omega) (by omega)
      have hidxPrev2 : idxPrev < d2.steps.length := Nat.lt_trans hidxPrev1 hd2Lt
      have hidxStar2 : idxStar < d2.steps.length := Nat.sub_lt (by omega) (by omega)
      have hvU2 : CPStep.isValid cnf d2.out (.axiomUpper u) = true := rfl
      let d3 := d2.push (.axiomUpper u) hvU2
      have hd3Len : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
      let idxU := d2.steps.length
      have hidxU3 : idxU < d3.steps.length := by omega
      have hidxStar3 : idxStar < d3.steps.length := by omega
      have hidxPrev3 : idxPrev < d3.steps.length := by omega
      have hvAdd3 : CPStep.isValid cnf d3.out (.add idxStar idxU) = true := by
        simp [CPStep.isValid, d3.out_length, hidxStar3, hidxU3]
      let d4 := d3.push (.add idxStar idxU) hvAdd3
      have hd4Len : d4.steps.length = d3.steps.length + 1 := d3.push_length _ _
      let idxSumU := d3.steps.length
      let m := (u' :: us').length
      have hidxPrev4 : idxPrev < d4.steps.length := by omega
      have hvScale4 : CPStep.isValid cnf d4.out (.scale m idxPrev) = true := by
        simp [CPStep.isValid, d4.out_length, hidxPrev4]
      let d5 := d4.push (.scale m idxPrev) hvScale4
      have hd5Len : d5.steps.length = d4.steps.length + 1 := d4.push_length _ _
      let idxScaled := d4.steps.length
      have hidxSumU5 : idxSumU < d5.steps.length := by omega
      have hidxScaled5 : idxScaled < d5.steps.length := by omega
      have hvAdd5 : CPStep.isValid cnf d5.out (.add idxSumU idxScaled) = true := by
        simp [CPStep.isValid, d5.out_length, hidxSumU5, hidxScaled5]
      let d6 := d5.push (.add idxSumU idxScaled) hvAdd5
      have hd6Len : d6.steps.length = d5.steps.length + 1 := d5.push_length _ _
      let idxPreDiv := d5.steps.length
      have hpreDivLine : d6.out.getD idxPreDiv (CPLineq.zero n) =
          ⟨fun w => if w ∈ u :: u' :: us' then -((m : Int) + 1) else 0,
            -(2 * (m : Int) + 1)⟩ := by
        have hget : d6.out.getD idxPreDiv (CPLineq.zero n) =
            CPStep.ineq d5.out (.add idxSumU idxScaled) := by
          dsimp only [d6, idxPreDiv]
          exact d5.push_getD_new (.add idxSumU idxScaled) hvAdd5
        have hStarOut : d3.out.getD idxStar (CPLineq.zero n) = negStarLineq u (u' :: us') := by
          dsimp only [d3]
          rw [d2.push_getD_old (.axiomUpper u) hvU2 hidxStar2, hd2Last]
        have hUOut : d3.out.getD idxU (CPLineq.zero n) = CPStep.ineq d2.out (.axiomUpper u) := by
          dsimp only [d3, idxU]
          exact d2.push_getD_new (.axiomUpper u) hvU2
        have hSumUOut : d5.out.getD idxSumU (CPLineq.zero n) =
            (d3.out.getD idxStar (CPLineq.zero n)).add (d3.out.getD idxU (CPLineq.zero n)) := by
          have h54 : d5.out.getD idxSumU (CPLineq.zero n) = d4.out.getD idxSumU (CPLineq.zero n) := by
            dsimp only [d5]
            exact d4.push_getD_old (.scale m idxPrev) hvScale4 (by omega)
          have h43 : d4.out.getD idxSumU (CPLineq.zero n) =
              CPStep.ineq d3.out (.add idxStar idxU) := by
            dsimp only [d4, idxSumU]
            exact d3.push_getD_new (.add idxStar idxU) hvAdd3
          rw [h54, h43, cpStep_ineq_add]
        have hPrevOut : d4.out.getD idxPrev (CPLineq.zero n) = atMostOneLineq (u' :: us') := by
          have h43 : d4.out.getD idxPrev (CPLineq.zero n) = d3.out.getD idxPrev (CPLineq.zero n) := by
            dsimp only [d4]
            exact d3.push_getD_old (.add idxStar idxU) hvAdd3 hidxPrev3
          have h32 : d3.out.getD idxPrev (CPLineq.zero n) = d2.out.getD idxPrev (CPLineq.zero n) := by
            dsimp only [d3]
            exact d2.push_getD_old (.axiomUpper u) hvU2 hidxPrev2
          rw [h43, h32, hd2Old idxPrev hidxPrev1, hd1Last]
        have hScaledOut : d5.out.getD idxScaled (CPLineq.zero n) =
            CPLineq.scale m (atMostOneLineq (u' :: us')) := by
          have h54 : d5.out.getD idxScaled (CPLineq.zero n) =
              CPStep.ineq d4.out (.scale m idxPrev) := by
            dsimp only [d5, idxScaled]
            exact d4.push_getD_new (.scale m idxPrev) hvScale4
          rw [h54, cpStep_ineq_scale, hPrevOut]
        rw [hget, cpStep_ineq_add, hSumUOut, hStarOut, hUOut, hScaledOut]
        apply cpLineq_eq_of
        · intro w
          simp only [CPLineq.add, CPLineq.scale, negStarLineq, atMostOneLineq]
          have hUcoeff : (CPStep.ineq d2.out (.axiomUpper u)).coeffs w =
              (if (w == u) = true then -1 else 0) := rfl
          rw [hUcoeff]
          by_cases hwu : w = u
          · subst hwu
            simp [huNotUs, m]
            ring
          · have hbeq : (w == u) = false := beq_false_of_ne hwu
            by_cases hwus : w ∈ u' :: us'
            · have hcons : w ∈ u :: u' :: us' := by simp [hwus]
              simp [hwu, hbeq, hwus, hcons, m]
            · have hcons : w ∉ u :: u' :: us' := by simp [hwu, hwus]
              simp [hwu, hbeq, hwus, hcons]
        · simp only [CPLineq.add, CPLineq.scale, negStarLineq, atMostOneLineq, m]
          have hUrhs : (CPStep.ineq d2.out (.axiomUpper u)).rhs = -1 := rfl
          rw [hUrhs]
          ring
      have hidxPreDiv6 : idxPreDiv < d6.steps.length := by omega
      have hdivValid : CPStep.isValid cnf d6.out (.div (m + 1) idxPreDiv) = true := by
        have hvalidDef : CPStep.isValid cnf d6.out (.div (m + 1) idxPreDiv) =
            (decide (idxPreDiv < d6.out.length) && decide (0 < m + 1) &&
              (List.finRange n).all fun v =>
                (d6.out.getD idxPreDiv (CPLineq.zero n)).coeffs v % ↑(m + 1) == 0) := rfl
        rw [hvalidDef, d6.out_length, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨hidxPreDiv6, Nat.succ_pos m⟩, fun w _ => ?_⟩
        rw [beq_iff_eq, hpreDivLine]
        dsimp only
        by_cases hw : w ∈ u :: u' :: us'
        · simp only [hw, ↓reduceIte]
          rw [show -((m : Int) + 1) = (-1) * ↑(m + 1) by push_cast; ring, Int.mul_emod_left]
        · simp [hw]
      let d7 := d6.push (.div (m + 1) idxPreDiv) hdivValid
      have hd7Len : d7.steps.length = d6.steps.length + 1 := d6.push_length _ _
      refine ⟨d7, ?_, ?_, ?_, ?_⟩
      · have hm1 : (u :: u' :: us').length = m + 1 := rfl
        rw [hm1]
        have hquad : 4 * m ^ 2 + 2 * m + 5 ≤ 4 * (m + 1) ^ 2 := by nlinarith
        have hd12 : d1.steps.length ≤ d.steps.length + 4 * m ^ 2 := by
          simpa [m] using hd1Len
        have hd23 : d2.steps.length ≤ d1.steps.length + 2 * m := by
          simpa [m] using hd2Len
        omega
      · omega
      · rw [hd7Len, Nat.add_sub_cancel]
        dsimp only [d7]
        rw [d6.push_getD_new (.div (m + 1) idxPreDiv) hdivValid, cpStep_ineq_div, hpreDivLine]
        apply cpLineq_eq_of
        · intro w
          simp only [CPLineq.div, atMostOneLineq]
          by_cases hw : w ∈ u :: u' :: us'
          · simp only [hw, ↓reduceIte]
            have hneg : -((m : Int) + 1) = -(((m + 1 : Nat) : Int)) := by push_cast; ring
            rw [hneg, Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by positivity)]
          · simp [hw]
        · simp only [CPLineq.div, atMostOneLineq]
          exact ceilDiv_neg_two_mul_add_one m
      · intro i hi
        have hid1 : i < d1.steps.length := Nat.lt_trans hi hd1Lt
        have hid2 : i < d2.steps.length := Nat.lt_trans hid1 hd2Lt
        have hid3 : i < d3.steps.length := by omega
        have hid4 : i < d4.steps.length := by omega
        have hid5 : i < d5.steps.length := by omega
        have hid6 : i < d6.steps.length := by omega
        have h76 : d7.out.getD i (CPLineq.zero n) = d6.out.getD i (CPLineq.zero n) := by
          dsimp only [d7]; exact d6.push_getD_old (.div (m + 1) idxPreDiv) hdivValid hid6
        have h65 : d6.out.getD i (CPLineq.zero n) = d5.out.getD i (CPLineq.zero n) := by
          dsimp only [d6]; exact d5.push_getD_old (.add idxSumU idxScaled) hvAdd5 hid5
        have h54 : d5.out.getD i (CPLineq.zero n) = d4.out.getD i (CPLineq.zero n) := by
          dsimp only [d5]; exact d4.push_getD_old (.scale m idxPrev) hvScale4 hid4
        have h43 : d4.out.getD i (CPLineq.zero n) = d3.out.getD i (CPLineq.zero n) := by
          dsimp only [d4]; exact d3.push_getD_old (.add idxStar idxU) hvAdd3 hid3
        have h32 : d3.out.getD i (CPLineq.zero n) = d2.out.getD i (CPLineq.zero n) := by
          dsimp only [d3]; exact d2.push_getD_old (.axiomUpper u) hvU2 hid2
        rw [h76, h65, h54, h43, h32, hd2Old i hid1, hd1Old i hi]

/-- Sums the lines at indices `idxs` inside `d` (`idxs ≠ []`) by adding them
sequentially, preserving all pre-existing lines. -/
def cpDeriveSumIndices {n : Nat} {cnf : CNF n} (d : CPDerivation cnf)
    (idxs : List Nat) (hne : idxs ≠ []) (hbound : ∀ i ∈ idxs, i < d.steps.length) :
    { d' : CPDerivation cnf //
      d'.steps.length ≤ d.steps.length + idxs.length ∧
      d.steps.length ≤ d'.steps.length ∧
      0 < d'.steps.length ∧
      (∀ v : Fin n,
        (d'.out.getD (d'.steps.length - 1) (CPLineq.zero n)).coeffs v =
          intSum idxs fun i => (d.out.getD i (CPLineq.zero n)).coeffs v) ∧
      (d'.out.getD (d'.steps.length - 1) (CPLineq.zero n)).rhs =
        (intSum idxs fun i => (d.out.getD i (CPLineq.zero n)).rhs) ∧
      ∀ j < d.steps.length, d'.out.getD j (CPLineq.zero n) = d.out.getD j (CPLineq.zero n) } := by
  induction idxs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : a < d.steps.length := hbound a (by simp)
      have hvS : CPStep.isValid cnf d.out (.scale 1 a) = true := by
        simp [CPStep.isValid, d.out_length, ha]
      let d1 := d.push (.scale 1 a) hvS
      have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
      refine ⟨d1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · omega
      · omega
      · intro v
        rw [hd1Len, Nat.add_sub_cancel]
        dsimp only [d1]
        rw [d.push_getD_new (.scale 1 a) hvS, cpStep_ineq_scale]
        simp [CPLineq.scale, intSum_cons, intSum_nil]
      · rw [hd1Len, Nat.add_sub_cancel]
        dsimp only [d1]
        rw [d.push_getD_new (.scale 1 a) hvS, cpStep_ineq_scale]
        simp [CPLineq.scale, intSum_cons, intSum_nil]
      · intro j hj
        exact d.push_getD_old (.scale 1 a) hvS hj
    | cons b bs =>
      have hneRest : b :: bs ≠ [] := by simp
      have hboundRest : ∀ i ∈ b :: bs, i < d.steps.length := fun i hi => hbound i (by simp [hi])
      rcases ih hneRest hboundRest with ⟨d1, hlen1, hge1, hpos1, hcoeff1, hrhs1, hold1⟩
      have ha1 : a < d1.steps.length := Nat.lt_of_lt_of_le (hbound a (by simp)) hge1
      have hlast1 : d1.steps.length - 1 < d1.steps.length := Nat.sub_lt hpos1 (by omega)
      have hvA : CPStep.isValid cnf d1.out (.add a (d1.steps.length - 1)) = true := by
        simp [CPStep.isValid, d1.out_length, ha1, hlast1]
      let d2 := d1.push (.add a (d1.steps.length - 1)) hvA
      have hd2Len : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
      refine ⟨d2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hlen1 ⊢
        omega
      · omega
      · omega
      · intro v
        rw [hd2Len, Nat.add_sub_cancel]
        dsimp only [d2]
        rw [d1.push_getD_new (.add a (d1.steps.length - 1)) hvA, cpStep_ineq_add]
        simp only [CPLineq.add, hold1 a (hbound a (by simp)), hcoeff1 v, intSum_cons]
      · rw [hd2Len, Nat.add_sub_cancel]
        dsimp only [d2]
        rw [d1.push_getD_new (.add a (d1.steps.length - 1)) hvA, cpStep_ineq_add]
        simp only [CPLineq.add, hold1 a (hbound a (by simp)), hrhs1, intSum_cons]
      · intro j hj
        have hj1 : j < d1.steps.length := Nat.lt_of_lt_of_le hj hge1
        dsimp only [d2]
        rw [d1.push_getD_old (.add a (d1.steps.length - 1)) hvA hj1, hold1 j hj]

/-- Complement counting identity `countP p + countP (!p) = length`. -/
theorem list_countP_add_not {α : Type} (L : List α) (p : α → Bool) :
    L.countP p + L.countP (fun x => !p x) = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] <;> omega

/-- At least one leaf exists in any `TreeResTree`. -/
theorem treeResTree_one_le_leaves {n : Nat} (t : TreeResTree n) : 1 ≤ t.leaves := by
  induction t with
  | leaf c => rfl
  | resolve v c l r ihl ihr =>
    have h : (TreeResTree.resolve v c l r).leaves = l.leaves + r.leaves := rfl
    omega

/-- Every `TreeResTree` has size at least `1`. -/
theorem treeResTree_one_le_size {n : Nat} (t : TreeResTree n) : 1 ≤ t.size :=
  le_trans (treeResTree_one_le_leaves t) t.leaves_le_size

/-- Length bound for `flatMap` when every fiber has length at most `B`. -/
theorem list_flatMap_length_le {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ L, (f x).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    nlinarith

/-- Length of `filterMap` never exceeds the length of the input list. -/
theorem list_filterMap_length_le {α β : Type} (L : List α) (f : α → Option β) :
    (L.filterMap f).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hfx : f x <;> simp [hfx] <;> omega

/-- Upper bound on `cnfSize` when every clause has length at most `B`. -/
theorem cnfSize_le_of_clause_len {n : Nat} (F : CNF n) (B : Nat)
    (h : ∀ c ∈ F, c.length ≤ B) : cnfSize F ≤ F.length * (B + 1) := by
  induction F with
  | nil =>
    have h0 : cnfSize ([] : CNF n) = 0 := rfl
    simp [h0]
  | cons c cs ih =>
    have hc : cnfSize (c :: cs) = c.length + 1 + cnfSize cs := rfl
    rw [hc]
    have hclen := h c (by simp)
    have hcs := ih fun c' hc' => h c' (by simp [hc'])
    simp only [List.length_cons]
    nlinarith

/-- Indicator `intSum` vanishes when `f x = false` on all elements of `L`. -/
theorem intSum_indicator_zero {α : Type} (L : List α) (f : α → Bool)
    (hz : ∀ x ∈ L, f x = false) :
    intSum L (fun x => if f x = true then (1 : Int) else 0) = 0 := by
  induction L with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
    rw [intSum_cons, hz x (by simp)]
    simp [ih fun y hy => hz y (by simp [hy])]

/-- Indicator `intSum` equals `1` when a nodup list contains a unique matching entry. -/
theorem intSum_nodup_indicator_one {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Bool) (a : α) (ha : a ∈ L) (huniq : ∀ x ∈ L, f x = true ↔ x = a) :
    intSum L (fun x => if f x = true then (1 : Int) else 0) = 1 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [intSum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hfx : f x = true := (huniq x (by simp)).2 rfl
      have hz : ∀ y ∈ xs, f y = false := by
        intro y hy
        by_contra hne
        rw [Bool.not_eq_false] at hne
        exact hnd.1 (by have := (huniq y (by simp [hy])).1 hne; simpa [this] using hy)
      have hrest := intSum_indicator_zero xs f hz
      simp [hfx, hrest]
    · have hfx : f x = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        exact hxa ((huniq x (by simp)).1 hne)
      have haxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hxa
        · exact h
      have hih := ih hnd.2 haxs fun y hy => huniq y (by simp [hy])
      simp [hfx, hih]

/-! ## Section 3: Weight-`k` Block-Totality Separation (`FPTTreeRes` vs. `FPTCP`) -/

/-- Variable encoding block `a : Fin (k + 1)` and option `j : Fin m`. -/
def blockVar (k m : Nat) (a : Fin (k + 1)) (j : Fin m) : Fin ((k + 1) * m) :=
  ⟨a.val * m + j.val, by
    have ha : a.val + 1 ≤ k + 1 := a.isLt
    calc
      a.val * m + j.val < a.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (a.val + 1) * m := by ring
      _ ≤ (k + 1) * m := Nat.mul_le_mul_right m ha⟩

/-- Injectivity of `blockVar k m`. -/
theorem blockVar_injective {k m : Nat} {a₁ a₂ : Fin (k + 1)} {j₁ j₂ : Fin m}
    (h : blockVar k m a₁ j₁ = blockVar k m a₂ j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hv : a₁.val * m + j₁.val = a₂.val * m + j₂.val := congrArg Fin.val h
  have hlt1 : j₁.val < m := j₁.isLt
  have hlt2 : j₂.val < m := j₂.isLt
  have ha : a₁.val = a₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h12 | h21
    · have : a₁.val * m + j₁.val < a₂.val * m := by nlinarith
      omega
    · have : a₂.val * m + j₂.val < a₁.val * m := by nlinarith
      omega
  have hj : j₁.val = j₂.val := by
    rw [ha] at hv
    omega
  exact ⟨Fin.ext ha, Fin.ext hj⟩

/-- Decode any variable `w : Fin ((k + 1) * m)` into `blockVar k m a j`. -/
theorem blockVar_surjective {k m : Nat} (w : Fin ((k + 1) * m)) :
    ∃ a : Fin (k + 1), ∃ j : Fin m, blockVar k m a j = w ∧ a.val = w.val / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 w
  have haLt : w.val / m < k + 1 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using w.isLt)
  refine ⟨⟨w.val / m, haLt⟩, ⟨w.val % m, Nat.mod_lt _ hm⟩, ?_, rfl⟩
  apply Fin.ext
  dsimp only [blockVar]
  rw [Nat.mul_comm (w.val / m) m]
  exact Nat.div_add_mod w.val m

/-- Totality clause asserting that block `a` chooses at least one variable. -/
def blockClause (k m : Nat) (a : Fin (k + 1)) : Clause ((k + 1) * m) :=
  (List.finRange m).map fun j => Lit.mk (blockVar k m a j) true

/-- Parameterized weight-`k` block-totality CNF over `(k + 1) * m` variables:
every block `a : Fin (k + 1)` has one positive totality clause of width `m`. -/
def blockTotalCNF (k m : Nat) : CNF ((k + 1) * m) :=
  (List.finRange (k + 1)).map (blockClause k m)

/-- Polynomial formula size bound for `blockTotalCNF k m`. -/
theorem blockTotalCNF_cnfSize_le (k m : Nat) :
    cnfSize (blockTotalCNF k m) ≤ (k + 1) * (m + 1) := by
  have hle := cnfSize_le_of_clause_len (blockTotalCNF k m) m (by
    intro c hc
    rw [blockTotalCNF, List.mem_map] at hc
    rcases hc with ⟨a, _, rfl⟩
    simp [blockClause])
  simpa [blockTotalCNF] using hle

/-- Every positive `blockClause k m a` belongs to `blockTotalCNF k m`. -/
theorem blockClause_mem_blockTotalCNF (k m : Nat) (a : Fin (k + 1)) :
    blockClause k m a ∈ blockTotalCNF k m :=
  List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

/-- `blockTotalCNF k m` is satisfiable at Hamming weight `k + 1` whenever `1 ≤ m`. -/
theorem blockTotalCNF_weightBoundedSat_succ (k m : Nat) (hm : 1 ≤ m) :
    WeightBoundedSat (blockTotalCNF k m) (k + 1) := by
  let α : FiniteSearch.Assignment ((k + 1) * m) :=
    fun v => (List.finRange (k + 1)).any fun a => v == blockVar k m a ⟨0, hm⟩
  refine ⟨α, ?_, ?_⟩
  · unfold listWeight
    rw [List.countP_eq_length_filter]
    let targets := (List.finRange (k + 1)).map fun a => blockVar k m a ⟨0, hm⟩
    have hnd : ((List.finRange ((k + 1) * m)).filter α).Nodup :=
      (List.nodup_finRange _).filter _
    have hsub : ∀ v ∈ (List.finRange ((k + 1) * m)).filter α, v ∈ targets := by
      intro v hv
      rw [List.mem_filter] at hv
      have hα : α v = true := hv.2
      simp only [α, List.any_eq_true, beq_iff_eq] at hα
      rcases hα with ⟨a, ha, heq⟩
      exact List.mem_map.mpr ⟨a, ha, heq.symm⟩
    have hle := nodup_length_le_of_subset _ _ hnd hsub
    simpa [targets] using hle
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [blockTotalCNF, List.mem_map] at hc
    rcases hc with ⟨a, _, rfl⟩
    rw [Clause.eval, List.any_eq_true]
    refine ⟨Lit.mk (blockVar k m a ⟨0, hm⟩) true,
      List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩, ?_⟩
    simp only [Lit.eval, α, List.any_eq_true, beq_iff_eq]
    exact ⟨a, List.mem_finRange a, rfl⟩

/-- Single step equation for `weightCPRun`. -/
theorem weightCPRun_cons {n : Nat} (k : Nat) (prev : List (CPLineq n))
    (s : WeightCPStep n) (ss : List (WeightCPStep n)) :
    weightCPRun k prev (s :: ss) = weightCPRun k (prev ++ [WeightCPStep.ineq k prev s]) ss := rfl

/-- Single step equation for `weightCPStepsValid`. -/
theorem weightCPStepsValid_cons {n : Nat} (k : Nat) (cnf : CNF n) (prev : List (CPLineq n))
    (s : WeightCPStep n) (ss : List (WeightCPStep n)) :
    weightCPStepsValid k cnf prev (s :: ss) =
      (WeightCPStep.isValid cnf prev s &&
        weightCPStepsValid k cnf (prev ++ [WeightCPStep.ineq k prev s]) ss) := rfl

/-- Length of `weightCPRun k prev ss`. -/
theorem weightCPRun_length {n : Nat} (k : Nat) (prev : List (CPLineq n))
    (ss : List (WeightCPStep n)) :
    (weightCPRun k prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => simp [weightCPRun]
  | cons s ss ih =>
    rw [weightCPRun_cons, ih]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Append law for `weightCPRun`. -/
theorem weightCPRun_append {n : Nat} (k : Nat) (prev : List (CPLineq n))
    (s₁ s₂ : List (WeightCPStep n)) :
    weightCPRun k prev (s₁ ++ s₂) = weightCPRun k (weightCPRun k prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [weightCPRun]
  | cons s ss ih =>
    rw [List.cons_append, weightCPRun_cons, weightCPRun_cons, ih]

/-- Append law for `weightCPStepsValid`. -/
theorem weightCPStepsValid_append {n : Nat} (k : Nat) (cnf : CNF n) (prev : List (CPLineq n))
    (s₁ s₂ : List (WeightCPStep n)) :
    weightCPStepsValid k cnf prev (s₁ ++ s₂) =
      (weightCPStepsValid k cnf prev s₁ &&
        weightCPStepsValid k cnf (weightCPRun k prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [weightCPStepsValid, weightCPRun]
  | cons s ss ih =>
    rw [List.cons_append, weightCPStepsValid_cons, weightCPStepsValid_cons,
      weightCPRun_cons, ih, Bool.and_assoc]

/-- Prefix preservation for `weightCPRun`. -/
theorem weightCPRun_prefix_getD {n : Nat} (k : Nat) (prev : List (CPLineq n))
    (ss : List (WeightCPStep n)) {i : Nat} (hi : i < prev.length) :
    (weightCPRun k prev ss).getD i (CPLineq.zero n) = prev.getD i (CPLineq.zero n) := by
  induction ss generalizing prev with
  | nil => simp [weightCPRun]
  | cons s ss ih =>
    rw [weightCPRun_cons, ih _ (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Validated weight-bounded Cutting Planes derivation trace. -/
structure WeightCPDerivation {n : Nat} (k : Nat) (cnf : CNF n) where
  -- Sequence of weighted Cutting Planes steps.
  steps : List (WeightCPStep n)
  -- Validity certificate from the empty context.
  valid : weightCPStepsValid k cnf [] steps = true

/-- Output lines produced by a `WeightCPDerivation`. -/
def WeightCPDerivation.out {n k : Nat} {cnf : CNF n} (d : WeightCPDerivation k cnf) :
    List (CPLineq n) :=
  weightCPRun k [] d.steps

/-- `d.out.length = d.steps.length`. -/
@[simp] theorem WeightCPDerivation.out_length {n k : Nat} {cnf : CNF n}
    (d : WeightCPDerivation k cnf) : d.out.length = d.steps.length := by
  simpa [WeightCPDerivation.out] using weightCPRun_length (n := n) k [] d.steps

/-- Push one validated weighted Cutting Planes step onto `d`. -/
def WeightCPDerivation.push {n k : Nat} {cnf : CNF n} (d : WeightCPDerivation k cnf)
    (s : WeightCPStep n) (hs : WeightCPStep.isValid cnf d.out s = true) :
    WeightCPDerivation k cnf where
  steps := d.steps ++ [s]
  valid := by
    rw [weightCPStepsValid_append, d.valid, Bool.true_and, weightCPStepsValid_cons]
    change WeightCPStep.isValid cnf d.out s && true = true
    rw [hs]
    rfl

/-- Length increases by `1` on push. -/
@[simp] theorem WeightCPDerivation.push_length {n k : Nat} {cnf : CNF n}
    (d : WeightCPDerivation k cnf) (s : WeightCPStep n)
    (hs : WeightCPStep.isValid cnf d.out s = true) :
    (d.push s hs).steps.length = d.steps.length + 1 := by
  simp [WeightCPDerivation.push]

/-- Newly appended line sits at index `d.steps.length`. -/
theorem WeightCPDerivation.push_getD_new {n k : Nat} {cnf : CNF n}
    (d : WeightCPDerivation k cnf) (s : WeightCPStep n)
    (hs : WeightCPStep.isValid cnf d.out s = true) :
    (d.push s hs).out.getD d.steps.length (CPLineq.zero n) =
      WeightCPStep.ineq k d.out s := by
  have hout : (d.push s hs).out = d.out ++ [WeightCPStep.ineq k d.out s] := by
    simp only [WeightCPDerivation.push, WeightCPDerivation.out, weightCPRun_append]
    rw [weightCPRun_cons]
    rfl
  rw [hout]
  have hlen : d.out.length = d.steps.length := d.out_length
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

/-- Prior lines remain unchanged on push. -/
theorem WeightCPDerivation.push_getD_old {n k : Nat} {cnf : CNF n}
    (d : WeightCPDerivation k cnf) (s : WeightCPStep n)
    (hs : WeightCPStep.isValid cnf d.out s = true)
    {i : Nat} (hi : i < d.steps.length) :
    (d.push s hs).out.getD i (CPLineq.zero n) = d.out.getD i (CPLineq.zero n) := by
  simp only [WeightCPDerivation.push, WeightCPDerivation.out, weightCPRun_append]
  exact weightCPRun_prefix_getD k d.out [s] (by simpa [d.out_length] using hi)

/-- Prefix-sum linear inequality over blocks `0..t`. -/
def blockSumLineq (k m t : Nat) : CPLineq ((k + 1) * m) where
  coeffs := fun w => if w.val / m ≤ t then 1 else 0
  rhs := (t : Int) + 1

/-- Linear translation of `blockClause k m a`. -/
theorem clauseToCPLineq_blockClause (k m : Nat) (a : Fin (k + 1)) :
    clauseToCPLineq (blockClause k m a) =
      ⟨fun w => if w.val / m = a.val then 1 else 0, 1⟩ := by
  apply cpLineq_eq_of
  · intro w
    rcases blockVar_surjective w with ⟨a', j', hjw, ha'⟩
    simp only [clauseToCPLineq, blockClause, intSum_map]
    by_cases hdiv : w.val / m = a.val
    · have haeq : a' = a := Fin.ext (by omega)
      subst haeq
      simp only [hdiv, ↓reduceIte]
      apply intSum_nodup_indicator_one (List.finRange m) (List.nodup_finRange m)
        (fun j => blockVar k m a' j == w) j' (List.mem_finRange j')
      intro j _
      rw [beq_iff_eq, ← hjw]
      constructor
      · intro h; exact (blockVar_injective h).2
      · intro h; subst h; rfl
    · simp only [hdiv, ↓reduceIte]
      apply intSum_indicator_zero (List.finRange m) (fun j => blockVar k m a j == w)
      intro j _
      rw [beq_false_of_ne]
      intro h
      rw [← hjw] at h
      have := (blockVar_injective h).1
      have : a.val = a'.val := congrArg Fin.val this
      omega
  · simp only [clauseToCPLineq, blockClause, intSum_map]
    have hz := intSum_indicator_zero (List.finRange m) (fun _ => false) (fun _ _ => rfl)
    have h0 : (intSum (List.finRange m) fun _ : Fin m => (0 : Int)) = 0 := by
      simpa using hz
    simp [h0]

/-- Derives `blockSumLineq k m t` for `t < k + 1` in `2 * t + 1` weighted Cutting
Planes steps. -/
def blockPrefixSum (k m t : Nat) (ht : t < k + 1) :
    { d : WeightCPDerivation k (blockTotalCNF k m) //
      d.steps.length = 2 * t + 1 ∧
      0 < d.steps.length ∧
      d.out.getD (d.steps.length - 1) (CPLineq.zero ((k + 1) * m)) = blockSumLineq k m t } := by
  induction t with
  | zero =>
    let a0 : Fin (k + 1) := ⟨0, ht⟩
    let d0 : WeightCPDerivation k (blockTotalCNF k m) := ⟨[], rfl⟩
    have hv : WeightCPStep.isValid (blockTotalCNF k m) d0.out
        (.axiomClause (blockClause k m a0)) = true := by
      simp [WeightCPStep.isValid, blockClause_mem_blockTotalCNF]
    let d1 := d0.push (.axiomClause (blockClause k m a0)) hv
    have hd1Len : d1.steps.length = 1 := d0.push_length _ hv
    refine ⟨d1, hd1Len, by omega, ?_⟩
    rw [hd1Len]
    change (d0.push (.axiomClause (blockClause k m a0)) hv).out.getD d0.steps.length
        (CPLineq.zero ((k + 1) * m)) = blockSumLineq k m 0
    rw [WeightCPDerivation.push_getD_new d0 (.axiomClause (blockClause k m a0)) hv]
    have hineq : WeightCPStep.ineq k d0.out (.axiomClause (blockClause k m a0)) =
        clauseToCPLineq (blockClause k m a0) := rfl
    rw [hineq, clauseToCPLineq_blockClause]
    apply cpLineq_eq_of
    · intro w; simp [blockSumLineq, a0]
    · simp [blockSumLineq]
  | succ t ih =>
    rcases ih (Nat.lt_of_succ_lt ht) with ⟨dPrev, hdLen, hdPos, hdLast⟩
    let at' : Fin (k + 1) := ⟨t + 1, ht⟩
    have hvC : WeightCPStep.isValid (blockTotalCNF k m) dPrev.out
        (.axiomClause (blockClause k m at')) = true := by
      simp [WeightCPStep.isValid, blockClause_mem_blockTotalCNF]
    let d1 := dPrev.push (.axiomClause (blockClause k m at')) hvC
    have hd1Len : d1.steps.length = dPrev.steps.length + 1 := dPrev.push_length _ _
    let idxPrev := dPrev.steps.length - 1
    let idxNew := dPrev.steps.length
    have hidxPrev1 : idxPrev < d1.steps.length := by omega
    have hidxNew1 : idxNew < d1.steps.length := by omega
    have hvA : WeightCPStep.isValid (blockTotalCNF k m) d1.out (.add idxPrev idxNew) = true := by
      simp [WeightCPStep.isValid, d1.out_length, hidxPrev1, hidxNew1]
    let d2 := d1.push (.add idxPrev idxNew) hvA
    have hd2Len : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
    refine ⟨d2, by omega, by omega, ?_⟩
    rw [hd2Len, Nat.add_sub_cancel]
    dsimp only [d2]
    rw [d1.push_getD_new (.add idxPrev idxNew) hvA]
    have hstep : WeightCPStep.ineq k d1.out (.add idxPrev idxNew) =
        (d1.out.getD idxPrev (CPLineq.zero _)).add (d1.out.getD idxNew (CPLineq.zero _)) := rfl
    have hprev1 : d1.out.getD idxPrev (CPLineq.zero _) = blockSumLineq k m t := by
      dsimp only [d1]
      rw [dPrev.push_getD_old _ hvC (by omega), hdLast]
    have hnew1 : d1.out.getD idxNew (CPLineq.zero _) = clauseToCPLineq (blockClause k m at') := by
      dsimp only [d1, idxNew]
      rw [dPrev.push_getD_new _ hvC]
      rfl
    rw [hstep, hprev1, hnew1, clauseToCPLineq_blockClause]
    apply cpLineq_eq_of
    · intro w
      simp only [CPLineq.add, blockSumLineq, at']
      by_cases hle : w.val / m ≤ t
      · have hle1 : w.val / m ≤ t + 1 := by omega
        have hne : w.val / m ≠ t + 1 := by omega
        simp [hle, hle1, hne]
      · by_cases heq : w.val / m = t + 1
        · have hle1 : w.val / m ≤ t + 1 := by omega
          simp [heq]
        · have hgt : ¬ (w.val / m ≤ t + 1) := by omega
          simp [hle, heq, hgt]
    · simp only [CPLineq.add, blockSumLineq, Nat.cast_add, Nat.cast_one]

/-- Short `2 * k + 3`-step weighted Cutting Planes refutation of `blockTotalCNF k m`
at weight bound `k`. -/
def blockTotalCNF_weightCPProof (k m : Nat) :
    { π : WeightCPProof (blockTotalCNF k m) k // π.size ≤ 2 * k + 3 } := by
  rcases blockPrefixSum k m k (Nat.lt_succ_self k) with ⟨d1, hd1Len, hd1Pos, hd1Last⟩
  have hvW : WeightCPStep.isValid (blockTotalCNF k m) d1.out .axiomWeight = true := by
    simp [WeightCPStep.isValid]
  let d2 := d1.push .axiomWeight hvW
  have hd2Len : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
  let idxSum := d1.steps.length - 1
  let idxW := d1.steps.length
  have hidxSum2 : idxSum < d2.steps.length := by omega
  have hidxW2 : idxW < d2.steps.length := by omega
  have hvA : WeightCPStep.isValid (blockTotalCNF k m) d2.out (.add idxSum idxW) = true := by
    simp [WeightCPStep.isValid, d2.out_length, hidxSum2, hidxW2]
  let d3 := d2.push (.add idxSum idxW) hvA
  have hd3Len : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
  have hcontra : (d3.out.getD (d3.steps.length - 1) (CPLineq.zero ((k + 1) * m))).isContradiction =
      true := by
    rw [hd3Len, Nat.add_sub_cancel]
    dsimp only [d3]
    rw [d2.push_getD_new (.add idxSum idxW) hvA]
    have hstep : WeightCPStep.ineq k d2.out (.add idxSum idxW) =
        (d2.out.getD idxSum (CPLineq.zero _)).add (d2.out.getD idxW (CPLineq.zero _)) := rfl
    have hsum2 : d2.out.getD idxSum (CPLineq.zero _) = blockSumLineq k m k := by
      dsimp only [d2]
      rw [d1.push_getD_old .axiomWeight hvW (by omega), hd1Last]
    have hw2 : d2.out.getD idxW (CPLineq.zero _) = weightLeCPLineq ((k + 1) * m) k := by
      dsimp only [d2, idxW]
      rw [d1.push_getD_new .axiomWeight hvW]
      rfl
    rw [hstep, hsum2, hw2]
    have hlineEq : (blockSumLineq k m k).add (weightLeCPLineq ((k + 1) * m) k) =
        ⟨fun _ => 0, 1⟩ := by
      apply cpLineq_eq_of
      · intro w
        rcases blockVar_surjective w with ⟨a, _, _, ha⟩
        have hle : w.val / m ≤ k := by rw [← ha]; exact Nat.lt_succ_iff.mp a.isLt
        simp [CPLineq.add, blockSumLineq, weightLeCPLineq, hle]
      · simp [CPLineq.add, blockSumLineq, weightLeCPLineq]
    rw [hlineEq]
    simp [CPLineq.isContradiction]
  let π : WeightCPProof (blockTotalCNF k m) k :=
    { steps := d3.steps
      valid := d3.valid
      nonempty := by intro h; rw [h] at hd3Len; simp at hd3Len
      last_contra := hcontra }
  refine ⟨π, ?_⟩
  change d3.steps.length ≤ 2 * k + 3
  omega

/-- Soundness consequence: `blockTotalCNF k m` is `WeightBoundedUnsat` at weight `k`. -/
theorem blockTotalCNF_weightBoundedUnsat (k m : Nat) :
    WeightBoundedUnsat (blockTotalCNF k m) k :=
  (blockTotalCNF_weightCPProof k m).1.sound

/-- Indicator whether block `a` has some variable assigned `some true`. -/
def blockMatched (k m : Nat) (ρ : PartialAssign ((k + 1) * m)) (a : Fin (k + 1)) : Bool :=
  (List.finRange m).any fun j => ρ (blockVar k m a j) == some true

/-- Number of variables in block `a` assigned `some false`. -/
def blockFalseCount (k m : Nat) (ρ : PartialAssign ((k + 1) * m)) (a : Fin (k + 1)) : Nat :=
  (List.finRange m).countP fun j => ρ (blockVar k m a j) == some false

/-- Number of blocks with at least one `true` assignment under `ρ`. -/
def blockMatchedCount (k m : Nat) (ρ : PartialAssign ((k + 1) * m)) : Nat :=
  (List.finRange (k + 1)).countP (blockMatched k m ρ)

/-- Consistency condition asserting at most one `true` variable per block. -/
def blockTrueUnique (k m : Nat) (ρ : PartialAssign ((k + 1) * m)) : Prop :=
  ∀ a j₁ j₂, ρ (blockVar k m a j₁) = some true → ρ (blockVar k m a j₂) = some true → j₁ = j₂

/-- State for the weighted Prover-Delayer game on `blockTotalCNF k m`. -/
structure BlockState (k m : Nat) where
  -- Partial assignment over the `(k + 1) * m` block variables.
  assign : PartialAssign ((k + 1) * m)
  -- Dead-branch sentinel when a weight-violating branch is cut to mass `0`.
  dead : Bool

/-- Mass function for `BlockState`: `0` on dead branches, otherwise the product of
`(1)` on matched blocks and `(m - falseCount)` on unmatched blocks. -/
def blockMass (k m : Nat) (s : BlockState k m) : Nat :=
  if s.dead then 0
  else listProdNat ((List.finRange (k + 1)).map fun a =>
    if blockMatched k m s.assign a then 1 else m - blockFalseCount k m s.assign a)

/-- `listWeight (partialTrueAssign ρ) ≤ blockMatchedCount k m ρ` under `blockTrueUnique`. -/
theorem listWeight_le_blockMatchedCount {k m : Nat} {ρ : PartialAssign ((k + 1) * m)}
    (hu : blockTrueUnique k m ρ) :
    listWeight (partialTrueAssign ρ) ≤ blockMatchedCount k m ρ := by
  have hL : listWeight (partialTrueAssign ρ) =
      ((List.finRange ((k + 1) * m)).filter fun v => decide (ρ v = some true)).length := by
    simp [listWeight, List.countP_eq_length_filter, partialTrueAssign]
  rw [hL, blockMatchedCount, List.countP_eq_length_filter]
  have hcnt := countP_le_of_inj_image
    (List.finRange ((k + 1) * m)) (List.finRange (k + 1))
    (fun v => decide (ρ v = some true)) (blockMatched k m ρ)
    (fun v => ⟨v.val / m, by
      have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 v
      exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using v.isLt)⟩)
    (List.nodup_finRange _)
    (by
      intro v _ hv
      simp only [decide_eq_true_eq] at hv
      rcases blockVar_surjective v with ⟨a, j, hjw, ha⟩
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [blockMatched, List.any_eq_true, beq_iff_eq]
      refine ⟨j, List.mem_finRange j, ?_⟩
      have haEq : (⟨v.val / m, by
          have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 v
          exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using v.isLt)⟩ : Fin (k + 1)) = a :=
        Fin.ext ha.symm
      rw [haEq, hjw]
      exact hv)
    (by
      intro v₁ _ hv₁ v₂ _ hv₂ hdiv
      simp only [decide_eq_true_eq] at hv₁ hv₂
      rcases blockVar_surjective v₁ with ⟨a₁, j₁, hj₁, ha₁⟩
      rcases blockVar_surjective v₂ with ⟨a₂, j₂, hj₂, ha₂⟩
      have haEq : a₁ = a₂ := by
        have := congrArg Fin.val hdiv
        dsimp only at this
        exact Fin.ext (by omega)
      subst haEq
      rw [← hj₁] at hv₁
      rw [← hj₂] at hv₂
      have hjEq := hu a₁ j₁ j₂ hv₁ hv₂
      subst hjEq
      rw [← hj₁, ← hj₂])
  rw [← List.countP_eq_length_filter]
  simpa [List.countP_eq_length_filter] using hcnt

/-- Weighted Prover-Delayer game for `blockTotalCNF k m` with scale `m` (`1 ≤ m`). -/
def blockTotal_delayer (k m : Nat) (hm : 1 ≤ m) :
    DMRWeightedDelayer (blockTotalCNF k m) k m where
  State := BlockState k m
  assignOf := BlockState.assign
  mass := blockMass k m
  Inv s := s.dead = false → blockTrueUnique k m s.assign ∧ blockMatchedCount k m s.assign ≤ k
  scale_pos := hm
  no_falsified := by
    intro s hs hgt
    have hdead : s.dead = false := by
      cases hd : s.dead
      · rfl
      · simp [blockMass, hd] at hgt
    have hpos : 0 < blockMass k m s := Nat.lt_trans hm hgt
    simp only [blockMass, hdead] at hpos
    rw [CNF.hasFalsifiedClause, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨c, hcMem, hcFal⟩
    rw [blockTotalCNF, List.mem_map] at hcMem
    rcases hcMem with ⟨a, _, rfl⟩
    have hfpos := pos_of_listProdNat_map_pos (List.finRange (k + 1))
      (fun b => if blockMatched k m s.assign b then 1 else m - blockFalseCount k m s.assign b)
      hpos (List.mem_finRange a)
    cases hmatch : blockMatched k m s.assign a
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hfpos
      have hcntLt : blockFalseCount k m s.assign a < m := by omega
      have hex : ∃ j ∈ List.finRange m, ¬ (s.assign (blockVar k m a j) == some false) := by
        by_contra hall
        push Not at hall
        have hfull : blockFalseCount k m s.assign a = m := by
          unfold blockFalseCount
          have := List.countP_eq_length.mpr (fun j hj => hall j hj)
          simpa using this
        omega
      rcases hex with ⟨j, hj, hnf⟩
      rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
      have hlit := hcFal (Lit.mk (blockVar k m a j) true)
        (List.mem_map.mpr ⟨j, hj, rfl⟩)
      simp only [Lit.falsifiedBy, Bool.not_true] at hlit
      exact hnf hlit
    · simp only [blockMatched, List.any_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨j, hj, htrue⟩
      rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
      have hlit := hcFal (Lit.mk (blockVar k m a j) true)
        (List.mem_map.mpr ⟨j, hj, rfl⟩)
      simp [Lit.falsifiedBy, htrue] at hlit
  weight_ok := by
    intro s hs hgt
    have hdead : s.dead = false := by
      cases hd : s.dead
      · rfl
      · simp [blockMass, hd] at hgt
    have ⟨hu, hmc⟩ := hs hdead
    exact le_trans (listWeight_le_blockMatchedCount hu) hmc
  move := by
    intro s hs hgt v hvnone
    have hdead : s.dead = false := by
      cases hd : s.dead
      · rfl
      · simp [blockMass, hd] at hgt
    rcases hs hdead with ⟨hu, hmc⟩
    rcases blockVar_surjective v with ⟨a, j, hjv, _⟩
    have hltK : blockMatchedCount k m s.assign < k := by
      have hmassDef : blockMass k m s = listProdNat ((List.finRange (k + 1)).map fun b =>
          if blockMatched k m s.assign b then 1 else m - blockFalseCount k m s.assign b) := by
        simp [blockMass, hdead]
      have hpow : blockMass k m s ≤ m ^ ((List.finRange (k + 1)).countP fun b => !blockMatched k m s.assign b) := by
        rw [hmassDef]
        apply listProdNat_le_pow_of_count
        · intro b _; split_ifs <;> omega
        · intro b _ hb; simp [hb]
      have hsplitCnt : blockMatchedCount k m s.assign +
          ((List.finRange (k + 1)).countP fun b => !blockMatched k m s.assign b) = k + 1 := by
        simpa [blockMatchedCount] using
          list_countP_add_not (List.finRange (k + 1)) (blockMatched k m s.assign)
      have hgtPow : m < m ^ ((List.finRange (k + 1)).countP fun b => !blockMatched k m s.assign b) :=
        lt_of_lt_of_le hgt hpow
      have h2 : 2 ≤ (List.finRange (k + 1)).countP fun b => !blockMatched k m s.assign b := by
        by_contra hlt2
        have hle1 : ((List.finRange (k + 1)).countP fun b => !blockMatched k m s.assign b) ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hz | h1
        · rw [hz, Nat.pow_zero] at hgtPow; omega
        · rw [h1, Nat.pow_one] at hgtPow; omega
      omega
    cases hmA : blockMatched k m s.assign a
    · let s₀ : BlockState k m := ⟨assignSet s.assign v false, false⟩
      let s₁ : BlockState k m := ⟨assignSet s.assign v true, false⟩
      have hs₀Inv : s₀.dead = false → blockTrueUnique k m s₀.assign ∧ blockMatchedCount k m s₀.assign ≤ k := by
        intro _
        refine ⟨?_, ?_⟩
        · intro b j₁ j₂ h₁ h₂
          have h1' : s.assign (blockVar k m b j₁) = some true := by
            by_cases heqv : blockVar k m b j₁ = v
            · subst heqv; simp [s₀, assignSet] at h₁
            · simpa [s₀, assignSet, heqv] using h₁
          have h2' : s.assign (blockVar k m b j₂) = some true := by
            by_cases heqv : blockVar k m b j₂ = v
            · subst heqv; simp [s₀, assignSet] at h₂
            · simpa [s₀, assignSet, heqv] using h₂
          exact hu b j₁ j₂ h1' h2'
        · have hmeq : ∀ b, blockMatched k m s₀.assign b = blockMatched k m s.assign b := by
            intro b
            apply Bool.eq_iff_iff.mpr
            simp only [blockMatched, List.any_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨j', hj', hval⟩
              refine ⟨j', hj', ?_⟩
              by_cases heqv : blockVar k m b j' = v
              · subst heqv; simp [s₀, assignSet] at hval
              · simpa [s₀, assignSet, heqv] using hval
            · rintro ⟨j', hj', hval⟩
              refine ⟨j', hj', ?_⟩
              by_cases heqv : blockVar k m b j' = v
              · subst heqv; rw [hvnone] at hval; cases hval
              · simpa [s₀, assignSet, heqv] using hval
          have hcntEq : blockMatchedCount k m s₀.assign = blockMatchedCount k m s.assign :=
            List.countP_congr fun b _ => by rw [hmeq b]
          rw [hcntEq]; exact hmc
      have hs₁Inv : s₁.dead = false → blockTrueUnique k m s₁.assign ∧ blockMatchedCount k m s₁.assign ≤ k := by
        intro _
        refine ⟨?_, ?_⟩
        · intro b j₁ j₂ h₁ h₂
          by_cases hb : b = a
          · subst hb
            have honly : ∀ j', s₁.assign (blockVar k m b j') = some true → j' = j := by
              intro j' hj'
              by_cases heqj : j' = j
              · exact heqj
              · have hnev : blockVar k m b j' ≠ v := by
                  intro h; rw [← hjv] at h; exact heqj (blockVar_injective h).2
                have hbold : s.assign (blockVar k m b j') = some true := by
                  simpa [s₁, assignSet, hnev] using hj'
                have hmTrue : blockMatched k m s.assign b = true := by
                  simp only [blockMatched, List.any_eq_true, beq_iff_eq]
                  exact ⟨j', List.mem_finRange j', hbold⟩
                rw [hmA] at hmTrue
                cases hmTrue
            exact (honly j₁ h₁).trans (honly j₂ h₂).symm
          · have hne1 : blockVar k m b j₁ ≠ v := by
              intro h; rw [← hjv] at h; exact hb (blockVar_injective h).1
            have hne2 : blockVar k m b j₂ ≠ v := by
              intro h; rw [← hjv] at h; exact hb (blockVar_injective h).1
            exact hu b j₁ j₂ (by simpa [s₁, assignSet, hne1] using h₁)
              (by simpa [s₁, assignSet, hne2] using h₂)
        · have hsub : ∀ b, b ≠ a → blockMatched k m s₁.assign b = blockMatched k m s.assign b := by
            intro b hba
            apply Bool.eq_iff_iff.mpr
            simp only [blockMatched, List.any_eq_true, beq_iff_eq]
            constructor <;> rintro ⟨j', hj', hv'⟩ <;> refine ⟨j', hj', ?_⟩
            · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
              simpa [s₁, assignSet, hne] using hv'
            · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
              simpa [s₁, assignSet, hne] using hv'
          have hcnt : blockMatchedCount k m s₁.assign ≤ blockMatchedCount k m s.assign + 1 := by
            unfold blockMatchedCount
            have : ∀ L : List (Fin (k + 1)), L.Nodup →
                L.countP (blockMatched k m s₁.assign) ≤ L.countP (blockMatched k m s.assign) + 1 := by
              intro L hndL
              induction L with
              | nil => simp
              | cons x xs ihL =>
                rw [List.nodup_cons] at hndL
                simp only [List.countP_cons]
                by_cases hxa : x = a
                · subst hxa
                  have hrest : xs.countP (blockMatched k m s₁.assign) =
                      xs.countP (blockMatched k m s.assign) :=
                    List.countP_congr fun y hy => by
                      rw [hsub y (fun hyx => hndL.1 (hyx ▸ hy))]
                  rw [hrest, hmA]
                  cases blockMatched k m s₁.assign x <;> simp
                · rw [hsub x hxa]
                  have := ihL hndL.2
                  cases blockMatched k m s.assign x <;> simp <;> omega
            exact this (List.finRange (k + 1)) (List.nodup_finRange _)
          omega
      refine Or.inr (Or.inr ⟨s₀, s₁, hs₀Inv, hs₁Inv, rfl, rfl, ?_⟩)
      simp only [blockMass, hdead, s₀, s₁]
      apply listProdNat_split_pointwise (List.finRange (k + 1)) (List.nodup_finRange _)
        a (List.mem_finRange a)
      · have hm0 : blockMatched k m (assignSet s.assign v false) a = false := by
          rw [Bool.eq_false_iff, ne_eq, blockMatched, List.any_eq_true]
          rintro ⟨j', hj', hval⟩
          rw [beq_iff_eq] at hval
          by_cases heqv : blockVar k m a j' = v
          · subst heqv; simp [assignSet] at hval
          · simp only [assignSet, heqv, ↓reduceIte] at hval
            have hmTrue : blockMatched k m s.assign a = true := by
              simp only [blockMatched, List.any_eq_true, beq_iff_eq]
              exact ⟨j', hj', hval⟩
            rw [hmA] at hmTrue; cases hmTrue
        have hm1 : blockMatched k m (assignSet s.assign v true) a = true := by
          simp only [blockMatched, List.any_eq_true, beq_iff_eq]
          exact ⟨j, List.mem_finRange j, by simp [assignSet, hjv]⟩
        have hfc0 : blockFalseCount k m (assignSet s.assign v false) a ≤
            blockFalseCount k m s.assign a + 1 := by
          unfold blockFalseCount
          clear hgt hs hmc hu hs₀Inv hs₁Inv hltK
          have : ∀ L : List (Fin m), L.Nodup →
              (L.countP fun j' => assignSet s.assign v false (blockVar k m a j') == some false) ≤
              (L.countP fun j' => s.assign (blockVar k m a j') == some false) + 1 := by
            intro L hndL
            induction L with
            | nil => simp
            | cons x xs ihL =>
              rw [List.nodup_cons] at hndL
              simp only [List.countP_cons]
              by_cases hxj : x = j
              · subst hxj
                have hrest :
                    (xs.countP fun j' =>
                      assignSet s.assign v false (blockVar k m a j') == some false) =
                    (xs.countP fun j' => s.assign (blockVar k m a j') == some false) := by
                  apply List.countP_congr
                  intro y hy
                  have hne : blockVar k m a y ≠ v :=
                    fun h => hndL.1 (by rw [← hjv] at h; exact (blockVar_injective h).2 ▸ hy)
                  simp [assignSet, hne]
                rw [hrest, hjv]
                simp only [assignSet, ↓reduceIte]
                cases hprev : s.assign v == some false <;> simp
              · have hne : blockVar k m a x ≠ v :=
                  fun h => hxj (by rw [← hjv] at h; exact (blockVar_injective h).2)
                have hxEq : assignSet s.assign v false (blockVar k m a x) =
                    s.assign (blockVar k m a x) := by simp [assignSet, hne]
                rw [hxEq]
                have := ihL hndL.2
                cases s.assign (blockVar k m a x) == some false <;> simp <;> omega
          exact this (List.finRange m) (List.nodup_finRange _)
        have hfcPos : blockFalseCount k m s.assign a < m := by
          have hpos : 0 < blockMass k m s := Nat.lt_trans hm hgt
          simp only [blockMass, hdead] at hpos
          have := pos_of_listProdNat_map_pos (List.finRange (k + 1)) _ hpos (List.mem_finRange a)
          simp [hmA] at this
          omega
        simp only [hmA, hm0, hm1, Bool.false_eq_true, ↓reduceIte]
        omega
      · intro b _ hba
        have hm0 : blockMatched k m (assignSet s.assign v false) b = blockMatched k m s.assign b := by
          apply Bool.eq_iff_iff.mpr
          simp only [blockMatched, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨j', hj', hv'⟩ <;> refine ⟨j', hj', ?_⟩
          · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
            simpa [assignSet, hne] using hv'
          · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
            simpa [assignSet, hne] using hv'
        have hm1 : blockMatched k m (assignSet s.assign v true) b = blockMatched k m s.assign b := by
          apply Bool.eq_iff_iff.mpr
          simp only [blockMatched, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨j', hj', hv'⟩ <;> refine ⟨j', hj', ?_⟩
          · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
            simpa [assignSet, hne] using hv'
          · have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
            simpa [assignSet, hne] using hv'
        have hfc0 : blockFalseCount k m (assignSet s.assign v false) b = blockFalseCount k m s.assign b := by
          apply List.countP_congr
          intro j' _
          have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
          simp [assignSet, hne]
        have hfc1 : blockFalseCount k m (assignSet s.assign v true) b = blockFalseCount k m s.assign b := by
          apply List.countP_congr
          intro j' _
          have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
          simp [assignSet, hne]
        simp [hm0, hm1, hfc0, hfc1]
    · let s₀ : BlockState k m := ⟨assignSet s.assign v false, false⟩
      let s₁ : BlockState k m := ⟨assignSet s.assign v true, true⟩
      refine Or.inl ⟨s₀, ?_, rfl, ?_⟩
      · intro _
        refine ⟨?_, ?_⟩
        · intro b j₁ j₂ h₁ h₂
          have h1' : s.assign (blockVar k m b j₁) = some true := by
            by_cases heqv : blockVar k m b j₁ = v
            · subst heqv; simp [s₀, assignSet] at h₁
            · simpa [s₀, assignSet, heqv] using h₁
          have h2' : s.assign (blockVar k m b j₂) = some true := by
            by_cases heqv : blockVar k m b j₂ = v
            · subst heqv; simp [s₀, assignSet] at h₂
            · simpa [s₀, assignSet, heqv] using h₂
          exact hu b j₁ j₂ h1' h2'
        · have hmeq : ∀ b, blockMatched k m s₀.assign b = blockMatched k m s.assign b := by
            intro b
            apply Bool.eq_iff_iff.mpr
            simp only [blockMatched, List.any_eq_true, beq_iff_eq]
            constructor <;> rintro ⟨j', hj', hv'⟩ <;> refine ⟨j', hj', ?_⟩
            · by_cases heqv : blockVar k m b j' = v
              · subst heqv; simp [s₀, assignSet] at hv'
              · simpa [s₀, assignSet, heqv] using hv'
            · by_cases heqv : blockVar k m b j' = v
              · subst heqv; rw [hvnone] at hv'; cases hv'
              · simpa [s₀, assignSet, heqv] using hv'
          have hcntEq : blockMatchedCount k m s₀.assign = blockMatchedCount k m s.assign :=
            List.countP_congr fun b _ => by rw [hmeq b]
          rw [hcntEq]; exact hmc
      · have hmeq : ∀ b, blockMatched k m s₀.assign b = blockMatched k m s.assign b := by
          intro b
          apply Bool.eq_iff_iff.mpr
          simp only [blockMatched, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨j', hj', hv'⟩ <;> refine ⟨j', hj', ?_⟩
          · by_cases heqv : blockVar k m b j' = v
            · subst heqv; simp [s₀, assignSet] at hv'
            · simpa [s₀, assignSet, heqv] using hv'
          · by_cases heqv : blockVar k m b j' = v
            · subst heqv; rw [hvnone] at hv'; cases hv'
            · simpa [s₀, assignSet, heqv] using hv'
        have hcongr : ∀ b, (if blockMatched k m s₀.assign b then 1 else m - blockFalseCount k m s₀.assign b) ≥
            (if blockMatched k m s.assign b then 1 else m - blockFalseCount k m s.assign b) := by
          intro b
          by_cases hba : b = a
          · subst hba; simp [hmeq b, hmA]
          · have hfc0 : blockFalseCount k m s₀.assign b = blockFalseCount k m s.assign b := by
              apply List.countP_congr
              intro j' _
              have hne : blockVar k m b j' ≠ v := fun h => hba (by rw [← hjv] at h; exact (blockVar_injective h).1)
              simp [s₀, assignSet, hne]
            simp [hmeq b, hfc0]
        simp only [blockMass, hdead, s₀]
        exact listProdNat_map_le (List.finRange (k + 1)) _ _ fun b _ => hcongr b

/-- Lower bound `m ^ k ≤ t.tree.size` for any `WeightedTreeResProof (blockTotalCNF k m) k`. -/
theorem blockTotalCNF_weightedTreeRes_lower_bound (k m : Nat)
    (t : WeightedTreeResProof (blockTotalCNF k m) k) :
    m ^ k ≤ t.tree.size := by
  by_cases hm : 1 ≤ m
  · let sInit : BlockState k m := ⟨emptyAssign _, false⟩
    have hinv : (blockTotal_delayer k m hm).Inv sInit := by
      intro _
      refine ⟨?_, ?_⟩
      · intro a j₁ j₂ h₁ _; simp [sInit, emptyAssign] at h₁
      · have hmc0 : blockMatchedCount k m (emptyAssign ((k + 1) * m)) = 0 := by
          unfold blockMatchedCount blockMatched
          rw [List.countP_eq_zero]
          intro a _
          simp [emptyAssign]
        change blockMatchedCount k m (emptyAssign ((k + 1) * m)) ≤ k
        rw [hmc0]
        exact Nat.zero_le k
    have hmass : m ^ k * m ≤ (blockTotal_delayer k m hm).mass sInit := by
      have hmap : ∀ a : Fin (k + 1),
          (if blockMatched k m (emptyAssign ((k + 1) * m)) a then 1
            else m - blockFalseCount k m (emptyAssign ((k + 1) * m)) a) = m := by
        intro a
        have hm0 : blockMatched k m (emptyAssign ((k + 1) * m)) a = false := by
          simp [blockMatched, emptyAssign]
        have hf0 : blockFalseCount k m (emptyAssign ((k + 1) * m)) a = 0 := by
          unfold blockFalseCount
          rw [List.countP_eq_zero]
          intro j _; simp [emptyAssign]
        simp [hm0, hf0]
      change m ^ k * m ≤ blockMass k m sInit
      unfold blockMass
      dsimp only [sInit]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : ((List.finRange (k + 1)).map fun a =>
          if blockMatched k m (emptyAssign ((k + 1) * m)) a then 1
          else m - blockFalseCount k m (emptyAssign ((k + 1) * m)) a) =
          (List.finRange (k + 1)).map (fun _ => m) := by
        apply List.map_congr_left
        intro a _
        exact hmap a
      rw [heq, listProdNat_map_const, List.length_finRange, Nat.pow_succ]
    exact ((blockTotal_delayer k m hm).weightedTreeRes_lower_bound t sInit (m ^ k) hinv rfl hmass).2
  · have hm0 : m = 0 := by omega
    subst hm0
    cases k with
    | zero => simpa using treeResTree_one_le_size t.tree
    | succ k' => simp [Nat.zero_pow (Nat.succ_pos k')]

/-- Canonical parameterized family witnessing `FPTTreeRes ⊊_fpt FPTCP` via pure
weight-`k` block-totality contradictions. -/
def blockTotalFam : ParamCNFFamily where
  vars := fun n k => (k + 1) * (n + 1)
  cnf := fun n k => blockTotalCNF k (n + 1)
  param := fun _ k => k

/-- `blockTotalFam` admits polynomial-size FPT Cutting Planes refutations. -/
theorem blockTotalFam_inFPTCP : InFPTCP blockTotalFam := by
  refine ⟨fun k => 2 * k + 3, 0, fun n k => ?_⟩
  rcases blockTotalCNF_weightCPProof k (n + 1) with ⟨π, hsz⟩
  refine ⟨π, ?_⟩
  simpa [blockTotalFam] using hsz

/-- `blockTotalFam` has no FPT Tree-Resolution refutations. -/
theorem blockTotalFam_not_inFPTTreeRes : ¬ InFPTTreeRes blockTotalFam := by
  rintro ⟨f, c, hbound⟩
  let k := c + 1
  let B := f k * (k + 3) ^ c + 1
  rcases hbound B k with ⟨π, hsz⟩
  have hlb : (B + 1) ^ k ≤ π.size := blockTotalCNF_weightedTreeRes_lower_bound k (B + 1) π
  have hubBase : B + blockTotalFam.vars B k + 2 ≤ (k + 3) * (B + 1) := by
    simp only [blockTotalFam]
    nlinarith
  have hubPow : (B + blockTotalFam.vars B k + 2) ^ c ≤ ((k + 3) * (B + 1)) ^ c :=
    Nat.pow_le_pow_left hubBase c
  have hub : π.size ≤ f k * ((k + 3) ^ c * (B + 1) ^ c) := by
    calc
      π.size ≤ f k * (B + blockTotalFam.vars B k + 2) ^ c := hsz
      _ ≤ f k * ((k + 3) * (B + 1)) ^ c := Nat.mul_le_mul_left _ hubPow
      _ = f k * ((k + 3) ^ c * (B + 1) ^ c) := by rw [Nat.mul_pow]
  have hchain : (B + 1) * (B + 1) ^ c ≤ (f k * (k + 3) ^ c) * (B + 1) ^ c := by
    calc
      (B + 1) * (B + 1) ^ c = (B + 1) ^ k := by
        rw [show k = c + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
      _ ≤ π.size := hlb
      _ ≤ f k * ((k + 3) ^ c * (B + 1) ^ c) := hub
      _ = (f k * (k + 3) ^ c) * (B + 1) ^ c := by ring
  have hpos : 0 < (B + 1) ^ c := Nat.pow_pos (Nat.succ_pos B)
  have hcontr : B + 1 ≤ f k * (k + 3) ^ c := Nat.le_of_mul_le_mul_right hchain hpos
  omega

/-- Pure parameterized separation (`FPTTreeRes ⊊_fpt FPTCP`). -/
theorem fptCP_strictlyDominates_fptTreeRes : StrictlyFPTDominates fptCPSystem fptTreeResSystem := by
  refine ⟨fpt_simulation_chain.2.2.1, ?_⟩
  apply not_fptPSimulates_of_separation blockTotalFam
  · exact blockTotalFam_inFPTCP
  · refine ⟨fun k => 2 * (k + 1), 1, fun n k => ?_⟩
    have h1 := blockTotalCNF_cnfSize_le k (n + 1)
    have hn : n + 2 ≤ 2 * (n + blockTotalFam.vars n k + 2) := by
      simp only [blockTotalFam]
      omega
    have h2 : (k + 1) * (n + 2) ≤ 2 * (k + 1) * (n + blockTotalFam.vars n k + 2) ^ 1 := by
      calc
        (k + 1) * (n + 2) ≤ (k + 1) * (2 * (n + blockTotalFam.vars n k + 2)) :=
          Nat.mul_le_mul_left _ hn
        _ = 2 * (k + 1) * (n + blockTotalFam.vars n k + 2) ^ 1 := by ring
    exact le_trans h1 h2
  · intro f c
    by_contra h
    push Not at h
    exact blockTotalFam_not_inFPTTreeRes ⟨f, c, fun n k => h n k⟩

/-! ## Section 4: Parameterized PHP Lower and Upper Bounds -/

/-- Variable count for `paramPHP n k`: `k` slots, `n` pigeons, `k - 1` holes. -/
def phpVars (n k : Nat) : Nat := k * n * (k - 1)

/-- Variable `x_{a, p, h}` indicating slot `a` maps pigeon `p` to hole `h`. -/
def phpVar (n k : Nat) (a : Fin k) (p : Fin n) (h : Fin (k - 1)) : Fin (phpVars n k) :=
  ⟨(a.val * n + p.val) * (k - 1) + h.val, by
    have ha : a.val + 1 ≤ k := a.isLt
    have hp : p.val + 1 ≤ n := p.isLt
    have hap : a.val * n + p.val + 1 ≤ k * n := by nlinarith
    calc
      (a.val * n + p.val) * (k - 1) + h.val
        < (a.val * n + p.val) * (k - 1) + (k - 1) := Nat.add_lt_add_left h.isLt _
      _ = (a.val * n + p.val + 1) * (k - 1) := by ring
      _ ≤ k * n * (k - 1) := Nat.mul_le_mul_right (k - 1) hap⟩

/-- Injectivity of `phpVar n k`. -/
theorem phpVar_injective {n k : Nat} {a₁ a₂ : Fin k} {p₁ p₂ : Fin n} {h₁ h₂ : Fin (k - 1)}
    (heq : phpVar n k a₁ p₁ h₁ = phpVar n k a₂ p₂ h₂) :
    a₁ = a₂ ∧ p₁ = p₂ ∧ h₁ = h₂ := by
  have hv : (a₁.val * n + p₁.val) * (k - 1) + h₁.val =
      (a₂.val * n + p₂.val) * (k - 1) + h₂.val := congrArg Fin.val heq
  have hk1 : 0 < k - 1 := Nat.zero_lt_of_lt h₁.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt p₁.isLt
  have hh : h₁.val = h₂.val := by
    have hm1 := congrArg (· % (k - 1)) hv
    rw [Nat.mul_comm _ (k - 1), Nat.mul_add_mod,
      Nat.mul_comm _ (k - 1), Nat.mul_add_mod,
      Nat.mod_eq_of_lt h₁.isLt, Nat.mod_eq_of_lt h₂.isLt] at hm1
    exact hm1
  have hq : a₁.val * n + p₁.val = a₂.val * n + p₂.val := by
    have hd1 := congrArg (· / (k - 1)) hv
    rw [Nat.add_comm ((a₁.val * n + p₁.val) * (k - 1)) h₁.val,
      Nat.add_comm ((a₂.val * n + p₂.val) * (k - 1)) h₂.val,
      Nat.add_mul_div_right _ _ hk1, Nat.add_mul_div_right _ _ hk1,
      Nat.div_eq_of_lt h₁.isLt, Nat.div_eq_of_lt h₂.isLt] at hd1
    omega
  have hp : p₁.val = p₂.val := by
    have hm2 := congrArg (· % n) hq
    rw [Nat.mul_comm _ n, Nat.mul_add_mod,
      Nat.mul_comm _ n, Nat.mul_add_mod,
      Nat.mod_eq_of_lt p₁.isLt, Nat.mod_eq_of_lt p₂.isLt] at hm2
    exact hm2
  have ha : a₁.val = a₂.val := by
    have hd2 := congrArg (· / n) hq
    rw [Nat.add_comm (a₁.val * n) p₁.val, Nat.add_comm (a₂.val * n) p₂.val,
      Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt p₁.isLt, Nat.div_eq_of_lt p₂.isLt] at hd2
    omega
  exact ⟨Fin.ext ha, Fin.ext hp, Fin.ext hh⟩

/-- Decode any `w : Fin (phpVars n k)` into `(a, p, h)` with `phpVar n k a p h = w`. -/
theorem phpVar_surjective {n k : Nat} (w : Fin (phpVars n k)) :
    ∃ a : Fin k, ∃ p : Fin n, ∃ h : Fin (k - 1),
      phpVar n k a p h = w ∧ a.val = (w.val / (k - 1)) / n ∧ h.val = w.val % (k - 1) := by
  have hk1 : 0 < k - 1 := Nat.pos_of_ne_zero fun hz => by
    have hw : phpVars n k = 0 := by simp [phpVars, hz]
    exact Fin.elim0 (hw ▸ w)
  have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by
    have hw : phpVars n k = 0 := by simp [phpVars, hz]
    exact Fin.elim0 (hw ▸ w)
  let q := w.val / (k - 1)
  have hqLt : q < k * n := (Nat.div_lt_iff_lt_mul hk1).2 (by simpa [phpVars] using w.isLt)
  have haLt : q / n < k := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using hqLt)
  refine ⟨⟨q / n, haLt⟩, ⟨q % n, Nat.mod_lt q hn⟩, ⟨w.val % (k - 1), Nat.mod_lt _ hk1⟩,
    ?_, rfl, rfl⟩
  apply Fin.ext
  dsimp only [phpVar]
  rw [Nat.mul_comm (q / n) n, Nat.div_add_mod q n,
    Nat.mul_comm q (k - 1), Nat.div_add_mod w.val (k - 1)]

/-- Ordered list of all `(p, h)` pairs for slot `a`. -/
def slotPairs (n k : Nat) : List (Fin n × Fin (k - 1)) :=
  (List.finRange n).flatMap fun p => (List.finRange (k - 1)).map fun h => (p, h)

/-- Membership in `slotPairs n k`. -/
@[simp] theorem mem_slotPairs {n k : Nat} (ph : Fin n × Fin (k - 1)) :
    ph ∈ slotPairs n k := by
  simp [slotPairs, List.mem_flatMap, List.mem_map, List.mem_finRange]

/-- `slotPairs n k` has no duplicates. -/
theorem slotPairs_nodup (n k : Nat) : (slotPairs n k).Nodup := by
  unfold slotPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro p _
    exact (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.snd h)
  · exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
      (fun hne ph h₁ h₂ => by
        simp only [List.mem_map, List.mem_finRange, true_and] at h₁ h₂
        rcases h₁ with ⟨h₁', rfl⟩
        rcases h₂ with ⟨h₂', heq⟩
        exact hne (congrArg Prod.fst heq).symm)

/-- Length of `slotPairs n k` is `n * (k - 1)`. -/
@[simp] theorem slotPairs_length (n k : Nat) : (slotPairs n k).length = n * (k - 1) := by
  simp [slotPairs, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Totality clause for slot `a`: `\/_{p, h} x_{a, p, h}`. -/
def phpTotalityClause (n k : Nat) (a : Fin k) : Clause (phpVars n k) :=
  (slotPairs n k).map fun ph => Lit.mk (phpVar n k a ph.1 ph.2) true

/-- Intra-slot conflict clauses enforcing at most one `(p, h)` per slot `a`. -/
def phpIntraSlotClauses (n k : Nat) : CNF (phpVars n k) :=
  (List.finRange k).flatMap fun a =>
    (slotPairs n k).flatMap fun ph₁ =>
      (slotPairs n k).filterMap fun ph₂ =>
        if ph₁ = ph₂ then none
        else some (negPairClause (phpVar n k a ph₁.1 ph₁.2) (phpVar n k a ph₂.1 ph₂.2))

/-- Hole conflict clauses enforcing at most one `(a, p)` per hole `h`. -/
def phpHoleClauses (n k : Nat) : CNF (phpVars n k) :=
  (List.finRange (k - 1)).flatMap fun h =>
    (List.finRange k).flatMap fun a₁ =>
      (List.finRange k).flatMap fun a₂ =>
        (List.finRange n).flatMap fun p₁ =>
          (List.finRange n).filterMap fun p₂ =>
            if a₁ = a₂ then none
            else some (negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h))

/-- Parameterized Pigeonhole Principle `paramPHP n k` (`k` slots selecting from
`n` pigeons into `k - 1` holes). -/
def paramPHP (n k : Nat) : CNF (phpVars n k) :=
  (List.finRange k).map (phpTotalityClause n k) ++ phpIntraSlotClauses n k ++ phpHoleClauses n k

/-- Every slot totality clause lies in `paramPHP n k`. -/
theorem phpTotalityClause_mem_paramPHP {n k : Nat} (a : Fin k) :
    phpTotalityClause n k a ∈ paramPHP n k := by
  simp [paramPHP, List.mem_map]

/-- Any two distinct variables sharing a hole `h` have their binary negative
conflict clause in `paramPHP n k`. -/
theorem negPair_mem_paramPHP_of_same_hole {n k : Nat}
    {a₁ a₂ : Fin k} {p₁ p₂ : Fin n} {h : Fin (k - 1)}
    (hne : phpVar n k a₁ p₁ h ≠ phpVar n k a₂ p₂ h) :
    negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h) ∈ paramPHP n k := by
  by_cases ha : a₁ = a₂
  · subst ha
    have hp : p₁ ≠ p₂ := fun heq => hne (by subst heq; rfl)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [phpIntraSlotClauses, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
      mem_slotPairs, true_and]
    refine ⟨a₁, (p₁, h), (p₂, h), ?_⟩
    have hnePair : (p₁, h) ≠ (p₂, h) := fun heq => hp (congrArg Prod.fst heq)
    simp [hnePair]
  · refine List.mem_append_right _ ?_
    simp only [phpHoleClauses, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨h, a₁, a₂, p₁, p₂, ?_⟩
    simp [ha]

/-- Polynomial formula size bound for `paramPHP n k`. -/
theorem paramPHP_cnfSize_le (n k : Nat) :
    cnfSize (paramPHP n k) ≤ 3 * (k + 1) ^ 3 * (n + 1) ^ 2 * (n * k + 3) := by
  have h1 : ((List.finRange k).map (phpTotalityClause n k)).length = k := by simp
  have h2 : (phpIntraSlotClauses n k).length ≤ k * (n * (k - 1) * (n * (k - 1))) := by
    unfold phpIntraSlotClauses
    have := list_flatMap_length_le (List.finRange k) (fun a =>
      (slotPairs n k).flatMap fun ph₁ =>
        (slotPairs n k).filterMap fun ph₂ =>
          if ph₁ = ph₂ then none
          else some (negPairClause (phpVar n k a ph₁.1 ph₁.2) (phpVar n k a ph₂.1 ph₂.2)))
      (n * (k - 1) * (n * (k - 1))) (fun a _ => by
        have := list_flatMap_length_le (slotPairs n k) (fun ph₁ =>
          (slotPairs n k).filterMap fun ph₂ =>
            if ph₁ = ph₂ then none
            else some (negPairClause (phpVar n k a ph₁.1 ph₁.2) (phpVar n k a ph₂.1 ph₂.2)))
          (n * (k - 1)) (fun ph₁ _ => by
            simpa [slotPairs_length] using list_filterMap_length_le (slotPairs n k) _)
        simpa [slotPairs_length] using this)
    simpa using this
  have h3 : (phpHoleClauses n k).length ≤ (k - 1) * (k * (k * (n * n))) := by
    unfold phpHoleClauses
    have hf1 := list_flatMap_length_le (List.finRange (k - 1)) (fun h =>
      (List.finRange k).flatMap fun a₁ =>
        (List.finRange k).flatMap fun a₂ =>
          (List.finRange n).flatMap fun p₁ =>
            (List.finRange n).filterMap fun p₂ =>
              if a₁ = a₂ then none
              else some (negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h)))
      (k * (k * (n * n))) (fun h _ => by
        have hf2 := list_flatMap_length_le (List.finRange k) (fun a₁ =>
          (List.finRange k).flatMap fun a₂ =>
            (List.finRange n).flatMap fun p₁ =>
              (List.finRange n).filterMap fun p₂ =>
                if a₁ = a₂ then none
                else some (negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h)))
          (k * (n * n)) (fun a₁ _ => by
            have hf3 := list_flatMap_length_le (List.finRange k) (fun a₂ =>
              (List.finRange n).flatMap fun p₁ =>
                (List.finRange n).filterMap fun p₂ =>
                  if a₁ = a₂ then none
                  else some (negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h)))
              (n * n) (fun a₂ _ => by
                have hf4 := list_flatMap_length_le (List.finRange n) (fun p₁ =>
                  (List.finRange n).filterMap fun p₂ =>
                    if a₁ = a₂ then none
                    else some (negPairClause (phpVar n k a₁ p₁ h) (phpVar n k a₂ p₂ h)))
                  n (fun p₁ _ => by simpa using list_filterMap_length_le (List.finRange n) _)
                simpa using hf4)
            simpa using hf3)
        simpa using hf2)
    simpa using hf1
  have hlen : (paramPHP n k).length ≤ 3 * (k + 1) ^ 3 * (n + 1) ^ 2 := by
    have hp : (paramPHP n k).length =
        ((List.finRange k).map (phpTotalityClause n k)).length +
          (phpIntraSlotClauses n k).length + (phpHoleClauses n k).length := by
      simp [paramPHP, List.length_append, Nat.add_assoc]
    have hkn : k - 1 ≤ k + 1 := by omega
    have hkLe : k ≤ k + 1 := Nat.le_succ k
    have hk1Pos : 1 ≤ k + 1 := Nat.succ_pos k
    have hn1Pos : 1 ≤ n + 1 := Nat.succ_pos n
    have hnn1 : n ≤ n + 1 := Nat.le_succ n
    have hpowPos : 1 ≤ (k + 1) ^ 2 * (n + 1) ^ 2 :=
      Nat.mul_pos (Nat.pow_pos hk1Pos) (Nat.pow_pos hn1Pos)
    have h1' : k ≤ (k + 1) ^ 3 * (n + 1) ^ 2 := by
      calc
        k ≤ k + 1 := hkLe
        _ = (k + 1) * 1 := by ring
        _ ≤ (k + 1) * ((k + 1) ^ 2 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hpowPos
        _ = (k + 1) ^ 3 * (n + 1) ^ 2 := by ring
    have h2' : k * (n * (k - 1) * (n * (k - 1))) ≤ (k + 1) ^ 3 * (n + 1) ^ 2 := by
      have hm1 : n * (k - 1) ≤ (n + 1) * (k + 1) := Nat.mul_le_mul hnn1 hkn
      have hm2 : n * (k - 1) * (n * (k - 1)) ≤ ((n + 1) * (k + 1)) * ((n + 1) * (k + 1)) :=
        Nat.mul_le_mul hm1 hm1
      calc
        k * (n * (k - 1) * (n * (k - 1)))
          ≤ (k + 1) * (((n + 1) * (k + 1)) * ((n + 1) * (k + 1))) := Nat.mul_le_mul hkLe hm2
        _ = (k + 1) ^ 3 * (n + 1) ^ 2 := by ring
    have h3' : (k - 1) * (k * (k * (n * n))) ≤ (k + 1) ^ 3 * (n + 1) ^ 2 := by
      have hnn : n * n ≤ (n + 1) ^ 2 := by
        calc
          n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hnn1 hnn1
          _ = (n + 1) ^ 2 := by ring
      have hkk : k * (k * (n * n)) ≤ (k + 1) * ((k + 1) * (n + 1) ^ 2) :=
        Nat.mul_le_mul hkLe (Nat.mul_le_mul hkLe hnn)
      calc
        (k - 1) * (k * (k * (n * n)))
          ≤ (k + 1) * ((k + 1) * ((k + 1) * (n + 1) ^ 2)) := Nat.mul_le_mul hkn hkk
        _ = (k + 1) ^ 3 * (n + 1) ^ 2 := by ring
    calc
      (paramPHP n k).length
        = ((List.finRange k).map (phpTotalityClause n k)).length +
            (phpIntraSlotClauses n k).length + (phpHoleClauses n k).length := hp
      _ ≤ (k + 1) ^ 3 * (n + 1) ^ 2 + (k + 1) ^ 3 * (n + 1) ^ 2 +
            (k + 1) ^ 3 * (n + 1) ^ 2 := by
          rw [h1]
          exact Nat.add_le_add (Nat.add_le_add h1' h2) h3 |>.trans
            (Nat.add_le_add (Nat.add_le_add le_rfl h2') h3')
      _ = 3 * (k + 1) ^ 3 * (n + 1) ^ 2 := by ring
  have hclen : ∀ c ∈ paramPHP n k, c.length ≤ n * k + 2 := by
    intro c hc
    simp only [paramPHP, List.mem_append, List.mem_map, List.mem_finRange] at hc
    rcases hc with (⟨⟨a, _, rfl⟩ | hc2⟩ | hc3)
    · simp only [phpTotalityClause, List.length_map, slotPairs_length]
      have : n * (k - 1) ≤ n * k := Nat.mul_le_mul_left n (Nat.sub_le k 1)
      omega
    · simp only [phpIntraSlotClauses, List.mem_flatMap, List.mem_filterMap] at hc2
      rcases hc2 with ⟨_, _, _, _, _, _, hopt⟩
      split_ifs at hopt with heq
      cases hopt
      simp [negPairClause]
    · simp only [phpHoleClauses, List.mem_flatMap, List.mem_filterMap] at hc3
      rcases hc3 with ⟨_, _, _, _, _, _, _, _, _, _, hopt⟩
      split_ifs at hopt with heq
      cases hopt
      simp [negPairClause]
  have hsz := cnfSize_le_of_clause_len (paramPHP n k) (n * k + 2) hclen
  calc
    cnfSize (paramPHP n k) ≤ (paramPHP n k).length * (n * k + 2 + 1) := hsz
    _ ≤ (3 * (k + 1) ^ 3 * (n + 1) ^ 2) * (n * k + 3) := Nat.mul_le_mul_right _ hlen
    _ = 3 * (k + 1) ^ 3 * (n + 1) ^ 2 * (n * k + 3) := by ring

/-- `paramPHP n k` is unsatisfiable for all `1 ≤ k`. -/
theorem paramPHP_unsat (n k : Nat) (hk : 1 ≤ k) :
    ∀ α : FiniteSearch.Assignment (phpVars n k), (paramPHP n k).eval α = false := by
  intro α
  by_contra hsat
  rw [Bool.not_eq_false] at hsat
  by_cases hkn : 2 ≤ k ∧ 1 ≤ n
  · rcases hkn with ⟨hk2, hn1⟩
    have hslot : ∀ a : Fin k, ∃ ph : Fin n × Fin (k - 1),
        α (phpVar n k a ph.1 ph.2) = true := by
      intro a
      rw [CNF.eval_eq_true_iff] at hsat
      have htot := hsat (phpTotalityClause n k a) (phpTotalityClause_mem_paramPHP a)
      rw [phpTotalityClause, Clause.eval, List.any_eq_true] at htot
      rcases htot with ⟨l, hl, heval⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨ph, _, rfl⟩
      simp only [Lit.eval, beq_iff_eq] at heval
      exact ⟨ph, heval⟩
    let holeOf : Fin k → Fin (k - 1) := fun a => (Classical.choose (hslot a)).2
    have hcard : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
      simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt holeOf hcard with ⟨a₁, a₂, hne, heqHole⟩
    let ph₁ := Classical.choose (hslot a₁)
    let ph₂ := Classical.choose (hslot a₂)
    have h1 : α (phpVar n k a₁ ph₁.1 ph₁.2) = true := Classical.choose_spec (hslot a₁)
    have h2 : α (phpVar n k a₂ ph₂.1 ph₂.2) = true := Classical.choose_spec (hslot a₂)
    have hph2 : ph₂.2 = ph₁.2 := heqHole.symm
    have hvne : phpVar n k a₁ ph₁.1 ph₁.2 ≠ phpVar n k a₂ ph₂.1 ph₁.2 :=
      fun heq => hne (phpVar_injective heq).1
    have hmem : negPairClause (phpVar n k a₁ ph₁.1 ph₁.2)
        (phpVar n k a₂ ph₂.1 ph₁.2) ∈ paramPHP n k :=
      negPair_mem_paramPHP_of_same_hole hvne
    rw [CNF.eval_eq_true_iff] at hsat
    have hneg := hsat _ hmem
    rw [hph2] at h2
    simp [negPairClause, Clause.eval, Lit.eval, h1, h2] at hneg
  · have hzero : n = 0 ∨ k - 1 = 0 := by omega
    have hemp : slotPairs n k = [] := by
      rcases hzero with rfl | hk1
      · simp [slotPairs]
      · simp [slotPairs, hk1]
    have ha0 : phpTotalityClause n k ⟨0, hk⟩ = [] := by
      simp [phpTotalityClause, hemp]
    rw [CNF.eval_eq_true_iff] at hsat
    have htot := hsat (phpTotalityClause n k ⟨0, hk⟩)
      (phpTotalityClause_mem_paramPHP ⟨0, hk⟩)
    rw [ha0] at htot
    simp [Clause.eval] at htot

/-- Indicator whether slot `a` has some `(p, h)` assigned `some true`. -/
def phpSlotMatched (n k : Nat) (ρ : PartialAssign (phpVars n k)) (a : Fin k) : Bool :=
  (slotPairs n k).any fun ph => ρ (phpVar n k a ph.1 ph.2) == some true

/-- Indicator whether hole `h` is occupied by some `(a, p)` under `ρ`. -/
def phpHoleTaken (n k : Nat) (ρ : PartialAssign (phpVars n k)) (h : Fin (k - 1)) : Bool :=
  (List.finRange k).any fun a => (List.finRange n).any fun p =>
    ρ (phpVar n k a p h) == some true

/-- Number of pigeons `p` for which slot `a` has a `false` assignment on a free hole. -/
def phpFreeFalseCount (n k : Nat) (ρ : PartialAssign (phpVars n k)) (a : Fin k) : Nat :=
  (List.finRange n).countP fun p =>
    (List.finRange (k - 1)).any fun h =>
      !phpHoleTaken n k ρ h && (ρ (phpVar n k a p h) == some false)

/-- Number of slots matched under `ρ`. -/
def phpMatchedCount (n k : Nat) (ρ : PartialAssign (phpVars n k)) : Nat :=
  (List.finRange k).countP (phpSlotMatched n k ρ)

/-- Delayer invariant for `paramPHP n k`: slot-uniqueness, hole-uniqueness,
and at most `k / 2` matched slots. -/
def PHPGood (n k : Nat) (ρ : PartialAssign (phpVars n k)) : Prop :=
  (∀ a p₁ h₁ p₂ h₂,
    ρ (phpVar n k a p₁ h₁) = some true → ρ (phpVar n k a p₂ h₂) = some true → p₁ = p₂ ∧ h₁ = h₂) ∧
  (∀ h a₁ p₁ a₂ p₂,
    ρ (phpVar n k a₁ p₁ h) = some true → ρ (phpVar n k a₂ p₂ h) = some true → a₁ = a₂ ∧ p₁ = p₂) ∧
  phpMatchedCount n k ρ ≤ k / 2

/-- Mass potential for `paramPHP n k`: product over slots of `1` (if matched) or
`n - phpFreeFalseCount n k ρ a` (if unmatched). -/
def phpMass (n k : Nat) (ρ : PartialAssign (phpVars n k)) : Nat :=
  listProdNat ((List.finRange k).map fun a =>
    if phpSlotMatched n k ρ a then 1 else n - phpFreeFalseCount n k ρ a)

/-- Under `PHPGood`, the number of taken holes is at most the number of matched slots. -/
theorem phpHoleTaken_count_le_matchedCount {n k : Nat} {ρ : PartialAssign (phpVars n k)}
    (hgood : PHPGood n k ρ) :
    (List.finRange (k - 1)).countP (phpHoleTaken n k ρ) ≤ phpMatchedCount n k ρ := by
  unfold phpMatchedCount
  classical
  let mapHole : Fin (k - 1) → Fin k := fun h =>
    if hex : ∃ a : Fin k, ∃ p : Fin n, ρ (phpVar n k a p h) = some true then
      Classical.choose hex
    else ⟨0, by
      by_cases hk0 : k = 0
      · exact absurd hk0 (by intro hz; subst hz; exact Fin.elim0 h)
      · exact Nat.pos_of_ne_zero hk0⟩
  apply countP_le_of_inj_image (List.finRange (k - 1)) (List.finRange k)
    (phpHoleTaken n k ρ) (phpSlotMatched n k ρ) mapHole (List.nodup_finRange _)
  · intro h _ htake
    refine ⟨List.mem_finRange _, ?_⟩
    simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq] at htake
    rcases htake with ⟨a, _, p, _, htrue⟩
    have hex : ∃ a' : Fin k, ∃ p' : Fin n, ρ (phpVar n k a' p' h) = some true := ⟨a, p, htrue⟩
    have hmap : mapHole h = Classical.choose hex := by simp only [mapHole, hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨p', htrue'⟩
    rw [hmap]
    simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
    exact ⟨(p', h), mem_slotPairs _, htrue'⟩
  · intro h₁ _ ht₁ h₂ _ ht₂ heqMap
    simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq] at ht₁ ht₂
    rcases ht₁ with ⟨a₁, _, p₁, _, htrue₁⟩
    rcases ht₂ with ⟨a₂, _, p₂, _, htrue₂⟩
    have hex₁ : ∃ a : Fin k, ∃ p : Fin n, ρ (phpVar n k a p h₁) = some true := ⟨a₁, p₁, htrue₁⟩
    have hex₂ : ∃ a : Fin k, ∃ p : Fin n, ρ (phpVar n k a p h₂) = some true := ⟨a₂, p₂, htrue₂⟩
    have hm₁ : mapHole h₁ = Classical.choose hex₁ := by simp only [mapHole, hex₁, ↓reduceDIte]
    have hm₂ : mapHole h₂ = Classical.choose hex₂ := by simp only [mapHole, hex₂, ↓reduceDIte]
    rcases Classical.choose_spec hex₁ with ⟨q₁, hq₁⟩
    rcases Classical.choose_spec hex₂ with ⟨q₂, hq₂⟩
    rw [hm₁, hm₂] at heqMap
    rw [heqMap] at hq₁
    exact (hgood.1 _ _ _ _ _ hq₁ hq₂).2

/-- Slot coordinate extracted from a `Fin (phpVars n k)` variable. -/
def phpSlotOf {n k : Nat} (v : Fin (phpVars n k)) : Fin k :=
  ⟨(v.val / (k - 1)) / n, by
    have hk1 : 0 < k - 1 := Nat.pos_of_ne_zero fun hz => by
      have hw : phpVars n k = 0 := by simp [phpVars, hz]
      exact Fin.elim0 (hw ▸ v)
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by
      have hw : phpVars n k = 0 := by simp [phpVars, hz]
      exact Fin.elim0 (hw ▸ v)
    have hqLt : v.val / (k - 1) < k * n :=
      (Nat.div_lt_iff_lt_mul hk1).2 (by simpa [phpVars] using v.isLt)
    exact (Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using hqLt)⟩

/-- Under `PHPGood`, total `true`-weight under `ρ` is at most `phpMatchedCount n k ρ`. -/
theorem php_listWeight_le_matchedCount {n k : Nat} {ρ : PartialAssign (phpVars n k)}
    (hgood : PHPGood n k ρ) :
    listWeight (partialTrueAssign ρ) ≤ phpMatchedCount n k ρ := by
  have hL : listWeight (partialTrueAssign ρ) =
      ((List.finRange (phpVars n k)).filter fun v => decide (ρ v = some true)).length := by
    simp [listWeight, List.countP_eq_length_filter, partialTrueAssign]
  rw [hL, phpMatchedCount, List.countP_eq_length_filter]
  have hcnt := countP_le_of_inj_image
    (List.finRange (phpVars n k)) (List.finRange k)
    (fun v => decide (ρ v = some true)) (phpSlotMatched n k ρ)
    phpSlotOf
    (List.nodup_finRange _)
    (by
      intro v _ hv
      simp only [decide_eq_true_eq] at hv
      rcases phpVar_surjective v with ⟨a, p, h, hjv, ha, _⟩
      refine ⟨List.mem_finRange _, ?_⟩
      have haEq : phpSlotOf v = a := Fin.ext ha.symm
      rw [haEq]
      rw [← hjv] at hv
      simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
      exact ⟨(p, h), mem_slotPairs _, hv⟩)
    (by
      intro v₁ _ hv₁ v₂ _ hv₂ hdiv
      simp only [decide_eq_true_eq] at hv₁ hv₂
      rcases phpVar_surjective v₁ with ⟨a₁, p₁, h₁, hj₁, ha₁, _⟩
      rcases phpVar_surjective v₂ with ⟨a₂, p₂, h₂, hj₂, ha₂, _⟩
      have haEq : a₁ = a₂ := Fin.ext (by
        have hval := congrArg Fin.val hdiv
        simp only [phpSlotOf] at hval
        omega)
      subst haEq
      rw [← hj₁] at hv₁
      rw [← hj₂] at hv₂
      have ⟨hp, hh⟩ := hgood.1 a₁ p₁ h₁ p₂ h₂ hv₁ hv₂
      subst hp hh
      rw [← hj₁, ← hj₂])
  rw [← List.countP_eq_length_filter]
  simpa [List.countP_eq_length_filter] using hcnt

/-- Weighted Prover-Delayer game for `paramPHP n k` (`1 ≤ n`, `2 ≤ k`) with scale
`n ^ (k - k / 2)` and initial mass `n ^ k`, yielding an `n ^ (k / 2)` lower bound. -/
def paramPHP_weighted_delayer (n k : Nat) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    DMRWeightedDelayer (paramPHP n k) k (n ^ (k - k / 2)) where
  State := PartialAssign (phpVars n k)
  assignOf := id
  mass := phpMass n k
  Inv := PHPGood n k
  scale_pos := Nat.pow_pos hn
  no_falsified := by
    intro ρ hgood hgt
    have hpos : 0 < phpMass n k ρ := Nat.lt_trans (Nat.pow_pos hn) hgt
    have hmcLt : phpMatchedCount n k ρ < k / 2 := by
      have hpow : phpMass n k ρ ≤ n ^ ((List.finRange k).countP fun a => !phpSlotMatched n k ρ a) := by
        unfold phpMass
        apply listProdNat_le_pow_of_count
        · intro a _; split_ifs <;> omega
        · intro a _ hm; simp [hm]
      have hsplitCnt : phpMatchedCount n k ρ +
          ((List.finRange k).countP fun a => !phpSlotMatched n k ρ a) = k := by
        simpa [phpMatchedCount] using
          list_countP_add_not (List.finRange k) (phpSlotMatched n k ρ)
      have hgtPow : n ^ (k - k / 2) < n ^ ((List.finRange k).countP fun a => !phpSlotMatched n k ρ a) :=
        lt_of_lt_of_le hgt hpow
      have hkLt : k - k / 2 < (List.finRange k).countP fun a => !phpSlotMatched n k ρ a := by
        by_contra hle
        have : n ^ ((List.finRange k).countP fun a => !phpSlotMatched n k ρ a) ≤ n ^ (k - k / 2) :=
          Nat.pow_le_pow_right hn (by omega)
        omega
      omega
    have hfreeHole : ∃ h₀ : Fin (k - 1), phpHoleTaken n k ρ h₀ = false := by
      have htakenLe : (List.finRange (k - 1)).countP (phpHoleTaken n k ρ) < k - 1 := by
        have := phpHoleTaken_count_le_matchedCount hgood
        omega
      by_contra hall
      push Not at hall
      have hfull : (List.finRange (k - 1)).countP (phpHoleTaken n k ρ) = k - 1 := by
        rw [List.countP_eq_length.mpr fun h _ => Bool.eq_true_of_not_eq_false (hall h),
          List.length_finRange]
      omega
    rcases hfreeHole with ⟨h₀, hh₀Free⟩
    rw [CNF.hasFalsifiedClause, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨c, hcMem, hcFal⟩
    simp only [paramPHP, List.mem_append, List.mem_map, List.mem_finRange] at hcMem
    rcases hcMem with (⟨⟨a, _, rfl⟩ | hcIntra⟩ | hcHole)
    · cases hm : phpSlotMatched n k ρ a
      · have hfpos := pos_of_listProdNat_map_pos (List.finRange k)
          (fun b => if phpSlotMatched n k ρ b then 1 else n - phpFreeFalseCount n k ρ b)
          hpos (List.mem_finRange a)
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hfpos
        have hcntLt : phpFreeFalseCount n k ρ a < n := by omega
        have hexP : ∃ p : Fin n, ¬ ((List.finRange (k - 1)).any fun h =>
            !phpHoleTaken n k ρ h && (ρ (phpVar n k a p h) == some false)) := by
          by_contra hall
          push Not at hall
          have hfull : phpFreeFalseCount n k ρ a = n := by
            unfold phpFreeFalseCount
            rw [List.countP_eq_length.mpr fun p _ => hall p, List.length_finRange]
          omega
        rcases hexP with ⟨p, hp⟩
        rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
        have hlit := hcFal (Lit.mk (phpVar n k a p h₀) true)
          (List.mem_map.mpr ⟨(p, h₀), mem_slotPairs _, rfl⟩)
        simp only [Lit.falsifiedBy, Bool.not_true] at hlit
        dsimp only [id] at hlit
        apply hp
        rw [List.any_eq_true]
        refine ⟨h₀, List.mem_finRange h₀, ?_⟩
        rw [hh₀Free, hlit]
        rfl
      · simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨p, h⟩, hmemPh, htrue⟩
        rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
        have hlit := hcFal (Lit.mk (phpVar n k a p h) true)
          (List.mem_map.mpr ⟨(p, h), hmemPh, rfl⟩)
        simp [Lit.falsifiedBy, htrue] at hlit
    · simp only [phpIntraSlotClauses, List.mem_flatMap, List.mem_filterMap] at hcIntra
      rcases hcIntra with ⟨a, _, ph₁, _, ph₂, _, hopt⟩
      split_ifs at hopt with hpeq
      cases hopt
      rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
      have h1 : ρ (phpVar n k a ph₁.1 ph₁.2) = some true := by
        simpa [Lit.falsifiedBy] using
          hcFal (Lit.mk (phpVar n k a ph₁.1 ph₁.2) false) (by simp [negPairClause])
      have h2 : ρ (phpVar n k a ph₂.1 ph₂.2) = some true := by
        simpa [Lit.falsifiedBy] using
          hcFal (Lit.mk (phpVar n k a ph₂.1 ph₂.2) false) (by simp [negPairClause])
      have ⟨hp, hh⟩ := hgood.1 a ph₁.1 ph₁.2 ph₂.1 ph₂.2 h1 h2
      exact hpeq (Prod.ext hp hh)
    · simp only [phpHoleClauses, List.mem_flatMap, List.mem_filterMap] at hcHole
      rcases hcHole with ⟨h, _, a₁, _, a₂, _, p₁, _, p₂, _, hopt⟩
      split_ifs at hopt with haeq
      cases hopt
      rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
      have h1 : ρ (phpVar n k a₁ p₁ h) = some true := by
        simpa [Lit.falsifiedBy] using
          hcFal (Lit.mk (phpVar n k a₁ p₁ h) false) (by simp [negPairClause])
      have h2 : ρ (phpVar n k a₂ p₂ h) = some true := by
        simpa [Lit.falsifiedBy] using
          hcFal (Lit.mk (phpVar n k a₂ p₂ h) false) (by simp [negPairClause])
      exact haeq (hgood.2.1 h a₁ p₁ a₂ p₂ h1 h2).1
  weight_ok := by
    intro ρ hgood _
    exact le_trans (php_listWeight_le_matchedCount hgood) (le_trans hgood.2.2 (Nat.div_le_self k 2))
  move := by
    intro ρ hgood hgt v hvnone
    dsimp only [id] at hvnone
    rcases phpVar_surjective v with ⟨a, p, h, hjv, _, _⟩
    have hmcLt : phpMatchedCount n k ρ < k / 2 := by
      have hpow : phpMass n k ρ ≤ n ^ ((List.finRange k).countP fun b => !phpSlotMatched n k ρ b) := by
        unfold phpMass
        apply listProdNat_le_pow_of_count
        · intro b _; split_ifs <;> omega
        · intro b _ hm; simp [hm]
      have hsplitCnt : phpMatchedCount n k ρ +
          ((List.finRange k).countP fun b => !phpSlotMatched n k ρ b) = k := by
        simpa [phpMatchedCount] using
          list_countP_add_not (List.finRange k) (phpSlotMatched n k ρ)
      have hgtPow : n ^ (k - k / 2) < n ^ ((List.finRange k).countP fun b => !phpSlotMatched n k ρ b) :=
        lt_of_lt_of_le hgt hpow
      have hkLt : k - k / 2 < (List.finRange k).countP fun b => !phpSlotMatched n k ρ b := by
        by_contra hle
        have : n ^ ((List.finRange k).countP fun b => !phpSlotMatched n k ρ b) ≤ n ^ (k - k / 2) :=
          Nat.pow_le_pow_right hn (by omega)
        omega
      omega
    by_cases hblock : phpSlotMatched n k ρ a = true ∨ phpHoleTaken n k ρ h = true
    · let ρ₀ := assignSet ρ v false
      have hgood₀ : PHPGood n k ρ₀ := by
        refine ⟨?_, ?_, ?_⟩
        · intro a' p₁ h₁ p₂ h₂ htrue₁ htrue₂
          have ht1' : ρ (phpVar n k a' p₁ h₁) = some true := by
            by_cases heq : phpVar n k a' p₁ h₁ = v
            · simp [ρ₀, heq] at htrue₁
            · simpa [ρ₀, heq] using htrue₁
          have ht2' : ρ (phpVar n k a' p₂ h₂) = some true := by
            by_cases heq : phpVar n k a' p₂ h₂ = v
            · simp [ρ₀, heq] at htrue₂
            · simpa [ρ₀, heq] using htrue₂
          exact hgood.1 a' p₁ h₁ p₂ h₂ ht1' ht2'
        · intro h' a₁ p₁ a₂ p₂ htrue₁ htrue₂
          have ht1' : ρ (phpVar n k a₁ p₁ h') = some true := by
            by_cases heq : phpVar n k a₁ p₁ h' = v
            · simp [ρ₀, heq] at htrue₁
            · simpa [ρ₀, heq] using htrue₁
          have ht2' : ρ (phpVar n k a₂ p₂ h') = some true := by
            by_cases heq : phpVar n k a₂ p₂ h' = v
            · simp [ρ₀, heq] at htrue₂
            · simpa [ρ₀, heq] using htrue₂
          exact hgood.2.1 h' a₁ p₁ a₂ p₂ ht1' ht2'
        · have hmeq : ∀ b, phpSlotMatched n k ρ₀ b = phpSlotMatched n k ρ b := by
            intro b
            apply Bool.eq_iff_iff.mpr
            simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
            constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
            · by_cases heq : phpVar n k b ph.1 ph.2 = v
              · simp [ρ₀, heq] at htr
              · simpa [ρ₀, heq] using htr
            · by_cases heq : phpVar n k b ph.1 ph.2 = v
              · have h1 : ρ v = some true := heq ▸ htr
                rw [hvnone] at h1; cases h1
              · simpa [ρ₀, heq] using htr
          have hcntEq : phpMatchedCount n k ρ₀ = phpMatchedCount n k ρ :=
            List.countP_congr fun b _ => by rw [hmeq b]
          rw [hcntEq]; exact hgood.2.2
      have hholeEq : ∀ h', phpHoleTaken n k ρ₀ h' = phpHoleTaken n k ρ h' := by
        intro h'
        apply Bool.eq_iff_iff.mpr
        simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq]
        constructor <;> rintro ⟨a', ha', p', hp', htr⟩ <;> refine ⟨a', ha', p', hp', ?_⟩
        · by_cases heq : phpVar n k a' p' h' = v
          · simp [ρ₀, heq] at htr
          · simpa [ρ₀, heq] using htr
        · by_cases heq : phpVar n k a' p' h' = v
          · have h1 : ρ v = some true := heq ▸ htr
            rw [hvnone] at h1; cases h1
          · simpa [ρ₀, heq] using htr
      refine Or.inl ⟨ρ₀, hgood₀, rfl, ?_⟩
      simp only [phpMass]
      apply listProdNat_map_le
      intro b _
      have hmEq : phpSlotMatched n k ρ₀ b = phpSlotMatched n k ρ b := by
        apply Bool.eq_iff_iff.mpr
        simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
        constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
        · by_cases heq : phpVar n k b ph.1 ph.2 = v
          · simp [ρ₀, heq] at htr
          · simpa [ρ₀, heq] using htr
        · by_cases heq : phpVar n k b ph.1 ph.2 = v
          · have h1 : ρ v = some true := heq ▸ htr
            rw [hvnone] at h1; cases h1
          · simpa [ρ₀, heq] using htr
      rcases hblock with hma | hth
      · by_cases hba : b = a
        · subst hba; simp [hmEq, hma]
        · have hfc : phpFreeFalseCount n k ρ₀ b = phpFreeFalseCount n k ρ b := by
            apply List.countP_congr
            intro q _
            have hf : (fun h' => !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k b q h') == some false)) =
                (fun h' => !phpHoleTaken n k ρ h' && (ρ (phpVar n k b q h') == some false)) := by
              funext h'
              have hne : phpVar n k b q h' ≠ v :=
                fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
              simp [hholeEq h', ρ₀, hne]
            rw [hf]
          simp [hmEq, hfc]
      · have hfc : phpFreeFalseCount n k ρ₀ b = phpFreeFalseCount n k ρ b := by
          apply List.countP_congr
          intro q _
          have hf : (fun h' => !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k b q h') == some false)) =
              (fun h' => !phpHoleTaken n k ρ h' && (ρ (phpVar n k b q h') == some false)) := by
            funext h'
            simp only [hholeEq h']
            by_cases hh' : h' = h
            · subst hh'; simp [hth]
            · have hne : phpVar n k b q h' ≠ v :=
                fun heq => hh' (by rw [← hjv] at heq; exact (phpVar_injective heq).2.2)
              simp [ρ₀, hne]
          rw [hf]
        simp [hmEq, hfc]
    · push Not at hblock
      have hmA : phpSlotMatched n k ρ a = false := Bool.eq_false_iff.mpr hblock.1
      have htH : phpHoleTaken n k ρ h = false := Bool.eq_false_iff.mpr hblock.2
      let ρ₀ := assignSet ρ v false
      let ρ₁ := assignSet ρ v true
      have hgood₀ : PHPGood n k ρ₀ := by
        refine ⟨?_, ?_, ?_⟩
        · intro a' p₁ h₁ p₂ h₂ htrue₁ htrue₂
          have ht1' : ρ (phpVar n k a' p₁ h₁) = some true := by
            by_cases heq : phpVar n k a' p₁ h₁ = v
            · simp [ρ₀, heq] at htrue₁
            · simpa [ρ₀, heq] using htrue₁
          have ht2' : ρ (phpVar n k a' p₂ h₂) = some true := by
            by_cases heq : phpVar n k a' p₂ h₂ = v
            · simp [ρ₀, heq] at htrue₂
            · simpa [ρ₀, heq] using htrue₂
          exact hgood.1 a' p₁ h₁ p₂ h₂ ht1' ht2'
        · intro h' a₁ p₁ a₂ p₂ htrue₁ htrue₂
          have ht1' : ρ (phpVar n k a₁ p₁ h') = some true := by
            by_cases heq : phpVar n k a₁ p₁ h' = v
            · simp [ρ₀, heq] at htrue₁
            · simpa [ρ₀, heq] using htrue₁
          have ht2' : ρ (phpVar n k a₂ p₂ h') = some true := by
            by_cases heq : phpVar n k a₂ p₂ h' = v
            · simp [ρ₀, heq] at htrue₂
            · simpa [ρ₀, heq] using htrue₂
          exact hgood.2.1 h' a₁ p₁ a₂ p₂ ht1' ht2'
        · have hmeq : ∀ b, phpSlotMatched n k ρ₀ b = phpSlotMatched n k ρ b := by
            intro b
            apply Bool.eq_iff_iff.mpr
            simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
            constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
            · by_cases heq : phpVar n k b ph.1 ph.2 = v
              · simp [ρ₀, heq] at htr
              · simpa [ρ₀, heq] using htr
            · by_cases heq : phpVar n k b ph.1 ph.2 = v
              · have h1 : ρ v = some true := heq ▸ htr
                rw [hvnone] at h1; cases h1
              · simpa [ρ₀, heq] using htr
          have hcntEq : phpMatchedCount n k ρ₀ = phpMatchedCount n k ρ :=
            List.countP_congr fun b _ => by rw [hmeq b]
          rw [hcntEq]; exact hgood.2.2
      have hgood₁ : PHPGood n k ρ₁ := by
        refine ⟨?_, ?_, ?_⟩
        · intro a' p₁ h₁ p₂ h₂ htrue₁ htrue₂
          by_cases ha' : a' = a
          · subst ha'
            have honly : ∀ p' h', ρ₁ (phpVar n k a' p' h') = some true → p' = p ∧ h' = h := by
              intro p' h' hp'
              by_cases heq : phpVar n k a' p' h' = v
              · rw [← hjv] at heq
                have := phpVar_injective heq
                exact ⟨this.2.1, this.2.2⟩
              · have hold : ρ (phpVar n k a' p' h') = some true := by
                  simpa [ρ₁, assignSet, heq] using hp'
                have hmTrue : phpSlotMatched n k ρ a' = true := by
                  simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
                  exact ⟨(p', h'), mem_slotPairs _, hold⟩
                rw [hmA] at hmTrue
                cases hmTrue
            have r1 := honly p₁ h₁ htrue₁
            have r2 := honly p₂ h₂ htrue₂
            exact ⟨r1.1.trans r2.1.symm, r1.2.trans r2.2.symm⟩
          · have hne1 : phpVar n k a' p₁ h₁ ≠ v := fun heq => ha' (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            have hne2 : phpVar n k a' p₂ h₂ ≠ v := fun heq => ha' (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            exact hgood.1 a' p₁ h₁ p₂ h₂ (by simpa [ρ₁, assignSet, hne1] using htrue₁)
              (by simpa [ρ₁, assignSet, hne2] using htrue₂)
        · intro h' a₁ p₁ a₂ p₂ htrue₁ htrue₂
          by_cases hh' : h' = h
          · subst hh'
            have honly : ∀ a' p', ρ₁ (phpVar n k a' p' h') = some true → a' = a ∧ p' = p := by
              intro a' p' ha'
              by_cases heq : phpVar n k a' p' h' = v
              · rw [← hjv] at heq
                have := phpVar_injective heq
                exact ⟨this.1, this.2.1⟩
              · have hold : ρ (phpVar n k a' p' h') = some true := by
                  simpa [ρ₁, assignSet, heq] using ha'
                have htTrue : phpHoleTaken n k ρ h' = true := by
                  simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq]
                  exact ⟨a', List.mem_finRange a', p', List.mem_finRange p', hold⟩
                rw [htH] at htTrue
                cases htTrue
            have r1 := honly a₁ p₁ htrue₁
            have r2 := honly a₂ p₂ htrue₂
            exact ⟨r1.1.trans r2.1.symm, r1.2.trans r2.2.symm⟩
          · have hne1 : phpVar n k a₁ p₁ h' ≠ v :=
              fun heq => hh' (by rw [← hjv] at heq; exact (phpVar_injective heq).2.2)
            have hne2 : phpVar n k a₂ p₂ h' ≠ v :=
              fun heq => hh' (by rw [← hjv] at heq; exact (phpVar_injective heq).2.2)
            exact hgood.2.1 h' a₁ p₁ a₂ p₂ (by simpa [ρ₁, assignSet, hne1] using htrue₁)
              (by simpa [ρ₁, assignSet, hne2] using htrue₂)
        · have hsub : ∀ b, b ≠ a → phpSlotMatched n k ρ₁ b = phpSlotMatched n k ρ b := by
            intro b hba
            apply Bool.eq_iff_iff.mpr
            simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
            constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
            · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
                fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
              simpa [ρ₁, assignSet, hne] using htr
            · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
                fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
              simpa [ρ₁, assignSet, hne] using htr
          have hcnt : phpMatchedCount n k ρ₁ ≤ phpMatchedCount n k ρ + 1 := by
            unfold phpMatchedCount
            have : ∀ L : List (Fin k), L.Nodup →
                L.countP (phpSlotMatched n k ρ₁) ≤ L.countP (phpSlotMatched n k ρ) + 1 := by
              intro L hndL
              induction L with
              | nil => simp
              | cons x xs ihL =>
                rw [List.nodup_cons] at hndL
                simp only [List.countP_cons]
                by_cases hxa : x = a
                · subst hxa
                  have hrest : xs.countP (phpSlotMatched n k ρ₁) =
                      xs.countP (phpSlotMatched n k ρ) :=
                    List.countP_congr fun y hy => by
                      rw [hsub y (fun hyx => hndL.1 (hyx ▸ hy))]
                  rw [hrest, hmA]
                  cases phpSlotMatched n k ρ₁ x <;> simp
                · rw [hsub x hxa]
                  have := ihL hndL.2
                  cases phpSlotMatched n k ρ x <;> simp <;> omega
            exact this (List.finRange k) (List.nodup_finRange _)
          omega
      refine Or.inr (Or.inr ⟨ρ₀, ρ₁, hgood₀, hgood₁, rfl, rfl, ?_⟩)
      simp only [phpMass]
      apply listProdNat_split_pointwise (List.finRange k) (List.nodup_finRange k)
        a (List.mem_finRange a)
      · have hm0 : phpSlotMatched n k ρ₀ a = false := by
          rw [Bool.eq_false_iff, ne_eq, phpSlotMatched, List.any_eq_true]
          rintro ⟨ph, hmPh, htr⟩
          rw [beq_iff_eq] at htr
          by_cases heq : phpVar n k a ph.1 ph.2 = v
          · simp [ρ₀, heq] at htr
          · simp only [ρ₀, assignSet, heq, ↓reduceIte] at htr
            have hmTrue : phpSlotMatched n k ρ a = true := by
              simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
              exact ⟨ph, hmPh, htr⟩
            rw [hmA] at hmTrue; cases hmTrue
        have hm1 : phpSlotMatched n k ρ₁ a = true := by
          simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
          exact ⟨(p, h), mem_slotPairs _, by simp [ρ₁, hjv]⟩
        have hholeEq0 : ∀ h', phpHoleTaken n k ρ₀ h' = phpHoleTaken n k ρ h' := by
          intro h'
          apply Bool.eq_iff_iff.mpr
          simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨a', ha', p', hp', htr⟩ <;> refine ⟨a', ha', p', hp', ?_⟩
          · by_cases heq : phpVar n k a' p' h' = v
            · simp [ρ₀, heq] at htr
            · simpa [ρ₀, heq] using htr
          · by_cases heq : phpVar n k a' p' h' = v
            · have h1 : ρ v = some true := heq ▸ htr
              rw [hvnone] at h1; cases h1
            · simpa [ρ₀, heq] using htr
        have hfc0 : phpFreeFalseCount n k ρ₀ a ≤ phpFreeFalseCount n k ρ a + 1 := by
          unfold phpFreeFalseCount
          clear hgt hgood hmcLt hgood₀ hgood₁ hmA htH hblock
          have : ∀ L : List (Fin n), L.Nodup →
              (L.countP fun q => (List.finRange (k - 1)).any fun h' =>
                !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k a q h') == some false)) ≤
              (L.countP fun q => (List.finRange (k - 1)).any fun h' =>
                !phpHoleTaken n k ρ h' && (ρ (phpVar n k a q h') == some false)) + 1 := by
            intro L hndL
            induction L with
            | nil => simp
            | cons x xs ihL =>
              rw [List.nodup_cons] at hndL
              rw [List.countP_cons, List.countP_cons]
              by_cases hxp : x = p
              · subst hxp
                have hrest : (xs.countP fun q => (List.finRange (k - 1)).any fun h' =>
                    !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k a q h') == some false)) =
                    (xs.countP fun q => (List.finRange (k - 1)).any fun h' =>
                    !phpHoleTaken n k ρ h' && (ρ (phpVar n k a q h') == some false)) := by
                  apply List.countP_congr
                  intro q hq
                  have hf :
                      (fun h' => !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k a q h') == some false)) =
                      (fun h' => !phpHoleTaken n k ρ h' && (ρ (phpVar n k a q h') == some false)) := by
                    funext h'
                    have hne : phpVar n k a q h' ≠ v := fun heq =>
                      hndL.1 (by rw [← hjv] at heq; exact (phpVar_injective heq).2.1 ▸ hq)
                    simp [hholeEq0 h', ρ₀, hne]
                  rw [hf]
                rw [hrest]
                cases ((List.finRange (k - 1)).any fun h' =>
                    !phpHoleTaken n k ρ h' && (ρ (phpVar n k a x h') == some false)) <;>
                  cases ((List.finRange (k - 1)).any fun h' =>
                    !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k a x h') == some false)) <;>
                  simp
                omega
              · have hf :
                    (fun h' => !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k a x h') == some false)) =
                    (fun h' => !phpHoleTaken n k ρ h' && (ρ (phpVar n k a x h') == some false)) := by
                  funext h'
                  have hne : phpVar n k a x h' ≠ v := fun heq =>
                    hxp (by rw [← hjv] at heq; exact (phpVar_injective heq).2.1)
                  simp [hholeEq0 h', ρ₀, hne]
                rw [hf]
                have := ihL hndL.2
                cases ((List.finRange (k - 1)).any fun h' =>
                  !phpHoleTaken n k ρ h' && (ρ (phpVar n k a x h') == some false)) <;> simp <;> omega
          exact this (List.finRange n) (List.nodup_finRange _)
        have hpos : 0 < phpMass n k ρ := Nat.lt_trans (Nat.pow_pos hn) hgt
        have hfpos := pos_of_listProdNat_map_pos (List.finRange k) _ hpos (List.mem_finRange a)
        simp only [hmA, Bool.false_eq_true, ↓reduceIte] at hfpos
        simp only [hmA, hm0, hm1, Bool.false_eq_true, ↓reduceIte]
        omega
      · intro b _ hba
        have hm0 : phpSlotMatched n k ρ₀ b = phpSlotMatched n k ρ b := by
          apply Bool.eq_iff_iff.mpr
          simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
          · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
              fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            simpa [ρ₀, assignSet, hne] using htr
          · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
              fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            simpa [ρ₀, assignSet, hne] using htr
        have hm1 : phpSlotMatched n k ρ₁ b = phpSlotMatched n k ρ b := by
          apply Bool.eq_iff_iff.mpr
          simp only [phpSlotMatched, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨ph, hmPh, htr⟩ <;> refine ⟨ph, hmPh, ?_⟩
          · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
              fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            simpa [ρ₁, assignSet, hne] using htr
          · have hne : phpVar n k b ph.1 ph.2 ≠ v :=
              fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            simpa [ρ₁, assignSet, hne] using htr
        have hholeEq0 : ∀ h', phpHoleTaken n k ρ₀ h' = phpHoleTaken n k ρ h' := by
          intro h'
          apply Bool.eq_iff_iff.mpr
          simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq]
          constructor <;> rintro ⟨a', ha', p', hp', htr⟩ <;> refine ⟨a', ha', p', hp', ?_⟩
          · by_cases heq : phpVar n k a' p' h' = v
            · simp [ρ₀, heq] at htr
            · simpa [ρ₀, heq] using htr
          · by_cases heq : phpVar n k a' p' h' = v
            · have h1 : ρ v = some true := heq ▸ htr
              rw [hvnone] at h1; cases h1
            · simpa [ρ₀, heq] using htr
        have hholeMon1 : ∀ h', phpHoleTaken n k ρ h' = true → phpHoleTaken n k ρ₁ h' = true := by
          intro h' htr
          simp only [phpHoleTaken, List.any_eq_true, beq_iff_eq] at htr ⊢
          rcases htr with ⟨a', ha', p', hp', hv'⟩
          have hne : phpVar n k a' p' h' ≠ v := by
            intro heq
            have h1 : ρ v = some true := heq ▸ hv'
            rw [hvnone] at h1; cases h1
          exact ⟨a', ha', p', hp', by simpa [ρ₁, assignSet, hne] using hv'⟩
        have hfc0 : phpFreeFalseCount n k ρ₀ b = phpFreeFalseCount n k ρ b := by
          apply List.countP_congr
          intro q _
          have hf : (fun h' => !phpHoleTaken n k ρ₀ h' && (ρ₀ (phpVar n k b q h') == some false)) =
              (fun h' => !phpHoleTaken n k ρ h' && (ρ (phpVar n k b q h') == some false)) := by
            funext h'
            have hne : phpVar n k b q h' ≠ v :=
              fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
            simp [hholeEq0 h', ρ₀, hne]
          rw [hf]
        have hfc1 : phpFreeFalseCount n k ρ₁ b ≤ phpFreeFalseCount n k ρ b := by
          unfold phpFreeFalseCount
          have : ∀ L : List (Fin n),
              (L.countP fun q => (List.finRange (k - 1)).any fun h' =>
                !phpHoleTaken n k ρ₁ h' && (ρ₁ (phpVar n k b q h') == some false)) ≤
              (L.countP fun q => (List.finRange (k - 1)).any fun h' =>
                !phpHoleTaken n k ρ h' && (ρ (phpVar n k b q h') == some false)) := by
            intro L
            induction L with
            | nil => simp
            | cons x xs ihL =>
              rw [List.countP_cons, List.countP_cons]
              have hleElem : (((List.finRange (k - 1)).any fun h' =>
                  !phpHoleTaken n k ρ₁ h' && (ρ₁ (phpVar n k b x h') == some false)) = true) →
                  ((List.finRange (k - 1)).any fun h' =>
                  !phpHoleTaken n k ρ h' && (ρ (phpVar n k b x h') == some false)) = true := by
                rw [List.any_eq_true, List.any_eq_true]
                rintro ⟨h', hmH', hcond⟩
                rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                have hne : phpVar n k b x h' ≠ v :=
                  fun heq => hba (by rw [← hjv] at heq; exact (phpVar_injective heq).1)
                have htOrig : phpHoleTaken n k ρ h' = false := by
                  by_contra hc
                  rw [Bool.not_eq_false] at hc
                  have := hholeMon1 h' hc
                  rw [this] at hcond
                  cases hcond.1
                refine ⟨h', hmH', ?_⟩
                rw [Bool.and_eq_true, Bool.not_eq_true']
                exact ⟨htOrig, by simpa [ρ₁, assignSet, hne] using hcond.2⟩
              cases hA : (List.finRange (k - 1)).any fun h' =>
                  !phpHoleTaken n k ρ₁ h' && (ρ₁ (phpVar n k b x h') == some false)
              · cases ((List.finRange (k - 1)).any fun h' =>
                  !phpHoleTaken n k ρ h' && (ρ (phpVar n k b x h') == some false)) <;> simp <;> omega
              · rw [hleElem hA]
                simp
                omega
          exact this (List.finRange n)
        have hfc1le := hfc1
        cases hmB : phpSlotMatched n k ρ b <;> simp [hm0, hm1, hmB, hfc0]
        omega

/-- Unconditional `n ^ (k / 2)` lower bound for `WeightedTreeResProof (paramPHP n k) k`
whenever `1 ≤ n` and `2 ≤ k`. -/
theorem paramPHP_weightedTreeRes_pow_lower_bound {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (t : WeightedTreeResProof (paramPHP n k) k) :
    n ^ (k / 2) ≤ t.tree.size := by
  have hinv : (paramPHP_weighted_delayer n k hn hk).Inv (emptyAssign (phpVars n k)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a p₁ h₁ _ _ h _; simp [emptyAssign] at h
    · intro h a₁ p₁ _ _ h' _; simp [emptyAssign] at h'
    · have hmc0 : phpMatchedCount n k (emptyAssign (phpVars n k)) = 0 := by
        unfold phpMatchedCount phpSlotMatched
        rw [List.countP_eq_zero]
        intro a _
        simp [emptyAssign]
      change phpMatchedCount n k (emptyAssign (phpVars n k)) ≤ k / 2
      rw [hmc0]
      exact Nat.zero_le _
  have hmass : n ^ (k / 2) * n ^ (k - k / 2) ≤
      (paramPHP_weighted_delayer n k hn hk).mass (emptyAssign (phpVars n k)) := by
    have hmap : ∀ a : Fin k,
        (if phpSlotMatched n k (emptyAssign (phpVars n k)) a then 1
          else n - phpFreeFalseCount n k (emptyAssign (phpVars n k)) a) = n := by
      intro a
      have hm0 : phpSlotMatched n k (emptyAssign (phpVars n k)) a = false := by
        simp [phpSlotMatched, emptyAssign]
      have hf0 : phpFreeFalseCount n k (emptyAssign (phpVars n k)) a = 0 := by
        unfold phpFreeFalseCount
        rw [List.countP_eq_zero]
        intro p _
        simp [emptyAssign]
      simp [hm0, hf0]
    change n ^ (k / 2) * n ^ (k - k / 2) ≤ phpMass n k (emptyAssign (phpVars n k))
    unfold phpMass
    have heq : ((List.finRange k).map fun a =>
        if phpSlotMatched n k (emptyAssign (phpVars n k)) a then 1
        else n - phpFreeFalseCount n k (emptyAssign (phpVars n k)) a) =
        (List.finRange k).map (fun _ => n) := by
      apply List.map_congr_left
      intro a _
      exact hmap a
    rw [heq, listProdNat_map_const, List.length_finRange, ← Nat.pow_add]
    have hsum : k / 2 + (k - k / 2) = k := by
      have : k / 2 ≤ k := Nat.div_le_self k 2
      omega
    rw [hsum]
  exact ((paramPHP_weighted_delayer n k hn hk).weightedTreeRes_lower_bound
    t (emptyAssign _) (n ^ (k / 2)) hinv rfl hmass).2

/-- Unconditional `(n / k) ^ (k / 2)` lower bound for `WeightedTreeResProof (paramPHP n k) k`
for all `n, k` (`1 ≤ k`). -/
theorem paramPHP_weightedTreeRes_lower_bound (n k : Nat) (hk : 1 ≤ k)
    (t : WeightedTreeResProof (paramPHP n k) k) :
    (n / k) ^ (k / 2) ≤ t.tree.size := by
  by_cases hkn : 2 ≤ k ∧ 1 ≤ n
  · rcases hkn with ⟨hk2, hn1⟩
    exact le_trans (Nat.pow_le_pow_left (Nat.div_le_self n k) (k / 2))
      (paramPHP_weightedTreeRes_pow_lower_bound hn1 hk2 t)
  · have hcase : k = 1 ∨ n = 0 := by omega
    rcases hcase with rfl | rfl
    · simp only [Nat.reduceDiv, Nat.pow_zero]
      exact treeResTree_one_le_size t.tree
    · cases hk2 : k / 2 with
      | zero => simp only [Nat.pow_zero]; exact treeResTree_one_le_size t.tree
      | succ m =>
        have hz : 0 / k = 0 := Nat.zero_div k
        rw [hz, Nat.zero_pow (Nat.succ_pos m)]
        exact Nat.zero_le _

/-- Plain `TreeResProof (paramPHP n k)` satisfies the same `(n / k) ^ (k / 2)` lower bound. -/
theorem paramPHP_treeRes_lower_bound (n k : Nat) (hk : 1 ≤ k)
    (t : TreeResProof (paramPHP n k)) :
    (n / k) ^ (k / 2) ≤ t.tree.size :=
  paramPHP_weightedTreeRes_lower_bound n k hk (WeightedTreeResProof.ofTreeResProof t)

/-- List of all variables `x_{a, p, h}` competing for hole `h`. -/
def holeVarsList (n k : Nat) (h : Fin (k - 1)) : List (Fin (phpVars n k)) :=
  (List.finRange k).flatMap fun a => (List.finRange n).map fun p => phpVar n k a p h

/-- `holeVarsList n k h` has length `k * n`. -/
@[simp] theorem holeVarsList_length (n k : Nat) (h : Fin (k - 1)) :
    (holeVarsList n k h).length = k * n := by
  simp [holeVarsList, List.length_flatMap, List.map_const', List.sum_replicate]

/-- `holeVarsList n k h` has no duplicates. -/
theorem holeVarsList_nodup (n k : Nat) (h : Fin (k - 1)) :
    (holeVarsList n k h).Nodup := by
  unfold holeVarsList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    exact (List.nodup_finRange n).map fun _ _ heq => (phpVar_injective heq).2.1
  · exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange k)).imp
      (fun hne w h₁ h₂ => by
        simp only [List.mem_map, List.mem_finRange, true_and] at h₁ h₂
        rcases h₁ with ⟨p₁, rfl⟩
        rcases h₂ with ⟨p₂, heq⟩
        exact hne (phpVar_injective heq).1.symm)

/-- Membership in `holeVarsList n k h`. -/
@[simp] theorem mem_holeVarsList {n k : Nat} {h : Fin (k - 1)} (w : Fin (phpVars n k)) :
    w ∈ holeVarsList n k h ↔ ∃ a : Fin k, ∃ p : Fin n, phpVar n k a p h = w := by
  simp [holeVarsList, List.mem_flatMap, List.mem_map, List.mem_finRange]

/-- Helper deriving `atMostOneLineq (holeVarsList n k h)` for every hole `h` in `hs`. -/
def paramPHP_deriveHoles {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hs : List (Fin (k - 1))) :
    { p : CPDerivation (paramPHP n k) × (Fin (k - 1) → Nat) //
      p.1.steps.length ≤ 4 * hs.length * (k * n) ^ 2 ∧
      ∀ h ∈ hs, p.2 h < p.1.steps.length ∧
        p.1.out.getD (p.2 h) (CPLineq.zero (phpVars n k)) =
          atMostOneLineq (holeVarsList n k h) } := by
  induction hs with
  | nil => exact ⟨(⟨[], rfl⟩, fun _ => 0), by simp, fun _ hc => absurd hc (by simp)⟩
  | cons h rest ih =>
    rcases ih with ⟨⟨d1, f1⟩, hlen1, hf1⟩
    dsimp only at hlen1 hf1
    have hne : holeVarsList n k h ≠ [] := by
      intro hz
      have := congrArg List.length hz
      simp only [holeVarsList_length, List.length_nil] at this
      have : 0 < k * n := Nat.mul_pos (by omega) hn
      omega
    have hmem : ∀ u ∈ holeVarsList n k h, ∀ v ∈ holeVarsList n k h, u ≠ v →
        negPairClause u v ∈ paramPHP n k := by
      intro u hu v hv huv
      rw [mem_holeVarsList] at hu hv
      rcases hu with ⟨a₁, p₁, rfl⟩
      rcases hv with ⟨a₂, p₂, rfl⟩
      exact negPair_mem_paramPHP_of_same_hole huv
    rcases cpDeriveAtMostOne d1 (holeVarsList n k h) (holeVarsList_nodup n k h) hne hmem with
      ⟨d2, hd2Len, hd2Lt, hd2Last, hd2Old⟩
    let idxH := d2.steps.length - 1
    let f2 : Fin (k - 1) → Nat := fun h' => if h' = h then idxH else f1 h'
    refine ⟨(d2, f2), ?_, ?_⟩
    · simp only [List.length_cons, holeVarsList_length] at hd2Len ⊢
      have : 4 * (rest.length + 1) * (k * n) ^ 2 = 4 * rest.length * (k * n) ^ 2 + 4 * (k * n) ^ 2 := by
        ring
      omega
    · intro h' hh'
      by_cases heq : h' = h
      · subst heq
        simp only [f2, ↓reduceIte]
        exact ⟨Nat.sub_lt (by omega) (by omega), hd2Last⟩
      · have hhRest : h' ∈ rest := by
          rcases List.mem_cons.mp hh' with heqh | hr
          · exact absurd heqh heq
          · exact hr
        rcases hf1 h' hhRest with ⟨hlt, hline⟩
        simp only [f2, heq, ↓reduceIte]
        refine ⟨Nat.lt_trans hlt hd2Lt, ?_⟩
        rw [hd2Old _ hlt, hline]

/-- Helper pushing all slot totality clauses `phpTotalityClause n k a` for `a ∈ as`. -/
def paramPHP_pushTotalities {n k : Nat} (d0 : CPDerivation (paramPHP n k))
    (as : List (Fin k)) :
    { p : CPDerivation (paramPHP n k) × (Fin k → Nat) //
      p.1.steps.length ≤ d0.steps.length + as.length ∧
      d0.steps.length ≤ p.1.steps.length ∧
      (∀ i < d0.steps.length,
        p.1.out.getD i (CPLineq.zero (phpVars n k)) = d0.out.getD i (CPLineq.zero (phpVars n k))) ∧
      (∀ a ∈ as, p.2 a < p.1.steps.length ∧
        p.1.out.getD (p.2 a) (CPLineq.zero (phpVars n k)) =
          clauseToCPLineq (phpTotalityClause n k a)) } := by
  induction as generalizing d0 with
  | nil => exact ⟨(d0, fun _ => 0), by simp, le_rfl, fun _ _ => rfl, fun _ hc => absurd hc (by simp)⟩
  | cons a rest ih =>
    have hvC : CPStep.isValid (paramPHP n k) d0.out (.axiomClause (phpTotalityClause n k a)) = true := by
      simp [CPStep.isValid, phpTotalityClause_mem_paramPHP]
    let d1 := d0.push (.axiomClause (phpTotalityClause n k a)) hvC
    have hd1Len : d1.steps.length = d0.steps.length + 1 := d0.push_length _ _
    rcases ih d1 with ⟨⟨d2, f2⟩, hd2Len, hd2Ge, hd2Old, hf2⟩
    dsimp only at hd2Len hd2Ge hd2Old hf2
    let idxA := d0.steps.length
    let f3 : Fin k → Nat := fun a' => if a' = a then idxA else f2 a'
    refine ⟨(d2, f3), ?_, ?_, ?_, ?_⟩
    · dsimp only; simp only [List.length_cons] at *; omega
    · dsimp only; omega
    · intro i hi
      have hi1 : i < d1.steps.length := by omega
      rw [hd2Old i hi1]
      exact d0.push_getD_old _ hvC hi
    · intro a' ha'
      by_cases heq : a' = a
      · subst heq
        simp only [f3, ↓reduceIte]
        have hlt1 : idxA < d1.steps.length := by omega
        refine ⟨Nat.lt_of_lt_of_le hlt1 hd2Ge, ?_⟩
        rw [hd2Old idxA hlt1]
        dsimp only [d1, idxA]
        rw [d0.push_getD_new (.axiomClause (phpTotalityClause n k a')) hvC]
        rfl
      · have haRest : a' ∈ rest := by
          rcases List.mem_cons.mp ha' with ha'' | hr
          · exact absurd ha'' heq
          · exact hr
        simpa [f3, heq] using hf2 a' haRest

/-- Linear translation of `phpTotalityClause n k a`. -/
theorem clauseToCPLineq_phpTotality {n k : Nat} (a : Fin k) :
    clauseToCPLineq (phpTotalityClause n k a) =
      ⟨fun w => if (w.val / (k - 1)) / n = a.val then 1 else 0, 1⟩ := by
  apply cpLineq_eq_of
  · intro w
    rcases phpVar_surjective w with ⟨a', p', h', hph, ha', _⟩
    simp only [clauseToCPLineq, phpTotalityClause, intSum_map]
    by_cases hdiv : (w.val / (k - 1)) / n = a.val
    · have haEq : a' = a := Fin.ext (by omega)
      subst haEq
      simp only [hdiv, ↓reduceIte]
      apply intSum_nodup_indicator_one (slotPairs n k) (slotPairs_nodup n k)
        (fun ph => phpVar n k a' ph.1 ph.2 == w) (p', h') (mem_slotPairs _)
      intro ph _
      rw [beq_iff_eq, ← hph]
      constructor
      · intro heq
        have ⟨hp, hh⟩ := (phpVar_injective heq).2
        exact Prod.ext hp hh
      · intro heq; subst heq; rfl
    · simp only [hdiv, ↓reduceIte]
      apply intSum_indicator_zero (slotPairs n k) (fun ph => phpVar n k a ph.1 ph.2 == w)
      intro ph _
      rw [beq_false_of_ne]
      intro heq
      rw [← hph] at heq
      have := congrArg Fin.val (phpVar_injective heq).1
      omega
  · simp only [clauseToCPLineq, phpTotalityClause, intSum_map]
    have hz := intSum_indicator_zero (slotPairs n k) (fun _ => false) (fun _ _ => rfl)
    have h0 : (intSum (slotPairs n k) fun _ : Fin n × Fin (k - 1) => (0 : Int)) = 0 := by
      simpa using hz
    simp [h0]

/-- Short `O(k ^ 3 * n ^ 2)` Cutting Planes refutation of `paramPHP n k` (`1 ≤ k`). -/
def paramPHP_cpProof (n k : Nat) (hk : 1 ≤ k) :
    { π : CPProof (paramPHP n k) // π.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4 } := by
  by_cases hkn : 2 ≤ k ∧ 1 ≤ n
  · rcases hkn with ⟨hk2, hn1⟩
    rcases paramPHP_deriveHoles hn1 hk2 (List.finRange (k - 1)) with ⟨⟨d1, fHole⟩, hlen1, hfHole⟩
    dsimp only at hlen1 hfHole
    rcases paramPHP_pushTotalities d1 (List.finRange k) with ⟨⟨d2, fTot⟩, hlen2, hge2, hold2, hfTot⟩
    dsimp only at hlen2 hge2 hold2 hfTot
    let idxsH := (List.finRange (k - 1)).map fHole
    let idxsT := (List.finRange k).map fTot
    let allIdxs := idxsH ++ idxsT
    have hne : allIdxs ≠ [] := by
      intro hz
      have := congrArg List.length hz
      simp only [allIdxs, idxsT, idxsH, List.length_append, List.length_map,
        List.length_finRange, List.length_nil] at this
      omega
    have hbound : ∀ i ∈ allIdxs, i < d2.steps.length := by
      intro i hi
      simp only [allIdxs, idxsH, idxsT, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hi
      rcases hi with ⟨h, rfl⟩ | ⟨a, rfl⟩
      · exact Nat.lt_of_lt_of_le (hfHole h (List.mem_finRange h)).1 hge2
      · exact (hfTot a (List.mem_finRange a)).1
    rcases cpDeriveSumIndices d2 allIdxs hne hbound with
      ⟨d3, hlen3, _, hpos3, hcoeff3, hrhs3, _⟩
    have hcontra : (d3.out.getD (d3.steps.length - 1)
        (CPLineq.zero (phpVars n k))).isContradiction = true := by
      have hlineZero : ∀ w : Fin (phpVars n k),
          (d3.out.getD (d3.steps.length - 1) (CPLineq.zero (phpVars n k))).coeffs w = 0 := by
        intro w
        rw [hcoeff3 w]
        dsimp only [allIdxs, idxsH, idxsT]
        rw [intSum_append, intSum_map, intSum_map]
        rcases phpVar_surjective w with ⟨a₀, p₀, h₀, hw, ha₀, hh₀⟩
        have hsumH : intSum (List.finRange (k - 1)) (fun h =>
            (d2.out.getD (fHole h) (CPLineq.zero (phpVars n k))).coeffs w) = -1 := by
          have hcongr : intSum (List.finRange (k - 1)) (fun h =>
              (d2.out.getD (fHole h) (CPLineq.zero (phpVars n k))).coeffs w) =
              -intSum (List.finRange (k - 1)) (fun h => if (h == h₀) = true then (1 : Int) else 0) := by
            have hpt : ∀ h ∈ List.finRange (k - 1),
                (d2.out.getD (fHole h) (CPLineq.zero (phpVars n k))).coeffs w =
                  -(if (h == h₀) = true then (1 : Int) else 0) := by
              intro h _
              rcases hfHole h (List.mem_finRange h) with ⟨hlt1, hline1⟩
              rw [hold2 _ hlt1, hline1]
              simp only [atMostOneLineq, mem_holeVarsList]
              by_cases heq : h = h₀
              · subst heq
                have hex : ∃ a : Fin k, ∃ p : Fin n, phpVar n k a p h = w := ⟨a₀, p₀, hw⟩
                simp [hex]
              · have hex : ¬ ∃ a : Fin k, ∃ p : Fin n, phpVar n k a p h = w := by
                  rintro ⟨a', p', heq'⟩
                  rw [← hw] at heq'
                  exact heq (phpVar_injective heq').2.2
                have hbeq : (h == h₀) = false := beq_false_of_ne heq
                simp [hex, hbeq]
            rw [intSum_congr hpt]
            induction (List.finRange (k - 1)) with
            | nil => simp [intSum_nil]
            | cons x xs ihx =>
              rw [intSum_cons, ihx, intSum_cons]
              ring
          rw [hcongr]
          have hone := intSum_nodup_indicator_one (List.finRange (k - 1)) (List.nodup_finRange _)
            (fun h => h == h₀) h₀ (List.mem_finRange h₀) (fun h _ => beq_iff_eq)
          rw [hone]
        have hsumT : intSum (List.finRange k) (fun a =>
            (d2.out.getD (fTot a) (CPLineq.zero (phpVars n k))).coeffs w) = 1 := by
          have hpt : ∀ a ∈ List.finRange k,
              (d2.out.getD (fTot a) (CPLineq.zero (phpVars n k))).coeffs w =
                if (a == a₀) = true then (1 : Int) else 0 := by
            intro a _
            rw [(hfTot a (List.mem_finRange a)).2, clauseToCPLineq_phpTotality]
            dsimp only
            by_cases heq : a = a₀
            · subst heq
              have hdiv : (w.val / (k - 1)) / n = a.val := ha₀.symm
              simp [hdiv]
            · have hdiv : (w.val / (k - 1)) / n ≠ a.val := by
                intro hd
                exact heq (Fin.ext (by omega))
              have hbeq : (a == a₀) = false := beq_false_of_ne heq
              simp [hdiv, hbeq]
          rw [intSum_congr hpt]
          exact intSum_nodup_indicator_one (List.finRange k) (List.nodup_finRange _)
            (fun a => a == a₀) a₀ (List.mem_finRange a₀) (fun a _ => beq_iff_eq)
        rw [hsumH, hsumT]
        ring
      have hrhsOne : (d3.out.getD (d3.steps.length - 1) (CPLineq.zero (phpVars n k))).rhs = 1 := by
        rw [hrhs3]
        dsimp only [allIdxs, idxsH, idxsT]
        rw [intSum_append, intSum_map, intSum_map]
        have hsumH : intSum (List.finRange (k - 1)) (fun h =>
            (d2.out.getD (fHole h) (CPLineq.zero (phpVars n k))).rhs) = -((k - 1 : Nat) : Int) := by
          have hpt : ∀ h ∈ List.finRange (k - 1),
              (d2.out.getD (fHole h) (CPLineq.zero (phpVars n k))).rhs = (-1 : Int) := by
            intro h _
            rcases hfHole h (List.mem_finRange h) with ⟨hlt1, hline1⟩
            rw [hold2 _ hlt1, hline1]
            rfl
          rw [intSum_congr hpt, intSum_const, List.length_finRange]
          ring
        have hsumT : intSum (List.finRange k) (fun a =>
            (d2.out.getD (fTot a) (CPLineq.zero (phpVars n k))).rhs) = (k : Int) := by
          have hpt : ∀ a ∈ List.finRange k,
              (d2.out.getD (fTot a) (CPLineq.zero (phpVars n k))).rhs = (1 : Int) := by
            intro a _
            rw [(hfTot a (List.mem_finRange a)).2, clauseToCPLineq_phpTotality]
          rw [intSum_congr hpt, intSum_const, List.length_finRange]
          ring
        rw [hsumH, hsumT]
        have hk1 : (1 : Nat) ≤ k := by omega
        omega
      simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      exact ⟨fun w _ => hlineZero w, by omega⟩
    let π := d3.toCPProof (by
        intro h
        have h1 : d3.steps.length = 0 := by simp [h]
        omega) hcontra
    refine ⟨π, ?_⟩
    change d3.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4
    have hallLen : allIdxs.length = (k - 1) + k := by
      simp [allIdxs, idxsH, idxsT]
    have hmul : 4 * (k - 1) * (k * n) ^ 2 ≤ 4 * k ^ 3 * n ^ 2 := by
      have : k - 1 ≤ k := Nat.sub_le k 1
      have hk1n : 4 * (k - 1) * (k * n) ^ 2 ≤ 4 * k * (k * n) ^ 2 := by nlinarith
      nlinarith
    simp only [List.length_finRange] at hlen1 hlen2
    omega
  · have hcase : k = 1 ∨ n = 0 := by omega
    have hemp : slotPairs n k = [] := by
      rcases hcase with rfl | rfl <;> simp [slotPairs]
    let d0 : CPDerivation (paramPHP n k) := ⟨[], rfl⟩
    have hv : CPStep.isValid (paramPHP n k) d0.out (.axiomClause []) = true := by
      have htot : phpTotalityClause n k ⟨0, hk⟩ = [] := by
        simp [phpTotalityClause, hemp]
      have hmem : ([] : Clause (phpVars n k)) ∈ paramPHP n k := by
        rw [← htot]
        exact phpTotalityClause_mem_paramPHP ⟨0, hk⟩
      simp [CPStep.isValid, hmem]
    let d1 := d0.push (.axiomClause []) hv
    have hcontra : (d1.out.getD (d1.steps.length - 1)
        (CPLineq.zero (phpVars n k))).isContradiction = true := by
      have hd1Len : d1.steps.length = 1 := d0.push_length _ hv
      rw [hd1Len]
      change ((d0.push (.axiomClause []) hv).out.getD d0.steps.length
          (CPLineq.zero (phpVars n k))).isContradiction = true
      rw [CPDerivation.push_getD_new d0 (.axiomClause []) hv]
      have hline : CPStep.ineq d0.out (.axiomClause []) = clauseToCPLineq [] := rfl
      rw [hline]
      simp [CPLineq.isContradiction, clauseToCPLineq, intSum_nil]
    let π := d1.toCPProof (by
        intro h
        have hlen : d1.steps.length = 1 := d0.push_length _ hv
        rw [h] at hlen; simp at hlen) hcontra
    refine ⟨π, ?_⟩
    have hlen : d1.steps.length = 1 := d0.push_length _ hv
    change d1.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4
    omega

/-- Weight-bounded Cutting Planes refutation of `paramPHP n k` of size `O(k ^ 3 * n ^ 2)`. -/
def paramPHP_weightCPProof (n k : Nat) (hk : 1 ≤ k) :
    { π : WeightCPProof (paramPHP n k) k // π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4 } :=
  let ⟨π, hlen⟩ := paramPHP_cpProof n k hk
  ⟨WeightCPProof.ofCPProof π, by simpa [WeightCPProof.size, WeightCPProof.ofCPProof] using hlen⟩

/-- Parameterized family `paramPHPFam` (`k + 2` slots, `n` pigeons, `k + 1` holes). -/
def paramPHPFam : ParamCNFFamily where
  vars := fun n k => phpVars n (k + 2)
  cnf := fun n k => paramPHP n (k + 2)
  param := fun _ k => k + 2

/-- `paramPHPFam` admits polynomial-size FPT Cutting Planes refutations. -/
theorem paramPHPFam_inFPTCP : InFPTCP paramPHPFam := by
  refine ⟨fun k => 4 * k ^ 3 + 4 * k + 4, 2, fun n k => ?_⟩
  rcases paramPHP_weightCPProof n (k + 2) (by omega) with ⟨π, hsz⟩
  refine ⟨π, ?_⟩
  have h1 : 4 * (k + 2) ^ 3 * n ^ 2 + (4 * (k + 2) + 4) ≤
      (4 * (k + 2) ^ 3 + 4 * (k + 2) + 4) * (n + paramPHPFam.vars n k + 2) ^ 2 := by
    have hbase : n ≤ n + paramPHPFam.vars n k + 2 := by omega
    have hpow : n ^ 2 ≤ (n + paramPHPFam.vars n k + 2) ^ 2 := Nat.pow_le_pow_left hbase 2
    have hpos : 1 ≤ (n + paramPHPFam.vars n k + 2) ^ 2 := Nat.pow_pos (by omega)
    calc
      4 * (k + 2) ^ 3 * n ^ 2 + (4 * (k + 2) + 4)
        ≤ 4 * (k + 2) ^ 3 * (n + paramPHPFam.vars n k + 2) ^ 2 +
            (4 * (k + 2) + 4) * (n + paramPHPFam.vars n k + 2) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (Nat.le_mul_of_pos_right _ hpos)
      _ = (4 * (k + 2) ^ 3 + 4 * (k + 2) + 4) * (n + paramPHPFam.vars n k + 2) ^ 2 := by ring
  exact le_trans hsz (by simpa [paramPHPFam, Nat.add_assoc] using h1)

/-- `paramPHPFam` requires `n ^ (Omega(k))` leaves in `FPTTreeRes`, hence lies
outside `InFPTTreeRes`. -/
theorem paramPHPFam_not_inFPTTreeRes : ¬ InFPTTreeRes paramPHPFam := by
  rintro ⟨f, c, hbound⟩
  let k := 2 * c
  let p := k + 2
  let C := p + p ^ 3 + 2
  let N := f p * C ^ c + 1
  rcases hbound (p * N) k with ⟨π, hsz⟩
  have hkDiv : p / 2 = c + 1 := by
    have : p = 2 * (c + 1) := by ring
    omega
  have hlb : N ^ (c + 1) ≤ π.size := by
    have hdiv : (p * N) / p = N := Nat.mul_div_right N (by omega)
    have htree : N ^ (c + 1) ≤ π.tree.size := by
      have := paramPHP_weightedTreeRes_lower_bound (p * N) p (by omega) π
      simpa [paramPHPFam, p, hdiv, hkDiv] using this
    exact htree
  have hvars : paramPHPFam.vars (p * N) k ≤ p ^ 3 * N := by
    simp only [paramPHPFam, phpVars]
    have hp1 : p - 1 ≤ p := Nat.sub_le p 1
    have h1 : (k + 2) * (p * N) ≤ p * (p * N) := by simp [p]
    have h2 : (k + 2) * (p * N) * (k + 2 - 1) ≤ p * (p * N) * p :=
      Nat.mul_le_mul h1 hp1
    calc
      (k + 2) * (p * N) * (k + 2 - 1) ≤ p * (p * N) * p := h2
      _ = p ^ 3 * N := by ring
  have hubBase : p * N + paramPHPFam.vars (p * N) k + 2 ≤ C * N := by
    have hN1 : 1 ≤ N := by omega
    have h1 : p * N + paramPHPFam.vars (p * N) k + 2 ≤ p * N + p ^ 3 * N + 2 * N := by
      nlinarith
    have h2 : p * N + p ^ 3 * N + 2 * N = C * N := by simp [C]; ring
    omega
  have hub : π.size ≤ (f p * C ^ c) * N ^ c := by
    calc
      π.size ≤ f p * (p * N + paramPHPFam.vars (p * N) k + 2) ^ c := by
        simpa [paramPHPFam, p] using hsz
      _ ≤ f p * (C * N) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hubBase c)
      _ = (f p * C ^ c) * N ^ c := by rw [Nat.mul_pow]; ring
  have hchain : N * N ^ c ≤ (f p * C ^ c) * N ^ c := by
    calc
      N * N ^ c = N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ π.size := hlb
      _ ≤ (f p * C ^ c) * N ^ c := hub
  have hpos : 0 < N ^ c := Nat.pow_pos (by omega)
  have hcontr : N ≤ f p * C ^ c := Nat.le_of_mul_le_mul_right hchain hpos
  omega

/-- Second witness of `FPTTreeRes ⊊_fpt FPTCP` via the parameterized pigeonhole
principle `paramPHPFam`. -/
theorem fptCP_strictlyDominates_fptTreeRes_via_paramPHP :
    StrictlyFPTDominates fptCPSystem fptTreeResSystem := by
  refine ⟨fpt_simulation_chain.2.2.1, ?_⟩
  apply not_fptPSimulates_of_separation paramPHPFam
  · exact paramPHPFam_inFPTCP
  · refine ⟨fun p => 3 * (p + 1) ^ 3 * (p + 3), 3, fun n k => ?_⟩
    have hsz := paramPHP_cnfSize_le n (k + 2)
    have hbase : n + 1 ≤ n + paramPHPFam.vars n k + 2 := by omega
    have hbase2 : n * (k + 2) + 3 ≤ ((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) := by
      have : n * (k + 2) + 3 ≤ ((k + 2) + 3) * (n + 2) := by nlinarith
      nlinarith
    have hpow : (n + 1) ^ 2 * (n * (k + 2) + 3) ≤
        ((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) ^ 3 := by
      have hp1 : (n + 1) ^ 2 ≤ (n + paramPHPFam.vars n k + 2) ^ 2 := Nat.pow_le_pow_left hbase 2
      calc
        (n + 1) ^ 2 * (n * (k + 2) + 3)
          ≤ (n + paramPHPFam.vars n k + 2) ^ 2 *
              (((k + 2) + 3) * (n + paramPHPFam.vars n k + 2)) :=
            Nat.mul_le_mul hp1 hbase2
        _ = ((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) ^ 3 := by
            rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ]; ring
    have hleft : 3 * ((k + 2) + 1) ^ 3 * (n + 1) ^ 2 * (n * (k + 2) + 3) ≤
        3 * ((k + 2) + 1) ^ 3 * ((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) ^ 3 := by
      calc
        3 * ((k + 2) + 1) ^ 3 * (n + 1) ^ 2 * (n * (k + 2) + 3)
          = 3 * ((k + 2) + 1) ^ 3 * ((n + 1) ^ 2 * (n * (k + 2) + 3)) := by ring
        _ ≤ 3 * ((k + 2) + 1) ^ 3 * (((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) ^ 3) :=
            Nat.mul_le_mul_left _ hpow
        _ = 3 * ((k + 2) + 1) ^ 3 * ((k + 2) + 3) * (n + paramPHPFam.vars n k + 2) ^ 3 := by
            ring
    exact le_trans hsz hleft
  · intro f c
    by_contra h
    push Not at h
    exact paramPHPFam_not_inFPTTreeRes ⟨f, c, fun n k => h n k⟩

end PNP.DantchevMartinRhodesWeightedGameLB

