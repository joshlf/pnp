/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.ExistentialPebbleConsistencyCore

/-!
# Pudlák–Impagliazzo Asymmetric Prover–Delayer Information Game & Super-Exponential `PHP` Lower Bound

Formalizes the asymmetric Prover–Delayer game of Pavel Pudlák and Russell Impagliazzo
(*Inform. Process. Lett.* 74(3–4):115–118, 2000, *"A lower bound for DLL algorithms for SAT"*),
entirely within constructive Lean 4 (`[propext, Quot.sound]`, `0` custom axioms, `0` uses of
`Classical.choice`).

Prior-art acknowledgement: builds on `PNP.PigeonholeTreeResolution`, `PNP.DAGResolutionWidthSize`,
and `PNP.ExistentialPebbleConsistencyCore`; complements `cslib-frontier`
(`CslibFrontier/Logics/Propositional/Resolution/ProverDelayer.lean` for symmetric Prover–Delayer
games) and `open-goat/pequalnp-proofs` (`PEqualNP/Search/Helpers/Tree/{Delayer,Game}.lean` for
symmetric tree games), which do not formalize asymmetric fractional/mass Prover–Delayer scoring or
the super-exponential `((n + 1) / 2)!` `TreeRes` lower bound on `PHP(n + 1, n)`.

## Main Components

1. **Pure `Nat` Asymmetric Mass Prover–Delayer Engine (`NatMassDelayer`):**
   - Models Delayer states carrying integer mass `mass s : Nat` relative to a positive leaf-threshold
     scale `scale > 0`. Whenever `scale < mass s`, `assignOf s` is `LocallyConsistent` (falsifies no
     clause of `cnf`) and on every unassigned query `v`, Delayer either commits to one branch
     preserving mass or splits `mass s ≤ mass s₀ + mass s₁`.
   - Proves `natMassDelayer_dpll_lower_bound` (`D.mass s ≤ t.leaves * D.scale`),
     `natMassDelayer_dpll_target_lb`, and `natMassDelayer_treeRes_lower_bound` (`W ≤ t.tree.leaves`
     and `W ≤ t.tree.size` whenever `W * D.scale ≤ D.mass s₀`).

2. **Exact Rational-Fraction Interface (`PosFrac`, `FracAsymDelayer`):**
   - Represents normalized sub-probability densities `μ(s) = num s / den s` with rational split
     shares `p₀ + p₁ ≥ 1` (covering `p₀ + p₁ = 1` / `c₀ + c₁ = 1`), proving
     `fracAsymDelayer_dpll_lower_bound` and `fracAsymDelayer_treeRes_lower_bound`.

3. **Symmetric Ceiling vs. Asymmetric Super-Exponential `PHP(n + 1, n)` Bound:**
   - Embeds every symmetric `DelayerStrategy` into `NatMassDelayer` (`delayerToNatMass`) and proves
     `symDelayer_comb_log_ceiling`: on the unbalanced `n + 1`-leaf comb formula `combCNF n`, any
     symmetric `DelayerStrategy` has `2 ^ (D.pot s₀) ≤ n + 1` (at most logarithmic potential).
   - Constructs `phpAsymDelayer n : NatMassDelayer (phpCNF n) (((n + 1) / 2) ^ (n + 1))`, proving
     `asymDelayer_php_factorial_lb` (`Nat.factorial ((n + 1) / 2) ≤ t.tree.leaves` and `≤ t.tree.size`)
     and `asymDelayer_php_superexp_and_exp_lb` (`(n / 4) ^ (n / 4) ≤ t.tree.size` and `2 ^ n ≤ t.tree.size`
     for `n ≥ 17`), achieving `2^{Ω(n log n)}` where fixed-step symmetric strategies stall at `2^n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AsymmetricProverDelayerCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore

/-! ## Section 1: Pure `Nat` Asymmetric Mass Prover–Delayer Engine -/

/-- Pure `Nat` Pudlák–Impagliazzo asymmetric mass Prover–Delayer strategy for `cnf` with
positive threshold unit `scale`. Whenever `scale < mass s`, no clause of `cnf` is falsified, and
on every unassigned variable `v` Delayer either fixes one branch without losing mass or splits
`mass s ≤ mass s₀ + mass s₁`. -/
structure NatMassDelayer {n : Nat} (cnf : CNF n) (scale : Nat) where
  State : Type
  assignOf : State → PartialAssign n
  mass : State → Nat
  Inv : State → Prop
  scale_pos : 0 < scale
  no_falsified : ∀ s, Inv s → scale < mass s → CNF.hasFalsifiedClause (assignOf s) cnf = false
  move : ∀ s, Inv s → scale < mass s → ∀ v : Fin n, (assignOf s) v = none →
    (∃ s₀, Inv s₀ ∧ assignOf s₀ = assignSet (assignOf s) v false ∧ mass s ≤ mass s₀) ∨
    (∃ s₁, Inv s₁ ∧ assignOf s₁ = assignSet (assignOf s) v true ∧ mass s ≤ mass s₁) ∨
    (∃ s₀ s₁, Inv s₀ ∧ Inv s₁ ∧
      assignOf s₀ = assignSet (assignOf s) v false ∧
      assignOf s₁ = assignSet (assignOf s) v true ∧
      mass s ≤ mass s₀ + mass s₁)

/-- Local-consistency view of `NatMassDelayer.no_falsified`. -/
theorem NatMassDelayer.locallyConsistent {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) {s : D.State} (hs : D.Inv s) (hm : scale < D.mass s) :
    LocallyConsistent cnf (D.assignOf s) :=
  D.no_falsified s hs hm

/-- **Core Asymmetric Mass DPLL Lower Bound:**
For every valid `DPLLTree` refuting `cnf` under `D.assignOf s`, `D.mass s ≤ t.leaves * scale`. -/
theorem natMassDelayer_dpll_lower_bound {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) (t : DPLLTree n) (s : D.State)
    (hs : D.Inv s) (ht : t.isValid cnf (D.assignOf s) = true) :
    D.mass s ≤ t.leaves * scale := by
  induction t generalizing s with
  | falsified c =>
      by_cases hgt : scale < D.mass s
      · exfalso
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at ht
        have hfalse : CNF.hasFalsifiedClause (D.assignOf s) cnf = true :=
          List.any_eq_true.mpr ⟨c, ht.1, ht.2⟩
        have hno := D.no_falsified s hs hgt
        rw [hfalse] at hno; cases hno
      · have hle : D.mass s ≤ scale := Nat.le_of_not_lt hgt
        simpa only [DPLLTree.leaves, Nat.one_mul] using hle
  | branch v l r ihL ihR =>
      by_cases hgt : scale < D.mass s
      · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
        obtain ⟨⟨hnone, hlv⟩, hrv⟩ := ht
        rcases D.move s hs hgt v hnone with
          ⟨s₀, hs₀, ha₀, hm₀⟩ | ⟨s₁, hs₁, ha₁, hm₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hsum⟩
        · have ih := ihL s₀ hs₀ (ha₀ ▸ hlv)
          have hle := Nat.le_trans hm₀ ih
          simp only [DPLLTree.leaves, Nat.add_mul]
          omega
        · have ih := ihR s₁ hs₁ (ha₁ ▸ hrv)
          have hle := Nat.le_trans hm₁ ih
          simp only [DPLLTree.leaves, Nat.add_mul]
          omega
        · have ih₀ := ihL s₀ hs₀ (ha₀ ▸ hlv)
          have ih₁ := ihR s₁ hs₁ (ha₁ ▸ hrv)
          simp only [DPLLTree.leaves, Nat.add_mul]
          omega
      · have hle : D.mass s ≤ scale := Nat.le_of_not_lt hgt
        have hpos : 1 ≤ (DPLLTree.branch v l r).leaves := DPLLTree.one_le_leaves _
        have hmul : scale ≤ (DPLLTree.branch v l r).leaves * scale := by
          calc scale = 1 * scale := (Nat.one_mul scale).symm
            _ ≤ (DPLLTree.branch v l r).leaves * scale := Nat.mul_le_mul_right scale hpos
        exact Nat.le_trans hle hmul

/-- Cancellation corollary of `natMassDelayer_dpll_lower_bound`:
if `W * scale ≤ D.mass s`, then `W ≤ t.leaves`. -/
theorem natMassDelayer_dpll_target_lb {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) (t : DPLLTree n) (s : D.State) (W : Nat)
    (hs : D.Inv s) (hw : W * scale ≤ D.mass s)
    (ht : t.isValid cnf (D.assignOf s) = true) :
    W ≤ t.leaves := by
  have hle := Nat.le_trans hw (natMassDelayer_dpll_lower_bound D t s hs ht)
  exact Nat.le_of_mul_le_mul_right hle D.scale_pos

/-- **General Asymmetric Mass Tree-Resolution Lower Bound (`[propext, Quot.sound]`):**
If `D : NatMassDelayer cnf scale` starts at a valid state `s` with `D.assignOf s = emptyAssign n`
and `W * scale ≤ D.mass s`, then every `TreeResProof cnf` has `W ≤ t.tree.leaves` and
`W ≤ t.tree.size`. -/
theorem natMassDelayer_treeRes_lower_bound {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) (t : TreeResProof cnf) (s : D.State) (W : Nat)
    (hs : D.Inv s) (hinit : D.assignOf s = emptyAssign n)
    (hw : W * scale ≤ D.mass s) :
    W ≤ t.tree.leaves ∧ W ≤ t.tree.size := by
  have hf : t.tree.rootClause.falsifiedBy (D.assignOf s) = true := by
    rw [hinit, t.root_nil]; rfl
  have hd := treeResToDPLL_valid t.tree (D.assignOf s) t.valid hf
  have hdl := natMassDelayer_dpll_target_lb D (treeResToDPLL t.tree (D.assignOf s)) s W hs hw hd
  have hle := treeResToDPLL_leaves_le t.tree (D.assignOf s)
  have h1 := Nat.le_trans hdl hle
  exact ⟨h1, Nat.le_trans h1 t.tree.leaves_le_size⟩

/-! ## Section 2: Exact Rational-Fraction Interface (`PosFrac` & `FracAsymDelayer`) -/

/-- Exact positive-denominator rational weight `num / den` (`0 < den`). -/
structure PosFrac where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Exact fractional Pudlák–Impagliazzo asymmetric Prover–Delayer strategy with target bound
`target : Nat`. Each state carries rational density `num s / den s` (`0 < den s`); whenever
`1 / target < num s / den s` (i.e. `den s < target * num s`), no clause is falsified, and splits
satisfy `p₀ + p₁ ≥ 1` (in particular `p₀ + p₁ = 1`) with `p_b * μ(s) ≤ μ(s_b)`. -/
structure FracAsymDelayer {n : Nat} (cnf : CNF n) (target : Nat) where
  State : Type
  assignOf : State → PartialAssign n
  num : State → Nat
  den : State → Nat
  den_pos : ∀ s, 0 < den s
  Inv : State → Prop
  no_falsified : ∀ s, Inv s → den s < target * num s →
    CNF.hasFalsifiedClause (assignOf s) cnf = false
  move : ∀ s, Inv s → den s < target * num s → ∀ v : Fin n, (assignOf s) v = none →
    (∃ s₀, Inv s₀ ∧ assignOf s₀ = assignSet (assignOf s) v false ∧
      num s * den s₀ ≤ num s₀ * den s) ∨
    (∃ s₁, Inv s₁ ∧ assignOf s₁ = assignSet (assignOf s) v true ∧
      num s * den s₁ ≤ num s₁ * den s) ∨
    (∃ s₀ s₁, ∃ p₀ p₁ : PosFrac, Inv s₀ ∧ Inv s₁ ∧
      assignOf s₀ = assignSet (assignOf s) v false ∧
      assignOf s₁ = assignSet (assignOf s) v true ∧
      p₀.den * p₁.den ≤ p₀.num * p₁.den + p₁.num * p₀.den ∧
      p₀.num * num s * den s₀ ≤ p₀.den * num s₀ * den s ∧
      p₁.num * num s * den s₁ ≤ p₁.den * num s₁ * den s)

private theorem frac_split_combine {W n_s d_s n₀ d₀ n₁ d₁ a₀ b₀ a₁ b₁ L₀ L₁ : Nat}
    (hd_s : 0 < d_s) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hsum : b₀ * b₁ ≤ a₀ * b₁ + a₁ * b₀)
    (hm₀ : a₀ * n_s * d₀ ≤ b₀ * n₀ * d_s)
    (hm₁ : a₁ * n_s * d₁ ≤ b₁ * n₁ * d_s)
    (ih₀ : W * n₀ ≤ L₀ * d₀)
    (ih₁ : W * n₁ ≤ L₁ * d₁) :
    W * n_s ≤ (L₀ + L₁) * d_s := by
  have h0 : a₀ * b₁ * (W * n_s) * d₀ * d₁ ≤ L₀ * b₀ * b₁ * d_s * d₀ * d₁ := by
    calc a₀ * b₁ * (W * n_s) * d₀ * d₁
        = W * (a₀ * n_s * d₀) * b₁ * d₁ := by ac_rfl
      _ ≤ W * (b₀ * n₀ * d_s) * b₁ * d₁ := by
          exact Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_right b₁ (Nat.mul_le_mul_left W hm₀))
      _ = b₀ * b₁ * d_s * (W * n₀) * d₁ := by ac_rfl
      _ ≤ b₀ * b₁ * d_s * (L₀ * d₀) * d₁ := by
          exact Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_left (b₀ * b₁ * d_s) ih₀)
      _ = L₀ * b₀ * b₁ * d_s * d₀ * d₁ := by ac_rfl
  have h1 : a₁ * b₀ * (W * n_s) * d₀ * d₁ ≤ L₁ * b₀ * b₁ * d_s * d₀ * d₁ := by
    calc a₁ * b₀ * (W * n_s) * d₀ * d₁
        = W * (a₁ * n_s * d₁) * b₀ * d₀ := by ac_rfl
      _ ≤ W * (b₁ * n₁ * d_s) * b₀ * d₀ := by
          exact Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_right b₀ (Nat.mul_le_mul_left W hm₁))
      _ = b₀ * b₁ * d_s * (W * n₁) * d₀ := by ac_rfl
      _ ≤ b₀ * b₁ * d_s * (L₁ * d₁) * d₀ := by
          exact Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left (b₀ * b₁ * d_s) ih₁)
      _ = L₁ * b₀ * b₁ * d_s * d₀ * d₁ := by ac_rfl
  have hcomb : (b₀ * b₁) * (W * n_s * (d₀ * d₁)) ≤ (b₀ * b₁) * ((L₀ + L₁) * d_s * (d₀ * d₁)) := by
    have hL : (b₀ * b₁) * (W * n_s * (d₀ * d₁)) ≤ (a₀ * b₁ + a₁ * b₀) * (W * n_s * (d₀ * d₁)) :=
      Nat.mul_le_mul_right _ hsum
    have hR : (a₀ * b₁ + a₁ * b₀) * (W * n_s * (d₀ * d₁))
        ≤ (L₀ + L₁) * b₀ * b₁ * d_s * d₀ * d₁ := by
      calc (a₀ * b₁ + a₁ * b₀) * (W * n_s * (d₀ * d₁))
          = a₀ * b₁ * (W * n_s) * d₀ * d₁ + a₁ * b₀ * (W * n_s) * d₀ * d₁ := by
              rw [Nat.add_mul]; ac_rfl
        _ ≤ L₀ * b₀ * b₁ * d_s * d₀ * d₁ + L₁ * b₀ * b₁ * d_s * d₀ * d₁ := Nat.add_le_add h0 h1
        _ = (L₀ + L₁) * b₀ * b₁ * d_s * d₀ * d₁ := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have hEq : (L₀ + L₁) * b₀ * b₁ * d_s * d₀ * d₁ = (b₀ * b₁) * ((L₀ + L₁) * d_s * (d₀ * d₁)) := by
      ac_rfl
    exact Nat.le_trans hL (hEq ▸ hR)
  have hb_pos : 0 < b₀ * b₁ := Nat.mul_pos hb₀ hb₁
  have hd_pos : 0 < d₀ * d₁ := Nat.mul_pos hd₀ hd₁
  have h1' : W * n_s * (d₀ * d₁) ≤ (L₀ + L₁) * d_s * (d₀ * d₁) :=
    Nat.le_of_mul_le_mul_left hcomb hb_pos
  have _ := hd_s
  exact Nat.le_of_mul_le_mul_right h1' hd_pos

/-- **Rational-Fraction DPLL Lower Bound:**
For every valid `DPLLTree` refuting `cnf` under `D.assignOf s`, `target * D.num s ≤ t.leaves * D.den s`. -/
theorem fracAsymDelayer_dpll_lower_bound {n : Nat} {cnf : CNF n} {target : Nat}
    (D : FracAsymDelayer cnf target) (t : DPLLTree n) (s : D.State)
    (hs : D.Inv s) (ht : t.isValid cnf (D.assignOf s) = true) :
    target * D.num s ≤ t.leaves * D.den s := by
  induction t generalizing s with
  | falsified c =>
      by_cases hgt : D.den s < target * D.num s
      · exfalso
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at ht
        have hfalse : CNF.hasFalsifiedClause (D.assignOf s) cnf = true :=
          List.any_eq_true.mpr ⟨c, ht.1, ht.2⟩
        have hno := D.no_falsified s hs hgt
        rw [hfalse] at hno; cases hno
      · have hle : target * D.num s ≤ D.den s := Nat.le_of_not_lt hgt
        simpa only [DPLLTree.leaves, Nat.one_mul] using hle
  | branch v l r ihL ihR =>
      by_cases hgt : D.den s < target * D.num s
      · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
        obtain ⟨⟨hnone, hlv⟩, hrv⟩ := ht
        rcases D.move s hs hgt v hnone with
          ⟨s₀, hs₀, ha₀, hm₀⟩ | ⟨s₁, hs₁, ha₁, hm₁⟩ |
          ⟨s₀, s₁, p₀, p₁, hs₀, hs₁, ha₀, ha₁, hsum, hm₀, hm₁⟩
        · have ih := ihL s₀ hs₀ (ha₀ ▸ hlv)
          have hmul : target * D.num s * D.den s₀ ≤ (l.leaves + r.leaves) * D.den s * D.den s₀ := by
            calc target * D.num s * D.den s₀
                = target * (D.num s * D.den s₀) := by ac_rfl
              _ ≤ target * (D.num s₀ * D.den s) := Nat.mul_le_mul_left target hm₀
              _ = (target * D.num s₀) * D.den s := by ac_rfl
              _ ≤ (l.leaves * D.den s₀) * D.den s := Nat.mul_le_mul_right (D.den s) ih
              _ ≤ ((l.leaves + r.leaves) * D.den s₀) * D.den s := by
                  exact Nat.mul_le_mul_right (D.den s)
                    (Nat.mul_le_mul_right (D.den s₀) (Nat.le_add_right _ _))
              _ = (l.leaves + r.leaves) * D.den s * D.den s₀ := by ac_rfl
          exact Nat.le_of_mul_le_mul_right hmul (D.den_pos s₀)
        · have ih := ihR s₁ hs₁ (ha₁ ▸ hrv)
          have hmul : target * D.num s * D.den s₁ ≤ (l.leaves + r.leaves) * D.den s * D.den s₁ := by
            calc target * D.num s * D.den s₁
                = target * (D.num s * D.den s₁) := by ac_rfl
              _ ≤ target * (D.num s₁ * D.den s) := Nat.mul_le_mul_left target hm₁
              _ = (target * D.num s₁) * D.den s := by ac_rfl
              _ ≤ (r.leaves * D.den s₁) * D.den s := Nat.mul_le_mul_right (D.den s) ih
              _ ≤ ((l.leaves + r.leaves) * D.den s₁) * D.den s := by
                  exact Nat.mul_le_mul_right (D.den s)
                    (Nat.mul_le_mul_right (D.den s₁) (Nat.le_add_left _ _))
              _ = (l.leaves + r.leaves) * D.den s * D.den s₁ := by ac_rfl
          exact Nat.le_of_mul_le_mul_right hmul (D.den_pos s₁)
        · exact frac_split_combine (D.den_pos s) (D.den_pos s₀) (D.den_pos s₁)
            p₀.den_pos p₁.den_pos hsum hm₀ hm₁ (ihL s₀ hs₀ (ha₀ ▸ hlv)) (ihR s₁ hs₁ (ha₁ ▸ hrv))
      · have hle : target * D.num s ≤ D.den s := Nat.le_of_not_lt hgt
        have hpos : 1 ≤ (DPLLTree.branch v l r).leaves := DPLLTree.one_le_leaves _
        have hmul : D.den s ≤ (DPLLTree.branch v l r).leaves * D.den s := by
          calc D.den s = 1 * D.den s := (Nat.one_mul (D.den s)).symm
            _ ≤ (DPLLTree.branch v l r).leaves * D.den s := Nat.mul_le_mul_right (D.den s) hpos
        exact Nat.le_trans hle hmul

/-- **Rational-Fraction Tree-Resolution Lower Bound:**
If `D : FracAsymDelayer cnf target` starts at `s₀` with `assignOf s₀ = emptyAssign n` and
initial density `≥ 1` (`den s₀ ≤ num s₀`), then `target ≤ t.tree.leaves ≤ t.tree.size`. -/
theorem fracAsymDelayer_treeRes_lower_bound {n : Nat} {cnf : CNF n} {target : Nat}
    (D : FracAsymDelayer cnf target) (t : TreeResProof cnf) (s : D.State)
    (hs : D.Inv s) (hinit : D.assignOf s = emptyAssign n) (hunit : D.den s ≤ D.num s) :
    target ≤ t.tree.leaves ∧ target ≤ t.tree.size := by
  have hf : t.tree.rootClause.falsifiedBy (D.assignOf s) = true := by
    rw [hinit, t.root_nil]; rfl
  have hd := treeResToDPLL_valid t.tree (D.assignOf s) t.valid hf
  have hdl := fracAsymDelayer_dpll_lower_bound D (treeResToDPLL t.tree (D.assignOf s)) s hs hd
  have hle : target * D.den s ≤ (treeResToDPLL t.tree (D.assignOf s)).leaves * D.den s :=
    Nat.le_trans (Nat.mul_le_mul_left target hunit) hdl
  have hleaves := Nat.le_of_mul_le_mul_right hle (D.den_pos s)
  have h1 := Nat.le_trans hleaves (treeResToDPLL_leaves_le t.tree (D.assignOf s))
  exact ⟨h1, Nat.le_trans h1 t.tree.leaves_le_size⟩

/-! ## Section 3: Embedding Symmetric `DelayerStrategy` & Comb Potential Ceiling -/

/-- Every symmetric `DelayerStrategy cnf` embeds losslessly into `NatMassDelayer cnf 1` via
`mass s = 2 ^ (D.pot s)`. -/
def delayerToNatMass {n : Nat} {cnf : CNF n} (D : DelayerStrategy cnf) :
    NatMassDelayer cnf 1 where
  State := D.State
  assignOf := D.assignOf
  mass s := 2 ^ (D.pot s)
  Inv := D.Inv
  scale_pos := Nat.zero_lt_one
  no_falsified s hs hgt := by
    have hpos : 0 < D.pot s := by
      cases hp : D.pot s with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    exact D.no_falsified s hs hpos
  move s hs hgt v hv := by
    have hpos : 0 < D.pot s := by
      cases hp : D.pot s with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    rcases D.move s hs hpos v hv with
      ⟨s₀, hs₀, ha₀, hp₀⟩ | ⟨s₁, hs₁, ha₁, hp₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hp₀, hp₁⟩
    · exact Or.inl ⟨s₀, hs₀, ha₀, Nat.pow_le_pow_right Nat.zero_lt_two hp₀⟩
    · exact Or.inr (Or.inl ⟨s₁, hs₁, ha₁, Nat.pow_le_pow_right Nat.zero_lt_two hp₁⟩)
    · refine Or.inr (Or.inr ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, ?_⟩)
      cases hp : D.pot s with
      | zero => omega
      | succ p =>
          rw [hp] at hp₀ hp₁
          have h0 : 2 ^ p ≤ 2 ^ D.pot s₀ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          have h1 : 2 ^ p ≤ 2 ^ D.pot s₁ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          rw [Nat.pow_succ]
          omega

/-- Recovering `prover_delayer_dpll_lower_bound` from `natMassDelayer_dpll_lower_bound`. -/
theorem delayerToNatMass_lb {n : Nat} {cnf : CNF n} (D : DelayerStrategy cnf)
    (t : TreeResProof cnf) (s : D.State) (hs : D.Inv s) (hinit : D.assignOf s = emptyAssign n) :
    2 ^ (D.pot s) ≤ t.tree.leaves ∧ 2 ^ (D.pot s) ≤ t.tree.size := by
  have hw : (2 ^ (D.pot s)) * 1 ≤ (delayerToNatMass D).mass s := by
    dsimp only [delayerToNatMass]; rw [Nat.mul_one]
  exact natMassDelayer_treeRes_lower_bound (delayerToNatMass D) t s (2 ^ (D.pot s)) hs hinit hw

/-- Unbalanced `(n + 1)`-leaf comb formula over `n` variables: unit negative clauses `¬x_i`
for each `i : Fin n`, together with the all-positive clause `⋁_{i < n} x_i`. -/
def combCNF (n : Nat) : CNF n :=
  ((List.finRange n).map (fun i => [⟨i, false⟩])) ++
    [(List.finRange n).map (fun i => ⟨i, true⟩)]

private def combDPLL (n : Nat) : ∀ rem : Nat, rem ≤ n → DPLLTree n
  | 0, _ => .falsified ((List.finRange n).map (fun i => ⟨i, true⟩))
  | rem + 1, hrem =>
      let kFin : Fin n := ⟨n - (rem + 1), by omega⟩
      .branch kFin (combDPLL n rem (by omega)) (.falsified [⟨kFin, false⟩])

private theorem combDPLL_leaves (n : Nat) :
    ∀ (rem : Nat) (hrem : rem ≤ n), (combDPLL n rem hrem).leaves = rem + 1
  | 0, _ => rfl
  | rem + 1, hrem => by
      dsimp only [combDPLL, DPLLTree.leaves]
      rw [combDPLL_leaves n rem (by omega)]

private theorem combDPLL_valid (n : Nat) :
    ∀ (rem : Nat) (hrem : rem ≤ n) (ρ : PartialAssign n),
      (∀ i : Fin n, i.val < n - rem → ρ i = some false) →
      (∀ i : Fin n, n - rem ≤ i.val → ρ i = none) →
      (combDPLL n rem hrem).isValid (combCNF n) ρ = true
  | 0, _, ρ, hfalse, _ => by
      simp only [combDPLL, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨List.mem_append_right _ List.mem_cons_self, ?_⟩
      refine (Clause.falsifiedBy_iff ρ _).mpr fun l hl => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact hfalse i (by have := i.isLt; omega)
  | rem + 1, hrem, ρ, hfalse, hnone => by
      let kFin : Fin n := ⟨n - (rem + 1), by omega⟩
      have hkNone : ρ kFin = none := hnone kFin (by dsimp only [kFin]; omega)
      have hleft : (combDPLL n rem (by omega)).isValid (combCNF n) (assignSet ρ kFin false) = true := by
        refine combDPLL_valid n rem (by omega) (assignSet ρ kFin false) ?_ ?_
        · intro i hi
          by_cases hik : i = kFin
          · subst hik; rw [assignSet_self]
          · rw [assignSet_ne ρ hik]
            exact hfalse i (by
              have hne : i.val ≠ kFin.val := fun h => hik (Fin.ext h)
              dsimp only [kFin] at hne
              omega)
        · intro i hi
          have hik : i ≠ kFin := fun h => by
            have := congrArg Fin.val h; dsimp only [kFin] at this; omega
          rw [assignSet_ne ρ hik]
          exact hnone i (by omega)
      have hright : (DPLLTree.falsified [⟨kFin, false⟩]).isValid (combCNF n) (assignSet ρ kFin true) = true := by
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨kFin, List.mem_finRange kFin, rfl⟩), ?_⟩
        refine (Clause.falsifiedBy_iff _ _).mpr fun l hl => ?_
        obtain rfl := List.mem_singleton.mp hl
        simp only [assignSet_self, Bool.not_false]
      dsimp only [combDPLL, DPLLTree.isValid]
      rw [hkNone, Option.isNone_none, Bool.true_and, hleft, Bool.true_and]
      exact hright

/-- **Symmetric Prover–Delayer Logarithmic Ceiling on Unbalanced Combs:**
On `combCNF n`, any symmetric `DelayerStrategy` starting from `emptyAssign n` has potential
bounded by `2 ^ (D.pot s) ≤ n + 1` (at most `O(log n)`), because Prover's unbalanced comb DPLL
refutation terminates in `n + 1` leaves. -/
theorem symDelayer_comb_log_ceiling (n : Nat) (D : DelayerStrategy (combCNF n))
    (s : D.State) (hs : D.Inv s) (hinit : D.assignOf s = emptyAssign n) :
    2 ^ (D.pot s) ≤ n + 1 := by
  have hv : (combDPLL n n (Nat.le_refl n)).isValid (combCNF n) (D.assignOf s) = true := by
    rw [hinit]
    exact combDPLL_valid n n (Nat.le_refl n) (emptyAssign n)
      (fun _ h => by simp only [Nat.sub_self] at h; omega)
      (fun _ _ => rfl)
  have hlb := prover_delayer_dpll_lower_bound D (combDPLL n n (Nat.le_refl n)) s hs hv
  rwa [combDPLL_leaves n n (Nat.le_refl n)] at hlb

/-! ## Section 4: Super-Exponential `NatMassDelayer` for `PHP(n + 1, n)` -/

private def natListProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * natListProd xs

private theorem natListProd_map_const {α : Type} (c : Nat) :
    ∀ l : List α, natListProd (l.map fun _ => c) = c ^ l.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.map_cons, natListProd, natListProd_map_const c xs, List.length_cons,
        Nat.pow_succ]
      exact Nat.mul_comm c _

private theorem natListProd_le_pow (m : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ m) → natListProd xs ≤ m ^ xs.length
  | [], _ => Nat.le_refl 1
  | x :: xs, hx => by
      have hx0 : x ≤ m := hx x List.mem_cons_self
      have hxs : natListProd xs ≤ m ^ xs.length :=
        natListProd_le_pow m xs (fun y hy => hx y (List.mem_cons_of_mem x hy))
      simp only [natListProd, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (m ^ xs.length) m]
      exact Nat.mul_le_mul hx0 hxs

private theorem natListProd_eq_zero_of_zero_mem :
    ∀ {xs : List Nat}, 0 ∈ xs → natListProd xs = 0
  | [], h => by cases h
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | hxs
      · simp only [natListProd, Nat.zero_mul]
      · simp only [natListProd, natListProd_eq_zero_of_zero_mem hxs, Nat.mul_zero]

private theorem natListProd_map_update {α : Type} [DecidableEq α] (x : α) (f g : α → Nat) :
    ∀ l : List α, l.Nodup → x ∈ l → (∀ y ∈ l, y ≠ x → g y = f y) →
      ∃ P : Nat, natListProd (l.map f) = f x * P ∧ natListProd (l.map g) = g x * P
  | [], _, hx, _ => by cases hx
  | y :: ys, hnd, hx, hagree => by
      obtain ⟨hynin, hys_nd⟩ := List.nodup_cons.mp hnd
      by_cases hyx : y = x
      · subst hyx
        have hmap : ys.map g = ys.map f := List.map_congr_left fun z hz =>
          hagree z (List.mem_cons_of_mem y hz) (fun heq => hynin (heq ▸ hz))
        refine ⟨natListProd (ys.map f), rfl, ?_⟩
        simp only [List.map_cons, natListProd, hmap]
      · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun h => hyx h.symm)
        obtain ⟨P', hPf, hPg⟩ := natListProd_map_update x f g ys hys_nd hx'
          (fun z hz hzx => hagree z (List.mem_cons_of_mem y hz) hzx)
        have hgy : g y = f y := hagree y List.mem_cons_self hyx
        refine ⟨f y * P', ?_, ?_⟩
        · simp only [List.map_cons, natListProd, hPf]; ac_rfl
        · simp only [List.map_cons, natListProd, hPg, hgy]; ac_rfl

private theorem natListProd_map_erase {α : Type} [DecidableEq α] (x : α) (f g : α → Nat) :
    ∀ l : List α, l.Nodup → x ∈ l → (∀ y ∈ l, y ≠ x → g y = f y) →
      natListProd (l.map f) = f x * natListProd ((l.filter (fun y => decide (y ≠ x))).map g)
  | [], _, hx, _ => by cases hx
  | y :: ys, hnd, hx, hagree => by
      obtain ⟨hynin, hys_nd⟩ := List.nodup_cons.mp hnd
      by_cases hyx : y = x
      · subst hyx
        have hfilt : (y :: ys).filter (fun z => decide (z ≠ y)) = ys := by
          simp only [List.filter_cons, decide_eq_true_eq, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          exact List.filter_eq_self.mpr fun z hz => decide_eq_true (fun heq => hynin (heq ▸ hz))
        have hmap : ys.map g = ys.map f := List.map_congr_left fun z hz =>
          hagree z (List.mem_cons_of_mem y hz) (fun heq => hynin (heq ▸ hz))
        rw [hfilt, hmap]
        rfl
      · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun h => hyx h.symm)
        have hih := natListProd_map_erase x f g ys hys_nd hx'
          (fun z hz hzx => hagree z (List.mem_cons_of_mem y hz) hzx)
        have hfilt : (y :: ys).filter (fun z => decide (z ≠ x)) =
            y :: ys.filter (fun z => decide (z ≠ x)) := by
          simp only [List.filter_cons, decide_eq_true hyx, ↓reduceIte]
        have hgy : g y = f y := hagree y List.mem_cons_self hyx
        rw [hfilt, List.map_cons, List.map_cons, natListProd, natListProd, hih, hgy]
        ac_rfl

/-- Equivalence between Boolean membership `memBool x xs = true` and `x ∈ xs`. -/
theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem length_filter_partition_nat {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      cases hpy : p y
      · simp only [List.filter_cons, hpy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          List.length_cons]
        omega
      · simp only [List.filter_cons, hpy, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          List.length_cons]
        omega

private theorem eq_of_map_fst_nodup {α β : Type} {a : α} {b₁ b₂ : β} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup → (a, b₁) ∈ l → (a, b₂) ∈ l → b₁ = b₂
  | [], _, h1, _ => by cases h1
  | (x, y) :: xs, hnd, h1, h2 => by
      obtain ⟨hxnin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp h1 with h1eq | h1xs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1eq
        rcases List.mem_cons.mp h2 with h2eq | h2xs
        · exact (Prod.mk.inj h2eq).2.symm
        · exfalso; exact hxnin (List.mem_map.mpr ⟨(a, b₂), h2xs, rfl⟩)
      · rcases List.mem_cons.mp h2 with h2eq | h2xs
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h2eq
          exfalso; exact hxnin (List.mem_map.mpr ⟨(a, b₁), h1xs, rfl⟩)
        · exact eq_of_map_fst_nodup hxs_nd h1xs h2xs

private theorem eq_of_map_snd_nodup {α β : Type} {a₁ a₂ : α} {b : β} :
    ∀ {l : List (α × β)}, (l.map Prod.snd).Nodup → (a₁, b) ∈ l → (a₂, b) ∈ l → a₁ = a₂
  | [], _, h1, _ => by cases h1
  | (x, y) :: xs, hnd, h1, h2 => by
      obtain ⟨hynin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp h1 with h1eq | h1xs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1eq
        rcases List.mem_cons.mp h2 with h2eq | h2xs
        · exact (Prod.mk.inj h2eq).1.symm
        · exfalso; exact hynin (List.mem_map.mpr ⟨(a₂, b), h2xs, rfl⟩)
      · rcases List.mem_cons.mp h2 with h2eq | h2xs
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h2eq
          exfalso; exact hynin (List.mem_map.mpr ⟨(a₁, b), h1xs, rfl⟩)
        · exact eq_of_map_snd_nodup hxs_nd h1xs h2xs

/-- Asymmetric `PHP(n + 1, n)` Delayer state tracking a partial assignment, matched pairs
`(pigeon, hole)`, and explicitly forbidden pairs `(pigeon, hole) ↦ false` among unmatched
pigeons and unoccupied holes. -/
structure PHPAsymState (n : Nat) where
  assign : PartialAssign ((n + 1) * n)
  matched : List (Fin (n + 1) × Fin n)
  forb : List (Fin (n + 1) × Fin n)

/-- Unmatched pigeons in `PHPAsymState n`, ordered canonically along `List.finRange (n + 1)`. -/
def phpAsymUnmatched {n : Nat} (s : PHPAsymState n) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter (fun i => !memBool i (s.matched.map Prod.fst))

/-- Number of forbidden edges recorded for pigeon `i` in `s.forb`. -/
def phpAsymForbCount {n : Nat} (s : PHPAsymState n) (i : Fin (n + 1)) : Nat :=
  (s.forb.filter (fun p => decide (p.1 = i))).length

/-- Integer mass potential `m ^ k * (m - k)! * ∏_{i unmatched} (m - r(i))` for `PHP(n + 1, n)`,
where `m = (n + 1) / 2` and `k = s.matched.length`. -/
def phpAsymMass (n : Nat) (s : PHPAsymState n) : Nat :=
  let m := (n + 1) / 2
  m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
    natListProd ((phpAsymUnmatched s).map (fun i => m - phpAsymForbCount s i))

/-- Invariant for `PHPAsymState n`: `matched` is a duplicate-free partial bijection of size
`≤ (n + 1) / 2`, `forb` is duplicate-free, every `true` variable appears in `matched`, and every
`false` variable is accounted for by `forb`, a matched pigeon, or an occupied hole. -/
def phpAsymInv (n : Nat) (s : PHPAsymState n) : Prop :=
  (s.matched.map Prod.fst).Nodup ∧
  (s.matched.map Prod.snd).Nodup ∧
  s.matched.length ≤ (n + 1) / 2 ∧
  s.forb.Nodup ∧
  (∀ i j, s.assign (phpVar n i j) = some true → (i, j) ∈ s.matched) ∧
  (∀ i j, (i, j) ∈ s.matched → s.assign (phpVar n i j) = some true) ∧
  (∀ i j, s.assign (phpVar n i j) = some false →
    (i, j) ∈ s.forb ∨ i ∈ s.matched.map Prod.fst ∨ j ∈ s.matched.map Prod.snd)

private theorem phpAsymUnmatched_length_le {n : Nat} {s : PHPAsymState n}
    (hfst : (s.matched.map Prod.fst).Nodup) :
    (phpAsymUnmatched s).length ≤ (n + 1) - s.matched.length := by
  have hpart := length_filter_partition_nat (List.finRange (n + 1))
    (fun i => !memBool i (s.matched.map Prod.fst))
  have hsub : ∀ i ∈ s.matched.map Prod.fst,
      i ∈ (List.finRange (n + 1)).filter (fun x => !(!memBool x (s.matched.map Prod.fst))) := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
    rw [memBool_eq_true_iff.mpr hi]
    rfl
  have hle := nodup_length_le_of_subset _ _ hfst hsub
  simp only [List.length_map, List.length_finRange] at hle hpart
  dsimp only [phpAsymUnmatched]
  omega

private theorem phpAsym_no_falsified (n : Nat) (hn : 1 ≤ n) (s : PHPAsymState n)
    (hs : phpAsymInv n s) (hgt : ((n + 1) / 2) ^ (n + 1) < phpAsymMass n s) :
    (phpCNF n).hasFalsifiedClause s.assign = false := by
  let m := (n + 1) / 2
  obtain ⟨hfst, hsnd, hk_le, _, htrue_mem, hmem_true, hfalse_cov⟩ := hs
  have hk_lt : s.matched.length < m := by
    by_contra hge
    have hkeq : s.matched.length = m := by omega
    have hunm_le : (phpAsymUnmatched s).length ≤ (n + 1) - m := by
      have := phpAsymUnmatched_length_le hfst
      rwa [hkeq] at this
    have hprod_le : natListProd ((phpAsymUnmatched s).map (fun i => m - phpAsymForbCount s i)) ≤
        m ^ (phpAsymUnmatched s).length := by
      simpa only [List.length_map] using
        natListProd_le_pow m ((phpAsymUnmatched s).map (fun i => m - phpAsymForbCount s i))
          fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; omega
    have hpow_le : m ^ (phpAsymUnmatched s).length ≤ m ^ ((n + 1) - m) := by
      have hm_pos : 0 < m := by dsimp only [m]; omega
      exact Nat.pow_le_pow_right hm_pos hunm_le
    have hmass_le : phpAsymMass n s ≤ ((n + 1) / 2) ^ (n + 1) := by
      dsimp only [phpAsymMass]
      change m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
          natListProd ((phpAsymUnmatched s).map (fun i => m - phpAsymForbCount s i)) ≤ m ^ (n + 1)
      rw [hkeq, Nat.sub_self]
      have hfac0 : Nat.factorial 0 = 1 := rfl
      rw [hfac0, Nat.mul_one]
      have h1 : m ^ m * natListProd ((phpAsymUnmatched s).map (fun i => m - phpAsymForbCount s i)) ≤
          m ^ m * m ^ ((n + 1) - m) :=
        Nat.mul_le_mul_left (m ^ m) (Nat.le_trans hprod_le hpow_le)
      have hsum : m + ((n + 1) - m) = n + 1 := by dsimp only [m]; omega
      rw [← Nat.pow_add, hsum] at h1
      exact h1
    omega
  have hr_lt : ∀ i ∈ phpAsymUnmatched s, phpAsymForbCount s i < m := by
    intro i hi
    by_contra hge
    have hsub0 : m - phpAsymForbCount s i = 0 := by omega
    have h0mem : 0 ∈ (phpAsymUnmatched s).map (fun j => m - phpAsymForbCount s j) :=
      List.mem_map.mpr ⟨i, hi, hsub0⟩
    have hz := natListProd_eq_zero_of_zero_mem h0mem
    have hmass0 : phpAsymMass n s = 0 := by
      dsimp only [phpAsymMass]
      change m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
        natListProd ((phpAsymUnmatched s).map (fun j => m - phpAsymForbCount s j)) = 0
      rw [hz, Nat.mul_zero]
    omega
  cases hhas : (phpCNF n).hasFalsifiedClause s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq] at hc_mem
      rcases hc_mem with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨hlt12, _⟩, j, _, rfl⟩
      · have htot_false : ∀ j : Fin n, s.assign (phpVar n i j) = some false := fun j =>
          (Clause.falsifiedBy_iff s.assign _).mp hc_fal ⟨phpVar n i j, true⟩
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        have hnin_fst : i ∉ s.matched.map Prod.fst := by
          intro him
          obtain ⟨⟨i', j'⟩, hp_mem, hp_fst⟩ := List.mem_map.mp him
          dsimp only at hp_fst; subst hp_fst
          have ht := hmem_true i' j' hp_mem
          rw [htot_false j'] at ht
          cases ht
        have hi_unm : i ∈ phpAsymUnmatched s := by
          refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
          cases hm : memBool i (s.matched.map Prod.fst) with
          | false => rfl
          | true => exact False.elim (hnin_fst (memBool_eq_true_iff.mp hm))
        have hri : phpAsymForbCount s i < m := hr_lt i hi_unm
        let holes := (s.forb.filter (fun p => decide (p.1 = i))).map Prod.snd ++
          s.matched.map Prod.snd
        have hsub_holes : ∀ j ∈ List.finRange n, j ∈ holes := fun j _ => by
          rcases hfalse_cov i j (htot_false j) with hforb | hpi | hhj
          · exact List.mem_append_left _
              (List.mem_map.mpr ⟨(i, j), List.mem_filter.mpr ⟨hforb, decide_eq_true rfl⟩, rfl⟩)
          · exact False.elim (hnin_fst hpi)
          · exact List.mem_append_right _ hhj
        have hle := nodup_length_le_of_subset (List.finRange n) holes (List.nodup_finRange n) hsub_holes
        have hholes_len : holes.length = phpAsymForbCount s i + s.matched.length := by
          simp only [holes, List.length_append, List.length_map, phpAsymForbCount]
        simp only [List.length_finRange] at hle
        rw [hholes_len] at hle
        have hm2 : 2 * m ≤ n + 1 := by dsimp only [m]; omega
        omega
      · have hc := (Clause.falsifiedBy_iff s.assign _).mp hc_fal
        have h1 := hc ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
        have h2 := hc ⟨phpVar n i₂ j, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Bool.not_false] at h1 h2
        have hm1 := htrue_mem i₁ j h1
        have hm2 := htrue_mem i₂ j h2
        have heq := eq_of_map_snd_nodup hsnd hm1 hm2
        subst heq
        omega

/-- Concrete Pudlák–Impagliazzo `NatMassDelayer` for `phpCNF n` (`1 ≤ n`) with scale
`((n + 1) / 2) ^ (n + 1)` and initial mass `((n + 1) / 2)! * ((n + 1) / 2) ^ (n + 1)`. -/
def phpAsymDelayer (n : Nat) (hn : 1 ≤ n) :
    NatMassDelayer (phpCNF n) (((n + 1) / 2) ^ (n + 1)) where
  State := PHPAsymState n
  assignOf := PHPAsymState.assign
  mass := phpAsymMass n
  Inv := phpAsymInv n
  scale_pos := by
    have hm : 0 < (n + 1) / 2 := by omega
    exact Nat.pow_pos hm
  no_falsified s hs hgt := phpAsym_no_falsified n hn s hs hgt
  move s hs hgt v hv := by
    let m := (n + 1) / 2
    let ij := decodePhpVar n v
    let i := ij.1
    let j := ij.2
    have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
    obtain ⟨hfst, hsnd, hk_le, hforb_nd, htrue_mem, hmem_true, hfalse_cov⟩ := hs
    have hk_lt : s.matched.length < m := by
      by_contra hge
      have hkeq : s.matched.length = m := by omega
      have hunm_le : (phpAsymUnmatched s).length ≤ (n + 1) - m := by
        have := phpAsymUnmatched_length_le hfst
        rwa [hkeq] at this
      have hprod_le : natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) ≤
          m ^ (phpAsymUnmatched s).length := by
        simpa only [List.length_map] using
          natListProd_le_pow m ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x))
            fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; omega
      have hpow_le : m ^ (phpAsymUnmatched s).length ≤ m ^ ((n + 1) - m) := by
        have hm_pos : 0 < m := by dsimp only [m]; omega
        exact Nat.pow_le_pow_right hm_pos hunm_le
      have hmass_le : phpAsymMass n s ≤ ((n + 1) / 2) ^ (n + 1) := by
        dsimp only [phpAsymMass]
        change m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
            natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) ≤ m ^ (n + 1)
        rw [hkeq, Nat.sub_self]
        have hfac0 : Nat.factorial 0 = 1 := rfl
        rw [hfac0, Nat.mul_one]
        have h1 : m ^ m * natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) ≤
            m ^ m * m ^ ((n + 1) - m) :=
          Nat.mul_le_mul_left (m ^ m) (Nat.le_trans hprod_le hpow_le)
        have hsum : m + ((n + 1) - m) = n + 1 := by dsimp only [m]; omega
        rw [← Nat.pow_add, hsum] at h1
        exact h1
      omega
    have h_false_same :
        (i ∈ s.matched.map Prod.fst ∨ j ∈ s.matched.map Prod.snd) →
        phpAsymInv n ⟨assignSet s.assign v false, s.matched, s.forb⟩ := by
      intro hcov_new
      refine ⟨hfst, hsnd, hk_le, hforb_nd, ?_, ?_, ?_⟩
      · intro a b hab
        dsimp only at hab
        have hne : phpVar n a b ≠ v := fun heq => by rw [heq, assignSet_self] at hab; cases hab
        rw [assignSet_ne _ hne] at hab
        exact htrue_mem a b hab
      · intro a b hab
        dsimp only
        have hne : phpVar n a b ≠ v := fun heq => by
          have ht := hmem_true a b hab
          rw [heq, hv] at ht; cases ht
        rw [assignSet_ne _ hne]
        exact hmem_true a b hab
      · intro a b hab
        dsimp only at hab
        by_cases e : phpVar n a b = v
        · rw [← hv_eq] at e
          obtain ⟨rfl, rfl⟩ := phpVar_inj e
          exact Or.inr hcov_new
        · rw [assignSet_ne _ e] at hab
          exact hfalse_cov a b hab
    cases hmi : memBool i (s.matched.map Prod.fst) with
    | true =>
        have hi_mem : i ∈ s.matched.map Prod.fst := memBool_eq_true_iff.mp hmi
        left
        exact ⟨⟨assignSet s.assign v false, s.matched, s.forb⟩,
          h_false_same (Or.inl hi_mem), rfl, Nat.le_refl _⟩
    | false =>
        have hi_nmem : i ∉ s.matched.map Prod.fst := fun hm => by
          rw [memBool_eq_true_iff.mpr hm] at hmi; cases hmi
        cases hmj : memBool j (s.matched.map Prod.snd) with
        | true =>
            have hj_mem : j ∈ s.matched.map Prod.snd := memBool_eq_true_iff.mp hmj
            left
            exact ⟨⟨assignSet s.assign v false, s.matched, s.forb⟩,
              h_false_same (Or.inr hj_mem), rfl, Nat.le_refl _⟩
        | false =>
            have hj_nmem : j ∉ s.matched.map Prod.snd := fun hm => by
              rw [memBool_eq_true_iff.mpr hm] at hmj; cases hmj
            by_cases hin : (i, j) ∈ s.forb
            · left
              refine ⟨⟨assignSet s.assign v false, s.matched, s.forb⟩, ?_, rfl, Nat.le_refl _⟩
              refine ⟨hfst, hsnd, hk_le, hforb_nd, ?_, ?_, ?_⟩
              · intro a b hab
                dsimp only at hab
                have hne : phpVar n a b ≠ v := fun heq => by
                  rw [heq, assignSet_self] at hab; cases hab
                rw [assignSet_ne _ hne] at hab; exact htrue_mem a b hab
              · intro a b hab
                dsimp only
                have hne : phpVar n a b ≠ v := fun heq => by
                  have ht := hmem_true a b hab; rw [heq, hv] at ht; cases ht
                rw [assignSet_ne _ hne]; exact hmem_true a b hab
              · intro a b hab
                dsimp only at hab
                by_cases e : phpVar n a b = v
                · rw [← hv_eq] at e; obtain ⟨rfl, rfl⟩ := phpVar_inj e; exact Or.inl hin
                · rw [assignSet_ne _ e] at hab; exact hfalse_cov a b hab
            · right; right
              let s₀ : PHPAsymState n := ⟨assignSet s.assign v false, s.matched, (i, j) :: s.forb⟩
              let s₁ : PHPAsymState n := ⟨assignSet s.assign v true, (i, j) :: s.matched, s.forb⟩
              have hs₀ : phpAsymInv n s₀ := by
                refine ⟨hfst, hsnd, hk_le, List.nodup_cons.mpr ⟨hin, hforb_nd⟩, ?_, ?_, ?_⟩
                · intro a b hab
                  dsimp only [s₀] at hab
                  have hne : phpVar n a b ≠ v := fun heq => by
                    rw [heq, assignSet_self] at hab; cases hab
                  rw [assignSet_ne _ hne] at hab; exact htrue_mem a b hab
                · intro a b hab
                  dsimp only [s₀] at hab ⊢
                  have hne : phpVar n a b ≠ v := fun heq => by
                    have ht := hmem_true a b hab; rw [heq, hv] at ht; cases ht
                  rw [assignSet_ne _ hne]; exact hmem_true a b hab
                · intro a b hab
                  dsimp only [s₀] at hab ⊢
                  by_cases e : phpVar n a b = v
                  · rw [← hv_eq] at e; obtain ⟨rfl, rfl⟩ := phpVar_inj e
                    exact Or.inl List.mem_cons_self
                  · rw [assignSet_ne _ e] at hab
                    rcases hfalse_cov a b hab with h1 | h2 | h3
                    · exact Or.inl (List.mem_cons_of_mem _ h1)
                    · exact Or.inr (Or.inl h2)
                    · exact Or.inr (Or.inr h3)
              have hs₁ : phpAsymInv n s₁ := by
                refine ⟨List.nodup_cons.mpr ⟨hi_nmem, hfst⟩, List.nodup_cons.mpr ⟨hj_nmem, hsnd⟩,
                  by simp only [s₁, List.length_cons]; omega, hforb_nd, ?_, ?_, ?_⟩
                · intro a b hab
                  dsimp only [s₁] at hab ⊢
                  by_cases e : phpVar n a b = v
                  · rw [← hv_eq] at e; obtain ⟨rfl, rfl⟩ := phpVar_inj e
                    exact List.mem_cons_self
                  · rw [assignSet_ne _ e] at hab
                    exact List.mem_cons_of_mem _ (htrue_mem a b hab)
                · intro a b hab
                  dsimp only [s₁] at hab ⊢
                  rcases List.mem_cons.mp hab with heq | hmem
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                    rw [hv_eq, assignSet_self]
                  · have hne : phpVar n a b ≠ v := fun heq => by
                      have ht := hmem_true a b hmem; rw [heq, hv] at ht; cases ht
                    rw [assignSet_ne _ hne]; exact hmem_true a b hmem
                · intro a b hab
                  dsimp only [s₁] at hab ⊢
                  have hne : phpVar n a b ≠ v := fun heq => by
                    rw [heq, assignSet_self] at hab; cases hab
                  rw [assignSet_ne _ hne] at hab
                  rcases hfalse_cov a b hab with h1 | h2 | h3
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
                  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
              have hi_unm : i ∈ phpAsymUnmatched s := by
                refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
                rw [hmi]; rfl
              have hunm_nd : (phpAsymUnmatched s).Nodup := (List.nodup_finRange (n + 1)).filter _
              have hr_lt_i : phpAsymForbCount s i < m := by
                by_contra hge
                have h0mem : 0 ∈ (phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x) :=
                  List.mem_map.mpr ⟨i, hi_unm, by omega⟩
                have hz := natListProd_eq_zero_of_zero_mem h0mem
                have hmass0 : phpAsymMass n s = 0 := by
                  dsimp only [phpAsymMass]
                  change m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
                    natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) = 0
                  rw [hz, Nat.mul_zero]
                omega
              have hforb_i : phpAsymForbCount s₀ i = phpAsymForbCount s i + 1 := by
                simp only [s₀, phpAsymForbCount, List.filter_cons, decide_true, ↓reduceIte,
                  List.length_cons]
              have hforb_ne : ∀ y : Fin (n + 1), y ≠ i → phpAsymForbCount s₀ y = phpAsymForbCount s y := by
                intro y hy
                have hne : i ≠ y := hy.symm
                simp only [s₀, phpAsymForbCount, List.filter_cons, decide_eq_false hne,
                  Bool.false_eq_true, ↓reduceIte]
              have hunm_eq0 : phpAsymUnmatched s₀ = phpAsymUnmatched s := rfl
              obtain ⟨P, hPs, hPs₀⟩ := natListProd_map_update i
                (fun x => m - phpAsymForbCount s x)
                (fun x => m - phpAsymForbCount s₀ x)
                (phpAsymUnmatched s) hunm_nd hi_unm
                (fun y _ hy => by rw [hforb_ne y hy])
              have hunm_eq1 : phpAsymUnmatched s₁ =
                  (phpAsymUnmatched s).filter (fun x => decide (x ≠ i)) := by
                dsimp only [phpAsymUnmatched, s₁]
                rw [List.filter_filter]
                refine List.filter_congr fun x _ => ?_
                simp only [List.map_cons, memBool, List.any_cons, Bool.not_or, Bool.and_comm]
                by_cases hxi : x = i
                · subst hxi; simp
                · have hne : i ≠ x := fun h => hxi h.symm
                  simp [hxi, hne]
              have hPs₁ : natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) =
                  (m - phpAsymForbCount s i) *
                    natListProd ((phpAsymUnmatched s₁).map (fun x => m - phpAsymForbCount s₁ x)) := by
                rw [hunm_eq1]
                exact natListProd_map_erase i
                  (fun x => m - phpAsymForbCount s x)
                  (fun x => m - phpAsymForbCount s₁ x)
                  (phpAsymUnmatched s) hunm_nd hi_unm (fun _ _ _ => rfl)
              let Q := natListProd ((phpAsymUnmatched s₁).map (fun x => m - phpAsymForbCount s₁ x))
              have hPQ : (m - phpAsymForbCount s i) * P = (m - phpAsymForbCount s i) * Q :=
                hPs.symm.trans hPs₁
              have hpos_coef : 0 < m - phpAsymForbCount s i := by omega
              have hP_eq_Q : P = Q := Nat.eq_of_mul_eq_mul_left hpos_coef hPQ
              have hsplit_mass : phpAsymMass n s =
                  phpAsymMass n s₀ +
                  m ^ s.matched.length * Nat.factorial (m - s.matched.length) * P := by
                dsimp only [phpAsymMass]
                change m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
                    natListProd ((phpAsymUnmatched s).map (fun x => m - phpAsymForbCount s x)) =
                  m ^ s.matched.length * Nat.factorial (m - s.matched.length) *
                    natListProd ((phpAsymUnmatched s₀).map (fun x => m - phpAsymForbCount s₀ x)) +
                  m ^ s.matched.length * Nat.factorial (m - s.matched.length) * P
                rw [hunm_eq0, hPs, hPs₀, hforb_i]
                have hdiff : m - phpAsymForbCount s i = (m - (phpAsymForbCount s i + 1)) + 1 := by
                  omega
                rw [hdiff, Nat.add_mul, Nat.one_mul, Nat.mul_add]
              have hfac_step : m ^ s.matched.length * Nat.factorial (m - s.matched.length) ≤
                  m ^ s₁.matched.length * Nat.factorial (m - s₁.matched.length) := by
                have hs1_len : s₁.matched.length = s.matched.length + 1 := rfl
                rw [hs1_len]
                have hsub : m - s.matched.length = (m - (s.matched.length + 1)) + 1 := by omega
                have hfac : Nat.factorial (m - s.matched.length) =
                    (m - s.matched.length) * Nat.factorial (m - (s.matched.length + 1)) := by
                  conv_lhs => rw [hsub, Nat.factorial_succ]
                  rw [← hsub]
                rw [hfac, Nat.pow_succ]
                have hle_m : m - s.matched.length ≤ m := Nat.sub_le m s.matched.length
                have h1 := Nat.mul_le_mul_right (Nat.factorial (m - (s.matched.length + 1))) hle_m
                have h2 := Nat.mul_le_mul_left (m ^ s.matched.length) h1
                calc m ^ s.matched.length * ((m - s.matched.length) *
                      Nat.factorial (m - (s.matched.length + 1)))
                    ≤ m ^ s.matched.length * (m * Nat.factorial (m - (s.matched.length + 1))) := h2
                  _ = m ^ s.matched.length * m * Nat.factorial (m - (s.matched.length + 1)) := by
                      ac_rfl
              have hs1_ge : m ^ s.matched.length * Nat.factorial (m - s.matched.length) * P ≤
                  phpAsymMass n s₁ := by
                dsimp only [phpAsymMass]
                change m ^ s.matched.length * Nat.factorial (m - s.matched.length) * P ≤
                  m ^ s₁.matched.length * Nat.factorial (m - s₁.matched.length) * Q
                rw [hP_eq_Q]
                exact Nat.mul_le_mul_right Q hfac_step
              refine ⟨s₀, s₁, hs₀, hs₁, rfl, rfl, ?_⟩
              omega

/-- **Pudlák–Impagliazzo (2000) Super-Exponential `PHP(n + 1, n)` Factorial Lower Bound:**
Every `TreeResProof (phpCNF n)` has at least `((n + 1) / 2)!` leaves and size `≥ ((n + 1) / 2)!`
(`100%` constructive within `[propext, Quot.sound]`). -/
theorem asymDelayer_php_factorial_lb (n : Nat) (t : TreeResProof (phpCNF n)) :
    Nat.factorial ((n + 1) / 2) ≤ t.tree.leaves ∧
    Nat.factorial ((n + 1) / 2) ≤ t.tree.size := by
  cases n with
  | zero =>
      have h0 : Nat.factorial ((0 + 1) / 2) = 1 := rfl
      rw [h0]
      exact ⟨t.tree.one_le_leaves, Nat.le_trans t.tree.one_le_leaves t.tree.leaves_le_size⟩
  | succ k =>
      let n' := k + 1
      let s₀ : PHPAsymState n' := ⟨emptyAssign ((n' + 1) * n'), [], []⟩
      have hs₀ : (phpAsymDelayer n' (Nat.succ_pos k)).Inv s₀ :=
        ⟨List.nodup_nil, List.nodup_nil, Nat.zero_le _, List.nodup_nil,
          (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      have hmass : (phpAsymDelayer n' (Nat.succ_pos k)).mass s₀ =
          Nat.factorial ((n' + 1) / 2) * (((n' + 1) / 2) ^ (n' + 1)) := by
        simp only [phpAsymDelayer, phpAsymMass, s₀, phpAsymUnmatched, phpAsymForbCount,
          memBool, List.map_nil, List.any_nil, Bool.not_false, List.filter_true, List.filter_nil,
          List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, natListProd_map_const,
          List.length_finRange]
      exact natMassDelayer_treeRes_lower_bound (phpAsymDelayer n' (Nat.succ_pos k)) t s₀
        (Nat.factorial ((n' + 1) / 2)) hs₀ rfl (Nat.le_of_eq hmass.symm)

private theorem pow_le_factorial_add (a : Nat) : ∀ b : Nat, a ^ b ≤ Nat.factorial (a + b)
  | 0 => by simpa only [Nat.pow_zero, Nat.add_zero] using Nat.succ_le_of_lt (Nat.factorial_pos a)
  | b + 1 => by
      have ih := pow_le_factorial_add a b
      rw [Nat.pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
      have hmul : a ^ b * a = a * a ^ b := Nat.mul_comm _ _
      rw [hmul]
      exact Nat.mul_le_mul (by omega) ih

private theorem two_pow_le_factorial_half :
    ∀ n : Nat, 17 ≤ n → 2 ^ n ≤ Nat.factorial ((n + 1) / 2)
  | 17, _ => by decide
  | 18, _ => by decide
  | n + 19, _ => by
      have ih := two_pow_le_factorial_half (n + 17) (by omega)
      have hdiv : (n + 19 + 1) / 2 = (n + 17 + 1) / 2 + 1 := by omega
      rw [hdiv, Nat.factorial_succ]
      have hge4 : 4 ≤ (n + 17 + 1) / 2 + 1 := by omega
      have h4 : 2 ^ (n + 19) = 4 * 2 ^ (n + 17) := by
        rw [show n + 19 = (n + 17) + 2 from by omega, Nat.pow_add]
        have h22 : (2 ^ 2 : Nat) = 4 := rfl
        rw [h22, Nat.mul_comm]
      rw [h4]
      exact Nat.mul_le_mul hge4 ih

/-- **Super-Exponential `(n / 4) ^ (n / 4)` and Exponential `2 ^ n` Corollaries for `PHP(n + 1, n)`:**
From `asymDelayer_php_factorial_lb`, every `TreeResProof (phpCNF n)` satisfies
`(n / 4) ^ (n / 4) ≤ t.tree.size` for all `n`, and `2 ^ n ≤ t.tree.size` for all `n ≥ 17`,
witnessing `2 ^ Ω(n log n)` growth strictly above the `2 ^ n` symmetric ceiling. -/
theorem asymDelayer_php_superexp_and_exp_lb (n : Nat) (t : TreeResProof (phpCNF n)) :
    (n / 4) ^ (n / 4) ≤ t.tree.size ∧
    (17 ≤ n → 2 ^ n ≤ t.tree.size) := by
  obtain ⟨_, hfac⟩ := asymDelayer_php_factorial_lb n t
  refine ⟨?_, fun hn => Nat.le_trans (two_pow_le_factorial_half n hn) hfac⟩
  let m := (n + 1) / 2
  let a := m / 2
  let b := m - a
  have h1 : a ^ b ≤ Nat.factorial m := by
    have hab : a + b = m := by dsimp only [a, b]; omega
    rw [← hab]
    exact pow_le_factorial_add a b
  have hle_a : n / 4 ≤ a := by dsimp only [a, m]; omega
  have hle_b : n / 4 ≤ b := by dsimp only [b, a, m]; omega
  by_cases hn4 : n / 4 = 0
  · rw [hn4, Nat.pow_zero]
    exact Nat.le_trans (Nat.succ_le_of_lt (Nat.factorial_pos m)) hfac
  · have hpow1 : (n / 4) ^ (n / 4) ≤ a ^ (n / 4) := Nat.pow_le_pow_left hle_a _
    have hpow2 : a ^ (n / 4) ≤ a ^ b := Nat.pow_le_pow_right (by omega) hle_b
    exact Nat.le_trans hpow1 (Nat.le_trans hpow2 (Nat.le_trans h1 hfac))

end PNP.AsymmetricProverDelayerCore
