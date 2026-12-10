/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Random-Query Branching Program Time-Space Lower Bounds (Dinur, `TR23-084`)

This module formalizes the random-query branching program time-space tradeoff theorems of
Itai Dinur, *Time-Space Lower Bounds for Bounded-Error Computation in the Random-Query Model*,
SODA 2024 (`https://doi.org/10.1137/1.9781611977912.103`), ECCC Report `TR23-084` Rev #1
(`https://eccc.weizmann.ac.il/report/2023/084/`):

1. **Layered Random-Query Branching Programs, `Prop 2`, & `[P2-DIN23-THM2-K1]` (`Section 1`):**
   - Defines `RandomQueryBP n T W` and bridges it directly to `PNP.NisanZuckermanBlockSourcePRG.ROBP`
     via `toROBP` and `evalStream` (`[P2-DIN23-CARRIER-BRIDGE]`).
   - Defines coordinate influence `influence` and total influence `totalInfluence`, proving
     **`Proposition 2`** (`totalInfluence f = n * Pr_{J,X}[J pivotal for f on X]`) and the
     `[P2-DIN23-THM2-K1]` non-constant time-space bound `rqbp_nonconst_time_space_lb`
     (`2 ≤ W` and `(1 - 2 * δ) * n ≤ T`).
2. **Deduplicated-`U_ℓ` Simulator & `Proposition 14` (`Section 2`):**
   - Implements the repaired deduplicated-support query simulator `dedupSim` (`[E-DIN23-1]`),
     proving exact `n^{-m}` query-stream uniformity via fiber counting (`card_dedupSim_fiber_eq`)
     and `InjTuple`-invariant input permutations, and proves **`Proposition 14`** reducing
     `RandomQueryBP` computation with error `δ` (`T < n^2 / 4`, `144 ≤ n`) to `ME_{k,n}` with
     communication `(k - 1) * S + 1`.
3. **Sequential Majority Amplification (`Prop 15`), `Theorem 2`, & `Theorem 3` (`Section 3`):**
   - Proves **`Proposition 15`** (`prop15_rqbp_amp`), general Boolean function lower bound
     **`Theorem 2`** (`thm2_rqbp_time_space_lb`, guarding small `I[f]` and `n ≥ 560`), and the
     **`Theorem 3`** `Majority` quadratic tradeoff `Ω(n^2)` (`thm3_majority_time_space_lb`) using
     the repaired `(n + 1) / (2 * n)` pivotal fraction and even/odd binomial complement symmetry
     (`[E-DIN23-3]`).
4. **Cross-Barrier & Bounded-Arithmetic Synthesis (`Section 4`):**
   - Connects the unconditional random-query branching program tradeoffs with
     `three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
     `algebrization_prevents_p_eq_np_and_p_neq_np`, `v0_vtc0_vnc1_unconditional_witnessing_contrast`,
     and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     standalone `dinur23_peano_incompleteness_capstone`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Dinur23RandomQueryBPLowerBounds

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.Dinur23HellingerAndMissingElementCore

/-! ## Section 1: Layered Random-Query BPs, `Prop 2`, & `[P2-DIN23-THM2-K1]` -/

section RandomQueryBPAndProp2

private theorem bool_probEvent_ne_false (D : ProbDist Bool) :
    probEvent D (fun b => b ≠ false) = D.p true := by
  unfold probEvent; rw [Fintype.sum_bool]; simp

private theorem bool_probEvent_ne_true (D : ProbDist Bool) :
    probEvent D (fun b => b ≠ true) = D.p false := by
  unfold probEvent; rw [Fintype.sum_bool]; simp

private theorem probEvent_bindProbDist_eq {α β : Type*} [Fintype α] [Fintype β]
    (D : ProbDist α) (K : α → ProbDist β) (E : β → Prop) [DecidablePred E] :
    probEvent (bindProbDist D K) E = expect D (fun a => probEvent (K a) E) := by
  unfold probEvent bindProbDist expect; dsimp only
  have hite : ∀ b : β, (if E b then ∑ a : α, D.p a * (K a).p b else 0) =
      ∑ a : α, if E b then D.p a * (K a).p b else 0 := fun b => by split_ifs <;> simp
  simp_rw [hite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring

private def finAdd {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.1 + b.1) % n, Nat.mod_lt _ (Fin.pos a)⟩

private def finNeg {n : Nat} (v : Fin n) : Fin n :=
  ⟨(n - v.1) % n, Nat.mod_lt _ (Fin.pos v)⟩

private def finSub {n : Nat} (a b : Fin n) : Fin n := finAdd a (finNeg b)

private theorem finAdd_comm {n : Nat} (a b : Fin n) : finAdd a b = finAdd b a :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.add_comm])

private theorem finAdd_assoc {n : Nat} (a b c : Fin n) :
    finAdd (finAdd a b) c = finAdd a (finAdd b c) :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem finAdd_finNeg_add {n : Nat} (a v : Fin n) :
    finAdd (finAdd a (finNeg v)) v = a := by
  ext; dsimp only [finAdd, finNeg]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm ((n - v.1) % n) v.1, ← Nat.add_assoc,
    Nat.add_mod_mod, Nat.add_assoc, show v.1 + (n - v.1) = n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem finAdd_add_finNeg {n : Nat} (a v : Fin n) :
    finAdd (finAdd a v) (finNeg v) = a := by
  rw [finAdd_assoc, finAdd_comm v (finNeg v), ← finAdd_assoc]; exact finAdd_finNeg_add a v

private theorem finSub_eq_iff {n : Nat} (a b c : Fin n) : finSub a b = c ↔ finAdd c b = a :=
  ⟨fun h => by rw [← h]; exact finAdd_finNeg_add a b,
   fun h => by rw [← h]; exact finAdd_add_finNeg c b⟩

private def finAddEquiv {n : Nat} (v : Fin n) : Fin n ≃ Fin n where
  toFun a := finAdd a v
  invFun a := finSub a v
  left_inv a := finAdd_add_finNeg a v
  right_inv a := finAdd_finNeg_add a v

private def encBits : (L : Nat) → Nat → Fin L → Bool
  | 0, _ => Fin.elim0
  | L + 1, m => Fin.cons (decide (m % 2 = 1)) (encBits L (m / 2))

private def decBits : (L : Nat) → (Fin L → Bool) → Nat
  | 0, _ => 0
  | L + 1, bs => (if bs 0 then 1 else 0) + 2 * decBits L (fun i => bs i.succ)

private theorem decBits_encBits (L : Nat) : ∀ m : Nat, m < 2 ^ L →
    decBits L (encBits L m) = m := by
  induction L with
  | zero => intro m hm; simp at hm; exact hm.symm
  | succ L ih =>
      intro m hm; dsimp only [decBits, encBits]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [ih (m / 2) (by rw [pow_succ'] at hm; omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- **Layered Random-Query Branching Program (`RandomQueryBP n T W`):**
explicit finite layered graph of length `T` and width `W` (no Turing-machine tapes),
transitioning on `(layer, state, query_index, answer_bit)` to `Fin W` and outputting `Bool`
at layer `T`. -/
structure RandomQueryBP (n T W : Nat) where
  -- Start vertex in layer `0`.
  start : Fin W
  -- Transition from `(layer, vertex, query_index, answer_bit)` to next vertex.
  step : Fin T → Fin W → Fin n → Bool → Fin W
  -- Output label at leaf layer `T`.
  out : Fin W → Bool

/-- Bridge (`[P2-DIN23-CARRIER-BRIDGE]`) viewing `bp : RandomQueryBP n T W` along a fixed query
sequence `q : Fin T → Fin n` as an explicit `PNP.NisanZuckermanBlockSourcePRG.ROBP W T`. -/
def RandomQueryBP.toROBP {n T W : Nat} (bp : RandomQueryBP n T W) (q : Fin T → Fin n) : ROBP W T where
  start := bp.start
  step t v b := bp.step t v (q t) b
  acc := bp.out

/-- Run `bp : RandomQueryBP n T W` for `m` steps starting at layer `k` in vertex `s` on explicit
query-answer pairs `(q, a)`. -/
def RandomQueryBP.runPrefix {n T W : Nat} (bp : RandomQueryBP n T W) (s : Fin W) (k : Nat) :
    (m : Nat) → (k + m ≤ T) → (Fin m → Fin n) → (Fin m → Bool) → Fin W
  | 0, _, _, _ => s
  | m + 1, hm, q, a =>
      bp.step ⟨k + m, by omega⟩
        (bp.runPrefix s k m (by omega) (fun i => q i.castSucc) (fun i => a i.castSucc))
        (q (Fin.last m)) (a (Fin.last m))

/-- Congruence of `RandomQueryBP.runPrefix` under equal step counts `m₁ = m₂`. -/
theorem RandomQueryBP.runPrefix_cast {n T W : Nat} (bp : RandomQueryBP n T W) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : k + m₁ ≤ T) (q : Fin m₁ → Fin n) (a : Fin m₁ → Bool) :
    bp.runPrefix s k m₁ h1 q a =
      bp.runPrefix s k m₂ (hm ▸ h1) (fun i => q ⟨i.1, hm ▸ i.isLt⟩)
        (fun i => a ⟨i.1, hm ▸ i.isLt⟩) := by
  subst hm; rfl

/-- Congruence of `RandomQueryBP.runPrefix` under equal starting layers `k₁ = k₂`. -/
theorem RandomQueryBP.runPrefix_k_congr {n T W : Nat} (bp : RandomQueryBP n T W) (s : Fin W)
    {k₁ k₂ m : Nat} (hk : k₁ = k₂) (h1 : k₁ + m ≤ T) (q : Fin m → Fin n) (a : Fin m → Bool) :
    bp.runPrefix s k₁ m h1 q a = bp.runPrefix s k₂ m (hk ▸ h1) q a := by
  subst hk; rfl

/-- Concatenation law for `RandomQueryBP.runPrefix` across `a + b` steps. -/
theorem RandomQueryBP.runPrefix_add {n T W : Nat} (bp : RandomQueryBP n T W) (s : Fin W)
    (k a b : Nat) (hk : k + (a + b) ≤ T) (q : Fin (a + b) → Fin n) (ans : Fin (a + b) → Bool) :
    bp.runPrefix s k (a + b) hk q ans =
      bp.runPrefix
        (bp.runPrefix s k a (by omega) (fun i => q ⟨i.1, by omega⟩) (fun i => ans ⟨i.1, by omega⟩))
        (k + a) b (by omega)
        (fun j => q ⟨a + j.1, by omega⟩) (fun j => ans ⟨a + j.1, by omega⟩) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [bp.runPrefix_cast s k (Nat.add_assoc a b 1).symm hk q ans]
      dsimp only [RandomQueryBP.runPrefix]
      rw [ih (by omega)]
      have heq : k + (a + b) = k + a + b := (Nat.add_assoc k a b).symm
      have hidx : (⟨k + (a + b), by omega⟩ : Fin T) = ⟨k + a + b, by omega⟩ := Fin.ext heq
      have hqL : q ⟨(Fin.last (a + b)).1, by have := (Fin.last (a + b)).isLt; omega⟩ =
          q ⟨a + (Fin.last b).1, by simp [Fin.last]⟩ :=
        congrArg q (Fin.ext (by simp [Fin.last, Nat.add_assoc]))
      have haL : ans ⟨(Fin.last (a + b)).1, by have := (Fin.last (a + b)).isLt; omega⟩ =
          ans ⟨a + (Fin.last b).1, by simp [Fin.last]⟩ :=
        congrArg ans (Fin.ext (by simp [Fin.last, Nat.add_assoc]))
      rw [hidx, hqL, haL]; rfl

/-- Evaluate `bp : RandomQueryBP n T W` on Boolean input `x` and query stream `q : Fin T → Fin n`
via `PNP.NisanZuckermanBlockSourcePRG.robpEval (bp.toROBP q) (fun t => x (q t))`. -/
def RandomQueryBP.evalStream {n T W : Nat} (bp : RandomQueryBP n T W) (x : Fin n → Bool)
    (q : Fin T → Fin n) : Bool :=
  robpEval (bp.toROBP q) (fun t => x (q t))

private theorem robpRunFrom_toROBP_eq {n T W : Nat} (bp : RandomQueryBP n T W)
    (q : Fin T → Fin n) (x : Fin n → Bool) (s : Fin W) :
    ∀ (m : Nat) (hm : m ≤ T),
      robpRunFrom (bp.toROBP q) s 0 m (by omega) (fun t => x (q ⟨t.1, lt_of_lt_of_le t.isLt hm⟩)) =
        bp.runPrefix s 0 m (by omega) (fun t => q ⟨t.1, lt_of_lt_of_le t.isLt hm⟩)
          (fun t => x (q ⟨t.1, lt_of_lt_of_le t.isLt hm⟩))
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [robpRunFrom, RandomQueryBP.runPrefix, RandomQueryBP.toROBP]
      have hrec := robpRunFrom_toROBP_eq bp q x s m (Nat.le_of_succ_le hm)
      refine congr (congr (congrArg (bp.step ⟨0 + m, by omega⟩) hrec) ?_) ?_
      · exact congrArg q (Fin.ext (by simp [Fin.last]))
      · exact congrArg (fun idx => x (q idx)) (Fin.ext (by simp [Fin.last]))

/-- Bridge theorem relating `bp.evalStream` to `bp.runPrefix` directly. -/
theorem RandomQueryBP.evalStream_eq_runPrefix {n T W : Nat} (bp : RandomQueryBP n T W)
    (x : Fin n → Bool) (q : Fin T → Fin n) :
    bp.evalStream x q = bp.out (bp.runPrefix bp.start 0 T (by omega) q (fun t => x (q t))) := by
  unfold RandomQueryBP.evalStream robpEval; exact congrArg bp.out (robpRunFrom_toROBP_eq bp q x bp.start T le_rfl)

/-- `bp` computes `f` with error at most `δ` under the independent random-query model
(`I_1, ..., I_T` i.i.d. uniform over `Fin n`). -/
noncomputable def RandomQueryBP.ComputesWithError {n T W : Nat} (hn : 1 ≤ n)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool) (δ : ℝ) : Prop :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ∀ x : Fin n → Bool, probEvent (unifProbDist (Fin T → Fin n)) (fun q => bp.evalStream x q ≠ f x) ≤ δ

/-- Coordinate `j` is pivotal for Boolean function `f` on input `x` iff `f(x) ≠ f(x^{⊕j})`. -/
def isPivotal {n : Nat} (f : (Fin n → Bool) → Bool) (j : Fin n) (x : Fin n → Bool) : Bool :=
  decide (f x ≠ f (Function.update x j (!(x j))))

/-- Coordinate influence `Inf_j[f] = Pr_X[f(X) ≠ f(X^{⊕j})]` under uniform `X : Fin n → Bool`. -/
noncomputable def influence {n : Nat} (f : (Fin n → Bool) → Bool) (j : Fin n) : ℝ :=
  probEvent (unifProbDist (Fin n → Bool)) (fun x => isPivotal f j x = true)

/-- Total influence `I[f] = ∑ j : Fin n, Inf_j[f]`. -/
noncomputable def totalInfluence {n : Nat} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ j : Fin n, influence f j

/-- Every coordinate influence is nonnegative. -/
theorem influence_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) (j : Fin n) : 0 ≤ influence f j :=
  probEvent_nonneg _ _

/-- Every coordinate influence is at most `1`. -/
theorem influence_le_one {n : Nat} (f : (Fin n → Bool) → Bool) (j : Fin n) : influence f j ≤ 1 :=
  probEvent_le_one _ _

/-- Total influence is nonnegative. -/
theorem totalInfluence_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun j _ => influence_nonneg f j

/-- Total influence is at most `n`. -/
theorem totalInfluence_le_n {n : Nat} (f : (Fin n → Bool) → Bool) : totalInfluence f ≤ (n : ℝ) :=
  calc totalInfluence f ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => influence_le_one f j
    _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **`Prop 2`** (Dinur `TR23-084` Proposition 2):
`I[f] = n · Pr_{J, X}[J is pivotal for f on X]` for any `1 ≤ n`. -/
theorem prop2_totalInfluence_eq_n_mul_prob_pivotal {n : Nat} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    totalInfluence f =
      (n : ℝ) * probEvent (prodProbDist (unifProbDist (Fin n)) (unifProbDist (Fin n → Bool)))
        (fun pr => isPivotal f pr.1 pr.2 = true) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold totalInfluence influence probEvent prodProbDist unifProbDist; dsimp only
  rw [Fintype.sum_prod_type]; simp only [Fintype.card_fin]
  calc ∑ j : Fin n, ∑ x : Fin n → Bool,
          (if isPivotal f j x = true then (Fintype.card (Fin n → Bool) : ℝ)⁻¹ else 0)
      = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ∑ x : Fin n → Bool,
          (if isPivotal f j x = true then (Fintype.card (Fin n → Bool) : ℝ)⁻¹ else 0)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    _ = (n : ℝ) * ∑ j : Fin n, ∑ x : Fin n → Bool,
          (if isPivotal f j x = true then (n : ℝ)⁻¹ * (Fintype.card (Fin n → Bool) : ℝ)⁻¹ else 0) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

-- Walking bit-by-bit from `x` to `y` yields a pivotal coordinate whenever `f x ≠ f y`.
private theorem exists_adjacent_pivotal_of_ne {n : Nat} (f : (Fin n → Bool) → Bool)
    {x y : Fin n → Bool} (hxy : f x ≠ f y) :
    ∃ (u : Fin n → Bool) (j : Fin n), f u ≠ f (Function.update u j (!(u j))) := by
  let hyb : Nat → (Fin n → Bool) := fun k i => if i.1 < k then y i else x i
  have h0 : hyb 0 = x := funext fun i => by simp [hyb]
  have hn : hyb n = y := funext fun i => by simp [hyb, i.isLt]
  have hstep : ∀ k : Nat, k ≤ n → (f x ≠ f (hyb k)) → ∃ m < k, f (hyb m) ≠ f (hyb (m + 1)) := by
    intro k hk hne
    induction k with
    | zero => rw [h0] at hne; exact absurd rfl hne
    | succ k ih =>
        by_cases hk0 : f x = f (hyb k)
        · exact ⟨k, Nat.lt_succ_self k, by rw [← hk0]; exact hne⟩
        · obtain ⟨m, hm, hfm⟩ := ih (Nat.le_of_succ_le hk) hk0; exact ⟨m, Nat.lt_succ_of_lt hm, hfm⟩
  obtain ⟨m, hm, hfm⟩ := hstep n le_rfl (hn ▸ hxy); let j : Fin n := ⟨m, hm⟩
  by_cases hbit : hyb m j = y j
  · have hsame : hyb (m + 1) = hyb m := funext fun i => by
      by_cases hij : i = j
      · subst hij; have hlt0 : ¬ j.1 < m := Nat.lt_irrefl m; have hlt1 : j.1 < m + 1 := Nat.lt_succ_self m
        simp only [hyb, hlt0, hlt1, ↓reduceIte] at hbit ⊢; exact hbit.symm
      · have hne_m : i.1 ≠ m := fun h => hij (Fin.ext h)
        have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
        simp only [hyb, hiff]
    rw [hsame] at hfm; exact absurd rfl hfm
  · have hupd : Function.update (hyb m) j (!(hyb m j)) = hyb (m + 1) := funext fun i => by
      by_cases hij : i = j
      · subst hij; have hlt0 : ¬ j.1 < m := Nat.lt_irrefl m; have hlt1 : j.1 < m + 1 := Nat.lt_succ_self m
        simp only [Function.update, ↓reduceDIte, hyb, hlt0, hlt1, ↓reduceIte] at hbit ⊢
        cases hx : x j <;> cases hy : y j <;> simp_all
      · have hne_m : i.1 ≠ m := fun h => hij (Fin.ext h)
        have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
        simp only [Function.update, hij, ↓reduceDIte, hyb, hiff]
    exact ⟨hyb m, j, hupd ▸ hfm⟩

/-- Any non-constant Boolean function has strictly positive total influence (`0 < totalInfluence f`). -/
theorem totalInfluence_pos_of_ne {n : Nat} (f : (Fin n → Bool) → Bool)
    (hne : ∃ x y : Fin n → Bool, f x ≠ f y) : 0 < totalInfluence f := by
  rcases hne with ⟨_, _, hxy⟩; obtain ⟨u, j, hflip⟩ := exists_adjacent_pivotal_of_ne f hxy
  have hmem : 0 < influence f j := by
    unfold influence probEvent
    have hge : (unifProbDist (Fin n → Bool)).p u ≤
        ∑ x : Fin n → Bool, if isPivotal f j x = true then (unifProbDist (Fin n → Bool)).p x else 0 := by
      have hp : isPivotal f j u = true := by simp [isPivotal, hflip]
      calc (unifProbDist (Fin n → Bool)).p u
          = if isPivotal f j u = true then (unifProbDist (Fin n → Bool)).p u else 0 := by simp [hp]
        _ ≤ _ := Finset.single_le_sum (f := fun z : Fin n → Bool =>
              if isPivotal f j z = true then (unifProbDist (Fin n → Bool)).p z else 0)
            (fun z _ => by by_cases hz : isPivotal f j z = true <;>
              simp [hz, (unifProbDist (Fin n → Bool)).nonneg z]) (Finset.mem_univ u)
    have hpos : 0 < (unifProbDist (Fin n → Bool)).p u := by unfold unifProbDist; positivity
    linarith
  have hj_le : influence f j ≤ totalInfluence f :=
    Finset.single_le_sum (fun i _ => influence_nonneg f i) (Finset.mem_univ j)
  linarith

/-- Conversely, `0 < totalInfluence f` implies `f` is non-constant. -/
theorem nonconst_of_totalInfluence_pos {n : Nat} (f : (Fin n → Bool) → Bool)
    (hpos : 0 < totalInfluence f) : ∃ x y : Fin n → Bool, f x ≠ f y := by
  by_contra hconst; push Not at hconst
  have hz : totalInfluence f = 0 := by
    unfold totalInfluence influence probEvent
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ => by
      have hsame : f x = f (Function.update x j (!(x j))) := hconst x _; simp [isPivotal, hsame]
  linarith

private theorem probEvent_unif_exists_eq_le {n T : Nat} (hn : 1 ≤ n) (j : Fin n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    probEvent (unifProbDist (Fin T → Fin n)) (fun q => ∃ t : Fin T, q t = j) ≤ (T : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  induction T with
  | zero => simp only [Nat.cast_zero, zero_div]; exact le_of_eq (Finset.sum_eq_zero fun _ _ => by simp)
  | succ T ih =>
      let e : (Fin (T + 1) → Fin n) ≃ Fin n × (Fin T → Fin n) :=
        ⟨fun f => (f 0, fun i => f i.succ), fun p => Fin.cases p.1 p.2,
         fun f => by funext i; cases i using Fin.cases <;> rfl, fun ⟨_, _⟩ => rfl⟩
      have hsub : probEvent (unifProbDist (Fin (T + 1) → Fin n)) (fun q => ∃ t, q t = j) ≤
          probEvent (unifProbDist (Fin (T + 1) → Fin n)) (fun q => q 0 = j ∨ ∃ t : Fin T, q t.succ = j) :=
        probEvent_mono _ fun q ⟨t, ht⟩ => by
          cases t using Fin.cases with
          | zero => left; exact ht
          | succ t => right; exact ⟨t, ht⟩
      have hun := le_trans hsub (probEvent_or_le (unifProbDist (Fin (T + 1) → Fin n))
        (fun q => q 0 = j) (fun q => ∃ t : Fin T, q t.succ = j))
      have hcard_eq : (Fintype.card (Fin (T + 1) → Fin n) : ℝ) =
          (n : ℝ) * (Fintype.card (Fin T → Fin n) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ']
      have hhead : probEvent (unifProbDist (Fin (T + 1) → Fin n)) (fun q => q 0 = j) = (n : ℝ)⁻¹ := by
        unfold probEvent
        rw [Fintype.sum_equiv e (fun q => if q 0 = j then (unifProbDist (Fin (T + 1) → Fin n)).p q else 0)
          (fun p => if p.1 = j then ((Fintype.card (Fin (T + 1) → Fin n) : ℝ))⁻¹ else 0)
          (fun _ => rfl), Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_eq]
        have hm : (∑ x : Fin n, (Fintype.card (Fin T → Fin n) : ℝ) *
            if x = j then ((n : ℝ) * (Fintype.card (Fin T → Fin n) : ℝ))⁻¹ else 0) =
            (Fintype.card (Fin T → Fin n) : ℝ) * ∑ x : Fin n,
              if x = j then ((n : ℝ) * (Fintype.card (Fin T → Fin n) : ℝ))⁻¹ else 0 :=
          (Finset.mul_sum _ _ _).symm
        rw [hm, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
        field_simp [hn_pos.ne', show (Fintype.card (Fin T → Fin n) : ℝ) ≠ 0 by positivity]
      have htail : probEvent (unifProbDist (Fin (T + 1) → Fin n)) (fun q => ∃ t : Fin T, q t.succ = j) =
          probEvent (unifProbDist (Fin T → Fin n)) (fun q => ∃ t : Fin T, q t = j) := by
        unfold probEvent
        rw [Fintype.sum_equiv e
          (fun q => if ∃ t : Fin T, q t.succ = j then (unifProbDist (Fin (T + 1) → Fin n)).p q else 0)
          (fun p => if ∃ t : Fin T, p.2 t = j then ((Fintype.card (Fin (T + 1) → Fin n) : ℝ))⁻¹ else 0)
          (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : ∃ t : Fin T, q t = j
        · simp only [hq, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            unifProbDist, hcard_eq]
          field_simp [hn_pos.ne', show (Fintype.card (Fin T → Fin n) : ℝ) ≠ 0 by positivity]
        · simp [hq, unifProbDist]
      rw [hhead, htail] at hun
      calc probEvent (unifProbDist (Fin (T + 1) → Fin n)) (fun q => ∃ t, q t = j)
          ≤ (n : ℝ)⁻¹ + (T : ℝ) / (n : ℝ) := by linarith
        _ = ((T + 1 : Nat) : ℝ) / (n : ℝ) := by push_cast; ring

/-- **`[P2-DIN23-THM2-K1]` Non-Constant Random-Query Time-Space Bound (`rqbp_nonconst_time_space_lb`):**
every `RandomQueryBP n T W` computing a non-constant `f : (Fin n → Bool) → Bool` with error
`δ < 1 / 2` satisfies `2 ≤ W` (hence `1 ≤ Nat.clog 2 W`) and `(1 - 2 * δ) * n ≤ T`
(forcing `k = ⌈4 T / n⌉ ≥ 2` whenever `δ ≤ 1 / 4`). -/
theorem rqbp_nonconst_time_space_lb {n T W : Nat} (hn : 1 ≤ n)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hne : ∃ x y : Fin n → Bool, f x ≠ f y) (hcomp : bp.ComputesWithError hn f δ) :
    2 ≤ W ∧ (1 - 2 * δ) * (n : ℝ) ≤ (T : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hW_pos : 0 < W := Fin.pos bp.start
  have hW2 : 2 ≤ W := by
    by_contra hlt
    have hW1 : W = 1 := by omega
    have hSub : Subsingleton (Fin W) := ⟨fun a b => Fin.ext (by omega)⟩
    rcases hne with ⟨x, y, hxy⟩
    let D := unifProbDist (Fin T → Fin n)
    have h1 : probEvent D (fun _ => True) ≤
        probEvent D (fun q => bp.evalStream x q ≠ f x ∨ bp.evalStream y q ≠ f y) :=
      probEvent_mono D fun q _ => by
        have hst : bp.evalStream x q = bp.evalStream y q := by
          rw [bp.evalStream_eq_runPrefix, bp.evalStream_eq_runPrefix]
          exact congrArg bp.out (Subsingleton.elim _ _)
        by_contra hnot; push Not at hnot; exact hxy (by rw [← hnot.1, ← hnot.2, hst])
    have hun := le_trans h1 (probEvent_or_le D (fun q => bp.evalStream x q ≠ f x)
      (fun q => bp.evalStream y q ≠ f y))
    have hprob1 : probEvent D (fun _ => True) = 1 := by unfold probEvent; simpa using D.sum_one
    linarith [hcomp x, hcomp y]
  refine ⟨hW2, ?_⟩
  rcases hne with ⟨x0, y0, hxy0⟩
  obtain ⟨u, j, hflip⟩ := exists_adjacent_pivotal_of_ne f hxy0
  let v := Function.update u j (!(u j))
  let D := unifProbDist (Fin T → Fin n)
  have hcov : probEvent D (fun _ => True) ≤
      probEvent D (fun q => (∃ t : Fin T, q t = j) ∨
        (bp.evalStream u q ≠ f u ∨ bp.evalStream v q ≠ f v)) :=
    probEvent_mono D fun q _ => by
      by_cases hhit : ∃ t : Fin T, q t = j
      · exact Or.inl hhit
      · right; push Not at hhit
        have hans : (fun t : Fin T => u (q t)) = (fun t : Fin T => v (q t)) :=
          funext fun t => by simp [v, Function.update_of_ne (hhit t)]
        have heq : bp.evalStream u q = bp.evalStream v q := by
          rw [bp.evalStream_eq_runPrefix, bp.evalStream_eq_runPrefix, hans]
        by_contra hnot; push Not at hnot; exact hflip (by rw [← hnot.1, ← hnot.2, heq])
  have hun := le_trans hcov (le_trans (probEvent_or_le D _ _)
    (add_le_add le_rfl (probEvent_or_le D _ _)))
  have hprob1 : probEvent D (fun _ => True) = 1 := by unfold probEvent; simpa using D.sum_one
  have hhit := probEvent_unif_exists_eq_le (T := T) hn j
  have hdiv : 1 - 2 * δ ≤ (T : ℝ) / (n : ℝ) := by linarith [hcomp u, hcomp v]
  rwa [le_div_iff₀ hn_pos] at hdiv

end RandomQueryBPAndProp2

/-! ## Section 2: `[E-DIN23-1]` Deduplicated-`U_ℓ` Simulator & `Proposition 14` -/

section Prop14DeduplicatedSimulator

/-- Hamming weight of `x : Fin n → Bool` (`|{ℓ : Fin n | x ℓ = true}|`). -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun ℓ : Fin n => x ℓ = true).card

/-- Injective `m`-tuples over `Fin n`: `{ g : Fin m → Fin n // Function.Injective g }`. -/
abbrev InjTuple (m n : Nat) := { g : Fin m → Fin n // Function.Injective g }

/-- Nonemptiness of `InjTuple m n` whenever `m ≤ n`. -/
theorem nonempty_injTuple {m n : Nat} (hmn : m ≤ n) : Nonempty (InjTuple m n) :=
  ⟨⟨fun i => ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩, fun i j h => by
    have hv := congrArg Fin.val h; exact Fin.ext hv⟩⟩

private def compInj {a b c : Nat} (f : InjTuple b c) (g : InjTuple a b) : InjTuple a c :=
  ⟨f.1 ∘ g.1, f.2.comp g.2⟩

private def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  dsimp only [swapFin]
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private def swapInj {n : Nat} (a b : Fin n) : InjTuple n n :=
  ⟨swapFin a b, Function.Involutive.injective (swapFin_invol a b)⟩

private theorem swapFin_self {n : Nat} (a b : Fin n) : swapFin a b a = b := by
  simp [swapFin]

private theorem swapFin_of_ne {n : Nat} {a b x : Fin n} (ha : x ≠ a) (hb : x ≠ b) :
    swapFin a b x = x := by
  simp [swapFin, ha, hb]

private noncomputable def injEquiv {n : Nat} (σ : InjTuple n n) : Fin n ≃ Fin n :=
  Equiv.ofBijective σ.1 ((Fintype.bijective_iff_injective_and_card σ.1).mpr ⟨σ.2, rfl⟩)

private noncomputable def injInv {n : Nat} (σ : InjTuple n n) : InjTuple n n :=
  ⟨(injEquiv σ).symm, (injEquiv σ).symm.injective⟩

private theorem injInv_apply {n : Nat} (σ : InjTuple n n) (y : Fin n) :
    σ.1 ((injInv σ).1 y) = y :=
  (injEquiv σ).apply_symm_apply y

private theorem apply_injInv {n : Nat} (σ : InjTuple n n) (x : Fin n) :
    (injInv σ).1 (σ.1 x) = x :=
  (injEquiv σ).symm_apply_apply x

private theorem exists_perm_map_injTuple {m n : Nat} (_hmn : m ≤ n) (g₁ g₂ : InjTuple m n) :
    ∃ σ : InjTuple n n, ∀ i : Fin m, σ.1 (g₁.1 i) = g₂.1 i := by
  have hk : ∀ (k : Nat) (hk : k ≤ m),
      ∃ σ : InjTuple n n, ∀ i : Fin k,
        σ.1 (g₁.1 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩) = g₂.1 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨⟨id, Function.injective_id⟩, fun i => Fin.elim0 i⟩
    | succ k ih =>
        intro hk
        obtain ⟨σ, hσ⟩ := ih (Nat.le_of_succ_le hk)
        let k1 : Fin m := ⟨k, hk⟩
        let a : Fin n := σ.1 (g₁.1 k1)
        let b : Fin n := g₂.1 k1
        refine ⟨compInj (swapInj a b) σ, fun i => ?_⟩
        by_cases hik : i.1 < k
        · have hprev := hσ ⟨i.1, hik⟩
          have hne_i : (⟨i.1, lt_of_lt_of_le i.isLt hk⟩ : Fin m) ≠ k1 := fun h => by
            have hv := congrArg Fin.val h; exact absurd hv (Nat.ne_of_lt hik)
          have hne_b : σ.1 (g₁.1 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩) ≠ b := by
            rw [hprev]; exact fun h => hne_i (g₂.2 h)
          have hne_a : σ.1 (g₁.1 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩) ≠ a := fun h =>
            hne_i (g₁.2 (σ.2 h))
          change swapFin a b (σ.1 (g₁.1 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)) = _
          rw [swapFin_of_ne hne_a hne_b]; exact hprev
        · have hik_eq : (⟨i.1, lt_of_lt_of_le i.isLt hk⟩ : Fin m) = k1 :=
            Fin.ext (by dsimp only [k1]; have hi := i.isLt; omega)
          rw [hik_eq]; exact swapFin_self a b
  exact hk m le_rfl

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

private theorem list_nodup_map {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, list_nodup_map hf hxs⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
      exact hx (hf hyx ▸ hy)

private theorem list_nodup_filter {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        exact list_nodup_filter p hxs
      · simp only [List.filter_cons, hp, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, list_nodup_filter p hxs⟩

private theorem list_filter_map {α β : Type*} (f : α → β) (p : β → Bool) :
    ∀ (l : List α), (l.map f).filter p = (l.filter fun x => p (f x)).map f
  | [] => rfl
  | x :: xs => by
      dsimp only [List.map, List.filter]
      cases h : p (f x) <;> simp [list_filter_map f p xs]

private theorem list_nodup_toFinset_card {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → l.toFinset.card = l.length
  | [], _ => rfl
  | x :: xs, h => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
      simp only [List.toFinset_cons, List.length_cons, Finset.card_insert_eq_ite, List.mem_toFinset]
      simp only [hx, ↓reduceIte, list_nodup_toFinset_card hxs]

private theorem list_nodup_getElem_inj {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, h, i, j, hi, hj, heq => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              have hj' : j < xs.length := by simp at hj; exact hj
              have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
              dsimp at heq; rw [← heq] at hmem; exact absurd hmem hx
      | succ i =>
          cases j with
          | zero =>
              have hi' : i < xs.length := by simp at hi; exact hi
              have hmem : xs[i]'hi' ∈ xs := List.getElem_mem hi'
              dsimp at heq; rw [heq] at hmem; exact absurd hmem hx
          | succ j =>
              exact congrArg Nat.succ (list_nodup_getElem_inj hxs (by simp at hi; omega)
                (by simp at hj; omega) heq)

private theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      cases i using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)

private theorem nodup_finList : ∀ (n : Nat), (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, list_nodup_map (Fin.succ_injective n) (nodup_finList n)⟩
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj

private def selList {n : Nat} (x : Fin n → Bool) (π : InjTuple n n) : List (Fin n) :=
  ((finList n).map π.1).filter (fun ℓ => x ℓ)

private theorem selList_nodup {n : Nat} (x : Fin n → Bool) (π : InjTuple n n) :
    (selList x π).Nodup :=
  list_nodup_filter _ (list_nodup_map π.2 (nodup_finList n))

private theorem selList_mem {n : Nat} (x : Fin n → Bool) (π : InjTuple n n) {ℓ : Fin n} :
    ℓ ∈ selList x π ↔ x ℓ = true := by
  unfold selList
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hx⟩; exact hx
  · intro hx
    refine ⟨List.mem_map.mpr ⟨(injInv π).1 ℓ, mem_finList _, injInv_apply π ℓ⟩, hx⟩

private theorem selList_length_eq {n : Nat} (x : Fin n → Bool) (π : InjTuple n n) :
    (selList x π).length = hammingWeight x := by
  have hs : (selList x π).toFinset = Finset.univ.filter (fun ℓ : Fin n => x ℓ = true) := by
    ext ℓ; simp only [List.mem_toFinset, selList_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← list_nodup_toFinset_card (selList_nodup x π), hs]; rfl

private theorem selList_comp {n : Nat} (x : Fin n → Bool) (σ π : InjTuple n n) :
    selList (x ∘ (injInv σ).1) (compInj σ π) = (selList x π).map σ.1 := by
  unfold selList compInj
  dsimp only [Function.comp_def]
  have hm : (finList n).map (fun a => σ.1 (π.1 a)) = ((finList n).map π.1).map σ.1 := by
    rw [List.map_map]; rfl
  rw [hm, list_filter_map]
  congr 1; refine List.filter_congr fun ℓ _ => ?_
  rw [apply_injInv]

private theorem hammingWeight_comp {n : Nat} (x : Fin n → Bool) (σ : InjTuple n n) :
    hammingWeight (x ∘ (injInv σ).1) = hammingWeight x := by
  rw [← selList_length_eq (x ∘ (injInv σ).1) (compInj σ ⟨id, Function.injective_id⟩),
    selList_comp, List.length_map, selList_length_eq]

private def takeM {m n : Nat} (x : Fin n → Bool) (π : InjTuple n n) (hm : m ≤ hammingWeight x) :
    InjTuple m n :=
  ⟨fun i =>
    let l := selList x π
    l[i.1]'(by rw [selList_length_eq]; exact lt_of_lt_of_le i.isLt hm),
   fun i j hij => Fin.ext (list_nodup_getElem_inj (selList_nodup x π) _ _ hij)⟩

private theorem takeM_mem_true {m n : Nat} (x : Fin n → Bool) (π : InjTuple n n)
    (hm : m ≤ hammingWeight x) (i : Fin m) : x ((takeM x π hm).1 i) = true :=
  (selList_mem x π).mp (List.getElem_mem _)

private theorem takeM_comp {m n : Nat} (x : Fin n → Bool) (σ π : InjTuple n n)
    (hm : m ≤ hammingWeight x) (hm' : m ≤ hammingWeight (x ∘ (injInv σ).1)) (i : Fin m) :
    (takeM (x ∘ (injInv σ).1) (compInj σ π) hm').1 i = σ.1 ((takeM x π hm).1 i) := by
  dsimp only [takeM]
  simp only [selList_comp, List.getElem_map]

private def shiftInj {m n : Nat} (v : Fin n) (g : InjTuple m n) : InjTuple m n :=
  ⟨fun i => finAdd (g.1 i) v, fun i j hij => g.2 (by
    calc g.1 i = finAdd (finAdd (g.1 i) v) (finNeg v) := (finAdd_add_finNeg _ v).symm
      _ = finAdd (finAdd (g.1 j) v) (finNeg v) := congrArg (fun a => finAdd a (finNeg v)) hij
      _ = g.1 j := finAdd_add_finNeg _ v)⟩

private theorem uniform_shifted_takeM {m n : Nat} (hn : 1 ≤ n) (hmn : m ≤ n) (v : Fin n)
    (g : InjTuple m n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
    let Dpair := prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (InjTuple n n))
    probEvent Dpair (fun pr => ∃ hm : m ≤ hammingWeight pr.1, shiftInj v (takeM pr.1 pr.2 hm) = g) =
      (Fintype.card (InjTuple m n) : ℝ)⁻¹ *
        probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
  have : Nonempty (InjTuple m n) := nonempty_injTuple hmn; intro Dpair
  let pEvt : InjTuple m n → ℝ := fun g0 =>
    probEvent Dpair (fun pr => ∃ hm : m ≤ hammingWeight pr.1, shiftInj v (takeM pr.1 pr.2 hm) = g0)
  have hconst : ∀ g₁ g₂ : InjTuple m n, pEvt g₁ = pEvt g₂ := fun g₁ g₂ => by
    obtain ⟨τ, hτ⟩ := exists_perm_map_injTuple hmn g₁ g₂
    let addV : InjTuple n n := ⟨fun a => finAdd a v, fun a b hab => by
      have h := congrArg (fun u => finAdd u (finNeg v)) hab
      dsimp only at h; rwa [finAdd_add_finNeg, finAdd_add_finNeg] at h⟩
    let subV : InjTuple n n := ⟨fun a => finSub a v, fun a b hab => by
      have h := congrArg (fun u => finAdd u v) hab
      dsimp only at h; unfold finSub at h; rwa [finAdd_finNeg_add, finAdd_finNeg_add] at h⟩
    let σ : InjTuple n n := compInj subV (compInj τ addV)
    have hσ_shift : ∀ y : Fin n, finAdd (σ.1 y) v = τ.1 (finAdd y v) := fun y =>
      finAdd_finNeg_add (τ.1 (finAdd y v)) v
    let F : (Fin n → Bool) × InjTuple n n → (Fin n → Bool) × InjTuple n n :=
      fun pr => (pr.1 ∘ (injInv σ).1, compInj σ pr.2)
    have hF_inj : Function.Injective F := fun pr₁ pr₂ h => by
      have h1 : pr₁.1 ∘ (injInv σ).1 = pr₂.1 ∘ (injInv σ).1 := congrArg Prod.fst h
      have h2 : compInj σ pr₁.2 = compInj σ pr₂.2 := congrArg Prod.snd h
      refine Prod.ext (funext fun y => ?_) (Subtype.ext (funext fun i => σ.2 ?_))
      · have hy := congrFun h1 (σ.1 y); simpa [apply_injInv] using hy
      · exact congrFun (congrArg Subtype.val h2) i
    let eF := Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj, rfl⟩)
    have hiff : ∀ pr : (Fin n → Bool) × InjTuple n n,
        (∃ hm : m ≤ hammingWeight pr.1, shiftInj v (takeM pr.1 pr.2 hm) = g₁) ↔
        (∃ hm' : m ≤ hammingWeight (eF pr).1, shiftInj v (takeM (eF pr).1 (eF pr).2 hm') = g₂) := by
      intro ⟨x, π⟩; constructor
      · rintro ⟨hm, hEq⟩
        have hm' : m ≤ hammingWeight (x ∘ (injInv σ).1) := by rw [hammingWeight_comp]; exact hm
        have hm'_eq : m ≤ hammingWeight (eF (x, π)).1 := hm'
        refine ⟨hm'_eq, Subtype.ext (funext fun i => ?_)⟩
        change finAdd ((takeM (x ∘ (injInv σ).1) (compInj σ π) hm').1 i) v = g₂.1 i
        rw [takeM_comp x σ π hm hm' i, hσ_shift,
          show finAdd ((takeM x π hm).1 i) v = (shiftInj v (takeM x π hm)).1 i from rfl, hEq]; exact hτ i
      · rintro ⟨hm', hEq⟩; dsimp only [eF, Equiv.coe_fn_mk, F] at hm' hEq
        have hm : m ≤ hammingWeight x := by rw [← hammingWeight_comp x σ]; exact hm'
        refine ⟨hm, Subtype.ext (funext fun i => τ.2 ?_)⟩
        rw [hτ i, ← congrFun (congrArg Subtype.val hEq) i]
        change τ.1 (finAdd ((takeM x π hm).1 i) v) =
          finAdd ((takeM (x ∘ (injInv σ).1) (compInj σ π) hm').1 i) v
        rw [takeM_comp x σ π hm hm' i, hσ_shift]
    dsimp only [pEvt]; unfold probEvent
    refine Fintype.sum_equiv eF _ _ fun pr => ?_
    have hmass : Dpair.p pr = Dpair.p (eF pr) := by simp only [Dpair, prodProbDist, unifProbDist]
    simp only [hiff pr, hmass]
  have hsum : ∑ g0 : InjTuple m n, pEvt g0 =
      probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) := by
    calc ∑ g0 : InjTuple m n, pEvt g0
        = ∑ g0 : InjTuple m n, ∑ pr : (Fin n → Bool) × InjTuple n n,
            if (∃ hm : m ≤ hammingWeight pr.1, shiftInj v (takeM pr.1 pr.2 hm) = g0) then Dpair.p pr else 0 := rfl
      _ = ∑ pr : (Fin n → Bool) × InjTuple n n, ∑ g0 : InjTuple m n,
            if (∃ hm : m ≤ hammingWeight pr.1, shiftInj v (takeM pr.1 pr.2 hm) = g0) then Dpair.p pr else 0 :=
            Finset.sum_comm
      _ = ∑ pr : (Fin n → Bool) × InjTuple n n, if m ≤ hammingWeight pr.1 then Dpair.p pr else 0 := by
            refine Finset.sum_congr rfl fun pr _ => ?_
            by_cases hm : m ≤ hammingWeight pr.1
            · rw [Finset.sum_eq_single (shiftInj v (takeM pr.1 pr.2 hm))]
              · simp [hm]
              · intro g0 _ hne; simp only [hm, exists_true_left]; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp [hm]
      _ = probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) := by
            rw [Fintype.sum_prod_type]; unfold probEvent; refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hm : m ≤ hammingWeight x
            · simp only [hm, ↓reduceIte, Dpair, prodProbDist]
              rw [← Finset.mul_sum, (unifProbDist (InjTuple n n)).sum_one, mul_one]
            · simp [hm]
  have hmul : (Fintype.card (InjTuple m n) : ℝ) * pEvt g =
      probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) := by
    rw [← hsum]; calc (Fintype.card (InjTuple m n) : ℝ) * pEvt g
        = ∑ _g0 : InjTuple m n, pEvt g := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ g0 : InjTuple m n, pEvt g0 := Finset.sum_congr rfl fun g0 _ => hconst g g0
  have hcard_pos : (Fintype.card (InjTuple m n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := InjTuple m n)).ne'
  dsimp only [pEvt] at hmul; rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hcard_pos, one_mul]

private theorem takeM_avoids_missing {m n : Nat} (x : Fin n → Bool) (π : InjTuple n n)
    (hm : m ≤ hammingWeight x) {j : Fin n} (hj : x j = false) (v : Fin n) (i : Fin m) :
    (shiftInj v (takeM x π hm)).1 i ≠ finAdd j v := by
  intro heq
  have hsub := congrArg (fun a => finAdd a (finNeg v)) heq
  dsimp only [shiftInj] at hsub
  rw [finAdd_add_finNeg, finAdd_add_finNeg] at hsub
  have ht := takeM_mem_true x π hm i
  rw [hsub, hj] at ht
  cases ht

/-- **`[E-DIN23-1]` Deduplicated-`U_ℓ` Query Simulator (`dedupSim`):**
maintains the deduplicated support `U_ℓ = {Q_0, ..., Q_{ℓ-1}}` (`|U_ℓ| ≤ ℓ < m`): when coin
`c ℓ ∈ U_ℓ` (probability `|U_ℓ| / n`), outputs `c ℓ`; otherwise (probability `1 - |U_ℓ| / n`),
outputs the next unused entry `g |U_ℓ|` from `g : InjTuple m n`. -/
def dedupPrefix (m n : Nat) (g c : Fin m → Fin n) : (ℓ : Nat) → ℓ ≤ m → (Fin ℓ → Fin n)
  | 0, _ => Fin.elim0
  | ℓ + 1, hℓ =>
      let pre := dedupPrefix m n g c ℓ (Nat.le_of_succ_le hℓ)
      let U : Finset (Fin n) := Finset.univ.image pre
      have hU : U.card < m := lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hℓ
      let nxt := if c ⟨ℓ, hℓ⟩ ∈ U then c ⟨ℓ, hℓ⟩ else g ⟨U.card, hU⟩
      Fin.snoc pre nxt

/-- Full `m`-step output of the deduplicated-`U_ℓ` simulator `dedupSim m n g c`. -/
def dedupSim (m n : Nat) (g c : Fin m → Fin n) : Fin m → Fin n :=
  dedupPrefix m n g c m le_rfl

private theorem dedupPrefix_mem_range {m n : Nat} (g c : Fin m → Fin n) {J' : Fin n}
    (hg : ∀ r : Fin m, g r ≠ J') :
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ m) (i : Fin ℓ), dedupPrefix m n g c ℓ hℓ i ≠ J'
  | 0, _, i => Fin.elim0 i
  | ℓ + 1, hℓ, i => by
      dsimp only [dedupPrefix]
      induction i using Fin.lastCases with
      | cast j =>
          rw [Fin.snoc_castSucc]; exact dedupPrefix_mem_range g c hg ℓ (Nat.le_of_succ_le hℓ) j
      | last =>
          rw [Fin.snoc_last]; split_ifs with hc
          · rcases Finset.mem_image.mp hc with ⟨j, _, hj⟩
            rw [← hj]; exact dedupPrefix_mem_range g c hg ℓ (Nat.le_of_succ_le hℓ) j
          · exact hg _

/-- If every entry of `g : Fin m → Fin n` avoids `J'`, then every query output by
`dedupSim m n g c` also avoids `J'`. -/
theorem dedupSim_mem_range {m n : Nat} (g c : Fin m → Fin n) {J' : Fin n}
    (hg : ∀ r : Fin m, g r ≠ J') (i : Fin m) : dedupSim m n g c i ≠ J' :=
  dedupPrefix_mem_range g c hg m le_rfl i

private def prefixImage {m n : Nat} (q : Fin m → Fin n) (ℓ : Nat) (hℓ : ℓ ≤ m) :
    Finset (Fin n) :=
  Finset.univ.image (fun i : Fin ℓ => q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩)

private theorem prefixImage_succ {m n : Nat} (q : Fin m → Fin n) (ℓ : Nat) (hℓ : ℓ + 1 ≤ m) :
    prefixImage q (ℓ + 1) hℓ = insert (q ⟨ℓ, hℓ⟩) (prefixImage q ℓ (Nat.le_of_succ_le hℓ)) := by
  ext y; simp only [prefixImage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | cast j => right; exact ⟨j, rfl⟩
    | last => left; exact congrArg q (Fin.ext (Fin.val_last ℓ))
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last ℓ, congrArg q (Fin.ext (Fin.val_last ℓ).symm)⟩
    · exact ⟨j.castSucc, rfl⟩

private def freshList {m n : Nat} (q : Fin m → Fin n) : (ℓ : Nat) → ℓ ≤ m → List (Fin n)
  | 0, _ => []
  | ℓ + 1, hℓ =>
      let pre := freshList q ℓ (Nat.le_of_succ_le hℓ)
      if q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ) then pre else pre ++ [q ⟨ℓ, hℓ⟩]

private theorem list_nodup_concat {α : Type*} {l : List α} {a : α} (hl : l.Nodup) (ha : a ∉ l) :
    (l ++ [a]).Nodup := by
  induction l with
  | nil => simp [List.nodup_cons]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hxs (fun hm => ha (List.mem_cons_of_mem x hm))⟩
      rcases List.mem_append.mp hm with hmem | hmem
      · exact hx hmem
      · rw [List.mem_singleton] at hmem; subst hmem; exact ha List.mem_cons_self

private theorem freshList_spec {m n : Nat} (q : Fin m → Fin n) :
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ m),
      (freshList q ℓ hℓ).Nodup ∧ (freshList q ℓ hℓ).toFinset = prefixImage q ℓ hℓ ∧
        (freshList q ℓ hℓ).length = (prefixImage q ℓ hℓ).card
  | 0, _ => ⟨List.nodup_nil, by ext y; simp [freshList, prefixImage], by simp [freshList, prefixImage]⟩
  | ℓ + 1, hℓ => by
      have ih := freshList_spec q ℓ (Nat.le_of_succ_le hℓ)
      dsimp only [freshList]; rw [prefixImage_succ q ℓ hℓ]
      by_cases hmem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
      · simp only [hmem, ↓reduceIte, Finset.insert_eq_of_mem hmem]; exact ih
      · simp only [hmem, ↓reduceIte]
        have hnot_l : q ⟨ℓ, hℓ⟩ ∉ freshList q ℓ (Nat.le_of_succ_le hℓ) := fun hm =>
          hmem (ih.2.1 ▸ List.mem_toFinset.mpr hm)
        have hnd := list_nodup_concat ih.1 hnot_l
        have hfin : (freshList q ℓ (Nat.le_of_succ_le hℓ) ++ [q ⟨ℓ, hℓ⟩]).toFinset =
            insert (q ⟨ℓ, hℓ⟩) (prefixImage q ℓ (Nat.le_of_succ_le hℓ)) := by
          ext y; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_toFinset, ih.2.1]
          exact or_comm
        exact ⟨hnd, hfin, by rw [← hfin, list_nodup_toFinset_card hnd]⟩

private theorem prefixImage_card_le {m n : Nat} (q : Fin m → Fin n) (ℓ : Nat) (hℓ : ℓ ≤ m) :
    (prefixImage q ℓ hℓ).card ≤ ℓ :=
  calc (prefixImage q ℓ hℓ).card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
    _ = ℓ := Fintype.card_fin ℓ

private def listAt {α : Type*} (l : List α) (r : Nat) (hr : r < l.length) : α := l[r]'hr

private theorem dedupPrefix_eq_iff {m n : Nat} (g : InjTuple m n) (c q : Fin m → Fin n) :
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ m),
      dedupPrefix m n g.1 c ℓ hℓ = (fun i : Fin ℓ => q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩) ↔
        (∀ (r : Nat) (hr : r < (freshList q ℓ hℓ).length),
          g.1 ⟨r, by have := (freshList_spec q ℓ hℓ).2.2; have := prefixImage_card_le q ℓ hℓ; omega⟩ =
            listAt (freshList q ℓ hℓ) r hr) ∧
        (∀ i : Fin ℓ,
          if q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ ∈ prefixImage q i.1 (by omega) then
            c ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ = q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩
          else c ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ ∉ prefixImage q i.1 (by omega)) := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro hℓ; constructor
      · intro _; exact ⟨fun r hr => absurd hr (by simp [freshList]), fun i => Fin.elim0 i⟩
      · intro _; funext i; exact Fin.elim0 i
  | succ ℓ ih =>
      intro hℓ; have ih_eq := ih (Nat.le_of_succ_le hℓ)
      have hspec := freshList_spec q ℓ (Nat.le_of_succ_le hℓ)
      let u := (freshList q ℓ (Nat.le_of_succ_le hℓ)).length
      have hu_lt : u < m := by have := prefixImage_card_le q ℓ (Nat.le_of_succ_le hℓ); omega
      constructor
      · intro hpre
        have hprev_eq : dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ) =
            (fun i : Fin ℓ => q ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hℓ)⟩) := by
          funext j; have hj := congrFun hpre j.castSucc; dsimp only [dedupPrefix] at hj
          rwa [Fin.snoc_castSucc] at hj
        obtain ⟨hg_prev, hc_prev⟩ := ih_eq.mp hprev_eq
        have hlast := congrFun hpre (Fin.last ℓ); dsimp only [dedupPrefix] at hlast
        rw [Fin.snoc_last] at hlast
        have hU_eq : Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ)) =
            prefixImage q ℓ (Nat.le_of_succ_le hℓ) := by rw [hprev_eq]; rfl
        have hUc : (Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))).card = u := by
          dsimp only [u]; rw [hU_eq, hspec.2.2]
        have hnot_gu : g.1 ⟨u, hu_lt⟩ ∉ prefixImage q ℓ (Nat.le_of_succ_le hℓ) := by
          intro hmem; rw [← hspec.2.1, List.mem_toFinset] at hmem
          rcases List.getElem_of_mem hmem with ⟨r, hr, hreq⟩
          have heq_g := hg_prev r hr; dsimp only [listAt] at heq_g; rw [hreq] at heq_g
          have hinj := congrArg Fin.val (g.2 heq_g); dsimp only at hinj; omega
        have hc_last : if q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ) then
            c ⟨ℓ, hℓ⟩ = q ⟨ℓ, hℓ⟩ else c ⟨ℓ, hℓ⟩ ∉ prefixImage q ℓ (Nat.le_of_succ_le hℓ) := by
          by_cases hq_mem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
          · simp only [hq_mem, ↓reduceIte]
            by_cases hcU : c ⟨ℓ, hℓ⟩ ∈ Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))
            · simp only [hcU, ↓reduceIte] at hlast; exact hlast
            · simp only [hcU, ↓reduceIte] at hlast
              have hgu_eq : g.1 ⟨u, hu_lt⟩ = q ⟨ℓ, hℓ⟩ := by
                have hfin : (⟨(Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))).card, by
                    have hle := Finset.card_image_le
                      (s := Finset.univ) (f := dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))
                    rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩ : Fin m) =
                    ⟨u, hu_lt⟩ := Fin.ext hUc
                rwa [hfin] at hlast
              exact absurd (hgu_eq ▸ hq_mem) hnot_gu
          · simp only [hq_mem, ↓reduceIte]; intro hcP
            have hcU : c ⟨ℓ, hℓ⟩ ∈ Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ)) :=
              hU_eq ▸ hcP
            simp only [hcU, ↓reduceIte] at hlast; exact hq_mem (hlast ▸ hcP)
        have hc_all : ∀ i : Fin (ℓ + 1), if q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ ∈ prefixImage q i.1 (by omega) then
            c ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ = q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩
            else c ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ ∉ prefixImage q i.1 (by omega) := fun i => by
          induction i using Fin.lastCases with
          | cast j => exact hc_prev j
          | last => simpa [Fin.val_last] using hc_last
        refine ⟨fun r hr => ?_, hc_all⟩
        dsimp only [freshList, listAt] at hr ⊢
        by_cases hq_mem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
        · simp only [hq_mem, ↓reduceIte] at hr ⊢; exact hg_prev r hr
        · simp only [hq_mem, ↓reduceIte] at hr ⊢
          have hc_notU : ¬ (c ⟨ℓ, hℓ⟩ ∈ Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))) := by
            rw [hU_eq]; simpa [hq_mem] using hc_last
          simp only [hc_notU, ↓reduceIte] at hlast
          have hgu : g.1 ⟨u, hu_lt⟩ = q ⟨ℓ, hℓ⟩ := by
            have hfin : (⟨(Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))).card, by
                have hle := Finset.card_image_le
                  (s := Finset.univ) (f := dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))
                rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩ : Fin m) =
                ⟨u, hu_lt⟩ := Fin.ext hUc
            rwa [hfin] at hlast
          rw [List.length_append, List.length_singleton] at hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | hr_eq
          · rw [List.getElem_append_left hr_lt]; exact hg_prev r hr_lt
          · subst hr_eq; rw [List.getElem_append_right le_rfl]; simp [u, hgu]
      · rintro ⟨hg_all, hc_all⟩
        have hg_prev : ∀ (r : Nat) (hr : r < u),
            g.1 ⟨r, by omega⟩ = listAt (freshList q ℓ (Nat.le_of_succ_le hℓ)) r hr := fun r hr => by
          dsimp only [freshList, listAt] at hg_all ⊢
          by_cases hq_mem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
          · have hr' : r < (if q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ) then
                freshList q ℓ (Nat.le_of_succ_le hℓ)
                else freshList q ℓ (Nat.le_of_succ_le hℓ) ++ [q ⟨ℓ, hℓ⟩]).length := by simpa [hq_mem] using hr
            simpa [hq_mem] using hg_all r hr'
          · have hr' : r < (if q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ) then
                freshList q ℓ (Nat.le_of_succ_le hℓ)
                else freshList q ℓ (Nat.le_of_succ_le hℓ) ++ [q ⟨ℓ, hℓ⟩]).length := by simp [hq_mem]; omega
            have hg' := hg_all r hr'; simp only [hq_mem, ↓reduceIte] at hg'
            rwa [List.getElem_append_left hr] at hg'
        have hprev_eq := ih_eq.mpr ⟨hg_prev, fun j => hc_all j.castSucc⟩
        have hU_eq : Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ)) =
            prefixImage q ℓ (Nat.le_of_succ_le hℓ) := by rw [hprev_eq]; rfl
        have hUc : (Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))).card = u := by
          dsimp only [u]; rw [hU_eq, hspec.2.2]
        have hc_last := hc_all (Fin.last ℓ); simp only [Fin.val_last] at hc_last
        funext i; dsimp only [dedupPrefix]
        induction i using Fin.lastCases with
        | cast j => rw [Fin.snoc_castSucc]; exact congrFun hprev_eq j
        | last =>
            rw [Fin.snoc_last]
            by_cases hq_mem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
            · simp only [hq_mem, ↓reduceIte] at hc_last
              have hcU : c ⟨ℓ, hℓ⟩ ∈ Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ)) := by
                rw [hU_eq, hc_last]; exact hq_mem
              simp only [hcU, ↓reduceIte]; exact hc_last
            · simp only [hq_mem, ↓reduceIte] at hc_last
              have hnotU : ¬ (c ⟨ℓ, hℓ⟩ ∈ Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))) := by
                rw [hU_eq]; exact hc_last
              simp only [hnotU, ↓reduceIte]
              have hr' : u < (freshList q (ℓ + 1) hℓ).length := by simp [freshList, hq_mem, u]
              have hg_u := hg_all u hr'; dsimp only [listAt] at hg_u
              have hfin : (⟨(Finset.univ.image (dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))).card, by
                  have hle := Finset.card_image_le
                    (s := Finset.univ) (f := dedupPrefix m n g.1 c ℓ (Nat.le_of_succ_le hℓ))
                  rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩ : Fin m) = ⟨u, hu_lt⟩ := Fin.ext hUc
              rw [hfin, hg_u]; simp only [freshList, hq_mem, ↓reduceIte]
              rw [List.getElem_append_right le_rfl]; simp [u]

private theorem prod_fin_sub_congr {n a b : Nat} (h : a = b) :
    (∏ r : Fin a, (n - r.1)) = ∏ r : Fin b, (n - r.1) := by subst h; rfl

private theorem prod_goodC_eq {m n : Nat} (hmn : m ≤ n) (q : Fin m → Fin n) :
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ m),
      (∏ i : Fin ℓ, if q ⟨i.1, lt_of_lt_of_le i.isLt hℓ⟩ ∈ prefixImage q i.1 (by omega) then 1
        else n - (prefixImage q i.1 (by omega)).card) =
        ∏ r : Fin (prefixImage q ℓ hℓ).card, (n - r.1)
  | 0, _ => by
      have h0 : prefixImage q 0 (Nat.zero_le m) = ∅ := by ext x; simp [prefixImage]
      rw [h0, Finset.card_empty]; simp
  | ℓ + 1, hℓ => by
      have ih := prod_goodC_eq hmn q ℓ (Nat.le_of_succ_le hℓ)
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, prefixImage_succ q ℓ hℓ]
      by_cases hmem : q ⟨ℓ, hℓ⟩ ∈ prefixImage q ℓ (Nat.le_of_succ_le hℓ)
      · simp only [hmem, ↓reduceIte, mul_one]
        exact prod_fin_sub_congr (congrArg Finset.card (Finset.insert_eq_of_mem hmem)).symm
      · have hcard : (insert (q ⟨ℓ, hℓ⟩) (prefixImage q ℓ (Nat.le_of_succ_le hℓ))).card =
            (prefixImage q ℓ (Nat.le_of_succ_le hℓ)).card + 1 := Finset.card_insert_of_notMem hmem
        simp only [hmem, ↓reduceIte]; rw [prod_fin_sub_congr hcard, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]

private theorem injPrefixCard_mul_prod {m n : Nat} (hmn : m ≤ n) :
    ∀ (k : Nat) (hk : k ≤ m) (d : Fin k → Fin n), Function.Injective d →
      (Finset.univ.filter fun g : InjTuple m n =>
          ∀ r : Fin k, g.1 ⟨r.1, lt_of_lt_of_le r.isLt hk⟩ = d r).card *
        (∏ r : Fin k, (n - r.1)) = Fintype.card (InjTuple m n)
  | 0, _, _, _ => by simp [Finset.filter_true]
  | k + 1, hk, d, hd => by
      let dPrev : Fin k → Fin n := fun r => d r.castSucc
      have hdPrev : Function.Injective dPrev := fun a b hab => Fin.castSucc_inj.mp (hd hab)
      have ih := injPrefixCard_mul_prod hmn k (Nat.le_of_succ_le hk) dPrev hdPrev
      let Sk := Finset.univ.filter fun g : InjTuple m n =>
        ∀ r : Fin k, g.1 ⟨r.1, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ = dPrev r
      let Sk1 := Finset.univ.filter fun g : InjTuple m n =>
        ∀ r : Fin (k + 1), g.1 ⟨r.1, lt_of_lt_of_le r.isLt hk⟩ = d r
      let b : Fin n := d (Fin.last k); let rest : Finset (Fin n) := Finset.univ \ Finset.univ.image dPrev
      have hrest_card : rest.card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hdPrev, Finset.card_univ, Fintype.card_fin]
      have hfib : ∀ y ∈ rest, (Sk.filter fun g => g.1 ⟨k, hk⟩ = y).card = Sk1.card := fun y hy => by
        have hy_not : y ∉ Finset.univ.image dPrev := (Finset.mem_sdiff.mp hy).2
        have hb_not : b ∉ Finset.univ.image dPrev := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
          have heq := congrArg Fin.val (hd hr); simp [Fin.last] at heq; omega
        let τ := swapInj y b
        refine Finset.card_bij (fun g _ => compInj τ g) (fun g hg => ?_) (fun g₁ _ g₂ _ h => ?_)
            (fun g hg => ?_)
        · obtain ⟨hg_sk, hgk⟩ := Finset.mem_filter.mp hg; have hg_prev := (Finset.mem_filter.mp hg_sk).2
          simp only [Sk1, Finset.mem_filter, Finset.mem_univ, true_and]; intro r
          induction r using Fin.lastCases with
          | cast j =>
              change swapFin y b (g.1 ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩) = d j.castSucc
              rw [hg_prev j]
              exact swapFin_of_ne (fun heq => hy_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
                (fun heq => hb_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
          | last =>
              change swapFin y b (g.1 ⟨(Fin.last k).1, _⟩) = d (Fin.last k)
              have hfin : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin m) = ⟨k, hk⟩ :=
                Fin.ext (Fin.val_last k)
              rw [hfin, hgk]; exact swapFin_self y b
        · exact Subtype.ext (funext fun i => τ.2 (congrFun (congrArg Subtype.val h) i))
        · simp only [Sk1, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨compInj τ g, ?_, Subtype.ext (funext fun i => swapFin_invol y b _)⟩
          simp only [Finset.mem_filter, Sk, Finset.mem_univ, true_and]; refine ⟨fun j => ?_, ?_⟩
          · change swapFin y b (g.1 ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩) = dPrev j
            have hjg := hg j.castSucc; simp only [Fin.val_castSucc] at hjg; rw [hjg]
            exact swapFin_of_ne (fun heq => hy_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
              (fun heq => hb_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
          · change swapFin y b (g.1 ⟨k, hk⟩) = y
            have hfin : (⟨k, hk⟩ : Fin m) = ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).isLt hk⟩ :=
              Fin.ext (Fin.val_last k).symm
            rw [hfin, hg (Fin.last k)]; dsimp only [b, swapFin]; by_cases hby : d (Fin.last k) = y
            · subst hby; simp
            · simp [hby]
      have hSk_eq : Sk.card = (n - k) * Sk1.card := by
        have hpart : Sk.card = ∑ y ∈ rest, (Sk.filter fun g => g.1 ⟨k, hk⟩ = y).card := by
          rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_filter.mpr fun g _ h1 h2 =>
              hne (h1.symm.trans h2))]
          congr 1; ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
          · intro hg; refine ⟨g.1 ⟨k, hk⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩, hg, rfl⟩
            rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have hj_eq := (Finset.mem_filter.mp hg).2 j; rw [← hj_eq] at hj
            have hinj := congrArg Fin.val (g.2 hj); dsimp only at hinj; omega
          · rintro ⟨_, _, hg, _⟩; exact hg
        rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hrest_card]
      calc Sk1.card * (∏ r : Fin (k + 1), (n - r.1))
          = Sk1.card * ((∏ r : Fin k, (n - r.1)) * (n - k)) := by rw [Fin.prod_univ_castSucc]; rfl
        _ = ((n - k) * Sk1.card) * (∏ r : Fin k, (n - r.1)) := by ring
        _ = Sk.card * (∏ r : Fin k, (n - r.1)) := by rw [hSk_eq]
        _ = Fintype.card (InjTuple m n) := ih

/-- **Exact `n^{-m}` Uniformity of `dedupSim` (`[E-DIN23-1]`):**
when `1 ≤ n`, `m ≤ n`, `g` is uniform on `InjTuple m n`, and `c` is uniform on `Fin m → Fin n`,
every query tuple `q : Fin m → Fin n` occurs with probability exact `(n ^ m)⁻¹`. -/
theorem probEvent_dedupSim_eq {m n : Nat} (hn : 1 ≤ n) (hmn : m ≤ n) (q : Fin m → Fin n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (InjTuple m n) := nonempty_injTuple hmn
    probEvent (prodProbDist (unifProbDist (InjTuple m n)) (unifProbDist (Fin m → Fin n)))
      (fun pr => dedupSim m n pr.1.1 pr.2 = q) = ((n : ℝ) ^ m)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (InjTuple m n) := nonempty_injTuple hmn
  have hspec := freshList_spec q m le_rfl; let u := (freshList q m le_rfl).length
  have hu_le : u ≤ m := by dsimp only [u]; rw [hspec.2.2]; exact prefixImage_card_le q m le_rfl
  let d : Fin u → Fin n := fun r => listAt (freshList q m le_rfl) r.1 r.isLt
  have hd_inj : Function.Injective d := fun a b hab =>
    Fin.ext (list_nodup_getElem_inj hspec.1 a.isLt b.isLt hab)
  let goodG := Finset.univ.filter fun g : InjTuple m n =>
    ∀ r : Fin u, g.1 ⟨r.1, lt_of_lt_of_le r.isLt hu_le⟩ = d r
  let goodC := Finset.univ.filter fun c : Fin m → Fin n =>
    ∀ i : Fin m, if q i ∈ prefixImage q i.1 i.isLt.le then c i = q i
      else c i ∉ prefixImage q i.1 i.isLt.le
  have hfib_eq : (Finset.univ.filter fun pr : InjTuple m n × (Fin m → Fin n) =>
      dedupSim m n pr.1.1 pr.2 = q) = goodG ×ˢ goodC := by
    ext ⟨g, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, goodG, goodC]
    rw [dedupSim, dedupPrefix_eq_iff g c q m le_rfl]
    exact ⟨fun ⟨hg, hc⟩ => ⟨fun r => hg r.1 r.isLt, fun i => hc i⟩,
      fun ⟨hg, hc⟩ => ⟨fun r hr => hg ⟨r, hr⟩, fun i => hc i⟩⟩
  have hgoodC_card : goodC.card = ∏ i : Fin m,
      if q i ∈ prefixImage q i.1 i.isLt.le then 1 else n - (prefixImage q i.1 i.isLt.le).card := by
    let eC : { c : Fin m → Fin n // c ∈ goodC } ≃
        ∀ i : Fin m, { x : Fin n // if q i ∈ prefixImage q i.1 i.isLt.le then x = q i
          else x ∉ prefixImage q i.1 i.isLt.le } :=
      { toFun := fun ⟨c, hc⟩ i => ⟨c i, (Finset.mem_filter.mp hc).2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hc1 : goodC.card = Fintype.card { c : Fin m → Fin n // c ∈ goodC } :=
      (Fintype.card_coe goodC).symm
    rw [hc1, Fintype.card_congr eC, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hmem : q i ∈ prefixImage q i.1 i.isLt.le
    · simp only [hmem, ↓reduceIte]
      have hs : (Finset.univ.filter fun x : Fin n => x = q i) = {q i} := by ext x; simp
      rw [Fintype.card_subtype, hs, Finset.card_singleton]
    · simp only [hmem, ↓reduceIte]
      have hs : (Finset.univ.filter fun x : Fin n => x ∉ prefixImage q i.1 i.isLt.le) =
          Finset.univ \ prefixImage q i.1 i.isLt.le := by ext x; simp
      rw [Fintype.card_subtype, hs, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
  have hC_prod : goodC.card = ∏ r : Fin u, (n - r.1) := by
    rw [hgoodC_card]
    have hp := prod_goodC_eq hmn q m le_rfl
    have heq_f : (∏ i : Fin m, if q i ∈ prefixImage q i.1 i.isLt.le then 1
        else n - (prefixImage q i.1 i.isLt.le).card) =
        ∏ r : Fin (prefixImage q m le_rfl).card, (n - r.1) := hp
    rw [heq_f]
    let eU : Fin (prefixImage q m le_rfl).card ≃ Fin u :=
      ⟨Fin.cast hspec.2.2.symm, Fin.cast hspec.2.2, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
    exact Fintype.prod_equiv eU _ _ (fun _ => rfl)
  have hG_mul : goodG.card * goodC.card = Fintype.card (InjTuple m n) := by
    rw [hC_prod]; exact injPrefixCard_mul_prod hmn u hu_le d hd_inj
  unfold probEvent prodProbDist unifProbDist; dsimp only
  rw [← Finset.sum_filter, hfib_eq, Finset.sum_const, Finset.card_product, hG_mul, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hcardG_ne : (Fintype.card (InjTuple m n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hpow_ne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (by omega : n ≠ 0))
  field_simp [hcardG_ne, hpow_ne]

end Prop14DeduplicatedSimulator

section Prop14Reduction

private theorem unif_bool_seq_eq_iid (d : Nat) :
    unifProbDist (Fin d → Bool) = iidProbDist Bool d (unifProbDist Bool) := by
  ext y; rw [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq]
  simp [unifProbDist, Finset.prod_const, inv_pow, ← pow_mul]

private theorem hammingWeight_tail_le {d m : Nat} (hm : ∀ w : Nat, w < m → 4 * w ≤ d) :
    probEvent (unifProbDist (Fin d → Bool)) (fun y => hammingWeight y < m) ≤
      Real.exp (-(d : ℝ) / 8) := by
  have hAll : HasAllSubsetProdBound (unifProbDist (Fin d → Bool))
      (fun i (y : Fin d → Bool) => !y i) (1 - (1 / 2 : ℝ)) := by
    rw [unif_bool_seq_eq_iid]
    have h := iid_hasAllSubsetProdBound (n := d) (unifProbDist Bool)
      (fun _ b => b = false) (δ := 1 / 2) (by norm_num) (fun _ => by
        unfold probEvent unifProbDist; rw [Fintype.sum_bool]; norm_num)
    have hfun : (fun i (y : Fin d → Bool) => decide (y i = false)) = (fun i y => !y i) := by
      funext i y; cases y i <;> rfl
    rw [hfun] at h; norm_num at h ⊢; exact h
  have hmono : probEvent (unifProbDist (Fin d → Bool)) (fun y => hammingWeight y < m) ≤
      probEvent (unifProbDist (Fin d → Bool))
        (fun y => (hitCount (fun i (z : Fin d → Bool) => z i) y : ℝ) ≤ (1 / 4 : ℝ) * (d : ℝ)) := by
    refine probEvent_mono _ fun y hy => ?_
    have h4 : (4 * hammingWeight y : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm (hammingWeight y) hy
    change (hammingWeight y : ℝ) ≤ _; linarith
  have hlo := ik10_hoeffding_lower (unifProbDist (Fin d → Bool))
    (fun i (y : Fin d → Bool) => y i) (γ := 1 / 4) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hAll
  have hexp : Real.exp (-2 * (1 / 2 - 1 / 4 : ℝ) ^ 2 * (d : ℝ)) = Real.exp (-(d : ℝ) / 8) := by congr 1; ring
  exact le_trans hmono (hexp ▸ hlo)

private theorem nat_le_two_pow_div20_add_one : ∀ n : Nat, 144 ≤ n → n ≤ 2 ^ (n / 20 + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h256 : n < 256
      · have hq : 7 ≤ n / 20 := by omega
        have hpow : 2 ^ 8 ≤ 2 ^ (n / 20 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 8 = 256 := by norm_num
        omega
      · have hn20 : 144 ≤ n - 20 := by omega
        have ih' := ih (n - 20) (by omega) hn20
        have hq : (n - 20) / 20 + 1 = n / 20 := by omega
        rw [hq] at ih'
        rw [Nat.pow_succ, Nat.mul_two]
        omega

private theorem k_mul_exp_le_inv_two_pow {k n : Nat} (hn : 144 ≤ n) (hk : k ≤ n) :
    (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) ≤ ((2 : ℝ) ^ (n / 20))⁻¹ := by
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (n / 20 + 1) := by
    exact_mod_cast nat_le_two_pow_div20_add_one n hn
  have he2 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n / 20) := by positivity
  have hprod : (n : ℝ) * (2 : ℝ) ^ (n / 20) ≤ Real.exp ((n - 1 : ℝ) / 8) := by
    have hpow : (2 : ℝ) ^ (2 * (n / 20) + 1) ≤ Real.exp ((2 * (n / 20) + 1 : Nat) : ℝ) := by
      calc (2 : ℝ) ^ (2 * (n / 20) + 1)
          ≤ (Real.exp 1) ^ (2 * (n / 20) + 1) := pow_le_pow_left₀ (by norm_num) he2 _
        _ = Real.exp (((2 * (n / 20) + 1 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((2 * (n / 20) + 1 : Nat) : ℝ) := by ring_nf
    have harg : ((2 * (n / 20) + 1 : Nat) : ℝ) ≤ (n - 1 : ℝ) / 8 := by
      have h8 : 8 * (2 * (n / 20) + 1) + 1 ≤ n := by omega
      have h8r : (8 : ℝ) * ((2 * (n / 20) + 1 : Nat) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h8
      linarith
    calc (n : ℝ) * (2 : ℝ) ^ (n / 20)
        ≤ (2 : ℝ) ^ (n / 20 + 1) * (2 : ℝ) ^ (n / 20) :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = (2 : ℝ) ^ (2 * (n / 20) + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ Real.exp ((2 * (n / 20) + 1 : Nat) : ℝ) := hpow
      _ ≤ Real.exp ((n - 1 : ℝ) / 8) := Real.exp_le_exp.mpr harg
  have hdiv : (n : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) ≤ ((2 : ℝ) ^ (n / 20))⁻¹ := by
    have h1 : (n : ℝ) * (Real.exp ((n - 1 : ℝ) / 8))⁻¹ * (2 : ℝ) ^ (n / 20) ≤ 1 := by
      calc (n : ℝ) * (Real.exp ((n - 1 : ℝ) / 8))⁻¹ * (2 : ℝ) ^ (n / 20)
          = ((n : ℝ) * (2 : ℝ) ^ (n / 20)) * (Real.exp ((n - 1 : ℝ) / 8))⁻¹ := by ring
        _ ≤ Real.exp ((n - 1 : ℝ) / 8) * (Real.exp ((n - 1 : ℝ) / 8))⁻¹ :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc (n : ℝ) * Real.exp (-(n - 1 : ℝ) / 8)
        = ((n : ℝ) * (Real.exp ((n - 1 : ℝ) / 8))⁻¹ * (2 : ℝ) ^ (n / 20)) *
            ((2 : ℝ) ^ (n / 20))⁻¹ := by
          rw [show -(n - 1 : ℝ) / 8 = -((n - 1 : ℝ) / 8) by ring, Real.exp_neg]
          field_simp [h2pos.ne']
      _ ≤ 1 * ((2 : ℝ) ^ (n / 20))⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr h2pos).le
      _ = ((2 : ℝ) ^ (n / 20))⁻¹ := one_mul _
  exact le_trans (mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le) hdiv

private def decVert (W S : Nat) (s0 : Fin W) (bs : Fin S → Bool) : Fin W :=
  let v := decBits S bs
  if hv : v < W then ⟨v, hv⟩ else s0

private theorem decVert_encBits {W S : Nat} (s0 : Fin W) (hW : W ≤ 2 ^ S) (v : Fin W) :
    decVert W S s0 (encBits S v.1) = v := by
  have hv2 : v.1 < 2 ^ S := lt_of_lt_of_le v.isLt hW
  simp [decVert, decBits_encBits S v.1 hv2, v.isLt]

private def meQueryOwner (k S : Nat) (hk : 1 ≤ k) (t : Fin ((k - 1) * S + 1)) : Fin k :=
  if ht : t.1 < (k - 1) * S then
    ⟨t.1 / S, by
      have hS0 : 0 < S := by
        by_contra h0; have : S = 0 := by omega
        subst this; simp at ht
      have hdiv : t.1 / S < k - 1 := (Nat.div_lt_iff_lt_mul hS0).mpr ht
      omega⟩
  else ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

private def playerQueries (n m : Nat) (hn : 1 ≤ n)
    (X : Fin n → Bool) (π : InjTuple n n) (c : Fin m → Fin n) (V : Fin n) : Fin m → Fin n :=
  if hm : m ≤ hammingWeight X then dedupSim m n (shiftInj V (takeM X π hm)).1 c
  else fun _ => ⟨0, hn⟩

private theorem playerQueries_avoids {n m : Nat} (hn : 1 ≤ n)
    (X : Fin n → Bool) (π : InjTuple n n) (c : Fin m → Fin n) (V : Fin n)
    (hm : m ≤ hammingWeight X) {j : Fin n} (hj : X j = false) (r : Fin m) :
    playerQueries n m hn X π c V r ≠ finAdd j V := by
  simp only [playerQueries, hm, ↓reduceDIte]
  exact dedupSim_mem_range (shiftInj V (takeM X π hm)).1 c
    (fun s => takeM_avoids_missing X π hm hj V s) r

private theorem me_chunk_bound (m n T : Nat) (hn : 1 ≤ n) :
    let k := max 1 ((4 * T + n - 1) / n)
    m = (n + 3) / 4 → T ≤ k * m := by
  intro k hm
  have h4m : n ≤ 4 * m := by omega
  by_cases hT : T = 0
  · subst hT; exact Nat.zero_le _
  · have hkn : 4 * T ≤ k * n := by
      have hle : (4 * T + n - 1) / n ≤ k := le_max_right _ _
      have hlt : 4 * T + n - 1 < ((4 * T + n - 1) / n + 1) * n := by
        have := Nat.lt_div_mul_add hn (a := 4 * T + n - 1)
        linarith
      have hmul : 4 * T ≤ (4 * T + n - 1) / n * n := by
        rw [Nat.add_mul, Nat.one_mul] at hlt; omega
      exact le_trans hmul (Nat.mul_le_mul_right n hle)
    have h4 : 4 * T ≤ 4 * (k * m) := by
      calc 4 * T ≤ k * n := hkn
        _ ≤ k * (4 * m) := Nat.mul_le_mul_left k h4m
        _ = 4 * (k * m) := by ring
    omega

private def meQueryAdvance {n T W : Nat} (bp : RandomQueryBP n T W) (R : Fin n → Bool)
    (Q : Fin ((n + 3) / 4) → Fin n) (p : Nat) (vIn : Fin W) : Fin W :=
  let m := (n + 3) / 4
  let s0 := min (p * m) T
  let s1 := min ((p + 1) * m) T
  let d := s1 - s0
  have hdm : d ≤ m := by dsimp only [d, s0, s1]; rw [Nat.add_mul, Nat.one_mul]; omega
  bp.runPrefix vIn s0 d (by dsimp only [d, s0, s1]; omega)
    (fun r => Q ⟨r.1, lt_of_lt_of_le r.isLt hdm⟩)
    (fun r => R (Q ⟨r.1, lt_of_lt_of_le r.isLt hdm⟩))

private def meQueryStep {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (R : Fin n → Bool) (V : Fin n)
    (t : Fin ((max 1 ((4 * T + n - 1) / n) - 1) * Nat.clog 2 W + 1))
    (x_i : Fin n → Bool) (r_i : InjTuple n n × (Fin ((n + 3) / 4) → Fin n))
    (pre : Fin t.1 → Bool) : Bool :=
  let m := (n + 3) / 4
  let k := max 1 ((4 * T + n - 1) / n)
  let S := Nat.clog 2 W
  let hk1 : 1 ≤ k := le_max_left _ _
  let p : Fin k := meQueryOwner k S hk1 t
  have hp_mul : p.1 * S ≤ t.1 := by
    dsimp only [p, meQueryOwner]
    split_ifs with ht
    · dsimp only; exact Nat.div_mul_le_self t.1 S
    · have : t.1 < (k - 1) * S + 1 := t.isLt; dsimp only; omega
  let vIn : Fin W := if hp0 : p.1 = 0 then bp.start else
    decVert W S bp.start (fun r : Fin S => pre ⟨(p.1 - 1) * S + r.1, by
      have hp_eq : p.1 = (p.1 - 1) + 1 := by omega
      have hlt : (p.1 - 1) * S + r.1 < p.1 * S := by
        conv_rhs => rw [hp_eq, Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left r.isLt _
      exact lt_of_lt_of_le hlt hp_mul⟩)
  let Q := playerQueries n m hn x_i r_i.1 r_i.2 V
  let vNext := meQueryAdvance bp R Q p.1 vIn
  if ht : t.1 < (k - 1) * S then
    have hS0 : 0 < S := by
      by_contra h0; have hS : S = 0 := by omega
      rw [hS] at ht; simp at ht
    encBits S vNext.1 ⟨t.1 % S, Nat.mod_lt t.1 hS0⟩
  else decide (bp.out vNext = f R)

/-- **Shared `ME_{k,n}` Simulation Protocol (`meQueryBPProtocol`):**
explicit public-coin `(max 1 ⌈4T/n⌉)`-party protocol simulating `bp : RandomQueryBP n T W` against
`f` using public coin `(R : Fin n → Bool, V : Fin n)` distributed as `pubR × unif(Fin n)` and
communication `C = (k - 1) * Nat.clog 2 W + 1` (`Prop 14` uses `pubR = unifProbDist`, while
`Theorem 3` uses balanced weight `⌈n/2⌉ / ⌊n/2⌋` `pubR`). -/
noncomputable def meQueryBPProtocol {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (pubR : ProbDist (Fin n → Bool)) :
    PubCoinProtocol (max 1 ((4 * T + n - 1) / n)) (Fin n → Bool) where
  C := (max 1 ((4 * T + n - 1) / n) - 1) * Nat.clog 2 W + 1
  PubCoin := (Fin n → Bool) × Fin n
  pubCoinNonempty := ⟨⟨fun _ => false, ⟨0, hn⟩⟩⟩
  pubDist := by
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact prodProbDist pubR (unifProbDist (Fin n))
  PrivCoin := fun _ => InjTuple n n × (Fin ((n + 3) / 4) → Fin n)
  privCoinNonempty := fun _ => ⟨⟨⟨id, fun _ _ h => h⟩, fun _ => ⟨0, hn⟩⟩⟩
  coinDist := fun _ => by
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
    exact prodProbDist (unifProbDist (InjTuple n n)) (unifProbDist (Fin ((n + 3) / 4) → Fin n))
  owner := meQueryOwner (max 1 ((4 * T + n - 1) / n)) (Nat.clog 2 W) (le_max_left _ _)
  step := fun rv t x_i r_i pre => meQueryStep hn bp f rv.1 rv.2 t x_i r_i pre
  out := fun _ τ =>
    let k := max 1 ((4 * T + n - 1) / n)
    let S := Nat.clog 2 W
    diracProbDist (τ ⟨(k - 1) * S, Nat.lt_succ_self _⟩)

private def meFlattenQueries {n T : Nat} (hn : 1 ≤ n)
    (qs : Fin (max 1 ((4 * T + n - 1) / n)) → Fin ((n + 3) / 4) → Fin n) : Fin T → Fin n :=
  let m := (n + 3) / 4
  let k := max 1 ((4 * T + n - 1) / n)
  let hTkm : T ≤ k * m := me_chunk_bound m n T hn rfl
  let hm_pos : 0 < m := by dsimp only [m]; omega
  fun t => qs ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr (lt_of_lt_of_le t.isLt hTkm)⟩
    ⟨t.1 % m, Nat.mod_lt t.1 hm_pos⟩

private def mePlayersQueries {n T : Nat} (hn : 1 ≤ n)
    (X : Fin (max 1 ((4 * T + n - 1) / n)) → Fin n → Bool)
    (priv : ∀ _ : Fin (max 1 ((4 * T + n - 1) / n)),
      InjTuple n n × (Fin ((n + 3) / 4) → Fin n))
    (V : Fin n) : Fin (max 1 ((4 * T + n - 1) / n)) → Fin ((n + 3) / 4) → Fin n :=
  let m := (n + 3) / 4
  fun i => playerQueries n m hn (X i) (priv i).1 (priv i).2 V

private theorem evalPrefix_mono {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) :
    ∀ (m₂ m₁ : Nat) (hm₂ : m₂ ≤ prot.C) (hm₁ : m₁ ≤ prot.C) (h12 : m₁ ≤ m₂) (j : Fin m₁),
      prot.evalPrefix x r m₂ hm₂ ⟨j.1, lt_of_lt_of_le j.isLt h12⟩ =
        prot.evalPrefix x r m₁ hm₁ j := by
  intro m₂ m₁ hm₂ hm₁ h12
  induction h12 with
  | refl => intro j; rfl
  | @step b hb ih =>
      intro j
      dsimp only [PrivCoinProtocol.evalPrefix]
      have hcs : (⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hb)⟩ : Fin (b + 1)) =
          (⟨j.1, lt_of_lt_of_le j.isLt hb⟩ : Fin b).castSucc := rfl
      rw [hcs, Fin.snoc_castSucc]
      exact ih (by omega) j

private theorem evalPrefix_last {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) (m : Nat) (hm : m + 1 ≤ prot.C) :
    prot.evalPrefix x r (m + 1) hm (Fin.last m) =
      prot.step ⟨m, hm⟩ (x (prot.owner ⟨m, hm⟩)) (r (prot.owner ⟨m, hm⟩))
        (prot.evalPrefix x r m (Nat.le_of_succ_le hm)) := by
  dsimp only [PrivCoinProtocol.evalPrefix]; exact Fin.snoc_last _ _

private theorem meQueryBP_evalRun_last {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (pubR : ProbDist (Fin n → Bool))
    (R : Fin n → Bool) (V : Fin n)
    (X : Fin (max 1 ((4 * T + n - 1) / n)) → Fin n → Bool)
    (priv : ∀ _ : Fin (max 1 ((4 * T + n - 1) / n)),
      InjTuple n n × (Fin ((n + 3) / 4) → Fin n)) :
    let P := meQueryBPProtocol hn bp f pubR
    let qCat := meFlattenQueries hn (mePlayersQueries hn X priv V)
    (P.fixPub (R, V)).prot.evalRun X priv ⟨(max 1 ((4 * T + n - 1) / n) - 1) * Nat.clog 2 W,
      Nat.lt_succ_self _⟩ = decide (bp.evalStream R qCat = f R) := by
  intro P qCat
  let m := (n + 3) / 4; let k := max 1 ((4 * T + n - 1) / n); let S := Nat.clog 2 W
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hTkm : T ≤ k * m := me_chunk_bound m n T hn rfl
  have hk1 : 1 ≤ k := le_max_left _ _; have h2S : W ≤ 2 ^ S := Nat.le_pow_clog (by norm_num) W
  let qs := mePlayersQueries hn X priv V
  let stateAt : Nat → Fin W := fun p =>
    bp.runPrefix bp.start 0 (min (p * m) T) (by rw [Nat.zero_add]; exact Nat.min_le_right _ _)
      (fun t => qCat ⟨t.1, lt_of_lt_of_le t.isLt (Nat.min_le_right _ _)⟩)
      (fun t => R (qCat ⟨t.1, lt_of_lt_of_le t.isLt (Nat.min_le_right _ _)⟩))
  have hstate0 : stateAt 0 = bp.start := by
    dsimp only [stateAt]
    exact bp.runPrefix_cast bp.start 0 (by simp : min (0 * m) T = 0)
      (by rw [Nat.zero_add]; exact Nat.min_le_right _ _) _ _
  have hstep_run : ∀ (p : Fin k) (vIn : Fin W), vIn = stateAt p.1 →
      meQueryAdvance bp R (qs p) p.1 vIn = stateAt (p.1 + 1) := by
    intro p vIn hv; dsimp only [meQueryAdvance, stateAt]
    have hp1 : (p.1 + 1) * m = p.1 * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have hsum : min (p.1 * m) T + (min ((p.1 + 1) * m) T - min (p.1 * m) T) =
        min ((p.1 + 1) * m) T := by rw [hp1]; omega
    rw [bp.runPrefix_cast bp.start 0 hsum.symm (by rw [Nat.zero_add]; exact Nat.min_le_right _ _),
      bp.runPrefix_add bp.start 0 (min (p.1 * m) T)
        (min ((p.1 + 1) * m) T - min (p.1 * m) T) (by rw [Nat.zero_add, hsum]; exact Nat.min_le_right _ _),
      bp.runPrefix_k_congr _ (Nat.zero_add _).symm]
    have hin : bp.runPrefix bp.start 0 (min (p.1 * m) T)
        (by rw [Nat.zero_add]; exact Nat.min_le_right _ _)
        (fun i => qCat ⟨i.1, _⟩) (fun i => R (qCat ⟨i.1, _⟩)) = vIn := hv.symm
    have hrun_congr : ∀ {v₁ v₂ : Fin W} (_ : v₁ = v₂) {s0 d : Nat} (hd1 hd2 : s0 + d ≤ T)
        {q₁ q₂ : Fin d → Fin n} (_ : q₁ = q₂),
        bp.runPrefix v₁ s0 d hd1 q₁ (fun r => R (q₁ r)) =
          bp.runPrefix v₂ s0 d hd2 q₂ (fun r => R (q₂ r)) := by
      intro v₁ v₂ hv' s0 d hd1 hd2 q₁ q₂ hq; subst hv'; subst hq; rfl
    refine (hrun_congr hin _ _ ?_).symm; funext r
    have hr_lt : min (p.1 * m) T + r.1 < min ((p.1 + 1) * m) T := by have := r.isLt; omega
    have hpm_lt : p.1 * m < T := by
      by_contra hge; have h1 : min (p.1 * m) T = T := min_eq_right (not_lt.mp hge)
      have h2 : min ((p.1 + 1) * m) T = T := min_eq_right (le_trans (not_lt.mp hge)
        (Nat.mul_le_mul_right m (Nat.le_succ _))); omega
    have hs0_eq : min (p.1 * m) T = p.1 * m := min_eq_left hpm_lt.le
    have hr_m : r.1 < m := by
      have : min ((p.1 + 1) * m) T ≤ p.1 * m + m := by rw [hp1]; exact min_le_left _ _
      omega
    have hs0r : min (p.1 * m) T + r.1 = p.1 * m + r.1 := congrArg (· + r.1) hs0_eq
    have hdiv : (min (p.1 * m) T + r.1) / m = p.1 := by
      rw [hs0r, Nat.add_comm, Nat.add_mul_div_right r.1 p.1 hm_pos, Nat.div_eq_of_lt hr_m, Nat.zero_add]
    have hmod : (min (p.1 * m) T + r.1) % m = r.1 := by
      rw [hs0r, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_m]
    dsimp only [qCat, meFlattenQueries]
    exact (congrFun (congrArg qs (Fin.ext hdiv)) _).trans (congrArg (qs p) (Fin.ext hmod))
  have hprefix_inv : ∀ (p : Nat) (hp : p ≤ k - 1) (q : Nat) (hq : q < p) (r : Fin S),
      (P.fixPub (R, V)).prot.evalPrefix X priv (p * S) (by
          have : p * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
          change p * S ≤ (k - 1) * S + 1; omega)
        ⟨q * S + r.1, by
          have : q + 1 ≤ p := hq; have h1 : (q + 1) * S ≤ p * S := Nat.mul_le_mul_right S this
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ = encBits S (stateAt (q + 1)).1 r := by
    intro p
    induction p with
    | zero => intro _ q hq; exact absurd hq (Nat.not_lt_zero q)
    | succ p ih =>
        intro hp q hq r; rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hqp | rfl
        · have hle : p * S ≤ (p + 1) * S := Nat.mul_le_mul_right S (Nat.le_succ p)
          have hmono := evalPrefix_mono (P.fixPub (R, V)).prot X priv ((p + 1) * S) (p * S)
            (by have : (p + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
                change (p + 1) * S ≤ (k - 1) * S + 1; omega)
            (by have : p * S ≤ (k - 1) * S := Nat.mul_le_mul_right S (by omega)
                change p * S ≤ (k - 1) * S + 1; omega) hle
            ⟨q * S + r.1, by
              have h1 : (q + 1) * S ≤ p * S := Nat.mul_le_mul_right S hqp
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
          simpa using hmono.trans (ih (by omega) q hqp r)
        · have hle : q * S + r.1 + 1 ≤ (q + 1) * S := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left r.isLt _
          have hC1 : q * S + r.1 + 1 ≤ (P.fixPub (R, V)).prot.C := by
            have : (q + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
            change q * S + r.1 + 1 ≤ (k - 1) * S + 1; omega
          have hC2 : (q + 1) * S ≤ (P.fixPub (R, V)).prot.C := by
            have : (q + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
            change (q + 1) * S ≤ (k - 1) * S + 1; omega
          have hmono := evalPrefix_mono (P.fixPub (R, V)).prot X priv ((q + 1) * S)
            (q * S + r.1 + 1) hC2 hC1 hle (Fin.last (q * S + r.1))
          have hlast := evalPrefix_last (P.fixPub (R, V)).prot X priv (q * S + r.1) hC1
          have ht_lt : q * S + r.1 < (k - 1) * S := by
            have h1 : (q + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hS0 : 0 < S := Nat.zero_lt_of_lt r.isLt
          have hown : meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩ = ⟨q, by omega⟩ := by
            dsimp only [meQueryOwner]; simp only [ht_lt, ↓reduceDIte]; ext; dsimp only
            rw [Nat.add_comm, Nat.add_mul_div_right r.1 q hS0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hmod : (q * S + r.1) % S = r.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          have ht_lt' : q * S + r.1 < (max 1 ((4 * T + n - 1) / n) - 1) * Nat.clog 2 W := ht_lt
          have hstep_congr : meQueryStep hn bp f R V ⟨q * S + r.1, lt_trans ht_lt (Nat.lt_succ_self _)⟩
              (X (meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩))
              (priv (meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩))
              ((P.fixPub (R, V)).prot.evalPrefix X priv (q * S + r.1)
                (Nat.le_of_lt (lt_trans ht_lt (Nat.lt_succ_self _)))) =
              encBits S (stateAt (q + 1)).1 r := by
            dsimp only [meQueryStep]; simp only [ht_lt', ↓reduceDIte]
            have hown1 : (meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 = q := congrArg Fin.val hown
            have hvin : (if hp0 : (meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 = 0
                then bp.start else decVert W S bp.start (fun r' : Fin S =>
                  ((P.fixPub (R, V)).prot.evalPrefix X priv (q * S + r.1)
                    (Nat.le_of_lt (lt_trans ht_lt (Nat.lt_succ_self _))))
                    ⟨((meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 - 1) * S + r'.1, by
                      have hq_pos : 0 < q := by rw [hown1] at hp0; exact Nat.pos_of_ne_zero hp0
                      have hq1 : q = (q - 1) + 1 := by omega
                      have hlt' : (q - 1) * S + r'.1 < q * S := by
                        conv_rhs => rw [hq1, Nat.add_mul, Nat.one_mul]
                        exact Nat.add_lt_add_left r'.isLt _
                      rw [hown1]; omega⟩)) = stateAt q := by
              by_cases hq0 : q = 0 <;> split_ifs with hp0
              · subst hq0; exact hstate0.symm
              · exfalso; subst hq0; exact hp0 hown1
              · exfalso; exact hq0 (hown1.symm.trans hp0)
              · have hlt_prev : ∀ r' : Fin S,
                    ((meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 - 1) * S + r'.1 < q * S + r.1 := by
                  intro r'; have hq_pos : 0 < q := by rw [hown1] at hp0; exact Nat.pos_of_ne_zero hp0
                  have hq1 : q = (q - 1) + 1 := by omega
                  have hlt' : (q - 1) * S + r'.1 < q * S := by
                    conv_rhs => rw [hq1, Nat.add_mul, Nat.one_mul]
                    exact Nat.add_lt_add_left r'.isLt _
                  rw [hown1]; omega
                have hbits : (fun r' : Fin S => ((P.fixPub (R, V)).prot.evalPrefix X priv
                    (q * S + r.1) (Nat.le_of_lt (lt_trans ht_lt (Nat.lt_succ_self _))))
                      ⟨((meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 - 1) * S + r'.1, hlt_prev r'⟩) =
                    encBits S (stateAt q).1 := by
                  funext r'
                  have hidx_eq : (⟨((meQueryOwner k S hk1 ⟨q * S + r.1, by omega⟩).1 - 1) * S + r'.1,
                      by have hq_pos : 0 < q := by rw [hown1] at hp0; exact Nat.pos_of_ne_zero hp0
                         have hq1 : q = (q - 1) + 1 := by omega
                         have hlt' : (q - 1) * S + r'.1 < q * S := by
                           conv_rhs => rw [hq1, Nat.add_mul, Nat.one_mul]
                           exact Nat.add_lt_add_left r'.isLt _
                         rw [hown1]; omega⟩ : Fin (q * S + r.1)) =
                      ⟨(q - 1) * S + r'.1, by
                        have hq1 : q = (q - 1) + 1 := by omega
                        have hlt' : (q - 1) * S + r'.1 < q * S := by
                          conv_rhs => rw [hq1, Nat.add_mul, Nat.one_mul]
                          exact Nat.add_lt_add_left r'.isLt _
                        omega⟩ := Fin.ext (by dsimp only; rw [hown1])
                  have hq_sub : q - 1 + 1 = q := by omega
                  have hmono' := evalPrefix_mono (P.fixPub (R, V)).prot X priv (q * S + r.1) (q * S)
                    (Nat.le_of_lt (lt_trans ht_lt (Nat.lt_succ_self _))) (by
                      have : q * S ≤ (k - 1) * S := Nat.mul_le_mul_right S (by omega)
                      change q * S ≤ (k - 1) * S + 1; omega)
                    (Nat.le_add_right (q * S) r.1) ⟨(q - 1) * S + r'.1, by
                      have : q = (q - 1) + 1 := by omega
                      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
                      exact Nat.add_lt_add_left r'.isLt _⟩
                  exact (congrArg _ hidx_eq).trans (hmono'.trans
                    ((ih (by omega) (q - 1) (by omega) r').trans
                      (congrArg (fun x => encBits S (stateAt x).1 r') hq_sub)))
                rw [hbits]; exact decVert_encBits bp.start h2S (stateAt q)
            rw [hvin, hown]
            have hadv : meQueryAdvance bp R (qs ⟨q, by omega⟩) q (stateAt q) = stateAt (q + 1) :=
              hstep_run ⟨q, by omega⟩ (stateAt q) rfl
            change encBits S (meQueryAdvance bp R (qs ⟨q, by omega⟩) q (stateAt q)).1
              ⟨(q * S + r.1) % S, _⟩ = encBits S (stateAt (q + 1)).1 r
            rw [hadv]; congr 1; exact Fin.ext hmod
          have hfin_eq : (⟨q * S + r.1, by
              have h1 : (q + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S hp
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin ((q + 1) * S)) =
              ⟨(Fin.last (q * S + r.1)).1, by rw [Fin.val_last]; exact hle⟩ :=
            Fin.ext (Fin.val_last _).symm
          exact (congrArg _ hfin_eq).trans (hmono.trans (hlast.trans hstep_congr))
  have hlastC := evalPrefix_last (P.fixPub (R, V)).prot X priv ((k - 1) * S)
    (le_rfl : (k - 1) * S + 1 ≤ (P.fixPub (R, V)).prot.C)
  have hfin_last : (⟨(k - 1) * S, Nat.lt_succ_self _⟩ : Fin (P.fixPub (R, V)).prot.C) =
      Fin.last ((k - 1) * S) := Fin.ext (Fin.val_last _).symm
  rw [show (P.fixPub (R, V)).prot.evalRun X priv ⟨(k - 1) * S, Nat.lt_succ_self _⟩ =
    (P.fixPub (R, V)).prot.evalPrefix X priv ((k - 1) * S + 1) le_rfl (Fin.last ((k - 1) * S)) from
    congrArg (fun idx => (P.fixPub (R, V)).prot.evalRun X priv idx) hfin_last, hlastC]
  change meQueryStep hn bp f R V ⟨(k - 1) * S, Nat.lt_succ_self _⟩
      (X (meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩))
      (priv (meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩))
      ((P.fixPub (R, V)).prot.evalPrefix X priv ((k - 1) * S) (Nat.le_succ _)) = _
  dsimp only [meQueryStep]
  have hnot_lt : ¬ ((k - 1) * S < (k - 1) * S) := Nat.lt_irrefl _
  rw [dite_eq_right_of_eq_false (eq_false hnot_lt :
      ((k - 1) * S < (max 1 ((4 * T + n - 1) / n) - 1) * Nat.clog 2 W) = False)]
  have hown_last : meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩ =
      ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ := by
    dsimp only [meQueryOwner]; simp only [hnot_lt, ↓reduceDIte]
  have hown_last1 : (meQueryOwner (max 1 ((4 * T + n - 1) / n)) (Nat.clog 2 W) hk1
      ⟨(k - 1) * S, Nat.lt_succ_self _⟩).1 = k - 1 := congrArg Fin.val hown_last
  have hfin_end : ∀ (vIn : Fin W), vIn = stateAt (k - 1) →
      decide (bp.out (meQueryAdvance bp R
        (playerQueries n ((n + 3) / 4) hn (X (meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩))
          (priv (meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩)).1
          (priv (meQueryOwner k S hk1 ⟨(k - 1) * S, Nat.lt_succ_self _⟩)).2 V)
        (meQueryOwner (max 1 ((4 * T + n - 1) / n)) (Nat.clog 2 W) hk1
          ⟨(k - 1) * S, Nat.lt_succ_self _⟩).1 vIn) = f R) = decide (bp.evalStream R qCat = f R) := by
    intro vIn hv; rw [hv, hown_last]; dsimp only [qs] at hstep_run
    have hadv_last : meQueryAdvance bp R
        (mePlayersQueries hn X priv V ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩)
        (k - 1) (stateAt (k - 1)) = stateAt k := by
      have hk_eq : (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).1 + 1 = k := by dsimp only; omega
      simpa [hk_eq] using hstep_run ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ (stateAt (k - 1)) rfl
    change decide (bp.out (meQueryAdvance bp R
      (mePlayersQueries hn X priv V ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩)
      (k - 1) (stateAt (k - 1))) = f R) = decide (bp.evalStream R qCat = f R)
    rw [hadv_last, bp.evalStream_eq_runPrefix]
    have hst_T : stateAt k = bp.runPrefix bp.start 0 T (by omega) qCat (fun t => R (qCat t)) := by
      dsimp only [stateAt]
      rw [bp.runPrefix_cast bp.start 0 (min_eq_right hTkm) (by rw [Nat.zero_add]; exact Nat.min_le_right _ _)]
    rw [hst_T]
  by_cases hk0 : k - 1 = 0 <;> split_ifs with hp0
  · exact hfin_end bp.start (by rw [hk0]; exact hstate0.symm)
  · exfalso; exact hp0 (hown_last1.trans hk0)
  · exfalso; exact hk0 (hown_last1.symm.trans hp0)
  · by_cases hS0 : S = 0
    · have hW1 : W ≤ 1 := by simpa [hS0] using h2S
      exact hfin_end _ (@Subsingleton.elim _ ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩ _ _)
    · have hdec_arg : ∀ (fn : Fin (Nat.clog 2 W) → Bool),
          (∀ r' : Fin (Nat.clog 2 W), fn r' = encBits S (stateAt (k - 1)).1 r') →
          decVert W (Nat.clog 2 W) bp.start fn = stateAt (k - 1) := by
        intro fn hfn; rw [show fn = encBits S (stateAt (k - 1)).1 from funext hfn]
        exact decVert_encBits bp.start h2S (stateAt (k - 1))
      refine hfin_end _ (hdec_arg _ fun r' => ?_)
      have hk_sub : k - 1 - 1 + 1 = k - 1 := by omega
      have ihk := hprefix_inv (k - 1) le_rfl (k - 1 - 1) (by omega) r'
      have hidx_eq : (⟨((meQueryOwner (max 1 ((4 * T + n - 1) / n)) (Nat.clog 2 W) hk1
          ⟨(k - 1) * S, Nat.lt_succ_self _⟩).1 - 1) * Nat.clog 2 W + r'.1, by
            have hk1' : k - 1 = (k - 1 - 1) + 1 := by omega
            have hlt' : (k - 1 - 1) * S + r'.1 < (k - 1) * S := by
              conv_rhs => rw [hk1', Nat.add_mul, Nat.one_mul]
              exact Nat.add_lt_add_left r'.isLt _
            rw [hown_last1]; exact hlt'⟩ : Fin ((k - 1) * S)) =
          ⟨(k - 1 - 1) * S + r'.1, by
            have hk1' : k - 1 = (k - 1 - 1) + 1 := by omega
            conv_rhs => rw [hk1', Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left r'.isLt _⟩ :=
        Fin.ext (by dsimp only; rw [hown_last1])
      exact ((congrArg ((P.fixPub (R, V)).prot.evalPrefix X priv ((k - 1) * S) (Nat.le_succ _))
        hidx_eq).trans ihk).trans (congrArg (fun x => encBits S (stateAt x).1 r') hk_sub)

private theorem unif_pi_eq {k : Nat} (α : Type*) [Fintype α] [Nonempty α] :
    unifProbDist (Fin k → α) = piProbDist (fun _ : Fin k => α) (fun _ => unifProbDist α) := by
  ext x; simp [unifProbDist, piProbDist, Finset.prod_const, inv_pow]

private theorem probEvent_pi_forall_eq {k : Nat} (α : Fin k → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) (E : ∀ i, α i → Prop) [∀ i, DecidablePred (E i)] :
    probEvent (piProbDist α D) (fun x => ∀ i, E i (x i)) = ∏ i : Fin k, probEvent (D i) (E i) := by
  unfold probEvent piProbDist; dsimp only
  have hterm : ∀ x : (∀ i, α i), (if ∀ i, E i (x i) then ∏ i : Fin k, (D i).p (x i) else 0) =
      ∏ i : Fin k, if E i (x i) then (D i).p (x i) else 0 := fun x => by
    split_ifs with hx
    · exact Finset.prod_congr rfl fun i _ => by simp [hx i]
    · push Not at hx; rcases hx with ⟨i₀, hi₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]; exact (Fintype.prod_sum fun i a => if E i a then (D i).p a else 0).symm

private theorem probEvent_pi_coord_eq {k : Nat} (α : Fin k → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) (i₀ : Fin k) (E : α i₀ → Prop) [DecidablePred (E)] :
    probEvent (piProbDist α D) (fun x => E (x i₀)) = probEvent (D i₀) E := by
  classical
  let E' : ∀ i, α i → Prop := fun i a => if h : i = i₀ then E (h ▸ a) else True
  have hiff : ∀ x : (∀ i, α i), E (x i₀) ↔ ∀ i, E' i (x i) := fun x => by
    constructor
    · intro hx i; by_cases h : i = i₀
      · subst h; simp [E', hx]
      · simp [E', h]
    · intro h; simpa [E'] using h i₀
  calc probEvent (piProbDist α D) (fun x => E (x i₀))
      = probEvent (piProbDist α D) (fun x => ∀ i, E' i (x i)) := by
          unfold probEvent; exact Finset.sum_congr rfl fun x _ => by simp [hiff x]
    _ = ∏ i : Fin k, probEvent (D i) (E' i) := probEvent_pi_forall_eq α D E'
    _ = probEvent (D i₀) (E' i₀) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrest : ∏ i ∈ Finset.univ.erase i₀, probEvent (D i) (E' i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              unfold probEvent; simp [E', hne, (D i).sum_one]
          rw [hrest, mul_one]
    _ = probEvent (D i₀) E := by unfold probEvent; simp [E']

private theorem probEvent_pi_exists_le {k : Nat} (α : Fin k → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) (E : ∀ i, α i → Prop) [∀ i, DecidablePred (E i)] :
    probEvent (piProbDist α D) (fun x => ∃ i, E i (x i)) ≤ ∑ i : Fin k, probEvent (D i) (E i) := by
  have hstep : probEvent (piProbDist α D) (fun x => ∃ i, E i (x i)) ≤
      ∑ i : Fin k, probEvent (piProbDist α D) (fun x => E i (x i)) := by
    unfold probEvent; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · rcases hx with ⟨i₀, hi₀⟩
      calc (piProbDist α D).p x = if E i₀ (x i₀) then (piProbDist α D).p x else 0 := by simp [hi₀]
        _ ≤ ∑ i : Fin k, if E i (x i) then (piProbDist α D).p x else 0 := Finset.single_le_sum
              (f := fun i : Fin k => if E i (x i) then (piProbDist α D).p x else 0)
              (fun i _ => by split_ifs; exact (piProbDist α D).nonneg x; exact le_rfl) (Finset.mem_univ i₀)
    · exact Finset.sum_nonneg fun i _ => by split_ifs; exact (piProbDist α D).nonneg x; exact le_rfl
  exact le_trans hstep (Finset.sum_le_sum fun i _ => le_of_eq (probEvent_pi_coord_eq α D i (E i)))

private theorem meQueryBP_evalOutDist_p {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (pubR : ProbDist (Fin n → Bool)) (R : Fin n → Bool) (V : Fin n)
    (X : Fin (max 1 ((4 * T + n - 1) / n)) → Fin n → Bool) (b : Bool) :
    let P := meQueryBPProtocol hn bp f pubR
    ((P.fixPub (R, V)).evalOutDist X).p b = probEvent (piProbDist P.PrivCoin P.coinDist) (fun priv =>
      decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = b) := by
  intro P; rw [PrivProtocolWithOut.evalOutDist, PrivCoinProtocol.transcriptDist, bindProbDist_mapProbDist]
  unfold bindProbDist probEvent; dsimp only [P, meQueryBPProtocol, PubCoinProtocol.fixPub]
  refine Finset.sum_congr rfl fun priv _ => ?_
  have hlast := meQueryBP_evalRun_last hn bp f pubR R V X priv
  dsimp only [meQueryBPProtocol, PubCoinProtocol.fixPub] at hlast ⊢
  rw [hlast]; unfold diracProbDist; dsimp only
  by_cases h : decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = b
  · simp [h]; rfl
  · simp [h, Ne.symm h]

private theorem prod_univ_nonneg_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : ∏ i, f i ≤ ∏ i, g i := by
  have hmem : ∀ s : Finset ι, 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact ⟨mul_nonneg (hf0 a) ih.1, mul_le_mul (hfg a) ih.2 ih.1 (le_trans (hf0 a) (hfg a))⟩
  exact (hmem Finset.univ).2

private theorem probEvent_playerQueries_eq {n m : Nat} (hn : 1 ≤ n) (hmn : m ≤ n) (V : Fin n)
    (q : Fin m → Fin n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
    let DX := unifProbDist (Fin n → Bool)
    let DP := prodProbDist (unifProbDist (InjTuple n n)) (unifProbDist (Fin m → Fin n))
    probEvent (prodProbDist DX DP) (fun xp =>
        m ≤ hammingWeight xp.1 ∧ playerQueries n m hn xp.1 xp.2.1 xp.2.2 V = q) ≤
      ((n : ℝ) ^ m)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
  have : Nonempty (InjTuple m n) := nonempty_injTuple hmn; intro DX DP
  let Dxp := prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (InjTuple n n))
  have hdecomp : probEvent (prodProbDist DX DP) (fun xp =>
        m ≤ hammingWeight xp.1 ∧ playerQueries n m hn xp.1 xp.2.1 xp.2.2 V = q) =
      ∑ g : InjTuple m n,
        probEvent Dxp (fun pr => ∃ hm : m ≤ hammingWeight pr.1, shiftInj V (takeM pr.1 pr.2 hm) = g) *
          probEvent (unifProbDist (Fin m → Fin n)) (fun c => dedupSim m n g.1 c = q) := by
    conv_lhs => dsimp only [DX, DP]; unfold probEvent prodProbDist; dsimp only
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hswap : ∀ x : Fin n → Bool,
        (∑ π : InjTuple n n, ∑ c : Fin m → Fin n,
          if m ≤ hammingWeight x ∧ playerQueries n m hn x π c V = q then
            (unifProbDist (Fin n → Bool)).p x *
              ((unifProbDist (InjTuple n n)).p π * (unifProbDist (Fin m → Fin n)).p c) else 0) =
        ∑ g : InjTuple m n, ∑ π : InjTuple n n, ∑ c : Fin m → Fin n,
          (if ∃ hm : m ≤ hammingWeight x, shiftInj V (takeM x π hm) = g then
              (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
            (if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0) := by
      intro x
      by_cases hm : m ≤ hammingWeight x
      · have hiff : ∀ π g, (∃ hm' : m ≤ hammingWeight x, shiftInj V (takeM x π hm') = g) ↔
            shiftInj V (takeM x π hm) = g := fun π g => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm, h⟩⟩
        calc (∑ π : InjTuple n n, ∑ c : Fin m → Fin n,
              if m ≤ hammingWeight x ∧ playerQueries n m hn x π c V = q then
                (unifProbDist (Fin n → Bool)).p x *
                  ((unifProbDist (InjTuple n n)).p π * (unifProbDist (Fin m → Fin n)).p c) else 0)
            = ∑ π : InjTuple n n, ∑ c : Fin m → Fin n, ∑ g : InjTuple m n,
                (if shiftInj V (takeM x π hm) = g then
                    (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
                  (if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0) := by
                refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_eq_single (shiftInj V (takeM x π hm))]
                · simp only [hm, playerQueries, ↓reduceDIte, true_and]; split_ifs <;> ring
                · intro g _ hne; simp [hne.symm]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
          _ = ∑ π : InjTuple n n, ∑ g : InjTuple m n, ∑ c : Fin m → Fin n,
                (if shiftInj V (takeM x π hm) = g then
                    (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
                  (if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ g : InjTuple m n, ∑ π : InjTuple n n, ∑ c : Fin m → Fin n,
                (if ∃ hm' : m ≤ hammingWeight x, shiftInj V (takeM x π hm') = g then
                    (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
                  (if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_
                exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun c _ => by simp only [hiff π g]
      · simp only [hm, false_and, ↓reduceIte, Finset.sum_const_zero]
        symm; exact Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun π _ =>
          Finset.sum_eq_zero fun c _ => by simp [hm]
    rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hswap x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hsplit : (∑ x : Fin n → Bool, ∑ π : InjTuple n n, ∑ c : Fin m → Fin n,
        (if ∃ hm : m ≤ hammingWeight x, shiftInj V (takeM x π hm) = g then
            (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
          (if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0)) =
        (∑ x : Fin n → Bool, ∑ π : InjTuple n n,
          if ∃ hm : m ≤ hammingWeight x, shiftInj V (takeM x π hm) = g then
            (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) *
          ∑ c : Fin m → Fin n,
            if dedupSim m n g.1 c = q then (unifProbDist (Fin m → Fin n)).p c else 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hfold : (∑ x : Fin n → Bool, ∑ π : InjTuple n n,
        if ∃ hm : m ≤ hammingWeight x, shiftInj V (takeM x π hm) = g then
          (unifProbDist (Fin n → Bool)).p x * (unifProbDist (InjTuple n n)).p π else 0) =
        ∑ pr : (Fin n → Bool) × InjTuple n n,
          if ∃ hm : m ≤ hammingWeight pr.1, shiftInj V (takeM pr.1 pr.2 hm) = g then
            (unifProbDist (Fin n → Bool)).p pr.1 * (unifProbDist (InjTuple n n)).p pr.2 else 0 :=
      (Fintype.sum_prod_type fun pr : (Fin n → Bool) × InjTuple n n =>
        if ∃ hm : m ≤ hammingWeight pr.1, shiftInj V (takeM pr.1 pr.2 hm) = g then
          (unifProbDist (Fin n → Bool)).p pr.1 * (unifProbDist (InjTuple n n)).p pr.2 else 0).symm
    rw [hsplit, hfold]; rfl
  rw [hdecomp]
  have hterm_eq : ∀ g : InjTuple m n,
      probEvent Dxp (fun pr => ∃ hm : m ≤ hammingWeight pr.1, shiftInj V (takeM pr.1 pr.2 hm) = g) =
        (Fintype.card (InjTuple m n) : ℝ)⁻¹ *
          probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) :=
    fun g => uniform_shifted_takeM hn hmn V g
  simp_rw [hterm_eq]
  have hfactor : (∑ g : InjTuple m n,
      ((Fintype.card (InjTuple m n) : ℝ)⁻¹ *
        probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x)) *
        probEvent (unifProbDist (Fin m → Fin n)) (fun c => dedupSim m n g.1 c = q)) =
      probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) *
        probEvent (prodProbDist (unifProbDist (InjTuple m n)) (unifProbDist (Fin m → Fin n)))
          (fun pr => dedupSim m n pr.1.1 pr.2 = q) := by
    let P_x := probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x)
    let invG := (Fintype.card (InjTuple m n) : ℝ)⁻¹
    calc ∑ g : InjTuple m n, (invG * P_x) *
          probEvent (unifProbDist (Fin m → Fin n)) (fun c => dedupSim m n g.1 c = q)
        = P_x * ∑ g : InjTuple m n, invG *
            probEvent (unifProbDist (Fin m → Fin n)) (fun c => dedupSim m n g.1 c = q) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
      _ = P_x * probEvent (prodProbDist (unifProbDist (InjTuple m n)) (unifProbDist (Fin m → Fin n)))
            (fun pr => dedupSim m n pr.1.1 pr.2 = q) := by
            congr 1; unfold probEvent prodProbDist unifProbDist; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun g _ => ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by by_cases h : dedupSim m n g.1 c = q <;> simp [h, invG]
  rw [hfactor, probEvent_dedupSim_eq hn hmn q]
  calc probEvent (unifProbDist (Fin n → Bool)) (fun x => m ≤ hammingWeight x) * ((n : ℝ) ^ m)⁻¹
      ≤ 1 * ((n : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_right (probEvent_le_one _ _) (by positivity)
    _ = ((n : ℝ) ^ m)⁻¹ := one_mul _

private theorem meFlattenQueries_evalStream_le {n T W : Nat} (hn : 1 ≤ n)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool) (R : Fin n → Bool) {δ : ℝ}
    (hcomp : bp.ComputesWithError hn f δ) :
    let m := (n + 3) / 4
    let k := max 1 ((4 * T + n - 1) / n)
    ∑ qs : Fin k → Fin m → Fin n,
      (if bp.evalStream R (meFlattenQueries hn qs) ≠ f R then ((n : ℝ) ^ (k * m))⁻¹ else 0) ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; intro m k
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hTkm : T ≤ k * m := me_chunk_bound m n T hn rfl
  let eKM : (Fin k → Fin m → Fin n) ≃ (Fin (k * m) → Fin n) :=
    { toFun := fun qs i => qs ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr i.isLt⟩ ⟨i.1 % m, Nat.mod_lt i.1 hm_pos⟩
      invFun := fun ql a b => ql ⟨a.1 * m + b.1, by
        have h1 : (a.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
      left_inv := fun qs => by
        funext a b; dsimp only
        have hdiv : (a.1 * m + b.1) / m = a.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right b.1 a.1 hm_pos, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
        have hmod : (a.1 * m + b.1) % m = b.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        simp only [hdiv, hmod]
      right_inv := fun ql => by
        funext i; dsimp only; congr 1; ext; dsimp only; rw [Nat.mul_comm (i.1 / m) m, Nat.div_add_mod] }
  let eSplit : (Fin (k * m) → Fin n) ≃ (Fin T → Fin n) × (Fin (k * m - T) → Fin n) :=
    { toFun := fun ql => (fun t => ql ⟨t.1, lt_of_lt_of_le t.isLt hTkm⟩, fun r => ql ⟨T + r.1, by omega⟩)
      invFun := fun pr i => if h : i.1 < T then pr.1 ⟨i.1, h⟩ else pr.2 ⟨i.1 - T, by omega⟩
      left_inv := fun ql => by
        funext i; by_cases h : i.1 < T
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      right_inv := fun ⟨q1, q2⟩ => by
        ext i
        · simp [i.isLt]
        · simp [show ¬ (T + i.1 < T) by omega] }
  have hsum : (∑ qs : Fin k → Fin m → Fin n,
      if bp.evalStream R (meFlattenQueries hn qs) ≠ f R then ((n : ℝ) ^ (k * m))⁻¹ else 0) =
      probEvent (unifProbDist (Fin T → Fin n)) (fun qShort => bp.evalStream R qShort ≠ f R) := by
    rw [Fintype.sum_equiv (eKM.trans eSplit) _ (fun pr : (Fin T → Fin n) × (Fin (k * m - T) → Fin n) =>
        if bp.evalStream R pr.1 ≠ f R then ((n : ℝ) ^ (k * m))⁻¹ else 0)
        (fun _ => by dsimp only [meFlattenQueries, eKM, eSplit]; rfl), Fintype.sum_prod_type]
    unfold probEvent unifProbDist; dsimp only; refine Finset.sum_congr rfl fun qShort _ => ?_
    have hpow : (n : ℝ) ^ (k * m) = (n : ℝ) ^ (k * m - T) * (n : ℝ) ^ T := by rw [← pow_add]; congr 1; omega
    have hne1 : (n : ℝ) ^ (k * m - T) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    have hne2 : (n : ℝ) ^ T ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    by_cases hq : bp.evalStream R qShort = f R
    · rw [Finset.sum_eq_zero fun _ _ => by simp [hq]]; simp [hq]
    · have hconst : (∑ _ : Fin (k * m - T) → Fin n,
          if bp.evalStream R qShort ≠ f R then ((n : ℝ) ^ (k * m))⁻¹ else 0) =
          (n : ℝ) ^ (k * m - T) * ((n : ℝ) ^ (k * m))⁻¹ := by
        calc (∑ _ : Fin (k * m - T) → Fin n,
              if bp.evalStream R qShort ≠ f R then ((n : ℝ) ^ (k * m))⁻¹ else 0)
            = ∑ _ : Fin (k * m - T) → Fin n, ((n : ℝ) ^ (k * m))⁻¹ := Finset.sum_congr rfl fun _ _ => by simp [hq]
          _ = (n : ℝ) ^ (k * m - T) * ((n : ℝ) ^ (k * m))⁻¹ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
      have hrhs : (if bp.evalStream R qShort ≠ f R then
          (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ else 0) = ((n : ℝ) ^ T)⁻¹ := by
        simp [hq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hconst, hrhs, hpow]; field_simp [hne1, hne2]
  rw [hsum]; exact hcomp R

/-- **General `ME_{k,n}` Error Bound Under `B = 1` (`prop14_err1_bound`):**
for any public-coin `R` distribution `pubR` on `Fin n → Bool`, `meQueryBPProtocol hn bp f pubR`
errs on `meMultiDist1 k n` with probability at most `δ + k * exp(-(n - 1) / 8)`. -/
theorem prop14_err1_bound {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (pubR : ProbDist (Fin n → Bool)) {δ : ℝ}
    (hcomp : bp.ComputesWithError hn f δ) :
    let P := meQueryBPProtocol hn bp f pubR
    let k := max 1 ((4 * T + n - 1) / n)
    meMultiErr₁ P ≤ δ + (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
  intro P k; let m := (n + 3) / 4; have hmn : m ≤ n := by dsimp only [m]; omega
  let DX := unifProbDist (Fin n → Bool)
  let DP := prodProbDist (unifProbDist (InjTuple n n)) (unifProbDist (Fin m → Fin n))
  have he1_fail : probEvent (meMultiDist1 k n) (fun X => ∃ i : Fin k, hammingWeight (X i) < m) ≤
      (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by
    rw [meMultiDist1, unif_pi_eq]
    have hun := probEvent_pi_exists_le (fun _ : Fin k => Fin n → Bool)
      (fun _ => unifProbDist (Fin n → Bool)) (fun _ x => hammingWeight x < m)
    have htail : probEvent (unifProbDist (Fin n → Bool)) (fun x => hammingWeight x < m) ≤
        Real.exp (-(n - 1 : ℝ) / 8) := by
      have hm_le : ∀ w : Nat, w < m → 4 * w ≤ n := fun w hw => by dsimp only [m] at hw; omega
      exact le_trans (hammingWeight_tail_le hm_le) (Real.exp_le_exp.mpr (by linarith))
    calc probEvent (piProbDist (fun _ : Fin k => Fin n → Bool) (fun _ => unifProbDist (Fin n → Bool)))
          (fun X => ∃ i, hammingWeight (X i) < m)
        ≤ ∑ _i : Fin k, probEvent (unifProbDist (Fin n → Bool)) (fun x => hammingWeight x < m) := hun
      _ ≤ ∑ _i : Fin k, Real.exp (-(n - 1 : ℝ) / 8) := Finset.sum_le_sum fun _ _ => htail
      _ = (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hgood_R : ∀ (R : Fin n → Bool) (V : Fin n),
      ∑ X : Fin k → Fin n → Bool, (meMultiDist1 k n).p X *
        probEvent (piProbDist P.PrivCoin P.coinDist) (fun priv =>
          (∀ i : Fin k, m ≤ hammingWeight (X i)) ∧
            bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) ≠ f R) ≤ δ := by
    intro R V
    let Dpair := prodProbDist (piProbDist (fun _ : Fin k => Fin n → Bool) (fun _ => DX))
      (piProbDist (fun _ : Fin k => InjTuple n n × (Fin m → Fin n)) (fun _ => DP))
    let eXP : ((Fin k → Fin n → Bool) × (∀ _ : Fin k, InjTuple n n × (Fin m → Fin n))) ≃
        (∀ _ : Fin k, (Fin n → Bool) × (InjTuple n n × (Fin m → Fin n))) :=
      ⟨fun pr i => (pr.1 i, pr.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
        fun _ => rfl, fun _ => rfl⟩
    have hD_eq : ∀ qs : Fin k → Fin m → Fin n,
        probEvent Dpair (fun pr => (∀ i, m ≤ hammingWeight (pr.1 i)) ∧
            mePlayersQueries hn pr.1 pr.2 V = qs) ≤ ((n : ℝ) ^ (k * m))⁻¹ := fun qs => by
      have hsplit : probEvent Dpair (fun pr => (∀ i, m ≤ hammingWeight (pr.1 i)) ∧
            mePlayersQueries hn pr.1 pr.2 V = qs) =
          probEvent (piProbDist (fun _ : Fin k => (Fin n → Bool) × (InjTuple n n × (Fin m → Fin n)))
              (fun _ => prodProbDist DX DP))
            (fun f => ∀ i : Fin k, m ≤ hammingWeight (f i).1 ∧
              playerQueries n m hn (f i).1 (f i).2.1 (f i).2.2 V = qs i) := by
        unfold probEvent Dpair prodProbDist piProbDist; dsimp only
        rw [Fintype.sum_equiv eXP _ _ fun pr => ?_]
        have hmass : (∏ i : Fin k, DX.p (pr.1 i)) * ∏ i : Fin k, DP.p (pr.2 i) =
            ∏ i : Fin k, DX.p (pr.1 i) * DP.p (pr.2 i) := Finset.prod_mul_distrib.symm
        have hiff : ((∀ i, m ≤ hammingWeight (pr.1 i)) ∧ mePlayersQueries hn pr.1 pr.2 V = qs) ↔
            ∀ i : Fin k, m ≤ hammingWeight (pr.1 i) ∧
              playerQueries n m hn (pr.1 i) (pr.2 i).1 (pr.2 i).2 V = qs i :=
          ⟨fun ⟨hm, hq⟩ i => ⟨hm i, congrFun hq i⟩, fun hall => ⟨fun i => (hall i).1, funext fun i => (hall i).2⟩⟩
        simp only [hiff, hmass]; rfl
      rw [hsplit, probEvent_pi_forall_eq (fun _ : Fin k => (Fin n → Bool) × (InjTuple n n × (Fin m → Fin n)))
        (fun _ => prodProbDist DX DP)
        (fun i x => m ≤ hammingWeight x.1 ∧ playerQueries n m hn x.1 x.2.1 x.2.2 V = qs i)]
      calc ∏ i : Fin k, probEvent (prodProbDist DX DP) (fun xp =>
              m ≤ hammingWeight xp.1 ∧ playerQueries n m hn xp.1 xp.2.1 xp.2.2 V = qs i)
          ≤ ∏ _i : Fin k, ((n : ℝ) ^ m)⁻¹ := prod_univ_nonneg_le _ _ (fun _ => probEvent_nonneg _ _)
              fun i => probEvent_playerQueries_eq hn hmn V (qs i)
        _ = ((n : ℝ) ^ (k * m))⁻¹ := by
              rw [Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul, mul_comm k m]
    have hev_eq : (∑ X : Fin k → Fin n → Bool, (meMultiDist1 k n).p X *
        probEvent (piProbDist P.PrivCoin P.coinDist) (fun priv =>
          (∀ i : Fin k, m ≤ hammingWeight (X i)) ∧
            bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) ≠ f R)) ≤
        probEvent Dpair (fun pr => (∀ i, m ≤ hammingWeight (pr.1 i)) ∧
          bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn pr.1 pr.2 V)) ≠ f R) := by
      unfold probEvent Dpair prodProbDist; dsimp only [P, meQueryBPProtocol, DX, DP, m]
      rw [Fintype.sum_prod_type]; refine Finset.sum_le_sum fun X _ => ?_
      rw [meMultiDist1, unif_pi_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun priv _ => ?_
      by_cases h1 : ∀ i, (n + 3) / 4 ≤ hammingWeight (X i)
      · by_cases h2 : bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) ≠ f R
        · simp only [eq_true (And.intro h1 h2), ↓reduceIte]; exact le_rfl
        · simp [h1, h2]
      · simp [h1]
    have hsum_qs : probEvent Dpair (fun pr => (∀ i, m ≤ hammingWeight (pr.1 i)) ∧
          bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn pr.1 pr.2 V)) ≠ f R) ≤
        ∑ qs : Fin k → Fin m → Fin n,
          if bp.evalStream R (meFlattenQueries hn qs) ≠ f R then
            probEvent Dpair (fun pr => (∀ i, m ≤ hammingWeight (pr.1 i)) ∧
              mePlayersQueries hn pr.1 pr.2 V = qs) else 0 := by
      unfold probEvent
      have hrewrite : (∑ qs : Fin k → Fin m → Fin n,
          if bp.evalStream R (meFlattenQueries hn qs) ≠ f R then
            ∑ ω : (Fin k → Fin n → Bool) × (∀ _ : Fin k, InjTuple n n × (Fin m → Fin n)),
              if (∀ i, m ≤ hammingWeight (ω.1 i)) ∧ mePlayersQueries hn ω.1 ω.2 V = qs then
                Dpair.p ω else 0 else 0) =
          ∑ ω : (Fin k → Fin n → Bool) × (∀ _ : Fin k, InjTuple n n × (Fin m → Fin n)),
            ∑ qs : Fin k → Fin m → Fin n,
              if (∀ i, m ≤ hammingWeight (ω.1 i)) ∧ mePlayersQueries hn ω.1 ω.2 V = qs ∧
                bp.evalStream R (meFlattenQueries hn qs) ≠ f R then Dpair.p ω else 0 := by
        calc (∑ qs : Fin k → Fin m → Fin n,
              if bp.evalStream R (meFlattenQueries hn qs) ≠ f R then
                ∑ ω : (Fin k → Fin n → Bool) × (∀ _ : Fin k, InjTuple n n × (Fin m → Fin n)),
                  if (∀ i, m ≤ hammingWeight (ω.1 i)) ∧ mePlayersQueries hn ω.1 ω.2 V = qs then
                    Dpair.p ω else 0 else 0)
            = ∑ qs : Fin k → Fin m → Fin n,
                ∑ ω : (Fin k → Fin n → Bool) × (∀ _ : Fin k, InjTuple n n × (Fin m → Fin n)),
                  if (∀ i, m ≤ hammingWeight (ω.1 i)) ∧ mePlayersQueries hn ω.1 ω.2 V = qs ∧
                    bp.evalStream R (meFlattenQueries hn qs) ≠ f R then Dpair.p ω else 0 :=
                Finset.sum_congr rfl fun qs _ => by
                  by_cases hq : bp.evalStream R (meFlattenQueries hn qs) ≠ f R <;> simp [hq]
          _ = _ := Finset.sum_comm
      rw [hrewrite]; refine Finset.sum_le_sum fun pr _ => ?_
      by_cases h1 : ∀ i, m ≤ hammingWeight (pr.1 i)
      · by_cases h2 : bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn pr.1 pr.2 V)) ≠ f R
        · simp only [h1, h2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (mePlayersQueries hn pr.1 pr.2 V)]
          · simp [h1, h2]
          · intro qs _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [h1, h2, and_false, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by split_ifs; exact Dpair.nonneg _; exact le_rfl
      · simp only [h1, false_and, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => le_rfl
    refine le_trans hev_eq (le_trans hsum_qs (le_trans (Finset.sum_le_sum fun qs _ => ?_)
      (meFlattenQueries_evalStream_le hn bp f R hcomp)))
    split_ifs
    · exact hD_eq qs
    · exact le_rfl
  unfold meMultiErr₁ privMultiErr₁
  have hr_sum : ∀ r : (Fin n → Bool) × Fin n,
      probEvent (bindProbDist (meMultiDist1 k n) (P.fixPub r).evalOutDist) (fun b => b ≠ true) ≤
        δ + (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := fun ⟨R, V⟩ => by
    rw [probEvent_bindProbDist_eq]; unfold expect
    have hsplit : ∑ X : Fin k → Fin n → Bool, (meMultiDist1 k n).p X *
          probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) ≤
        (∑ X : Fin k → Fin n → Bool, (meMultiDist1 k n).p X *
          if ∀ i, m ≤ hammingWeight (X i) then
            probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) else 0) +
        probEvent (meMultiDist1 k n) (fun X => ∃ i : Fin k, hammingWeight (X i) < m) := by
      unfold probEvent; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun X _ => ?_
      by_cases h1 : ∀ i, m ≤ hammingWeight (X i)
      · have hnot : ¬ ∃ i, hammingWeight (X i) < m := by push Not; exact h1
        simp [h1, hnot]
      · have hex : ∃ i, hammingWeight (X i) < m := by by_contra hnot; push Not at hnot; exact h1 hnot
        have hnnX : 0 ≤ (meMultiDist1 k n).p X := (meMultiDist1 k n).nonneg X
        simp only [h1, ↓reduceIte, mul_zero, zero_add, hex]
        calc (meMultiDist1 k n).p X * probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true)
            ≤ (meMultiDist1 k n).p X * 1 := mul_le_mul_of_nonneg_left (probEvent_le_one _ _) hnnX
          _ = (meMultiDist1 k n).p X := mul_one _
    have hfirst : (∑ X : Fin k → Fin n → Bool, (meMultiDist1 k n).p X *
        if ∀ i, m ≤ hammingWeight (X i) then
          probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) else 0) ≤ δ := by
      have hterm : ∀ X, (meMultiDist1 k n).p X *
          (if ∀ i, m ≤ hammingWeight (X i) then
            probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) else 0) =
          (meMultiDist1 k n).p X * probEvent (piProbDist P.PrivCoin P.coinDist) (fun priv =>
            (∀ i : Fin k, m ≤ hammingWeight (X i)) ∧
              bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) ≠ f R) := by
        intro X
        by_cases h1 : ∀ i, m ≤ hammingWeight (X i)
        · have hite : (if ∀ i, m ≤ hammingWeight (X i) then
              probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) else 0) =
              probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) := by split_ifs; rfl
          rw [hite, bool_probEvent_ne_true, meQueryBP_evalOutDist_p]; dsimp only [P]
          congr 1; unfold probEvent; refine Finset.sum_congr rfl fun priv _ => ?_
          by_cases he : bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R <;>
            simp [h1, he]
        · have hite : (if ∀ i, m ≤ hammingWeight (X i) then
              probEvent ((P.fixPub (R, V)).evalOutDist X) (fun b => b ≠ true) else 0) = 0 := by
            split_ifs; rfl
          rw [hite, mul_zero]; symm
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun priv _ => by simp [h1])
      simp_rw [hterm]; exact hgood_R R V
    linarith [hsplit, hfirst, he1_fail]
  calc ∑ r : P.PubCoin, P.pubDist.p r *
        probEvent (bindProbDist (meMultiDist1 k n) (P.fixPub r).evalOutDist) (fun b => b ≠ true)
      ≤ ∑ r : P.PubCoin, P.pubDist.p r * (δ + (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr_sum r) (P.pubDist.nonneg r)
    _ = δ + (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by rw [← Finset.sum_mul, P.pubDist.sum_one, one_mul]

private def eraseBoolCoord {n : Nat} (j : Fin n) (y : Fin n → Bool) : Fin (n - 1) → Bool :=
  fun r => y ⟨if r.1 < j.1 then r.1 else r.1 + 1, by
    have := r.isLt; have := j.isLt; split_ifs <;> omega⟩

private def insertBoolCoord {n : Nat} (hn : 1 ≤ n) (j : Fin n) (b : Bool)
    (z : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun i => if hij : i.1 < j.1 then z ⟨i.1, by have := j.isLt; omega⟩
    else if heq : i.1 = j.1 then b
    else z ⟨i.1 - 1, by have := i.isLt; have := j.isLt; omega⟩

private theorem insertBoolCoord_self {n : Nat} (hn : 1 ≤ n) (j : Fin n) (b : Bool)
    (z : Fin (n - 1) → Bool) : insertBoolCoord hn j b z j = b := by
  simp [insertBoolCoord]

private theorem eraseBoolCoord_insert {n : Nat} (hn : 1 ≤ n) (j : Fin n) (b : Bool)
    (z : Fin (n - 1) → Bool) : eraseBoolCoord j (insertBoolCoord hn j b z) = z := by
  funext r; dsimp only [eraseBoolCoord, insertBoolCoord]
  by_cases hr : r.1 < j.1
  · simp [hr]
  · simp [hr, show ¬ (r.1 + 1 < j.1) by omega, show r.1 + 1 ≠ j.1 by omega]

private theorem insertBoolCoord_erase {n : Nat} (hn : 1 ≤ n) (j : Fin n) (y : Fin n → Bool) :
    insertBoolCoord hn j (y j) (eraseBoolCoord j y) = y := by
  funext i; dsimp only [insertBoolCoord, eraseBoolCoord]
  by_cases hij : i.1 < j.1
  · simp [hij]
  · by_cases heq : i.1 = j.1
    · rw [dite_eq_right_of_eq_false (eq_false hij), dite_eq_left_of_eq_true (eq_true heq)]
      exact congrArg y (Fin.ext heq.symm)
    · have h1 : ¬ (i.1 - 1 < j.1) := by omega
      simp only [hij, heq, h1, ↓reduceDIte, ↓reduceIte]; exact congrArg y (Fin.ext (by dsimp only; omega))

private theorem hammingWeight_insert_false {n : Nat} (hn : 1 ≤ n) (j : Fin n)
    (z : Fin (n - 1) → Bool) :
    hammingWeight (insertBoolCoord hn j false z) = hammingWeight z := by
  let e : { i : Fin n // insertBoolCoord hn j false z i = true } ≃
      { r : Fin (n - 1) // z r = true } :=
    { toFun := fun ⟨i, hi⟩ =>
        have hne : i.1 ≠ j.1 := fun heq => by
          have hij : i = j := Fin.ext heq; subst hij; rw [insertBoolCoord_self] at hi; cases hi
        ⟨⟨if i.1 < j.1 then i.1 else i.1 - 1, by have := i.isLt; have := j.isLt; split_ifs <;> omega⟩, by
          dsimp only [insertBoolCoord] at hi
          by_cases hij : i.1 < j.1
          · simpa [hij] using hi
          · simpa [hij, hne] using hi⟩
      invFun := fun ⟨r, hr⟩ =>
        ⟨⟨if r.1 < j.1 then r.1 else r.1 + 1, by have := r.isLt; have := j.isLt; split_ifs <;> omega⟩, by
          dsimp only [insertBoolCoord]
          by_cases h : r.1 < j.1
          · simpa [h] using hr
          · simpa [h, show ¬ (r.1 + 1 < j.1) by omega, show r.1 + 1 ≠ j.1 by omega] using hr⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by
        have hne : i.1 ≠ j.1 := fun heq => by
          have hij : i = j := Fin.ext heq; subst hij; rw [insertBoolCoord_self] at hi; cases hi
        dsimp only; split_ifs <;> omega))
      right_inv := fun ⟨r, _⟩ => Subtype.ext (Fin.ext (by dsimp only; split_ifs <;> omega)) }
  unfold hammingWeight; rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr e

private theorem probEvent_meMultiDist0_not_E1 {k n m : Nat} (hn : 1 ≤ n)
    (hm : ∀ w : Nat, w < m → 4 * w ≤ n - 1) (j : Fin n) :
    probEvent (meMultiDist0 k n j) (fun X => ∃ i : Fin k, hammingWeight (X i) < m) ≤
      (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcol : ∀ i : Fin k,
      probEvent (meMultiDist0 k n j) (fun X => hammingWeight (X i) < m) ≤
        Real.exp (-(n - 1 : ℝ) / 8) := fun i => by
    let eBool : (Fin (n - 1) → Bool) ≃ ↥(Finset.univ.filter fun y : Fin n → Bool => y j = false) :=
      { toFun := fun z => ⟨insertBoolCoord hn j false z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, insertBoolCoord_self hn j false z⟩⟩
        invFun := fun ⟨y, _⟩ => eraseBoolCoord j y
        left_inv := fun z => eraseBoolCoord_insert hn j false z
        right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
          have hyf := (Finset.mem_filter.mp hy).2
          calc insertBoolCoord hn j false (eraseBoolCoord j y)
              = insertBoolCoord hn j (y j) (eraseBoolCoord j y) := by rw [hyf]
            _ = y := insertBoolCoord_erase hn j y) }
    have hcoord_mass : ∀ y : Fin n → Bool,
        probEvent (meMultiDist0 k n j) (fun X => X i = y) =
          if y j = false then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := fun y => by
      rw [meMultiDist0, probEvent_mapProbDist]
      have heq : ∀ col : Fin n → Fin k → Bool,
          (flipCol k n col) i = y ↔ ∀ ℓ : Fin n, col ℓ i = y ℓ := fun col =>
        ⟨fun h ℓ => congrFun h ℓ, fun h => funext h⟩
      have hpi : probEvent (prodSeqProbDist (Fin k → Bool) n (meColDist0 k n j))
            (fun col => (flipCol k n col) i = y) =
          probEvent (prodSeqProbDist (Fin k → Bool) n (meColDist0 k n j))
            (fun col => ∀ ℓ : Fin n, col ℓ i = y ℓ) := by
        unfold probEvent; exact Finset.sum_congr rfl fun col _ => by
          by_cases hc : (flipCol k n col) i = y
          · have h2 := (heq col).mp hc; simp [hc, h2]
          · have h2 : ¬ ∀ ℓ, col ℓ i = y ℓ := fun h => hc ((heq col).mpr h)
            simp [hc, h2]
      have hprod_pi : probEvent (prodSeqProbDist (Fin k → Bool) n (meColDist0 k n j))
            (fun col => ∀ ℓ : Fin n, col ℓ i = y ℓ) =
          probEvent (piProbDist (fun _ : Fin n => Fin k → Bool) (meColDist0 k n j))
            (fun col => ∀ ℓ : Fin n, col ℓ i = y ℓ) := by
        unfold probEvent piProbDist; refine Finset.sum_congr rfl fun col _ => ?_
        split_ifs
        · exact prodSeqProbDist_p_eq n (meColDist0 k n j) col
        · rfl
      rw [hpi, hprod_pi, probEvent_pi_forall_eq (fun _ : Fin n => Fin k → Bool)
        (meColDist0 k n j) (fun ℓ v => v i = y ℓ), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_term : probEvent (meColDist0 k n j j) (fun v => v i = y j) =
          if y j = false then 1 else 0 := by
        unfold meColDist0 probEvent diracProbDist; simp only [↓reduceDIte]
        rw [Finset.sum_eq_single (meZeroInput k)]
        · cases hy : y j <;> simp [meZeroInput, hy]
        · intro v _ hv; simp [hv]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hrest_term : ∀ ℓ ∈ Finset.univ.erase j,
          probEvent (meColDist0 k n j ℓ) (fun v => v i = y ℓ) = (2 : ℝ)⁻¹ := fun ℓ hℓ => by
        have hne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1; unfold meColDist0; simp only [hne, ↓reduceIte]
        rw [unif_pi_eq]; change probEvent (piProbDist (fun _ : Fin k => Bool) (fun _ => unifProbDist Bool))
          (fun v => (fun b : Bool => b = y ℓ) (v i)) = (2 : ℝ)⁻¹
        rw [probEvent_pi_coord_eq (fun _ : Fin k => Bool) (fun _ => unifProbDist Bool) i (fun b => b = y ℓ)]
        unfold probEvent unifProbDist; rw [Fintype.sum_bool]; cases y ℓ <;> norm_num
      rw [hj_term, Finset.prod_congr rfl hrest_term, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, inv_pow]; split_ifs <;> ring
    have hfib : probEvent (meMultiDist0 k n j) (fun X => hammingWeight (X i) < m) =
        probEvent (unifProbDist (Fin (n - 1) → Bool)) (fun z => hammingWeight z < m) := by
      have hpart : probEvent (meMultiDist0 k n j) (fun X => hammingWeight (X i) < m) =
          ∑ y : Fin n → Bool, if hammingWeight y < m then
            probEvent (meMultiDist0 k n j) (fun X => X i = y) else 0 := by
        unfold probEvent
        have hswap : (∑ y : Fin n → Bool, if hammingWeight y < m then
              ∑ X, if X i = y then (meMultiDist0 k n j).p X else 0 else 0) =
            ∑ X : Fin k → Fin n → Bool, ∑ y : Fin n → Bool,
              if hammingWeight y < m ∧ X i = y then (meMultiDist0 k n j).p X else 0 := by
          calc (∑ y : Fin n → Bool, if hammingWeight y < m then
                ∑ X, if X i = y then (meMultiDist0 k n j).p X else 0 else 0)
              = ∑ y : Fin n → Bool, ∑ X,
                  if hammingWeight y < m ∧ X i = y then (meMultiDist0 k n j).p X else 0 :=
                  Finset.sum_congr rfl fun y _ => by by_cases hy : hammingWeight y < m <;> simp [hy]
            _ = _ := Finset.sum_comm
        rw [hswap]; refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hy : hammingWeight (X i) < m
        · rw [Finset.sum_eq_single (X i)]
          · simp [hy]
          · intro y _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [show (if hammingWeight (X i) < m then (meMultiDist0 k n j).p X else 0) = 0 by simp [hy]]; symm
          exact Finset.sum_eq_zero fun y _ => by
            split_ifs with h1
            · exact absurd (h1.2 ▸ h1.1) hy
            · rfl
      rw [hpart]; simp_rw [hcoord_mass]
      have hsub : (∑ y : Fin n → Bool, if hammingWeight y < m then
          (if y j = false then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) else 0) =
          ∑ y : ↥(Finset.univ.filter fun y : Fin n → Bool => y j = false),
            if hammingWeight y.1 < m then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
        calc (∑ y : Fin n → Bool, if hammingWeight y < m then
              (if y j = false then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) else 0)
            = ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y j = false),
                if hammingWeight y < m then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => by
                  by_cases hy : hammingWeight y < m <;> by_cases hj : y j = false <;> simp [hy, hj]
          _ = _ := (Finset.sum_coe_sort (Finset.univ.filter fun y : Fin n → Bool => y j = false)
                (fun y => if hammingWeight y < m then ((2 : ℝ) ^ (n - 1))⁻¹ else 0)).symm
      rw [hsub, ← Fintype.sum_equiv eBool
        (fun z => if hammingWeight z < m then ((2 : ℝ) ^ (n - 1))⁻¹ else 0)
        (fun y => if hammingWeight y.1 < m then ((2 : ℝ) ^ (n - 1))⁻¹ else 0)
        (fun z => by simp [eBool, hammingWeight_insert_false])]
      unfold probEvent unifProbDist; simp [Nat.cast_pow]
    have htail := hammingWeight_tail_le hm
    have hcast : -((n - 1 : Nat) : ℝ) / 8 = -(n - 1 : ℝ) / 8 := by rw [Nat.cast_sub hn]; norm_num
    rw [hcast] at htail; rw [hfib]; exact htail
  have hun : probEvent (meMultiDist0 k n j) (fun X => ∃ i : Fin k, hammingWeight (X i) < m) ≤
      ∑ i : Fin k, probEvent (meMultiDist0 k n j) (fun X => hammingWeight (X i) < m) := by
    unfold probEvent; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun X _ => ?_
    split_ifs with hx
    · rcases hx with ⟨i₀, hi₀⟩
      calc (meMultiDist0 k n j).p X
          = if hammingWeight (X i₀) < m then (meMultiDist0 k n j).p X else 0 := by simp [hi₀]
        _ ≤ ∑ i : Fin k, if hammingWeight (X i) < m then (meMultiDist0 k n j).p X else 0 :=
            Finset.single_le_sum
              (f := fun i : Fin k => if hammingWeight (X i) < m then (meMultiDist0 k n j).p X else 0)
              (fun i _ => by split_ifs; exact (meMultiDist0 k n j).nonneg X; exact le_rfl) (Finset.mem_univ i₀)
    · exact Finset.sum_nonneg fun i _ => by split_ifs; exact (meMultiDist0 k n j).nonneg X; exact le_rfl
  calc probEvent (meMultiDist0 k n j) (fun X => ∃ i : Fin k, hammingWeight (X i) < m)
      ≤ ∑ i : Fin k, probEvent (meMultiDist0 k n j) (fun X => hammingWeight (X i) < m) := hun
    _ ≤ ∑ _i : Fin k, Real.exp (-(n - 1 : ℝ) / 8) := Finset.sum_le_sum fun i _ => hcol i
    _ = (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private theorem meMultiDist0_col_zero_of_pos {k n : Nat} (j : Fin n) (X : Fin k → Fin n → Bool)
    (hpos : 0 < (meMultiDist0 k n j).p X) (i : Fin k) : X i j = false := by
  by_contra hne
  have hzero : (meMultiDist0 k n j).p X = 0 := by
    rw [meMultiDist0, mapProbDist_equiv_p (flipCol k n), prodSeqProbDist_p_eq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj0 : (meColDist0 k n j j).p ((flipCol k n).symm X j) = 0 := by
      unfold meColDist0 diracProbDist; simp only [↓reduceIte]
      have : (flipCol k n).symm X j ≠ meZeroInput k := fun heq =>
        hne (by simpa [flipCol, meZeroInput] using congrFun heq i)
      simp [this]
    rw [hj0, zero_mul]
  linarith

/-- **General `ME_{k,n}` Error Bound Under `B = 0` (`prop14_err0_general`):**
for any public-coin `R` distribution `pubR` whose mass is invariant under pivotal single-bit
flips (`∀ J' R, isPivotal f J' R = true → pubR.p (Function.update R J' (!(R J'))) = pubR.p R`),
`meMultiErr₀ (meQueryBPProtocol hn bp f pubR) j ≤ 1 - (1/2) * Pr_{R,V}[E₂] + k * exp(-(n-1)/8)`. -/
theorem prop14_err0_general {n T W : Nat} (hn : 1 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (pubR : ProbDist (Fin n → Bool))
    (hpub_flip : ∀ (J' : Fin n) (R : Fin n → Bool),
      isPivotal f J' R = true → pubR.p (Function.update R J' (!(R J'))) = pubR.p R)
    (j : Fin n) :
    let P := meQueryBPProtocol hn bp f pubR
    let k := max 1 ((4 * T + n - 1) / n)
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    meMultiErr₀ P j ≤ 1 - (1 / 2 : ℝ) *
        probEvent (prodProbDist pubR (unifProbDist (Fin n)))
          (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true) +
      (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (InjTuple n n) := nonempty_injTuple le_rfl
  intro P k; let m := (n + 3) / 4; have hm_pos : 0 < m := by dsimp only [m]; omega
  have hTkm : T ≤ k * m := me_chunk_bound m n T hn rfl
  let E2 : (Fin n → Bool) × Fin n → Prop := fun rv => isPivotal f (finAdd j rv.2) rv.1 = true
  let E1 : (Fin k → Fin n → Bool) → Prop := fun X => ∀ i : Fin k, m ≤ hammingWeight (X i)
  have hflip_eval : ∀ (V : Fin n) (X : Fin k → Fin n → Bool) (hX0 : ∀ i, X i j = false)
      (hE1 : E1 X) (priv : ∀ i : Fin k, P.PrivCoin i) (R : Fin n → Bool),
      bp.evalStream (Function.update R (finAdd j V) (!(R (finAdd j V))))
        (meFlattenQueries hn (mePlayersQueries hn X priv V)) =
      bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) := by
    intro V X hX0 hE1 priv R
    rw [bp.evalStream_eq_runPrefix, bp.evalStream_eq_runPrefix]; congr 1; congr 1; funext t
    exact Function.update_of_ne (playerQueries_avoids hn (X _) (priv _).1 (priv _).2 V (hE1 _) (hX0 _) _) _ R
  have hhalf_R : ∀ (V : Fin n) (X : Fin k → Fin n → Bool) (hX0 : ∀ i, X i j = false)
      (hE1 : E1 X) (priv : ∀ i : Fin k, P.PrivCoin i),
      let J' := finAdd j V; let qCat := meFlattenQueries hn (mePlayersQueries hn X priv V)
      probEvent pubR (fun R => isPivotal f J' R = true ∧ decide (bp.evalStream R qCat = f R) = true) =
        (1 / 2 : ℝ) * probEvent pubR (fun R => isPivotal f J' R = true) := by
    intro V X hX0 hE1 priv J' qCat
    let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun R => Function.update R J' (!(R J')), fun R => Function.update R J' (!(R J')),
        fun R => funext fun i => by by_cases h : i = J' <;> simp [h, Function.update],
        fun R => funext fun i => by by_cases h : i = J' <;> simp [h, Function.update]⟩
    have hpiv_φ : ∀ R : Fin n → Bool, isPivotal f J' (φ R) = isPivotal f J' R := fun R => by
      have hinv : Function.update (φ R) J' (!((φ R) J')) = R := φ.left_inv R
      change decide (f (φ R) ≠ f (Function.update (φ R) J' (!((φ R) J')))) = decide (f R ≠ f (φ R))
      rw [hinv]; cases f R <;> cases f (φ R) <;> rfl
    have hdec_φ : ∀ R : Fin n → Bool, isPivotal f J' R = true →
        (decide (bp.evalStream (φ R) qCat = f (φ R)) = true ↔
          decide (bp.evalStream R qCat = f R) = false) := fun R hpiv => by
      have hev := hflip_eval V X hX0 hE1 priv R; change bp.evalStream (φ R) qCat = bp.evalStream R qCat at hev
      have hne : f R ≠ f (φ R) := by simpa [isPivotal, φ] using hpiv
      rw [hev]; cases hb : bp.evalStream R qCat <;> cases hr : f R <;> cases hfr : f (φ R) <;> simp_all
    have hswap : probEvent pubR (fun R => isPivotal f J' R = true ∧
          decide (bp.evalStream R qCat = f R) = true) =
        probEvent pubR (fun R => isPivotal f J' R = true ∧
          decide (bp.evalStream R qCat = f R) = false) := by
      unfold probEvent; refine Fintype.sum_equiv φ _ _ fun R => ?_
      by_cases hpiv : isPivotal f J' R = true
      · have hmass' : pubR.p (φ R) = pubR.p R := hpub_flip J' R hpiv
        have h1 : isPivotal f J' (φ R) = true := (hpiv_φ R).trans hpiv; have h2 := hdec_φ R hpiv
        by_cases hd : decide (bp.evalStream R qCat = f R) = true
        · have hφd : decide (bp.evalStream (φ R) qCat = f (φ R)) = false := by
            cases h : decide (bp.evalStream (φ R) qCat = f (φ R)) <;> simp_all
          simp [hpiv, hd, h1, hφd, hmass']
        · have hd' : decide (bp.evalStream R qCat = f R) = false := Bool.eq_false_iff.mpr hd
          simp [hpiv, hd, hd', h1, h2.mpr hd', hmass']
      · simp [hpiv, show ¬ (isPivotal f J' (φ R) = true) by rw [hpiv_φ R]; exact hpiv]
    have hadd : probEvent pubR (fun R => isPivotal f J' R = true ∧
          decide (bp.evalStream R qCat = f R) = true) +
        probEvent pubR (fun R => isPivotal f J' R = true ∧
          decide (bp.evalStream R qCat = f R) = false) =
        probEvent pubR (fun R => isPivotal f J' R = true) := by
      unfold probEvent; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hpiv : isPivotal f J' R = true
      · cases hd : decide (bp.evalStream R qCat = f R) <;> simp [hpiv, hd]
      · simp [hpiv]
    linarith
  have hjoint_E1_E2 :
      (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
          if E1 X ∧ E2 r then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) ≤
        (1 / 2 : ℝ) * probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2 := by
    have hswap : (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool,
        (meMultiDist0 k n j).p X *
          if E1 X ∧ E2 r then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) =
        ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X * ∑ V : Fin n,
          (unifProbDist (Fin n)).p V * ∑ priv : (∀ i, P.PrivCoin i),
            (piProbDist P.PrivCoin P.coinDist).p priv *
              probEvent pubR (fun R => if E1 X then
                (isPivotal f (finAdd j V) R = true ∧
                  decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true)
                else False) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun X _ => ?_
      have hpub_prod : (∑ r : P.PubCoin, P.pubDist.p r * ((meMultiDist0 k n j).p X *
          if E1 X ∧ E2 r then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0)) =
          ∑ R : Fin n → Bool, ∑ V : Fin n,
            (prodProbDist pubR (unifProbDist (Fin n))).p (R, V) *
              ((meMultiDist0 k n j).p X * if E1 X ∧ E2 (R, V) then
                probEvent (((meQueryBPProtocol hn bp f pubR).fixPub (R, V)).evalOutDist X)
                  (fun b => b ≠ false) else 0) := by
        dsimp only [P, meQueryBPProtocol]; convert Fintype.sum_prod_type _; exact congrArg _ (Subsingleton.elim _ _)
      rw [hpub_prod, Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ => ?_
      have hR : (∑ R : Fin n → Bool, (prodProbDist pubR (unifProbDist (Fin n))).p (R, V) *
          ((meMultiDist0 k n j).p X * if E1 X ∧ E2 (R, V) then
            probEvent (((meQueryBPProtocol hn bp f pubR).fixPub (R, V)).evalOutDist X)
              (fun b => b ≠ false) else 0)) =
          ∑ priv : (∀ i, P.PrivCoin i), ∑ R : Fin n → Bool,
            (meMultiDist0 k n j).p X * ((unifProbDist (Fin n)).p V *
              ((piProbDist P.PrivCoin P.coinDist).p priv *
                (if (if E1 X then isPivotal f (finAdd j V) R = true ∧
                    decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                  else False) then pubR.p R else 0))) := by
        have hrewrite : ∀ R : Fin n → Bool,
            (prodProbDist pubR (unifProbDist (Fin n))).p (R, V) *
              ((meMultiDist0 k n j).p X * if E1 X ∧ E2 (R, V) then
                probEvent (((meQueryBPProtocol hn bp f pubR).fixPub (R, V)).evalOutDist X)
                  (fun b => b ≠ false) else 0) =
            ∑ priv : (∀ i, P.PrivCoin i),
              (meMultiDist0 k n j).p X * ((unifProbDist (Fin n)).p V *
                ((piProbDist P.PrivCoin P.coinDist).p priv *
                  (if (if E1 X then isPivotal f (finAdd j V) R = true ∧
                      decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                    else False) then pubR.p R else 0))) := fun R => by
          rw [bool_probEvent_ne_false, meQueryBP_evalOutDist_p]
          unfold probEvent prodProbDist; dsimp only [P, meQueryBPProtocol, E2]
          by_cases h1 : E1 X <;> by_cases h2 : isPivotal f (finAdd j V) R = true
          · simp only [h1, h2, true_and, and_self, ↓reduceIte]; rw [Finset.mul_sum, Finset.mul_sum]
            change (∑ ω : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n), _) =
              (∑ priv : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n), _)
            refine Finset.sum_congr rfl fun priv _ => ?_
            by_cases hd : decide (bp.evalStream R
                (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true <;> simp [hd]; ring
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [hrewrite]; exact Finset.sum_comm
      rw [hR]; unfold probEvent; dsimp only; refine Finset.sum_congr rfl fun priv _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [hswap]
    have hX_le : ∀ X : Fin k → Fin n → Bool,
        (meMultiDist0 k n j).p X * ∑ V : Fin n, (unifProbDist (Fin n)).p V *
          ∑ priv : (∀ i, P.PrivCoin i), (piProbDist P.PrivCoin P.coinDist).p priv *
            probEvent pubR (fun R => if E1 X then isPivotal f (finAdd j V) R = true ∧
              decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
              else False) ≤
        (meMultiDist0 k n j).p X * ((1 / 2 : ℝ) *
          probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2) := fun X => by
      by_cases hpos : 0 < (meMultiDist0 k n j).p X
      · have hX0 : ∀ i, X i j = false := fun i => meMultiDist0_col_zero_of_pos j X hpos i
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hV_le : ∀ V : Fin n, ∑ priv : (∀ i, P.PrivCoin i),
            (piProbDist P.PrivCoin P.coinDist).p priv *
              probEvent pubR (fun R => if E1 X then isPivotal f (finAdd j V) R = true ∧
                decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                else False) ≤
            (1 / 2 : ℝ) * probEvent pubR (fun R => isPivotal f (finAdd j V) R = true) := fun V => by
          by_cases hE1 : E1 X
          · have hif_eq : ∀ priv : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n),
                probEvent pubR (fun R => if E1 X then isPivotal f (finAdd j V) R = true ∧
                    decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                  else False) =
                probEvent pubR (fun R => isPivotal f (finAdd j V) R = true ∧
                  decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true) :=
              fun priv => by unfold probEvent; simp [hE1]
            dsimp only [P, meQueryBPProtocol]; refine le_of_eq ?_
            calc ∑ priv : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n),
                  (piProbDist (fun _ : Fin k => InjTuple n n × (Fin ((n + 3) / 4) → Fin n))
                    (fun _ => prodProbDist (unifProbDist (InjTuple n n))
                      (unifProbDist (Fin ((n + 3) / 4) → Fin n)))).p priv *
                  probEvent pubR (fun R => if E1 X then isPivotal f (finAdd j V) R = true ∧
                      decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                    else False)
                = ∑ priv : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n),
                    (piProbDist (fun _ : Fin k => InjTuple n n × (Fin ((n + 3) / 4) → Fin n))
                      (fun _ => prodProbDist (unifProbDist (InjTuple n n))
                        (unifProbDist (Fin ((n + 3) / 4) → Fin n)))).p priv *
                    ((1 / 2 : ℝ) * probEvent pubR (fun R => isPivotal f (finAdd j V) R = true)) :=
                  Finset.sum_congr rfl fun priv _ => by rw [hif_eq priv, hhalf_R V X hX0 hE1 priv]
              _ = (1 / 2 : ℝ) * probEvent pubR (fun R => isPivotal f (finAdd j V) R = true) := by
                  rw [← Finset.sum_mul, (piProbDist _ _).sum_one, one_mul]
          · have hif_eq : ∀ priv : Fin k → InjTuple n n × (Fin ((n + 3) / 4) → Fin n),
                probEvent pubR (fun R => if E1 X then isPivotal f (finAdd j V) R = true ∧
                    decide (bp.evalStream R (meFlattenQueries hn (mePlayersQueries hn X priv V)) = f R) = true
                  else False) = 0 := fun priv => by unfold probEvent; simp [hE1]
            dsimp only [P, meQueryBPProtocol]
            exact le_trans (le_of_eq (Finset.sum_eq_zero fun priv _ => by rw [hif_eq priv, mul_zero]))
              (mul_nonneg (by norm_num) (probEvent_nonneg _ _))
        calc ∑ V : Fin n, (unifProbDist (Fin n)).p V * _
            ≤ ∑ V : Fin n, (unifProbDist (Fin n)).p V *
                ((1 / 2 : ℝ) * probEvent pubR (fun R => isPivotal f (finAdd j V) R = true)) :=
              Finset.sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (hV_le V) ((unifProbDist (Fin n)).nonneg V)
          _ = (1 / 2 : ℝ) * probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2 := by
              unfold probEvent prodProbDist; dsimp only [E2]; rw [Fintype.sum_prod_type]; dsimp only
              rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun V _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => ?_
              by_cases hpiv : isPivotal f (finAdd j V) R = true <;> simp [hpiv]; ring
      · have h0 : (meMultiDist0 k n j).p X = 0 := le_antisymm (not_lt.mp hpos) ((meMultiDist0 k n j).nonneg X)
        simp [h0]
    calc ∑ X, (meMultiDist0 k n j).p X * _
        ≤ ∑ X, (meMultiDist0 k n j).p X * ((1 / 2 : ℝ) * probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2) :=
          Finset.sum_le_sum fun X _ => hX_le X
      _ = (1 / 2 : ℝ) * probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2 := by
          rw [← Finset.sum_mul, (meMultiDist0 k n j).sum_one, one_mul]
  have hnot_E12 :
      (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
          if ¬ (E1 X ∧ E2 r) then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) ≤
        (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) +
          (1 - probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2) := by
    have hsplit_not : ∀ (r : P.PubCoin) (X : Fin k → Fin n → Bool),
        (if ¬ (E1 X ∧ E2 r) then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) ≤
          (if ¬ E1 X then 1 else 0) + (if ¬ E2 r then 1 else 0) := fun r X => by
      have hle := probEvent_le_one ((P.fixPub r).evalOutDist X) (fun b => b ≠ false)
      by_cases h1 : E1 X <;> by_cases h2 : E2 r <;>
        simp only [h1, h2, true_and, false_and, and_self, and_false,
          not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> linarith
    have hle1 : (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool,
        (meMultiDist0 k n j).p X * (if ¬ E1 X then 1 else 0)) ≤
        (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) := by
      have hm_le : ∀ w : Nat, w < m → 4 * w ≤ n - 1 := fun w hw => by dsimp only [m] at hw; omega
      have hX_sum : (∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X * (if ¬ E1 X then (1 : ℝ) else 0)) =
          probEvent (meMultiDist0 k n j) (fun X => ∃ i : Fin k, hammingWeight (X i) < m) := by
        unfold probEvent; refine Finset.sum_congr rfl fun X _ => ?_
        by_cases h1 : E1 X
        · simp [h1, show ¬ ∃ i, hammingWeight (X i) < m by push Not; exact h1]
        · simp [h1, show ∃ i, hammingWeight (X i) < m by by_contra hnot; push Not at hnot; exact h1 hnot]
      simp_rw [hX_sum]; rw [← Finset.sum_mul, P.pubDist.sum_one, one_mul]
      exact probEvent_meMultiDist0_not_E1 hn hm_le j
    have hle2 : (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool,
        (meMultiDist0 k n j).p X * (if ¬ E2 r then (1 : ℝ) else 0)) =
        1 - probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2 := by
      have hX1 : ∀ r : P.PubCoin, (∑ X : Fin k → Fin n → Bool,
          (meMultiDist0 k n j).p X * (if ¬ E2 r then (1 : ℝ) else 0)) = if ¬ E2 r then 1 else 0 := fun r => by
        rw [← Finset.sum_mul, (meMultiDist0 k n j).sum_one, one_mul]
      simp_rw [hX1]; rw [← probEvent_not (prodProbDist pubR (unifProbDist (Fin n))) E2]
      unfold probEvent; exact Finset.sum_congr rfl fun r _ => by dsimp only [P, meQueryBPProtocol]; split_ifs <;> ring
    calc (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
            if ¬ (E1 X ∧ E2 r) then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0)
        ≤ ∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
            ((if ¬ E1 X then (1 : ℝ) else 0) + (if ¬ E2 r then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ =>
            mul_le_mul_of_nonneg_left (hsplit_not r X) ((meMultiDist0 k n j).nonneg X)) (P.pubDist.nonneg r)
      _ = (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool,
            (meMultiDist0 k n j).p X * (if ¬ E1 X then (1 : ℝ) else 0)) +
          (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool,
            (meMultiDist0 k n j).p X * (if ¬ E2 r then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      _ ≤ (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) +
            (1 - probEvent (prodProbDist pubR (unifProbDist (Fin n))) E2) := by linarith [hle1, hle2]
  have htot : meMultiErr₀ P j =
      (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
        if E1 X ∧ E2 r then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) +
      (∑ r : P.PubCoin, P.pubDist.p r * ∑ X : Fin k → Fin n → Bool, (meMultiDist0 k n j).p X *
        if ¬ (E1 X ∧ E2 r) then probEvent ((P.fixPub r).evalOutDist X) (fun b => b ≠ false) else 0) := by
    unfold meMultiErr₀ privMultiErr₀; simp_rw [probEvent_bindProbDist_eq, expect]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (P.pubDist.p r * ·) (Finset.sum_congr rfl fun X _ => by
      dsimp only [k]; by_cases h : E1 X ∧ E2 r <;> simp [h])
  linarith [htot, hjoint_E1_E2, hnot_E12]

/-- **`Prop 14`** (Dinur `TR23-084` Proposition 14 — Reduction from `ME_{k,n}` to Bounded-Error
`RandomQueryBP` with `144 ≤ n`, `T < n^2 / 4`, and `2^{-(n/20)}` `[E-DIN23-4]` Exponent):
any `RandomQueryBP n T W` computing `f : (Fin n → Bool) → Bool` with error `δ` yields a
public-coin protocol `P` for `ME_{k,n}` with `k = max 1 ((4 * T + n - 1) / n)`,
`P.C = (k - 1) * Nat.clog 2 W + 1`, `∀ j, meMultiErr₀ P j ≤ 1 + ((2 : ℝ) ^ (n / 20))⁻¹ - I[f] / (2n)`,
and `meMultiErr₁ P ≤ δ + ((2 : ℝ) ^ (n / 20))⁻¹`. -/
theorem prop14_me_from_rqbp {n T W : Nat} (hn : 144 ≤ n) (hT : T < n ^ 2 / 4)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool) {δ : ℝ}
    (hcomp : bp.ComputesWithError (by omega : 1 ≤ n) f δ) :
    let k := max 1 ((4 * T + n - 1) / n)
    ∃ P : PubCoinProtocol k (Fin n → Bool),
      P.C = (k - 1) * Nat.clog 2 W + 1 ∧
      (∀ j : Fin n, meMultiErr₀ P j ≤
        1 + ((2 : ℝ) ^ (n / 20))⁻¹ - totalInfluence f / (2 * (n : ℝ))) ∧
      meMultiErr₁ P ≤ δ + ((2 : ℝ) ^ (n / 20))⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  intro k
  let P := meQueryBPProtocol hn1 bp f (unifProbDist (Fin n → Bool))
  have hkn : k ≤ n := by
    dsimp only [k]; rw [max_le_iff]; refine ⟨hn1, ?_⟩
    have h4T : 4 * T < n * n := by have : n ^ 2 = n * n := sq n; omega
    have hlt : 4 * T + n - 1 < (n + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn1).mpr hlt)
  have hexp_2 : (k : ℝ) * Real.exp (-(n - 1 : ℝ) / 8) ≤ ((2 : ℝ) ^ (n / 20))⁻¹ := k_mul_exp_le_inv_two_pow hn hkn
  refine ⟨P, rfl, fun j => ?_, ?_⟩
  · have herr0 := prop14_err0_general hn1 bp f (unifProbDist (Fin n → Bool)) (fun _ _ _ => rfl) j
    have hpiv : probEvent (prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (Fin n)))
        (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true) = totalInfluence f / (n : ℝ) := by
      let eRV : ((Fin n → Bool) × Fin n) ≃ (Fin n × (Fin n → Bool)) :=
        ⟨fun rv => (finAdd j rv.2, rv.1), fun pr => (pr.2, finSub pr.1 j),
          fun ⟨R, V⟩ => Prod.ext rfl (by
            simpa [finSub, finAdd_comm] using (finSub_eq_iff (finAdd j V) j V).mpr (finAdd_comm V j)),
          fun ⟨J', R⟩ => Prod.ext (by have h := finAdd_finNeg_add J' j; rwa [finAdd_comm] at h) rfl⟩
      have heq_prob : probEvent (prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (Fin n)))
            (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true) =
          probEvent (prodProbDist (unifProbDist (Fin n)) (unifProbDist (Fin n → Bool)))
            (fun pr => isPivotal f pr.1 pr.2 = true) := by
        unfold probEvent prodProbDist unifProbDist; dsimp only
        exact Fintype.sum_equiv eRV _ _ fun ⟨R, V⟩ => by simp [eRV, mul_comm]
      rw [heq_prob, prop2_totalInfluence_eq_n_mul_prob_pivotal hn1 f]
      have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_pos]
    dsimp only [P, k] at herr0 hexp_2 ⊢
    have hhalf_eq : (1 / 2 : ℝ) * (totalInfluence f / (n : ℝ)) = totalInfluence f / (2 * (n : ℝ)) := by ring
    rw [hpiv, hhalf_eq] at herr0; linarith
  · have herr1 := prop14_err1_bound hn1 bp f (unifProbDist (Fin n → Bool)) hcomp
    dsimp only [P, k] at herr1 hexp_2 ⊢; linarith

end Prop14Reduction

/-! ## Section 3: Sequential Majority Amplification (`Prop 15`), `Theorem 2`, & `Theorem 3` -/

section AmplificationAndMainBounds

private theorem unif_fun_eq_iid (α : Type*) [Fintype α] [Nonempty α] (t : Nat) :
    unifProbDist (Fin t → α) = iidProbDist α t (unifProbDist α) := by
  ext f
  rw [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq]
  simp [unifProbDist, Finset.prod_const, inv_pow, ← pow_mul]

private theorem hasAllSubsetProdBound_equiv {t : Nat} {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂)
    (hmass : ∀ ω, D₂.p (e ω) = D₁.p ω) (X₁ : Fin t → Ω₁ → Bool) (X₂ : Fin t → Ω₂ → Bool)
    (hX : ∀ i ω, X₂ i (e ω) = X₁ i ω) {δ : ℝ} (hAll : HasAllSubsetProdBound D₂ X₂ δ) :
    HasAllSubsetProdBound D₁ X₁ δ := fun S => by
  have hsum : expect D₁ (subsetProd X₁ S) = expect D₂ (subsetProd X₂ S) := by
    unfold expect subsetProd
    refine Fintype.sum_equiv e _ _ fun ω => ?_
    rw [hmass ω]
    exact congrArg (D₁.p ω * ·) (Finset.prod_congr rfl fun i _ => congrArg boolInd (hX i ω).symm)
  exact hsum ▸ hAll S

/-- Sequential `t = 2 * s + 1`-fold majority amplification of `bp : RandomQueryBP n T W`,
packing `(true_count, inner_vertex) : Fin (t + 1) × Fin W` into `Fin ((t + 1) * W)`. -/
def ampBP {n T W : Nat} (bp : RandomQueryBP n T W) (s : Nat) :
    RandomQueryBP n ((2 * s + 1) * T) (((2 * s + 1) + 1) * W) where
  start := ⟨(if T = 0 ∧ bp.out bp.start = true then 2 * s + 1 else 0) * W + bp.start.1, by
    have hW := Fin.pos bp.start
    split_ifs <;> nlinarith [bp.start.isLt]⟩
  step τ u idx ans :=
    let c := u.1 / W; let v : Fin W := ⟨u.1 % W, Nat.mod_lt _ (Fin.pos bp.start)⟩
    if hT : 0 < T then
      let r := τ.1 % T; let vNext := bp.step ⟨r, Nat.mod_lt _ hT⟩ v idx ans
      if hr : r + 1 < T then
        ⟨min (2 * s + 1) c * W + vNext.1, by
          have h1 := min_le_left (2 * s + 1) c; have h2 := vNext.isLt; nlinarith⟩
      else
        ⟨min (2 * s + 1) (min (2 * s + 1) c + if bp.out vNext then 1 else 0) * W + bp.start.1, by
          have h1 := min_le_left (2 * s + 1) (min (2 * s + 1) c + if bp.out vNext then 1 else 0)
          have h2 := bp.start.isLt; nlinarith⟩
    else
      Fin.elim0 ⟨τ.1, Nat.lt_of_lt_of_eq τ.isLt (show (2 * s + 1) * T = 0 by
        rw [show T = 0 by omega, Nat.mul_zero])⟩
  out u := decide (s + 1 ≤ u.1 / W)

private theorem block_idx_lt {b r T t : Nat} (hb : b < t) (hr : r < T) :
    b * T + r < t * T :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (b * T))
    (le_trans (Nat.succ_mul b T).symm.le (Nat.mul_le_mul_right T hb))

private theorem ampBP_step_lt {n T W : Nat} (bp : RandomQueryBP n T W) (s : Nat) (hT : 0 < T)
    (τ : Fin ((2 * s + 1) * T)) (u : Fin (((2 * s + 1) + 1) * W))
    (idx : Fin n) (ans : Bool) (hr : τ.1 % T + 1 < T) :
    ((ampBP bp s).step τ u idx ans).1 =
      min (2 * s + 1) (u.1 / W) * W +
        (bp.step ⟨τ.1 % T, Nat.mod_lt _ hT⟩
          ⟨u.1 % W, Nat.mod_lt _ (Fin.pos bp.start)⟩ idx ans).1 := by
  dsimp only [ampBP]; simp only [hT, hr, ↓reduceDIte]

private theorem ampBP_step_end {n T W : Nat} (bp : RandomQueryBP n T W) (s : Nat) (hT : 0 < T)
    (τ : Fin ((2 * s + 1) * T)) (u : Fin (((2 * s + 1) + 1) * W))
    (idx : Fin n) (ans : Bool) (hr : ¬ (τ.1 % T + 1 < T)) :
    ((ampBP bp s).step τ u idx ans).1 =
      min (2 * s + 1) (min (2 * s + 1) (u.1 / W) +
        if bp.out (bp.step ⟨τ.1 % T, Nat.mod_lt _ hT⟩
          ⟨u.1 % W, Nat.mod_lt _ (Fin.pos bp.start)⟩ idx ans) then 1 else 0) * W +
        bp.start.1 := by
  dsimp only [ampBP]; simp only [hT, hr, ↓reduceDIte]

private theorem ampBP_runPrefix_block_inner {n T W : Nat} (hT : 0 < T) (bp : RandomQueryBP n T W)
    (s b c : Nat) (hb : b < 2 * s + 1) (hc : c ≤ 2 * s + 1)
    (q : Fin ((2 * s + 1) * T) → Fin n) (ans : Fin ((2 * s + 1) * T) → Bool) :
    ∀ (r : Nat) (hr : r < T),
      ((ampBP bp s).runPrefix ⟨c * W + bp.start.1, by nlinarith [bp.start.isLt]⟩
        (b * T) r (Nat.le_of_lt (block_idx_lt hb hr))
        (fun i => q ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
        (fun i => ans ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)).1 =
        c * W + (bp.runPrefix bp.start 0 r (by omega)
          (fun i => q ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
          (fun i => ans ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)).1 := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro hr1; have hW : 0 < W := Fin.pos bp.start; have hr : r < T := by omega
      have ihr := ih hr
      dsimp only [RandomQueryBP.runPrefix]
      set st := (ampBP bp s).runPrefix
        ⟨c * W + bp.start.1, by nlinarith [bp.start.isLt]⟩
        (b * T) r (Nat.le_of_lt (block_idx_lt hb hr))
        (fun i => q ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
        (fun i => ans ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
      set vr := bp.runPrefix bp.start 0 r (by omega)
        (fun i => q ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
        (fun i => ans ⟨b * T + i.1, block_idx_lt hb (lt_trans i.isLt hr)⟩)
      have hst_div : st.1 / W = c := by
        rw [ihr, Nat.add_comm (c * W) vr.1, Nat.add_mul_div_right _ _ hW,
          Nat.div_eq_of_lt vr.isLt, Nat.zero_add]
      have hst_mod : st.1 % W = vr.1 := by
        rw [ihr, Nat.mul_comm c W, Nat.mul_add_mod, Nat.mod_eq_of_lt vr.isLt]
      have hτ_mod : (b * T + r) % T = r := by
        rw [Nat.mul_comm b T, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hr_lt : (b * T + r) % T + 1 < T := by rw [hτ_mod]; exact hr1
      have hstep := ampBP_step_lt bp s hT ⟨b * T + r, block_idx_lt hb hr⟩ st
        (q ⟨b * T + r, block_idx_lt hb hr⟩) (ans ⟨b * T + r, block_idx_lt hb hr⟩) hr_lt
      rw [hst_div, min_eq_right hc] at hstep
      have hvr : (⟨st.1 % W, Nat.mod_lt _ hW⟩ : Fin W) = vr := Fin.ext hst_mod
      have hr' : (⟨(b * T + r) % T, Nat.mod_lt _ hT⟩ : Fin T) = ⟨0 + r, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hτ_mod, Nat.zero_add])
      rw [hvr, hr'] at hstep; exact hstep

private theorem ampBP_evalStream_eq {n T W : Nat} (bp : RandomQueryBP n T W) (s : Nat)
    (x : Fin n → Bool) (q : Fin ((2 * s + 1) * T) → Fin n) :
    (ampBP bp s).evalStream x q =
      decide (s + 1 ≤ ∑ b : Fin (2 * s + 1),
        if bp.evalStream x (fun r : Fin T => q ⟨b.1 * T + r.1, block_idx_lt b.isLt r.isLt⟩) =
            true
        then 1 else 0) := by
  let t := 2 * s + 1; have hW : 0 < W := Fin.pos bp.start
  by_cases hT : 0 < T
  · let qBlk : Fin t → Fin T → Fin n := fun b r => q ⟨b.1 * T + r.1, block_idx_lt b.isLt r.isLt⟩
    let hits : (k : Nat) → k ≤ t → Nat := fun k hk =>
      ∑ b : Fin k, if bp.evalStream x (qBlk ⟨b.1, lt_of_lt_of_le b.isLt hk⟩) = true then 1 else 0
    have hblocks : ∀ (k : Nat) (hk : k ≤ t),
        ((ampBP bp s).runPrefix (ampBP bp s).start 0 (k * T)
            (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right T hk)
          (fun i => q ⟨i.1, lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right T hk)⟩)
          (fun i => x (q ⟨i.1, lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right T hk)⟩))).1 =
          hits k hk * W + bp.start.1 := by
      intro k
      induction k with
      | zero =>
          intro _; have hT0 : T ≠ 0 := by omega
          rw [(ampBP bp s).runPrefix_cast (ampBP bp s).start 0 (Nat.zero_mul T) (by simp)]
          dsimp only [RandomQueryBP.runPrefix, ampBP, hits]; simp [hT0]
      | succ k ih =>
          intro hk1; have hk : k ≤ t := Nat.le_of_succ_le hk1; have hkt : k < t := by omega
          have hkm : k * T + T = (k + 1) * T := by ring
          have hbound : 0 + (k * T + T) ≤ t * T := by rw [Nat.zero_add, hkm]; exact Nat.mul_le_mul_right T hk1
          have ihk := ih hk
          have hhits_lt : hits k hk < t := by
            calc hits k hk ≤ ∑ _b : Fin k, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = k := by simp
              _ < t := hkt
          have hst_lt : hits k hk * W + bp.start.1 < (t + 1) * W :=
            Nat.lt_of_lt_of_le (block_idx_lt hhits_lt bp.start.isLt) (Nat.mul_le_mul_right W (Nat.le_succ t))
          rw [(ampBP bp s).runPrefix_cast (ampBP bp s).start 0 hkm.symm
              (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right T hk1),
            (ampBP bp s).runPrefix_add (ampBP bp s).start 0 (k * T) T hbound]
          have hst_k : (ampBP bp s).runPrefix (ampBP bp s).start 0 (k * T)
                (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right T hk)
              (fun i => q ⟨i.1, lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right T hk)⟩)
              (fun i => x (q ⟨i.1, lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right T hk)⟩)) =
              ⟨hits k hk * W + bp.start.1, hst_lt⟩ := Fin.ext ihk
          have hT1 : T = (T - 1) + 1 := by omega
          have hbound1 : k * T + T ≤ t * T := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right T hk1
          rw [hst_k, (ampBP bp s).runPrefix_k_congr _ (Nat.zero_add (k * T)),
            (ampBP bp s).runPrefix_cast _ (k * T) hT1 hbound1]
          dsimp only [RandomQueryBP.runPrefix]
          have hinner := ampBP_runPrefix_block_inner hT bp s k (hits k hk) hkt hhits_lt.le
            q (fun τ => x (q τ)) (T - 1) (by omega)
          have hsub_le : k * T + (T - 1) ≤ t * T := Nat.le_of_lt (block_idx_lt hkt (by omega : T - 1 < T))
          set st := (ampBP bp s).runPrefix ⟨hits k hk * W + bp.start.1, hst_lt⟩
            (k * T) (T - 1) hsub_le
            (fun i => q ⟨k * T + i.1, block_idx_lt hkt (lt_of_lt_of_le i.isLt (Nat.sub_le T 1))⟩)
            (fun i => x (q ⟨k * T + i.1, block_idx_lt hkt (lt_of_lt_of_le i.isLt (Nat.sub_le T 1))⟩))
          set vPrev := bp.runPrefix bp.start 0 (T - 1) (by omega)
            (fun i => q ⟨k * T + i.1, block_idx_lt hkt (lt_of_lt_of_le i.isLt (Nat.sub_le T 1))⟩)
            (fun i => x (q ⟨k * T + i.1, block_idx_lt hkt (lt_of_lt_of_le i.isLt (Nat.sub_le T 1))⟩))
          have hst_div : st.1 / W = hits k hk := by
            rw [hinner, Nat.add_comm (hits k hk * W) vPrev.1, Nat.add_mul_div_right _ _ hW,
              Nat.div_eq_of_lt vPrev.isLt, Nat.zero_add]
          have hst_mod : st.1 % W = vPrev.1 := by
            rw [hinner, Nat.mul_comm (hits k hk) W, Nat.mul_add_mod, Nat.mod_eq_of_lt vPrev.isLt]
          have hτ_mod : (k * T + (T - 1)) % T = T - 1 := by
            rw [Nat.mul_comm k T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : T - 1 < T)]
          have hnot_lt : ¬ ((k * T + (T - 1)) % T + 1 < T) := by rw [hτ_mod]; omega
          have hv_eq : (⟨st.1 % W, Nat.mod_lt _ hW⟩ : Fin W) = vPrev := Fin.ext hst_mod
          have hr_eq : (⟨(k * T + (T - 1)) % T, Nat.mod_lt _ hT⟩ : Fin T) = ⟨T - 1, by omega⟩ := Fin.ext hτ_mod
          have hidx_last : k * T + (T - 1) < t * T := block_idx_lt hkt (by omega : T - 1 < T)
          have hvNext_eq :
              bp.step ⟨T - 1, by omega⟩ vPrev (q ⟨k * T + (T - 1), hidx_last⟩)
                (x (q ⟨k * T + (T - 1), hidx_last⟩)) =
              bp.runPrefix bp.start 0 T (by rw [Nat.zero_add]) (qBlk ⟨k, hkt⟩)
                (fun r => x (qBlk ⟨k, hkt⟩ r)) := by
            rw [bp.runPrefix_cast bp.start 0 hT1 (by rw [Nat.zero_add]) (qBlk ⟨k, hkt⟩) _]
            dsimp only [RandomQueryBP.runPrefix]
            rw [show (⟨0 + (T - 1), by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ from Fin.ext (Nat.zero_add _)]; rfl
          have hhits_succ : hits (k + 1) hk1 =
              hits k hk + if bp.evalStream x (qBlk ⟨k, hkt⟩) = true then 1 else 0 := by
            dsimp only [hits]; rw [Fin.sum_univ_castSucc]; rfl
          have hc_le : hits (k + 1) hk1 ≤ 2 * s + 1 := by
            rw [hhits_succ]; dsimp only [t] at hhits_lt ⊢; split_ifs <;> omega
          have hstep := ampBP_step_end bp s hT ⟨k * T + (T - 1), hidx_last⟩ st
            (q ⟨k * T + (T - 1), hidx_last⟩) (x (q ⟨k * T + (T - 1), hidx_last⟩)) hnot_lt
          rw [hst_div, min_eq_right hhits_lt.le, hv_eq, hr_eq, hvNext_eq,
            ← bp.evalStream_eq_runPrefix, ← hhits_succ, min_eq_right hc_le] at hstep
          exact hstep
    rw [(ampBP bp s).evalStream_eq_runPrefix]
    have hfin := hblocks t le_rfl
    have hdiv : ((ampBP bp s).runPrefix (ampBP bp s).start 0 (t * T)
        (by rw [Nat.zero_add]) q (fun τ => x (q τ))).1 / W = hits t le_rfl := by
      have heq_f : (fun i : Fin (t * T) => q ⟨i.1, by dsimp only [t] at i ⊢; exact i.isLt⟩) = q :=
        funext fun _ => rfl
      have heq_a : (fun i : Fin (t * T) => x (q ⟨i.1, by dsimp only [t] at i ⊢; exact i.isLt⟩)) =
          (fun τ => x (q τ)) := funext fun _ => rfl
      rw [← heq_f, ← heq_a]
      rw [hfin, Nat.add_comm (hits t le_rfl * W) bp.start.1, Nat.add_mul_div_right _ _ hW,
        Nat.div_eq_of_lt bp.start.isLt, Nat.zero_add]
    change decide (s + 1 ≤ _ / W) = _; rw [hdiv]
  · have hT0 : T = 0 := by omega
    subst hT0
    have hev_const : ∀ b : Fin t,
        bp.evalStream x (fun r : Fin 0 => q ⟨b.1 * 0 + r.1, Fin.elim0 r⟩) = bp.out bp.start :=
      fun b => by rw [bp.evalStream_eq_runPrefix]; rfl
    have hsum : (∑ b : Fin t, if bp.evalStream x
        (fun r : Fin 0 => q ⟨b.1 * 0 + r.1, Fin.elim0 r⟩) = true then 1 else 0) =
        if bp.out bp.start = true then t else 0 := by
      simp_rw [hev_const]; by_cases hb : bp.out bp.start = true <;> simp [hb]
    rw [hsum, (ampBP bp s).evalStream_eq_runPrefix,
      (ampBP bp s).runPrefix_cast (ampBP bp s).start 0 (mul_zero t) le_rfl]
    dsimp only [RandomQueryBP.runPrefix, ampBP]
    have hdiv0 : ((if 0 = 0 ∧ bp.out bp.start = true then t else 0) * W + bp.start.1) / W =
        if bp.out bp.start = true then t else 0 := by
      rw [Nat.add_comm _ bp.start.1, Nat.add_mul_div_right _ _ hW,
        Nat.div_eq_of_lt bp.start.isLt, Nat.zero_add]; simp
    exact congrArg (fun k => decide (s + 1 ≤ k)) hdiv0

/-- **`Prop 15`** (Dinur `TR23-084` Proposition 15 — Sequential Majority Amplification):
repeating `bp` (`δ < 1 / 2`) sequentially `t = 2 * s + 1` times yields `ampBP bp s` of length
`t * T` and width `(t + 1) * W` computing `f` with error at most `exp(-2 * (1 / 2 - δ)^2 * t)`. -/
theorem prop15_rqbp_amp {n T W : Nat} (hn : 1 ≤ n)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool) {δ : ℝ}
    (hδ : δ < 1 / 2) (hcomp : bp.ComputesWithError hn f δ) (s : Nat) :
    let t := 2 * s + 1
    (ampBP bp s).ComputesWithError hn f (Real.exp (-2 * (1 / 2 - δ) ^ 2 * (t : ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin T → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  let t := 2 * s + 1
  intro _ x
  have hδ0 : 0 ≤ δ := le_trans (probEvent_nonneg _ _) (hcomp x)
  let qBlk : (Fin (t * T) → Fin n) → Fin t → Fin T → Fin n := fun q b r =>
    q ⟨b.1 * T + r.1, block_idx_lt b.isLt r.isLt⟩
  let X : Fin t → (Fin (t * T) → Fin n) → Bool := fun b q =>
    decide (bp.evalStream x (qBlk q b) ≠ f x)
  have hsub : probEvent (unifProbDist (Fin (t * T) → Fin n))
        (fun q => (ampBP bp s).evalStream x q ≠ f x) ≤
      probEvent (unifProbDist (Fin (t * T) → Fin n))
        (fun q => (1 / 2 : ℝ) * (t : ℝ) ≤ (hitCount X q : ℝ)) := by
    refine probEvent_mono _ fun q hq => ?_
    rw [ampBP_evalStream_eq bp s x q] at hq
    have hcnt : s + 1 ≤ hitCount X q := by
      have hc_eq : hitCount X q = ∑ b : Fin t, if X b q = true then 1 else 0 :=
        Finset.card_filter _ _
      rw [hc_eq]
      cases hfx : f x <;> rw [hfx] at hq
      · have htrue : s + 1 ≤ ∑ b : Fin t, if bp.evalStream x (qBlk q b) = true then 1 else 0 := by
          by_contra hlt
          have hfalse : decide (s + 1 ≤ ∑ b : Fin t,
              if bp.evalStream x (qBlk q b) = true then 1 else 0) = false :=
            decide_eq_false (Nat.not_le.mpr (lt_of_not_ge hlt))
          exact hq hfalse
        refine le_trans htrue (Finset.sum_le_sum fun b _ => ?_)
        by_cases hb : bp.evalStream x (qBlk q b) = true <;> simp [X, hb, hfx]
      · have hnot : ¬ (s + 1 ≤ ∑ b : Fin t,
            if bp.evalStream x (qBlk q b) = true then 1 else 0) := fun hs =>
          hq (decide_eq_true hs)
        have hcomp_sum : (∑ b : Fin t, if bp.evalStream x (qBlk q b) = true then 1 else 0) +
            (∑ b : Fin t, if X b q = true then 1 else 0) = t := by
          rw [← Finset.sum_add_distrib]
          calc ∑ b : Fin t, ((if bp.evalStream x (qBlk q b) = true then (1 : Nat) else 0) +
                (if X b q = true then 1 else 0))
              = ∑ _b : Fin t, 1 := Finset.sum_congr rfl fun b _ => by
                  cases hb : bp.evalStream x (qBlk q b) <;> simp [X, hfx, hb]
            _ = t := by simp [t]
        omega
    have h2 : (t : ℝ) ≤ 2 * (hitCount X q : ℝ) := by exact_mod_cast (by omega : t ≤ 2 * hitCount X q)
    linarith
  have hAll : HasAllSubsetProdBound (unifProbDist (Fin (t * T) → Fin n)) X δ := by
    let e : (Fin (t * T) → Fin n) ≃ (Fin t → (Fin T → Fin n)) :=
      { toFun := qBlk
        invFun := fun g τ =>
          if hT : 0 < T then
            g ⟨τ.1 / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_le τ.isLt (le_of_eq (mul_comm t T)))⟩
              ⟨τ.1 % T, Nat.mod_lt _ hT⟩
          else
            False.elim (Nat.not_lt_zero τ.1
              (Nat.lt_of_lt_of_eq τ.isLt (show t * T = 0 by rw [show T = 0 by omega, mul_zero])))
        left_inv := fun q => funext fun τ => by
          have hT : 0 < T := by
            by_contra h0
            exact absurd (Nat.lt_of_lt_of_eq τ.isLt
              (show t * T = 0 by rw [show T = 0 by omega, mul_zero])) (Nat.not_lt_zero _)
          simp only [hT, ↓reduceDIte]
          have hEq : (τ.1 / T) * T + τ.1 % T = τ.1 := by rw [Nat.mul_comm, Nat.div_add_mod]
          exact congrArg q (Fin.ext hEq)
        right_inv := fun g => funext fun b => funext fun r => by
          have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) r.isLt
          simp only [hT, ↓reduceDIte]
          have hdiv : (b.1 * T + r.1) / T = b.1 := by
            rw [Nat.add_comm (b.1 * T) r.1, Nat.add_mul_div_right _ _ hT,
              Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hmod : (b.1 * T + r.1) % T = r.1 := by
            rw [Nat.mul_comm b.1 T, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          exact congrArg₂ g (Fin.ext hdiv) (Fin.ext hmod) }
    have hD2 : HasAllSubsetProdBound (unifProbDist (Fin t → (Fin T → Fin n)))
        (fun b g => decide (bp.evalStream x (g b) ≠ f x)) δ := by
      rw [unif_fun_eq_iid (Fin T → Fin n) t]
      exact iid_hasAllSubsetProdBound (n := t) (unifProbDist (Fin T → Fin n))
        (fun _ qb => bp.evalStream x qb ≠ f x) hδ0 (fun _ => hcomp x)
    refine hasAllSubsetProdBound_equiv e (unifProbDist (Fin (t * T) → Fin n))
      (unifProbDist (Fin t → (Fin T → Fin n))) (fun q => ?_) _ _ (fun _ _ => rfl) hD2
    simp only [unifProbDist, Fintype.card_fun, Fintype.card_fin, ← pow_mul]; rw [mul_comm T t]
  exact le_trans hsub
    (ik10_hoeffding_upper (unifProbDist (Fin (t * T) → Fin n)) X (γ := 1 / 2) hδ0 hδ.le
      (by norm_num) hAll)

private theorem nat_90_mul_sq_le_two_pow_div20 : ∀ n : Nat, 560 ≤ n → 90 * n ^ 2 ≤ 2 ^ (n / 20) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn; by_cases h580 : n < 580
      · have hq : n / 20 = 28 := by omega
        rw [hq]
        have hsq : n ^ 2 ≤ 579 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hnum : 90 * 579 ^ 2 ≤ 2 ^ 28 := by norm_num
        omega
      · let m := n - 20; have hm : 560 ≤ m := by omega
        have ihm := ih m (by omega) hm
        have hq : m / 20 + 1 = n / 20 := by omega
        have hm_eq : n = m + 20 := by omega
        have hm49 : 49 ≤ m := by omega
        have hsq : n ^ 2 ≤ 2 * m ^ 2 := by rw [hm_eq]; nlinarith
        calc 90 * n ^ 2 ≤ 2 * (90 * m ^ 2) := by nlinarith
          _ ≤ 2 * 2 ^ (m / 20) := Nat.mul_le_mul_left 2 ihm
          _ = 2 ^ (m / 20 + 1) := by rw [pow_succ, mul_comm]
          _ = 2 ^ (n / 20) := by rw [hq]

private theorem one_le_clog_two {m : Nat} (hm : 2 ≤ m) : 1 ≤ Nat.clog 2 m := by
  by_contra hlt; have h0 : Nat.clog 2 m = 0 := by omega
  have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m; rw [h0, pow_zero] at hle; omega

private theorem nat_clog_two_mul_le (a b : Nat) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num : 1 < 2) a) (Nat.le_pow_clog (by norm_num : 1 < 2) b)

private theorem half_lt_real_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2 : ℝ) ^ 2))
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog; linarith

private theorem two_lt_real_log_nine : (2 : ℝ) < Real.log 9 := by
  have h1 : Real.exp 2 < (9 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hex := Real.exp_one_lt_d9; have hex0 := (Real.exp_pos 1).le; nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at hlog

private theorem nat_clog_two_le_real_log {m : Nat} (hm : 2 ≤ m) {u : ℝ} (hmu : (m : ℝ) ≤ u) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.log u + 1 := by
  have h1 := one_le_clog_two hm
  have hpow : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hlt : ((2 ^ (Nat.clog 2 m - 1) : Nat) : ℝ) < u := lt_of_lt_of_le (by exact_mod_cast hpow) hmu
  have hlog := Real.log_lt_log (by positivity) hlt
  push_cast at hlog; rw [Real.log_pow, Nat.cast_sub h1, Nat.cast_one] at hlog
  have hlog2 := half_lt_real_log_two
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ Nat.clog 2 m by exact_mod_cast h1]
  nlinarith

private theorem rqbp_amp_me_lb {n T W : Nat} (hn : 560 ≤ n) (bp : RandomQueryBP n T W)
    (f : (Fin n → Bool) → Bool) (hne : ∃ x y : Fin n → Bool, f x ≠ f y)
    {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hcomp : bp.ComputesWithError (by omega : 1 ≤ n) f δ)
    (pubR : ProbDist (Fin n → Bool))
    (hpub_flip : ∀ J' R, isPivotal f J' R = true →
      pubR.p (Function.update R J' (!(R J'))) = pubR.p R)
    {γ₀ L : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_half : γ₀ ≤ 1 / 2)
    (hγ₀_gap : 90 * ((2 : ℝ) ^ (n / 20))⁻¹ < 2 * γ₀)
    (hL_gt2 : 2 < L) (hL_exp : Real.exp (-L) ≤ (2 / 9 : ℝ) * γ₀)
    (hpiv_lb : letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      ∀ j : Fin n, γ₀ ≤ (1 / 2 : ℝ) *
        probEvent (prodProbDist pubR (unifProbDist (Fin n)))
          (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true)) :
    2 ≤ W ∧
      ((11 : ℝ) / 518408640) * (1 / 2 - δ) ^ 2 * γ₀ * (n : ℝ) ^ 2 ≤
        (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / (1 / 2 - δ) ^ 2) + 1) * L := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨hW2, _⟩ := rqbp_nonconst_time_space_lb hn1 bp f hδ hne hcomp
  refine ⟨hW2, ?_⟩
  let η := (1 / 2 - δ) ^ 2
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := by dsimp only [η]; nlinarith
  let m := Nat.ceil (L / (2 * η))
  let s := m / 2
  let t := 2 * s + 1
  have ht_lb : L / (2 * η) ≤ (t : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : m ≤ t))
  have hm_lt : (m : ℝ) < L / (2 * η) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL2η_gt4 : 4 < L / (2 * η) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have ht1_le : ((t + 1 : Nat) : ℝ) ≤ L / η := by
    have htR : (t + 1 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : t + 1 ≤ m + 2)
    have hdiv : L / (2 * η) + L / (2 * η) = L / η := by field_simp [hη_pos.ne']; ring
    push_cast; linarith
  have ht_le : (t : ℝ) ≤ L / η := le_trans (by exact_mod_cast Nat.le_succ t) ht1_le
  have hamp := prop15_rqbp_amp hn1 bp f hδ hcomp s
  let bp' := ampBP bp s; let T' := t * T; let W' := (t + 1) * W
  have herr_le : Real.exp (-2 * η * (t : ℝ)) ≤ (2 / 9 : ℝ) * γ₀ := by
    have h2 : -2 * η * (t : ℝ) ≤ -L := by
      have hm := mul_le_mul_of_nonneg_left ht_lb (by positivity : 0 ≤ 2 * η)
      have hc : 2 * η * (L / (2 * η)) = L := by field_simp [hη_pos.ne']
      linarith
    exact le_trans (Real.exp_le_exp.mpr h2) hL_exp
  have hcomp' : bp'.ComputesWithError hn1 f ((2 / 9 : ℝ) * γ₀) := fun x => le_trans (hamp x) herr_le
  have hδ' : (2 / 9 : ℝ) * γ₀ < 1 / 2 := by linarith
  obtain ⟨hW'2, hT'_lb⟩ := rqbp_nonconst_time_space_lb hn1 bp' f hδ' hne hcomp'
  have hS'1 : 1 ≤ Nat.clog 2 W' := one_le_clog_two hW'2
  have hS'1R : (1 : ℝ) ≤ (Nat.clog 2 W' : ℝ) := by exact_mod_cast hS'1
  have hme : ((11 : ℝ) / 518408640) * γ₀ * (n : ℝ) ^ 2 ≤ (T' : ℝ) * (Nat.clog 2 W' : ℝ) := by
    by_cases hT' : T' < n ^ 2 / 4
    · let P := meQueryBPProtocol hn1 bp' f pubR
      let k := max 1 ((4 * T' + n - 1) / n)
      have h4T' : 3 * n < 4 * T' := by
        have h79 : (7 / 9 : ℝ) * (n : ℝ) ≤ (T' : ℝ) := by
          have : (1 - 2 * ((2 / 9 : ℝ) * γ₀)) * (n : ℝ) ≤ (T' : ℝ) := hT'_lb
          nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn1]
        have hcast : ((3 * n : Nat) : ℝ) < ((4 * T' : Nat) : ℝ) := by
          push_cast; linarith [show (560 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        exact_mod_cast hcast
      have hk4 : 4 ≤ k := le_trans ((Nat.le_div_iff_mul_le hn1).mpr (by omega)) (le_max_right 1 _)
      have hk1 : 1 ≤ k := by omega
      have hk_le : k ≤ n := by
        have hmul_div : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
        have h4T'_le : 4 * T' + 4 ≤ n * n := by
          have : 4 * (T' + 1) ≤ 4 * (n ^ 2 / 4) := Nat.mul_le_mul_left 4 hT'
          have : n ^ 2 = n * n := sq n; omega
        have hlt_n1 : 4 * T' + n - 1 < (n + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [max_le_iff]; exact ⟨hn1, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn1).mpr hlt_n1)⟩
      have hkn : (k - 1) * n ≤ 4 * T' := by
        have hk_eq : k = (4 * T' + n - 1) / n := by dsimp only [k]; omega
        rw [hk_eq, Nat.sub_mul, Nat.one_mul]
        have hmul := Nat.div_mul_le_self (4 * T' + n - 1) n; omega
      have hPC_le : (P.C : ℝ) * (n : ℝ) ≤ 8 * (T' : ℝ) * (Nat.clog 2 W' : ℝ) := by
        have hprod1 : 1 ≤ (k - 1) * Nat.clog 2 W' := Nat.mul_pos (by omega) hS'1
        have hPC_nat : P.C ≤ 2 * ((k - 1) * Nat.clog 2 W') := by change (k - 1) * Nat.clog 2 W' + 1 ≤ _; omega
        have hle_T : P.C * n ≤ 2 * (4 * T' * Nat.clog 2 W') := by
          calc P.C * n ≤ 2 * ((k - 1) * Nat.clog 2 W') * n := Nat.mul_le_mul_right n hPC_nat
            _ = 2 * (((k - 1) * n) * Nat.clog 2 W') := by ring
            _ ≤ 2 * (4 * T' * Nat.clog 2 W') :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hkn)
        have hcast : ((P.C * n : Nat) : ℝ) ≤ ((2 * (4 * T' * Nat.clog 2 W') : Nat) : ℝ) := by exact_mod_cast hle_T
        push_cast at hcast; linarith
      have hexp2 := k_mul_exp_le_inv_two_pow (by omega : 144 ≤ n) hk_le
      let γ := γ₀ - ((2 : ℝ) ^ (n / 20))⁻¹
      have hγ0 : 0 < γ := by dsimp only [γ]; linarith
      have hγ_half : γ < 1 / 2 := by dsimp only [γ]; linarith [show (0 : ℝ) < ((2 : ℝ) ^ (n / 20))⁻¹ by positivity]
      have h13 := prop13_pub_cost_lb_near_half hk1 (by omega : 480 ≤ n) P hγ0 hγ_half
        (fun j => by
          have herr0 := prop14_err0_general hn1 bp' f pubR hpub_flip j
          have hpiv := hpiv_lb j
          dsimp only [P, γ] at herr0 hexp2 ⊢; linarith)
        (by
          have herr1 := prop14_err1_bound hn1 bp' f pubR hcomp'
          dsimp only [P, γ] at herr1 hexp2 ⊢; linarith)
      have h13_n := mul_le_mul_of_nonneg_right h13 (Nat.cast_nonneg n)
      have hγ_lb : (44 / 45 : ℝ) * γ₀ ≤ γ := by dsimp only [γ]; linarith
      have hprod_lb : ((44 : ℝ) / (45 * 2880048)) * γ₀ * (n : ℝ) ^ 2 ≤ (P.C : ℝ) * (n : ℝ) := by
        have hstep1 : ((1 : ℝ) / 2880048) * γ * (n : ℝ) ^ 2 ≤ (P.C : ℝ) * (n : ℝ) := by
          calc ((1 : ℝ) / 2880048) * γ * (n : ℝ) ^ 2
              = (1 / 2880048 : ℝ) * γ * (n : ℝ) * (n : ℝ) := by ring
            _ ≤ (P.C : ℝ) * (n : ℝ) := h13_n
        have hstep2 : ((44 : ℝ) / (45 * 2880048)) * γ₀ * (n : ℝ) ^ 2 ≤
            ((1 : ℝ) / 2880048) * γ * (n : ℝ) ^ 2 := by
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2880048) * (n : ℝ) ^ 2 := by positivity
          calc ((44 : ℝ) / (45 * 2880048)) * γ₀ * (n : ℝ) ^ 2
              = ((44 / 45 : ℝ) * γ₀) * (((1 : ℝ) / 2880048) * (n : ℝ) ^ 2) := by ring
            _ ≤ γ * (((1 : ℝ) / 2880048) * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hγ_lb hnn
            _ = ((1 : ℝ) / 2880048) * γ * (n : ℝ) ^ 2 := by ring
        exact le_trans hstep2 hstep1
      calc ((11 : ℝ) / 518408640) * γ₀ * (n : ℝ) ^ 2
          ≤ ((11 : ℝ) / 259204320) * γ₀ * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hγ₀_pos.le) (sq_nonneg _)
        _ = (1 / 8 : ℝ) * (((44 : ℝ) / (45 * 2880048)) * γ₀ * (n : ℝ) ^ 2) := by ring
        _ ≤ (1 / 8 : ℝ) * (8 * (T' : ℝ) * (Nat.clog 2 W' : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hprod_lb hPC_le) (by norm_num)
        _ = (T' : ℝ) * (Nat.clog 2 W' : ℝ) := by ring
    · have h4T' : n ^ 2 ≤ 4 * T' + 3 := by omega
      have h4T'R : (n : ℝ) ^ 2 ≤ 4 * (T' : ℝ) + 3 := by exact_mod_cast h4T'
      have hn560 : (560 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h560sq : (560 : ℝ) * 560 ≤ (n : ℝ) ^ 2 := by
        calc (560 : ℝ) * 560 ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hn560 hn560 (by norm_num) (by linarith)
          _ = (n : ℝ) ^ 2 := (sq _).symm
      have hT_ge : (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤ (T' : ℝ) := by linarith
      have hcoeff : ((11 : ℝ) / 518408640) * γ₀ ≤ 1 / 5 := by linarith
      calc ((11 : ℝ) / 518408640) * γ₀ * (n : ℝ) ^ 2
          ≤ (1 / 5 : ℝ) * (n : ℝ) ^ 2 * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ ≤ (T' : ℝ) * (Nat.clog 2 W' : ℝ) := mul_le_mul hT_ge hS'1R (by norm_num) (Nat.cast_nonneg _)
  have hS'_le : (Nat.clog 2 W' : ℝ) ≤
      (Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1 := by
    have hclog_mul : (Nat.clog 2 W' : ℝ) ≤ (Nat.clog 2 (t + 1) : ℝ) + (Nat.clog 2 W : ℝ) := by
      exact_mod_cast nat_clog_two_mul_le (t + 1) W
    have hclog_t1 : (Nat.clog 2 (t + 1) : ℝ) ≤ 2 * Real.log (L / η) + 1 :=
      nat_clog_two_le_real_log (by omega : 2 ≤ t + 1) ht1_le
    rw [Real.log_div (by linarith) hη_pos.ne'] at hclog_t1
    have hlog_inv : Real.log (1 / η) = -Real.log η := by rw [one_div, Real.log_inv]
    linarith
  have hT'_eq : (T' : ℝ) = (t : ℝ) * (T : ℝ) := by exact_mod_cast rfl
  have hprod_le : (T' : ℝ) * (Nat.clog 2 W' : ℝ) ≤
      (L / η) * (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1) := by
    rw [hT'_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg T)) hS'_le
      (Nat.cast_nonneg _) (by positivity)
  have hmulη := mul_le_mul_of_nonneg_left (le_trans hme hprod_le) hη_pos.le
  have hrightη : η * ((L / η) * (T : ℝ) *
      ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1)) =
      (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1) * L := by
    field_simp [hη_pos.ne']
  rw [hrightη] at hmulη
  exact le_trans (le_of_eq (by dsimp only [η]; ring)) hmulη

/-- **`Theorem 2`** (Dinur `TR23-084` Theorem 2 — General Boolean Function Random-Query
Time-Space Lower Bound with `560 ≤ n` and `[P2-DIN23-THM2-K1]`):
for any non-constant `f : (Fin n → Bool) → Bool` (`n ≥ 560`) and `bp : RandomQueryBP n T W`
computing `f` with error `0 ≤ δ < 1 / 2`, letting `I := totalInfluence f`, `η := (1 / 2 - δ)^2`,
and `L := Real.log (9 * n / I)`, we have `2 ≤ W` and
`(11 / 1036817280) * η * n * I ≤ T * (Nat.clog 2 W + 2 * Real.log L + 2 * Real.log (1 / η) + 1) * L`. -/
theorem thm2_rqbp_time_space_lb {n T W : Nat} (hn : 560 ≤ n)
    (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool)
    (hne : ∃ x y : Fin n → Bool, f x ≠ f y) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcomp : bp.ComputesWithError (by omega : 1 ≤ n) f δ) :
    let I := totalInfluence f
    let η := (1 / 2 - δ) ^ 2
    let L := Real.log (9 * (n : ℝ) / I)
    2 ≤ W ∧
      ((11 : ℝ) / 1036817280) * η * (n : ℝ) * I ≤
        (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1) * L := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨hW2, hT_lb⟩ := rqbp_nonconst_time_space_lb hn1 bp f hδ hne hcomp
  refine ⟨hW2, ?_⟩
  let I := totalInfluence f; let η := (1 / 2 - δ) ^ 2; let L := Real.log (9 * (n : ℝ) / I)
  have hI_pos : 0 < I := totalInfluence_pos_of_ne f hne
  have hI_le : I ≤ (n : ℝ) := totalInfluence_le_n f
  have hη_pos : 0 < η := by positivity
  have h9_le : (9 : ℝ) ≤ 9 * (n : ℝ) / I := by rw [le_div_iff₀ hI_pos]; linarith
  have hL_gt2 : 2 < L := lt_of_lt_of_le two_lt_real_log_nine (Real.log_le_log (by norm_num) h9_le)
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogη_pos : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη_pos]; dsimp only [η]; nlinarith)
  have hS1 : (1 : ℝ) ≤ (Nat.clog 2 W : ℝ) := by exact_mod_cast one_le_clog_two hW2
  by_cases hI_small : I ≤ 90 * (n : ℝ) * ((2 : ℝ) ^ (n / 20))⁻¹
  · have hpow_le : 90 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 20) := by exact_mod_cast nat_90_mul_sq_le_two_pow_div20 n hn
    have hnI_le : (n : ℝ) * I ≤ 1 := by
      calc (n : ℝ) * I ≤ (90 * (n : ℝ) ^ 2) * ((2 : ℝ) ^ (n / 20))⁻¹ := by
            have := mul_le_mul_of_nonneg_left hI_small (Nat.cast_nonneg n); linarith
        _ ≤ ((2 : ℝ) ^ (n / 20)) * ((2 : ℝ) ^ (n / 20))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hT_ge : 4 * η * 560 ≤ (T : ℝ) := by
      have : 4 * η ≤ 1 - 2 * δ := by dsimp only [η]; nlinarith
      have hn560 : (560 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact le_trans (by nlinarith) hT_lb
    have hfac_ge : (1 : ℝ) ≤ (Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1 := by linarith
    have hrhs_ge : 4 * η * 560 * 2 ≤
        (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1) * L := by
      calc 4 * η * 560 * 2 = (4 * η * 560 * 1) * 2 := by ring
        _ ≤ ((T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log L + 2 * Real.log (1 / η) + 1)) * L :=
            mul_le_mul (mul_le_mul hT_ge hfac_ge (by positivity) (by positivity)) hL_gt2.le
              (by norm_num) (by positivity)
    have hlhs_le : ((11 : ℝ) / 1036817280) * η * (n : ℝ) * I ≤ 4 * η * 560 * 2 := by
      have : ((11 : ℝ) / 1036817280) * η * ((n : ℝ) * I) ≤ ((11 : ℝ) / 1036817280) * η * 1 :=
        mul_le_mul_of_nonneg_left hnI_le (by positivity)
      linarith
    exact le_trans hlhs_le hrhs_ge
  · have hI_big : 90 * (n : ℝ) * ((2 : ℝ) ^ (n / 20))⁻¹ < I := lt_of_not_ge hI_small
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hγ₀_pos : 0 < I / (2 * (n : ℝ)) := div_pos hI_pos (by positivity)
    have hγ₀_half : I / (2 * (n : ℝ)) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hγ₀_gap : 90 * ((2 : ℝ) ^ (n / 20))⁻¹ < 2 * (I / (2 * (n : ℝ))) := by
      rw [show 2 * (I / (2 * (n : ℝ))) = I / (n : ℝ) by field_simp [hn0.ne'], lt_div_iff₀ hn0]
      linarith
    have hL_exp : Real.exp (-L) ≤ (2 / 9 : ℝ) * (I / (2 * (n : ℝ))) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith [hn0]) hI_pos), inv_div]
      exact le_of_eq (by field_simp [hn0.ne'])
    have hpiv_lb : ∀ j : Fin n, I / (2 * (n : ℝ)) ≤ (1 / 2 : ℝ) *
        probEvent (prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (Fin n)))
          (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true) := fun j => by
      let eRV : ((Fin n → Bool) × Fin n) ≃ (Fin n × (Fin n → Bool)) :=
        { toFun := fun rv => (finAdd j rv.2, rv.1)
          invFun := fun pr => (pr.2, finSub pr.1 j)
          left_inv := fun ⟨R, V⟩ => Prod.ext rfl (by
            simpa [finSub, finAdd_comm] using (finSub_eq_iff (finAdd j V) j V).mpr (finAdd_comm V j))
          right_inv := fun ⟨J', R⟩ => Prod.ext (by
            have h := finAdd_finNeg_add J' j; rwa [finAdd_comm] at h) rfl }
      have heq : probEvent (prodProbDist (unifProbDist (Fin n → Bool)) (unifProbDist (Fin n)))
            (fun rv => isPivotal f (finAdd j rv.2) rv.1 = true) =
          probEvent (prodProbDist (unifProbDist (Fin n)) (unifProbDist (Fin n → Bool)))
            (fun pr => isPivotal f pr.1 pr.2 = true) := by
        unfold probEvent prodProbDist unifProbDist; dsimp only
        exact Fintype.sum_equiv eRV _ _ fun ⟨R, V⟩ => by simp [eRV, mul_comm]
      dsimp only [I]
      rw [heq, prop2_totalInfluence_eq_n_mul_prob_pivotal hn1 f]
      exact le_of_eq (by field_simp [hn0.ne'])
    have hmain := (rqbp_amp_me_lb hn bp f hne hδ0 hδ hcomp (unifProbDist (Fin n → Bool))
      (fun _ _ _ => rfl) hγ₀_pos hγ₀_half hγ₀_gap hL_gt2 hL_exp hpiv_lb).2
    have hsimp : ((11 : ℝ) / 518408640) * (1 / 2 - δ) ^ 2 * (I / (2 * (n : ℝ))) * (n : ℝ) ^ 2 =
        ((11 : ℝ) / 1036817280) * η * (n : ℝ) * I := by
      dsimp only [η]; field_simp [hn0.ne']; ring
    dsimp only [I, η, L] at hsimp hmain ⊢; linarith

/-- The `Majority` function on `n` bits: `decide (n / 2 < hammingWeight x)`. -/
def majorityFun (n : Nat) (x : Fin n → Bool) : Bool := decide (n / 2 < hammingWeight x)

/-- Middle-layer inputs `HammingWeight ∈ {n / 2, n / 2 + 1}` (`[E-DIN23-3]`). -/
def MidWeight (n : Nat) : Type :=
  { x : Fin n → Bool // hammingWeight x = n / 2 ∨ hammingWeight x = n / 2 + 1 }

private theorem hammingWeight_update_true {n : Nat} (x : Fin n → Bool) {j : Fin n}
    (hj : x j = false) : hammingWeight (Function.update x j true) = hammingWeight x + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter fun ℓ : Fin n => Function.update x j true ℓ = true) =
      insert j (Finset.univ.filter fun ℓ : Fin n => x ℓ = true) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : ℓ = j
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  rw [hset, Finset.card_insert_of_notMem (by simp [hj])]

private theorem hammingWeight_update_false {n : Nat} (x : Fin n → Bool) {j : Fin n}
    (hj : x j = true) : hammingWeight x = hammingWeight (Function.update x j false) + 1 := by
  let y := Function.update x j false
  have hxy : Function.update y j true = x := funext fun ℓ => by
    by_cases h : ℓ = j
    · subst h; simp [hj]
    · simp [y, Function.update_of_ne h]
  have h := hammingWeight_update_true y (Function.update_self j false x)
  rwa [hxy] at h

private theorem midWeight_nonempty (n : Nat) : Nonempty (MidWeight n) := by
  let x₀ : Fin n → Bool := fun i => decide (i.1 < n / 2)
  have hhw : hammingWeight x₀ = n / 2 := by
    unfold hammingWeight x₀
    let f : Fin (n / 2) ↪ Fin n := ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
    have himg : (Finset.univ.filter fun i : Fin n => decide (i.1 < n / 2) = true) =
        Finset.univ.map f := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map, f]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ⟨⟨x₀, Or.inl hhw⟩⟩

private instance (n : Nat) : Fintype (MidWeight n) := Subtype.fintype _
private instance (n : Nat) : Nonempty (MidWeight n) := midWeight_nonempty n

/-- Uniform distribution on `MidWeight n` (strings of Hamming weight `n / 2` or `n / 2 + 1`). -/
noncomputable def midWeightDist (n : Nat) : ProbDist (Fin n → Bool) :=
  mapProbDist Subtype.val (unifProbDist (MidWeight n))

private theorem midWeightDist_p_eq (n : Nat) (x : Fin n → Bool) :
    (midWeightDist n).p x =
      if hammingWeight x = n / 2 ∨ hammingWeight x = n / 2 + 1 then
        (Fintype.card (MidWeight n) : ℝ)⁻¹
      else 0 := by
  unfold midWeightDist mapProbDist unifProbDist; dsimp only
  by_cases hx : hammingWeight x = n / 2 ∨ hammingWeight x = n / 2 + 1
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : MidWeight n)]
    · simp
    · intro y _ hne; have : y.1 ≠ x := fun h => hne (Subtype.ext h); simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_eq_zero fun y _ => by
      have : y.1 ≠ x := fun h => hx (h ▸ y.2); simp [this]

private theorem midWeight_flip_invariant (n : Nat) (J' : Fin n) (R : Fin n → Bool)
    (hpiv : isPivotal (majorityFun n) J' R = true) :
    (midWeightDist n).p (Function.update R J' (!(R J'))) = (midWeightDist n).p R := by
  have hne : majorityFun n R ≠ majorityFun n (Function.update R J' (!(R J'))) := by
    simpa [isPivotal] using hpiv
  have hboth : (hammingWeight R = n / 2 ∨ hammingWeight R = n / 2 + 1) ∧
      (hammingWeight (Function.update R J' (!(R J'))) = n / 2 ∨
        hammingWeight (Function.update R J' (!(R J'))) = n / 2 + 1) := by
    cases hRJ : R J'
    · rw [hRJ] at hne; simp only [Bool.not_false] at hne ⊢
      have hw := hammingWeight_update_true R hRJ; unfold majorityFun at hne; rw [hw] at hne
      have hcut : hammingWeight R = n / 2 := by
        by_contra h; rcases lt_or_gt_of_ne h with hlt | hgt
        · simp [show ¬ n / 2 < hammingWeight R by omega, show ¬ n / 2 < hammingWeight R + 1 by omega] at hne
        · simp [show n / 2 < hammingWeight R by omega, show n / 2 < hammingWeight R + 1 by omega] at hne
      exact ⟨Or.inl hcut, Or.inr (by omega)⟩
    · rw [hRJ] at hne; simp only [Bool.not_true] at hne ⊢
      have hw := hammingWeight_update_false R hRJ; unfold majorityFun at hne; rw [hw] at hne
      have hcut : hammingWeight (Function.update R J' false) = n / 2 := by
        by_contra h; rcases lt_or_gt_of_ne h with hlt | hgt
        · simp [show ¬ n / 2 < hammingWeight (Function.update R J' false) + 1 by omega,
            show ¬ n / 2 < hammingWeight (Function.update R J' false) by omega] at hne
        · simp [show n / 2 < hammingWeight (Function.update R J' false) + 1 by omega,
            show n / 2 < hammingWeight (Function.update R J' false) by omega] at hne
      exact ⟨Or.inr (by omega), Or.inl hcut⟩
  rw [midWeightDist_p_eq, midWeightDist_p_eq]; simp only [hboth.1, hboth.2, ↓reduceIte]

private theorem midWeight_pivotal_count {n : Nat} (hodd : n % 2 = 1) (x : Fin n → Bool)
    (hx : hammingWeight x = n / 2 ∨ hammingWeight x = n / 2 + 1) :
    (Finset.univ.filter fun J' : Fin n => isPivotal (majorityFun n) J' x = true).card = (n + 1) / 2 := by
  have htrue : (Finset.univ.filter fun J' : Fin n => x J' = true).card = hammingWeight x := rfl
  rcases hx with hw | hw
  · have hfilt : (Finset.univ.filter fun J' : Fin n => isPivotal (majorityFun n) J' x = true) =
        Finset.univ.filter fun J' : Fin n => ¬ (x J' = true) := by
      ext J'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPivotal, decide_eq_true_eq]
      cases hxJ : x J'
      · simp only [Bool.not_false, Bool.false_eq_true, not_false_eq_true, iff_true]
        unfold majorityFun; rw [hammingWeight_update_true x hxJ, hw]
        simp [show ¬ n / 2 < n / 2 by omega, show n / 2 < n / 2 + 1 by omega]
      · simp only [Bool.not_true, not_true_eq_false, iff_false]
        have hwf := hammingWeight_update_false x hxJ
        unfold majorityFun; rw [show hammingWeight (Function.update x J' false) = n / 2 - 1 by omega, hw]
        simp [show ¬ n / 2 < n / 2 - 1 by omega]
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun J' : Fin n => x J' = true)
    rw [hfilt]; simp only [Finset.card_univ, Fintype.card_fin, htrue, hw] at hadd; omega
  · have hfilt : (Finset.univ.filter fun J' : Fin n => isPivotal (majorityFun n) J' x = true) =
        Finset.univ.filter fun J' : Fin n => x J' = true := by
      ext J'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPivotal, decide_eq_true_eq]
      cases hxJ : x J'
      · simp only [Bool.not_false, Bool.false_eq_true, iff_false]
        unfold majorityFun; rw [hammingWeight_update_true x hxJ, hw]
        simp [show n / 2 < n / 2 + 1 by omega, show n / 2 < n / 2 + 2 by omega]
      · simp only [Bool.not_true, iff_true]
        have hwf := hammingWeight_update_false x hxJ
        unfold majorityFun; rw [show hammingWeight (Function.update x J' false) = n / 2 by omega, hw]
        simp [show n / 2 < n / 2 + 1 by omega, show ¬ n / 2 < n / 2 by omega]
    rw [hfilt, htrue, hw]; omega

private theorem midWeight_prob_pivotal_ge_half {n : Nat} (hn1 : 1 ≤ n) (hodd : n % 2 = 1) (j : Fin n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    (1 / 2 : ℝ) ≤ probEvent (prodProbDist (midWeightDist n) (unifProbDist (Fin n)))
      (fun rv => isPivotal (majorityFun n) (finAdd j rv.2) rv.1 = true) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hval : probEvent (prodProbDist (midWeightDist n) (unifProbDist (Fin n)))
      (fun rv => isPivotal (majorityFun n) (finAdd j rv.2) rv.1 = true) =
      (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) := by
    unfold probEvent prodProbDist; dsimp only; rw [Fintype.sum_prod_type]
    have hrow : ∀ R : Fin n → Bool,
        (∑ V : Fin n, if isPivotal (majorityFun n) (finAdd j V) R = true then
            (midWeightDist n).p R * (unifProbDist (Fin n)).p V else 0) =
          (midWeightDist n).p R * ((((n + 1) / 2 : Nat) : ℝ) / (n : ℝ)) := fun R => by
      by_cases hR : hammingWeight R = n / 2 ∨ hammingWeight R = n / 2 + 1
      · have hre : (∑ V : Fin n, if isPivotal (majorityFun n) (finAdd j V) R = true then
              (midWeightDist n).p R * (unifProbDist (Fin n)).p V else 0) =
            ∑ J' : Fin n, if isPivotal (majorityFun n) J' R = true then
              (midWeightDist n).p R * (n : ℝ)⁻¹ else 0 := by
          refine Fintype.sum_equiv (finAddEquiv j) _ _ fun V => ?_
          dsimp only [finAddEquiv, Equiv.coe_fn_mk, unifProbDist]
          rw [finAdd_comm j V, Fintype.card_fin]; rfl
        rw [hre, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          midWeight_pivotal_count hodd R hR]; ring
      · have hp0 : (midWeightDist n).p R = 0 := by rw [midWeightDist_p_eq]; simp [hR]
        simp [hp0]
    simp_rw [hrow, ← Finset.sum_mul, (midWeightDist n).sum_one, one_mul]
  rw [hval, le_div_iff₀ hn_pos]
  have hnumR : (n : ℝ) ≤ 2 * (((n + 1) / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
  linarith

/-- Generalized error-`δ` quadratic time-space lower bound for `majorityFun n` (`560 ≤ n`,
`n` odd, `0 ≤ δ < 1 / 2`) proved via `MidWeight n` (`[E-DIN23-3]`). -/
theorem thm3_majority_time_space_lb_eps {n T W : Nat} (hn : 560 ≤ n) (hodd : n % 2 = 1)
    (bp : RandomQueryBP n T W) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcomp : bp.ComputesWithError (by omega : 1 ≤ n) (majorityFun n) δ) :
    let η := (1 / 2 - δ) ^ 2
    2 ≤ W ∧
      ((11 : ℝ) / 2073634560) * η * (n : ℝ) ^ 2 ≤
        (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log (Real.log 18) + 2 * Real.log (1 / η) + 1) *
          Real.log 18 := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hne : ∃ x y : Fin n → Bool, majorityFun n x ≠ majorityFun n y := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have hw0 : hammingWeight (fun _ : Fin n => false) = 0 := by unfold hammingWeight; simp
    have hw1 : hammingWeight (fun _ : Fin n => true) = n := by unfold hammingWeight; simp
    unfold majorityFun; rw [hw0, hw1]; simp [show ¬ n / 2 < 0 by omega, show n / 2 < n by omega]
  have hL18 : 2 < Real.log 18 := lt_of_lt_of_le two_lt_real_log_nine (Real.log_le_log (by norm_num) (by norm_num))
  have hγ₀_gap : 90 * ((2 : ℝ) ^ (n / 20))⁻¹ < 2 * (1 / 4 : ℝ) := by
    have hpow : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ (n / 20) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 28 ≤ n / 20)
    have hinv : ((2 : ℝ) ^ (n / 20))⁻¹ ≤ ((2 : ℝ) ^ 28)⁻¹ := inv_anti₀ (by positivity) hpow
    linarith [show 90 * ((2 : ℝ) ^ 28)⁻¹ < (1 / 2 : ℝ) by norm_num]
  have hL_exp : Real.exp (-Real.log 18) ≤ (2 / 9 : ℝ) * (1 / 4 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hmain := rqbp_amp_me_lb hn bp (majorityFun n) hne hδ0 hδ hcomp (midWeightDist n)
    (midWeight_flip_invariant n) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hγ₀_gap
    hL18 hL_exp (fun j => by linarith [midWeight_prob_pivotal_ge_half hn1 hodd j])
  exact ⟨hmain.1, le_trans (le_of_eq (by ring)) hmain.2⟩

/-- **`Theorem 3`** (Dinur `TR23-084` Theorem 3 — `Majority` Random-Query `Ω(n^2)`
Time-Space Tradeoff at Bounded Error `1 / 3`):
there exists a uniform constant `c > 0` such that for all odd `n ≥ 560` and every
`bp : RandomQueryBP n T W` computing `majorityFun n` with error `1 / 3`,
`2 ≤ W` and `c * n ^ 2 ≤ T * Nat.clog 2 W`. -/
theorem thm3_majority_time_space_lb :
    ∃ c : ℝ, 0 < c ∧ ∀ {n T W : Nat} (hn : 560 ≤ n), n % 2 = 1 →
      ∀ (bp : RandomQueryBP n T W),
        bp.ComputesWithError (by omega : 1 ≤ n) (majorityFun n) (1 / 3) →
        2 ≤ W ∧ c * (n : ℝ) ^ 2 ≤ (T : ℝ) * (Nat.clog 2 W : ℝ) := by
  refine ⟨11 / (2073634560 * 36 * 106 * 17), by norm_num, fun {n T W} hn hodd bp hcomp => ?_⟩
  obtain ⟨hW2, hlb⟩ := thm3_majority_time_space_lb_eps hn hodd bp (by norm_num) (by norm_num) hcomp
  refine ⟨hW2, ?_⟩
  have hS1 : (1 : ℝ) ≤ (Nat.clog 2 W : ℝ) := by exact_mod_cast one_le_clog_two hW2
  have hL18 : Real.log 18 ≤ 17 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)]
  have hL18_pos : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hLL18 : Real.log (Real.log 18) ≤ 17 := le_trans (Real.log_le_sub_one_of_pos hL18_pos) (by linarith)
  have hL36 : Real.log (1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2) ≤ 35 := by
    rw [show 1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2 = (36 : ℝ) by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36)]
  have hfac : (Nat.clog 2 W : ℝ) + 2 * Real.log (Real.log 18) +
      2 * Real.log (1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2) + 1 ≤ 106 * (Nat.clog 2 W : ℝ) := by linarith
  have hfac_nn : 0 ≤ (Nat.clog 2 W : ℝ) + 2 * Real.log (Real.log 18) +
      2 * Real.log (1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2) + 1 := by
    have : 0 ≤ Real.log (Real.log 18) := Real.log_nonneg (by
      linarith [two_lt_real_log_nine, Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by norm_num : (9 : ℝ) ≤ 18)])
    have : 0 ≤ Real.log (1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2) := Real.log_nonneg (by norm_num)
    linarith
  have hmul : (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log (Real.log 18) +
        2 * Real.log (1 / (1 / 2 - (1 / 3 : ℝ)) ^ 2) + 1) * Real.log 18 ≤
      (T : ℝ) * (106 * (Nat.clog 2 W : ℝ)) * 17 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg T)) hL18 hL18_pos.le
      (mul_nonneg (Nat.cast_nonneg T) (by positivity))
  linarith

end AmplificationAndMainBounds

/-! ## Section 4: Cross-Barrier & Bounded-Arithmetic Synthesis -/

section BarrierSynthesis

/-- **Cross-Barrier & Bounded-Arithmetic Contrast Synthesis (`dinur23_classical_and_bounded_arith_barriers`):**
unites unconditional Dinur `TR23-084` `Theorem 2` & `Theorem 3` time-space lower bounds with
three classical barriers (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
`razborov_rudich_natural_proofs_barrier`, `algebrization_prevents_p_eq_np_and_p_neq_np`) and
Pich bounded-arithmetic `V⁰` circuit lower-bound unprovability and `VTC⁰`/`VNC¹` collapse
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`), requiring no `Peano` consistency assumption. -/
theorem dinur23_classical_and_bounded_arith_barriers :
    ((∃ c : ℝ, 0 < c ∧ ∀ {n T W : Nat} (hn : 560 ≤ n), n % 2 = 1 →
        ∀ (bp : RandomQueryBP n T W),
          bp.ComputesWithError (by omega : 1 ≤ n) (majorityFun n) (1 / 3) →
          2 ≤ W ∧ c * (n : ℝ) ^ 2 ≤ (T : ℝ) * (Nat.clog 2 W : ℝ)) ∧
      (∀ {n T W : Nat} (hn : 560 ≤ n) (bp : RandomQueryBP n T W) (f : (Fin n → Bool) → Bool),
        (∃ x y : Fin n → Bool, f x ≠ f y) → ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 / 2 →
        bp.ComputesWithError (by omega : 1 ≤ n) f δ →
        2 ≤ W ∧ (11 / 1036817280 : ℝ) * (1 / 2 - δ) ^ 2 * (n : ℝ) * totalInfluence f ≤
          (T : ℝ) * ((Nat.clog 2 W : ℝ) + 2 * Real.log (Real.log (9 * (n : ℝ) / totalInfluence f)) +
            2 * Real.log (1 / (1 / 2 - δ) ^ 2) + 1) *
            Real.log (9 * (n : ℝ) / totalInfluence f))) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (PNP.AlgebrizationBarrier.algExtOracle
            PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨⟨thm3_majority_time_space_lb,
      fun {_ _ _} hn bp f hne {_} hδ0 hδ hcomp => thm2_rqbp_time_space_lb hn bp f hne hδ0 hδ hcomp⟩,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1,
      PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩

/-- **`Peano`-Consistency Capstone (`dinur23_peano_incompleteness_capstone`):**
strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this capstone,
joining `dinur23_classical_and_bounded_arith_barriers`,
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`
(`Peano ⊬ counterexampleWordwiseEqBstar`), and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem dinur23_peano_incompleteness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ c : ℝ, 0 < c ∧ ∀ {n T W : Nat} (hn : 560 ≤ n), n % 2 = 1 →
        ∀ (bp : RandomQueryBP n T W),
          bp.ComputesWithError (by omega : 1 ≤ n) (majorityFun n) (1 / 3) →
          2 ≤ W ∧ c * (n : ℝ) ^ 2 ≤ (T : ℝ) * (Nat.clog 2 W : ℝ)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) :=
  ⟨dinur23_classical_and_bounded_arith_barriers.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.2⟩

end BarrierSynthesis

end PNP.Dinur23RandomQueryBPLowerBounds
