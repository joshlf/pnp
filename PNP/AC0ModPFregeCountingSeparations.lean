/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ModPFregeCountingCore
import PNP.ModularFregeSeparations
import PNP.TC0FregeSimulations

/-!
# `AC⁰[p]`/`V⁰[p]` Counting Barriers, Pairwise Incomparability, and `TC⁰`-Frege Collapse

This module completes the `AC⁰[p]`-Frege, `V⁰[p]` / `VTC⁰` bounded-arithmetic, and threshold-logic
(`CP*`, `TC⁰`-Frege, `PK`) chapters of the Modular Counting Principles theory
(Beame–Impagliazzo–Krajíček–Pitassi–Pudlák *STOC* 1994 / *Proc. LMS* 1996;
Buss–Grigoriev–Impagliazzo–Pitassi *JCSS* 2001; Riis *APAL* 1997; Razborov 1987; Smolensky 1987;
Cook–Nguyen 2010), building on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`,
`PNP.AC0ModPFregeCountingCore`, `PNP.ModularFregeSeparations`, and `PNP.TC0FregeSimulations`:

1. **Section 1 — `V⁰[p]`/`AC⁰[p]` Counting Power, Smolensky Barriers, & Prime Incomparability:**
   - Synthesizes depth-`1` polynomial `AC⁰[p]`-Frege refutations of `Count_m^N` when `p ∣ m` and
     `p ∤ N`, the unconditional exponential `AC⁰`-Frege lower bound and `AC⁰ ⊊_p AC⁰[p]` dominance,
     Smolensky's `AC⁰[p]` circuit and interpolant exponential lower bounds against `Mod_q` (`p ≠ q`),
     the BIKPP `Ω(N / q²)` `k`-evaluated `QMatchTreeDeriv` height lower bound over `AC⁰ + Count_p`
     (explicitly recording that unrestricted non-tree-evaluated `AC⁰[p]`-Frege lower bounds on
     `Count_q^N` remain open), and all-prime pairwise incomparability `V⁰(p) ⋈ V⁰(q)`.
2. **Section 2 — Constructive Unary Cutting Planes, `TC⁰`-Frege, & `Frege` Collapse + `V⁰[p] ⊊ VTC⁰`:**
   - Constructs explicit polynomial-size, polynomial unary-weight Cutting Planes refutations
     (`CPProof` and `cpUnarySize`) for `countCNF S` (`UniformCountSpec m`, `1 ≤ m`, `¬ (m ∣ S.numV)`),
     by deriving `∑_{e ∈ S.inc v} x_e ≤ 1` in `O(|S.inc v|²)` steps per vertex from pairwise
     exclusion clauses, summing both orientations across all vertices via `S.uniform`, dividing by `m`
     to obtain `∑ x_e ≥ ⌊N/m⌋ + 1` and `-∑ x_e ≥ -⌊N/m⌋`, and adding to `0 ≥ 1`.
   - Specializes to `countCompleteCNF m N` and `countCycleCNF m N`, lifts to polynomial `TC⁰`-Frege
     (`PKTRefutation`) and unrestricted `Frege` (`FregeRefutation`) via `cp_to_tc0_frege` and
     `tc0_frege_to_frege`, and pairs with `V⁰[p] ⊊ VTC⁰` for every prime `p`.
-/

namespace PNP.AC0ModPFregeCountingSeparations

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates FregeRefutation pkFregeSystem)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const)
open PNP.TC0Frege
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.ModularFregeSeparations
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore

private theorem inc_length_le_numE {m : Nat} (S : UniformCountSpec m) (v : Fin S.numV) :
    (S.inc v).length ≤ S.numE := by
  have hnd := S.inc_nodup v
  calc (S.inc v).length
      = (S.inc v).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset (Fin S.numE)).card := Finset.card_le_univ _
    _ = S.numE := Fintype.card_fin S.numE

/-! ## Section 1: `V⁰[p]` / `AC⁰[p]` Counting Power, Smolensky Barriers, & Prime Incomparability -/

/-- **Complete `AC⁰[p]`-Frege Counting, Smolensky Barrier, & BIKPP `q`-Tree Synthesis (`p ≠ q` Primes):**
for any distinct primes `p` and `q`:
1. **`AC⁰[p]`-Frege polynomial `Count_m^N` refutation (`p ∣ m`, `p ∤ N`):** every `UniformCountSpec m`
   with `p ∣ m` and `¬ (p ∣ S.numV)` has an explicit depth-`d` (`1 ≤ d`) polynomial-size
   `AC⁰[p]`-Frege refutation (specialized to `countCompleteCNF` and `countCycleCNF`).
2. **Unconditional `AC⁰`-Frege exponential lower bound & `AC⁰ ⊊_p AC⁰[p]` dominance:**
   `countCompleteCNF m (m * n + 1)` requires `2^{n^{1 / 5^{max d 2 + 2}}}` symbols (up to the
   polynomial `countToPhpVarMap` pullback overhead) in `AC⁰`-Frege, giving
   `StrictPSimulates (ac0ModPFregeSystem p d hd) (ac0PKFregeSystem d)`.
3. **Smolensky `AC⁰[p]` circuit & interpolant exponential barriers against `Mod_q`:** no constant-depth
   polynomial-size `AC⁰[p]` circuit family computes `modQFin q`, with exponential `p^r / (4q)`
   size lower bound whenever `4 * (2 * (r * (p - 1))^d + 1)^2 < n`, while `modQGateFormula q`
   computes `modQFin q` in size `n + 1` and `AC⁰[q]`-Frege polynomially refutes `MOD_q` contradictions.
4. **BIKPP `QMatchTreeDeriv` boundary over `AC⁰ + Count_p` (`p ≠ q`):** height-`1` refutation
   of `Count_p^N` over `𝔽_p`, versus unconditional `Ω(N / q²)` `k`-evaluation height lower bound on
   `Count_q^N` (`QMatchTreeDeriv p q N h (.leaf false)`) for `N ≥ 35 * 30804 * q²`, `q ∤ N`.
   (Unrestricted non-tree-evaluated `AC⁰[p]`-Frege lower bounds on `Count_q^N` remain open.) -/
theorem ac0ModPFrege_counting_and_smolensky_bundle (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∀ (m N d : Nat), 1 ≤ d → p ∣ m → ¬ (p ∣ N) →
      ∀ (S : UniformCountSpec m), S.numV = N →
        ∃ π : AC0ModPFregeRefutation (p := p) (Fact.out : p.Prime).pos (countCNF S) d,
          π.symbolSize ≤ S.numV * (500 * p * p * (S.numE + 12) ^ 3) +
            6000 * p ^ 3 * (m * S.numE + S.numV * S.numE + S.numV + p + 12) ^ 4) ∧
    (∀ (m d : Nat), 2 ≤ m →
      let E := 5 ^ (max d 2 + 2)
      let N₀ := 4 ^ E
      ∀ (n : Nat), max 1 N₀ ≤ n →
        ∀ (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d),
          4 ≤ natRoot E n ∧
          2 ^ (natRoot E n) ≤
            π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4))) ∧
    (∀ (d : Nat), 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) (ac0PKFregeSystem d)) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    (∀ (n d r S : Nat), 1 ≤ r → 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n →
      ∀ (C : AC0ModPCircuit p (n + q)), C.depth ≤ d → C.size ≤ S →
      (∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) →
      p ^ r < 4 * q * S) ∧
    (∀ (n : Nat) (x : Fin n → Bool),
      (modQGateFormula q n (Fact.out : q.Prime).pos).eval x = modQFin q n x) ∧
    (∀ (N : Nat), ¬ (p ∣ N) →
      Nonempty (QMatchTreeDeriv p p N 1 (.leaf false))) ∧
    (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : q.Prime := Fact.out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m N d hd hdvd hndiv S hN
    have hres := countCNF_ac0ModPFrege_poly_refutation hp2 hd hdvd S
      (fun v => inc_length_le_numE S v) (hN.symm ▸ hndiv)
    exact ⟨hres.1, hres.2⟩
  · intro m d hm
    exact countCompleteCNF_ac0Frege_exp_lower_bound m d hm
  · intro d hd
    exact (ac0ModP_strictly_p_dominates_ac0PKFrege_all p d hp2 hd).1
  · intro d k C hdep hsz
    exact smolensky_ac0ModP_circuit_eval_barrier hq hne d k C hdep hsz
  · intro n d r S hr hn C hdep hsz hcomp
    exact ac0ModP_interpolant_exp_lower_bound hq hne hr hn C hdep hsz hcomp
  · intro n x
    exact ac0ModQ_formula_computes_modQFin q n (Fact.out : q.Prime).pos x
  · intro N hndiv
    exact ⟨qMatchTreeDeriv_char_div_q_height_one (Fact.out : p.Prime)
      (by omega) (dvd_refl p) hndiv⟩
  · intro N h hndiv hN π
    exact bikpp_ac0_plus_countP_on_countQ_height_lb hne hndiv hN π

/-- **All-Prime Bounded-Arithmetic Incomparability `V⁰(p) ⋈ V⁰(q)` & `AC⁰[p]` vs. `AC⁰[q]` Bundle:**
unites pairwise bounded-arithmetic incomparability `V⁰[p] ⊬ Mod_q` / `V⁰[q] ⊢ Mod_q` and
`V⁰[q] ⊬ Mod_p` / `V⁰[p] ⊢ Mod_p` (`v0_modp_modq_pairwise_incomparable`), Paris–Wilkie reflection
(`v0ModP_modQ_reflection_and_incomparability`), and `modP_modQ_pairwise_incomparability` for every
pair of distinct primes `p ≠ q`. -/
theorem v0ModP_pairwise_incomparable_counting_and_smolensky (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
        y.length = q * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) ∧
      IsEmpty (V0ModPSigmaB1Proof q [] []
        [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
        y.length = p * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true)) ∧
    (∀ (φ : SigmaB0ModPForm p),
      (∀ d k : Nat, ∃ n : Nat,
        ∀ D : AC0ModPFregeDerivation p (Fact.out : p.Prime).pos ([] : CNF n) d
            { lhs := [], rhs := [pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ] },
          (p + n + 2) ^ k < D.symbolSize) →
      IsEmpty (V0ModPProof p [] [φ])) := by
  have h1 := v0_modp_modq_pairwise_incomparable p q hne
  have h2 := v0ModP_modQ_reflection_and_incomparability p q (Fact.out : q.Prime) hne
  exact ⟨h1, h2.1⟩

/-! ## Section 2: Constructive Cutting Planes, `TC⁰`-Frege, & `Frege` Collapse + `V⁰[p] ⊊ VTC⁰` -/

/-! ### Part 2A: Uniform-Bound Cutting Planes Builder & `cpUnarySize` Bound -/

private structure CPUniformBuilder {n : Nat} (cnf : CNF n) (C R P : Nat) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true
  step_param_le : ∀ s ∈ steps, cpStepParam s ≤ P
  line_bounds : ∀ l ∈ cpRun [] steps, (∀ v : Fin n, (l.coeffs v).natAbs ≤ C) ∧ l.rhs.natAbs ≤ R

private structure CPRes {n : Nat} {cnf : CNF n} {C R P : Nat}
    (b_in : CPUniformBuilder cnf C R P) (l : CPLineq n) where
  builder : CPUniformBuilder cnf C R P
  idx : Nat
  idx_lt : idx < builder.steps.length
  mono : ∀ i : Nat, i < b_in.steps.length →
    (cpRun [] builder.steps).getD i (.zero n) = (cpRun [] b_in.steps).getD i (.zero n)
  get_eq : (cpRun [] builder.steps).getD idx (.zero n) = l
  len_ge : b_in.steps.length ≤ builder.steps.length

private theorem cpRun_singleton {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    cpRun prev [s] = prev ++ [s.ineq prev] := rfl

private def cpPush {n : Nat} {cnf : CNF n} {C R P : Nat}
    (b : CPUniformBuilder cnf C R P) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] b.steps) = true)
    (hparam : cpStepParam s ≤ P)
    (hcoeff : ∀ v : Fin n, ((s.ineq (cpRun [] b.steps)).coeffs v).natAbs ≤ C)
    (hrhs : (s.ineq (cpRun [] b.steps)).rhs.natAbs ≤ R) :
    CPRes b (s.ineq (cpRun [] b.steps)) where
  builder :=
    { steps := b.steps ++ [s]
      valid := by
        rw [cpStepsValid_append, b.valid, Bool.true_and]
        simp only [cpStepsValid, hs, Bool.and_true]
      step_param_le := fun s' hs' => by
        rcases List.mem_append.mp hs' with h1 | h1
        · exact b.step_param_le s' h1
        · rw [List.mem_singleton.mp h1]; exact hparam
      line_bounds := fun l' hl' => by
        rw [cpRun_append, cpRun_singleton] at hl'
        rcases List.mem_append.mp hl' with h1 | h1
        · exact b.line_bounds l' h1
        · rw [List.mem_singleton.mp h1]; exact ⟨hcoeff, hrhs⟩ }
  idx := b.steps.length
  idx_lt := by rw [List.length_append, List.length_singleton]; omega
  mono := fun i hi => by
    have hi_run : i < (cpRun [] b.steps).length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hi
    rw [cpRun_append]
    exact cpRun_prefix_getD (cpRun [] b.steps) [s] hi_run
  get_eq := by
    rw [cpRun_append, cpRun_singleton]
    have hlen : (cpRun [] b.steps).length = b.steps.length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  len_ge := by rw [List.length_append, List.length_singleton]; omega

private theorem coeffLits_length_eq {n : Nat} (v : Fin n) (c : Int) :
    (coeffLits v c).length = c.natAbs := by
  dsimp only [coeffLits]
  split <;> simp only [List.length_replicate] <;> omega

private theorem coeffShift_le_natAbs (c : Int) :
    coeffShift c ≤ c.natAbs := by
  dsimp only [coeffShift]
  split <;> omega

private theorem shiftSum_le_of_bound {n : Nat} (f : Fin n → Int) (C : Nat)
    (hf : ∀ v : Fin n, (f v).natAbs ≤ C) :
    ∀ vs : List (Fin n), shiftSum f vs ≤ vs.length * C
  | [] => by simp [shiftSum]
  | v :: vs => by
      have ih := shiftSum_le_of_bound f C hf vs
      have h1 : coeffShift (f v) ≤ C := le_trans (coeffShift_le_natAbs _) (hf v)
      dsimp only [shiftSum, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem lineqLits_length_le {n : Nat} (l : CPLineq n) (C : Nat)
    (hl : ∀ v : Fin n, (l.coeffs v).natAbs ≤ C) :
    (lineqLits l).length ≤ n * C := by
  dsimp only [lineqLits]
  have hlen : ∀ (vs : List (Fin n)),
      (vs.flatMap fun v => coeffLits v (l.coeffs v)).length ≤ vs.length * C := by
    intro vs; induction vs with
    | nil => simp
    | cons v vs ih =>
        rw [List.flatMap_cons, List.length_append, coeffLits_length_eq, List.length_cons,
          Nat.add_mul, Nat.one_mul]
        have hv := hl v
        omega
  simpa [List.length_finRange] using hlen (List.finRange n)

private theorem lineqThresh_le {n : Nat} (l : CPLineq n) (C R : Nat)
    (hc : ∀ v : Fin n, (l.coeffs v).natAbs ≤ C) (hr : l.rhs.natAbs ≤ R) :
    lineqThresh l ≤ R + n * C := by
  dsimp only [lineqThresh, lineqShift]
  have hs := shiftSum_le_of_bound l.coeffs C hc (List.finRange n)
  rw [List.length_finRange] at hs
  omega

private theorem foldl_add_le_const {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.length * B := by
  have hgen : ∀ (ys : List α) (init : Nat),
      (∀ y ∈ ys, f y ≤ B) → ys.foldl (fun acc y => acc + f y) init ≤ init + ys.length * B := by
    intro ys
    induction ys with
    | nil => intro init _; simp
    | cons y ys ih =>
        intro init hy
        dsimp only [List.foldl_cons, List.length_cons]
        have h1 := hy y List.mem_cons_self
        have h2 := ih (init + f y) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        rw [Nat.add_mul, Nat.one_mul]
        omega
  simpa using hgen xs 0 hf

private theorem cpUnarySize_le_of_uniform {n : Nat} {cnf : CNF n} (π : CPProof cnf)
    (T C R P : Nat) (hT : π.steps.length ≤ T)
    (hp : ∀ s ∈ π.steps, cpStepParam s ≤ P)
    (hb : ∀ l ∈ cpRun [] π.steps, (∀ v : Fin n, (l.coeffs v).natAbs ≤ C) ∧ l.rhs.natAbs ≤ R) :
    cpUnarySize π ≤ T * (2 * n * C + R + P + 2) := by
  dsimp only [cpUnarySize]
  have h1 : (cpRun [] π.steps).foldl
      (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 ≤
      T * (2 * n * C + R + 1) := by
    have heq : (fun acc (l : CPLineq n) => acc + (lineqLits l).length + lineqThresh l + 1) =
        (fun acc l => acc + ((lineqLits l).length + lineqThresh l + 1)) := by
      funext acc l; omega
    rw [heq]
    have hfold := foldl_add_le_const (cpRun [] π.steps)
      (fun l => (lineqLits l).length + lineqThresh l + 1) (2 * n * C + R + 1) (fun l hl => by
        have hbl := hb l hl
        have hl1 := lineqLits_length_le l C hbl.1
        have hl2 := lineqThresh_le l C R hbl.1 hbl.2
        have hmul : 2 * n * C = n * C + n * C := by ring
        omega)
    have hlen : (cpRun [] π.steps).length = π.steps.length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]
    rw [hlen] at hfold
    exact le_trans hfold (Nat.mul_le_mul_right _ hT)
  have h2 : π.steps.foldl (fun acc s => acc + cpStepParam s + 1) 0 ≤ T * (P + 1) := by
    have heq : (fun acc (s : CPStep n) => acc + cpStepParam s + 1) =
        (fun acc s => acc + (cpStepParam s + 1)) := by
      funext acc s; omega
    rw [heq]
    have hfold := foldl_add_le_const π.steps (fun s => cpStepParam s + 1) (P + 1) (fun s hs => by
      have := hp s hs; omega)
    exact le_trans hfold (Nat.mul_le_mul_right _ hT)
  calc (cpRun [] π.steps).foldl _ 0 + π.steps.foldl _ 0
      ≤ T * (2 * n * C + R + 1) + T * (P + 1) := Nat.add_le_add h1 h2
    _ = T * (2 * n * C + R + P + 2) := by ring

/-! ### Part 2B: Exact Clause Formulas, `ceilDiv` Lemmas, & Vertex `≤ 1` Derivation -/

private theorem intSum_beq_nodup {n : Nat} :
    ∀ {l : List (Fin n)}, l.Nodup → ∀ w : Fin n,
      intSum l (fun e => if e == w then (1 : Int) else 0) = if w ∈ l then 1 else 0
  | [], _, w => by simp [intSum_nil]
  | a :: as, hnd, w => by
      rw [List.nodup_cons] at hnd
      have ih := intSum_beq_nodup hnd.2 w
      rw [intSum_cons, ih]
      by_cases haw : a = w
      · subst haw
        have hw_notin : a ∉ as := hnd.1
        simp [hw_notin]
      · have hne : (a == w) = false := beq_false_of_ne haw
        simp [hne, haw, eq_comm]

private theorem intSum_neg_beq_nodup {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) (w : Fin n) :
    intSum l (fun e => if e == w then (-1 : Int) else 0) = if w ∈ l then -1 else 0 := by
  have hneg : (fun e : Fin n => if e == w then (-1 : Int) else 0) =
      (fun e => -(if e == w then (1 : Int) else 0)) := by
    funext e; split_ifs <;> omega
  rw [hneg, intSum_neg, intSum_beq_nodup hnd w]
  split_ifs <;> omega

@[ext]
private theorem cpLineq_ext {n : Nat} {a b : CPLineq n}
    (hc : a.coeffs = b.coeffs) (hr : a.rhs = b.rhs) : a = b := by
  cases a; cases b; cases hc; cases hr; rfl

private theorem posClause_ineq {m : Nat} (S : UniformCountSpec m) (v : Fin S.numV) :
    clauseToCPLineq ((S.inc v).map fun e => ⟨e, true⟩) =
      ⟨fun w => if w ∈ S.inc v then 1 else 0, 1⟩ := by
  dsimp only [clauseToCPLineq]
  ext w <;> dsimp only
  · rw [intSum_map]
    exact intSum_beq_nodup (S.inc_nodup v) w
  · rw [intSum_map]
    simp only [↓reduceIte]
    have hz : intSum (S.inc v) (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
    rw [hz]; omega

private theorem pairClause_ineq {n : Nat} (a b : Fin n) :
    clauseToCPLineq ([⟨a, false⟩, ⟨b, false⟩] : Clause n) =
      ⟨fun w => (if w == a then -1 else 0) + (if w == b then -1 else 0), -1⟩ := by
  dsimp only [clauseToCPLineq]
  ext w <;> dsimp only
  · simp only [intSum_cons, intSum_nil]
    by_cases h1 : a = w <;> by_cases h2 : b = w
    · subst h1; simp [h2]
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp [intSum_cons, intSum_nil]

private theorem posClause_mem_countCNF {m : Nat} (S : UniformCountSpec m) (v : Fin S.numV) :
    ((S.inc v).map fun e => ⟨e, true⟩) ∈ countCNF S := by
  dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
    modPExactlyOneClauses]
  exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_self⟩

private theorem pairClause_mem_countCNF {m : Nat} (S : UniformCountSpec m) (v : Fin S.numV)
    {i j : Nat} (hi : i < (S.inc v).length) (hj : j < (S.inc v).length) (hlt : i < j) :
    ([⟨(S.inc v).get ⟨i, hi⟩, false⟩, ⟨(S.inc v).get ⟨j, hj⟩, false⟩] : Clause S.numE) ∈
      countCNF S := by
  dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
    modPExactlyOneClauses]
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _ ?_⟩
  refine List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange ⟨i, hi⟩, List.mem_filterMap.mpr ?_⟩
  refine ⟨⟨j, hj⟩, List.mem_finRange ⟨j, hj⟩, ?_⟩
  simp only [hlt, ↓reduceIte, List.get_eq_getElem]

private theorem ceilDiv_neg_two_mul_sub_one {k : Nat} (hk : 1 ≤ k) :
    ceilDiv (-((2 * k - 1 : Nat) : Int)) k = -1 := by
  dsimp only [ceilDiv]
  have hnum : (-(-((2 * k - 1 : Nat) : Int))) = ((k - 1 : Nat) : Int) + (k : Int) * 1 := by
    omega
  have hk0 : (k : Int) ≠ 0 := by omega
  have hlt0 : (0 : Int) ≤ ((k - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hlt1 : ((k - 1 : Nat) : Int) < (k : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left _ 1 hk0, Int.ediv_eq_zero_of_lt hlt0 hlt1]
  rfl

private theorem ceilDiv_neg_nat {N m : Nat} :
    ceilDiv (-(N : Int)) m = -((N / m : Nat) : Int) := by
  dsimp only [ceilDiv]
  rw [neg_neg, Int.natCast_ediv]

private theorem ceilDiv_nat_of_not_dvd {N m : Nat} (hm : 1 ≤ m) (hndiv : ¬ (m ∣ N)) :
    ceilDiv (N : Int) m = ((N / m : Nat) : Int) + 1 := by
  dsimp only [ceilDiv]
  have hmod_ne : N % m ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
  have hmod_pos : 1 ≤ N % m := Nat.pos_of_ne_zero hmod_ne
  have hmod_lt : N % m < m := Nat.mod_lt N hm
  have hdiv_nat : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  let rem : Int := ((m - N % m : Nat) : Int)
  have hsub : ((m - N % m : Nat) : Int) = (m : Int) - ((N % m : Nat) : Int) := by omega
  have hdecomp : -(N : Int) = rem + (m : Int) * (-(((N / m : Nat) : Int) + 1)) := by
    dsimp only [rem]
    have hZ : (N : Int) = (m : Int) * ((N / m : Nat) : Int) + ((N % m : Nat) : Int) := by
      exact_mod_cast hdiv_nat
    rw [hsub, hZ]
    ring
  have hm0 : (m : Int) ≠ 0 := by omega
  have hrem0 : 0 ≤ rem := Int.natCast_nonneg _
  have hrem_lt : rem < (m : Int) := by dsimp only [rem]; omega
  rw [hdecomp, Int.add_mul_ediv_left rem (-(((N / m : Nat) : Int) + 1)) hm0,
    Int.ediv_eq_zero_of_lt hrem0 hrem_lt, Int.zero_add]
  omega

private theorem list_getElem_ne_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ≠ l[j] := by
  intro heq
  have heq' : l[(⟨i, hi⟩ : Fin l.length).val] = l[(⟨j, hj⟩ : Fin l.length).val] := heq
  exact hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd heq'))

private theorem list_getElem_not_mem_take {α : Type} {l : List α} (hnd : l.Nodup)
    {k : Nat} (hk : k < l.length) : l[k] ∉ l.take k := by
  intro hmem
  obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take, Nat.min_eq_left hk.le] at ht
  rw [List.getElem_take] at hget
  exact list_getElem_ne_of_nodup hnd (lt_trans ht hk) hk (Nat.ne_of_lt ht) hget

private def listNegIneq {n : Nat} (es : List (Fin n)) : CPLineq n :=
  ⟨fun w => if w ∈ es then -1 else 0, -1⟩

private def pairSumIneq {n : Nat} (es : List (Fin n)) (e_new : Fin n) (j : Nat) : CPLineq n :=
  ⟨fun w => (if w ∈ es.take j then -1 else 0) + (if w == e_new then -(j : Int) else 0),
    -(j : Int)⟩

private def derivePairSum {m C R P : Nat} (S : UniformCountSpec m) (v : Fin S.numV)
    (k : Nat) (hk : k < (S.inc v).length)
    (hC : k ≤ C) (hR : k ≤ R) (hP : 1 ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    (j : Nat) → 1 ≤ j → j ≤ k →
      CPRes b_in (pairSumIneq (S.inc v) ((S.inc v).get ⟨k, hk⟩) j)
  | 0, hj1, _ => absurd hj1 (by omega)
  | 1, _, hj_le => by
      let es := S.inc v
      have h0_lt : 0 < es.length :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hj_le (Nat.le_of_lt hk))
      let e0 := es.get ⟨0, h0_lt⟩
      let ek := es.get ⟨k, hk⟩
      have hmem : ([⟨e0, false⟩, ⟨ek, false⟩] : Clause S.numE) ∈ countCNF S :=
        pairClause_mem_countCNF S v h0_lt hk (Nat.lt_of_lt_of_le Nat.zero_lt_one hj_le)
      have hval : (CPStep.axiomClause ([⟨e0, false⟩, ⟨ek, false⟩] : Clause S.numE)).isValid
          (countCNF S) (cpRun [] b_in.steps) = true := decide_eq_true hmem
      have htake : es.take 1 = [e0] := by
        rw [show (1 : Nat) = 0 + 1 from rfl, List.take_succ_eq_append_getElem h0_lt,
          List.take_zero, List.nil_append]
        simp [e0, List.get_eq_getElem]
      have hineq : (CPStep.axiomClause ([⟨e0, false⟩, ⟨ek, false⟩] : Clause S.numE)).ineq
          (cpRun [] b_in.steps) = pairSumIneq es ek 1 := by
        dsimp only [CPStep.ineq]
        rw [pairClause_ineq]
        ext w <;> dsimp only [pairSumIneq]
        · rw [htake]
          by_cases h1 : w = e0 <;> by_cases h2 : w = ek <;> simp [h1, h2]
        · rfl
      have hres := cpPush b_in (.axiomClause [⟨e0, false⟩, ⟨ek, false⟩]) hval
        (by dsimp only [cpStepParam]; exact hP)
        (fun w => by
          rw [hineq]; dsimp only [pairSumIneq]
          have hne : e0 ≠ ek := by
            simpa [e0, ek, es, List.get_eq_getElem] using
              list_getElem_ne_of_nodup (S.inc_nodup v) h0_lt hk (by omega)
          by_cases h1 : w ∈ es.take 1 <;> by_cases h2 : w == ek
          · exfalso
            have hw0 : w = e0 := by rw [htake, List.mem_singleton] at h1; exact h1
            exact hne (hw0.symm.trans (beq_iff_eq.mp h2))
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega
          · simp [h1, h2])
        (by rw [hineq]; dsimp only [pairSumIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt, hres.mono, hineq ▸ hres.get_eq, hres.len_ge⟩
  | j + 2, _, hj_le => by
      let es := S.inc v
      let ek := es.get ⟨k, hk⟩
      have hj1_lt : j + 1 < es.length := Nat.lt_of_lt_of_le (by omega) hk
      let ej := es.get ⟨j + 1, hj1_lt⟩
      let r1 := derivePairSum S v k hk hC hR hP b_in (j + 1) (by omega) (by omega)
      have hmem : ([⟨ej, false⟩, ⟨ek, false⟩] : Clause S.numE) ∈ countCNF S :=
        pairClause_mem_countCNF S v hj1_lt hk (by omega)
      have hval_p : (CPStep.axiomClause ([⟨ej, false⟩, ⟨ek, false⟩] : Clause S.numE)).isValid
          (countCNF S) (cpRun [] r1.builder.steps) = true := decide_eq_true hmem
      have hineq_p : (CPStep.axiomClause ([⟨ej, false⟩, ⟨ek, false⟩] : Clause S.numE)).ineq
          (cpRun [] r1.builder.steps) =
          ⟨fun w => (if w == ej then -1 else 0) + (if w == ek then -1 else 0), -1⟩ := by
        dsimp only [CPStep.ineq]; exact pairClause_ineq ej ek
      have rP := cpPush r1.builder (.axiomClause [⟨ej, false⟩, ⟨ek, false⟩]) hval_p
        (by dsimp only [cpStepParam]; exact hP)
        (fun w => by
          rw [hineq_p]; dsimp only
          have hne : ej ≠ ek := by
            simpa [ej, ek, es, List.get_eq_getElem] using
              list_getElem_ne_of_nodup (S.inc_nodup v) hj1_lt hk (by omega)
          by_cases h1 : w == ej <;> by_cases h2 : w == ek
          · exact absurd ((beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)) hne
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega
          · simp [h1, h2])
        (by rw [hineq_p]; dsimp only; omega)
      have hidx_r1 : r1.idx < rP.builder.steps.length := lt_of_lt_of_le r1.idx_lt rP.len_ge
      have hval_add : (CPStep.add r1.idx rP.idx).isValid
          (countCNF S) (cpRun [] rP.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        have hlen : (cpRun [] rP.builder.steps).length = rP.builder.steps.length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]
        rw [hlen, decide_eq_true hidx_r1, decide_eq_true rP.idx_lt, Bool.true_and]
      have hineq_add : (CPStep.add r1.idx rP.idx).ineq (cpRun [] rP.builder.steps) =
          pairSumIneq es ek (j + 2) := by
        dsimp only [CPStep.ineq]
        rw [rP.mono r1.idx r1.idx_lt, r1.get_eq, rP.get_eq, hineq_p]
        dsimp only [CPLineq.add, pairSumIneq]
        have htake : es.take (j + 2) = es.take (j + 1) ++ [ej] := by
          rw [List.take_succ_eq_append_getElem hj1_lt]
          simp [ej, es, List.get_eq_getElem]
        have hej_notin : ej ∉ es.take (j + 1) := by
          have h0 := list_getElem_not_mem_take (S.inc_nodup v) hj1_lt
          dsimp only [ej, es]
          rw [List.get_eq_getElem]
          exact h0
        have hne_jk : ej ≠ ek := by
          have h0 := list_getElem_ne_of_nodup (S.inc_nodup v) hj1_lt hk (by omega)
          dsimp only [ej, ek, es]
          rw [List.get_eq_getElem, List.get_eq_getElem]
          exact h0
        ext w <;> dsimp only [es]
        · have htake' : (S.inc v).take (j + 2) = (S.inc v).take (j + 1) ++ [ej] := htake
          have hej' : ej ∉ (S.inc v).take (j + 1) := hej_notin
          have h_ek_eq : (S.inc v).get ⟨k, hk⟩ = ek := rfl
          simp only [htake', List.mem_append, List.mem_singleton, h_ek_eq]
          by_cases hw_take : w ∈ (S.inc v).take (j + 1) <;>
            by_cases hw_ej : w = ej <;>
            by_cases hw_ek : w = ek
          · exact absurd (hw_ej ▸ hw_take) hej'
          · exact absurd (hw_ej ▸ hw_take) hej'
          · subst hw_ek; simp [hw_take, hw_ej]; omega
          · simp [hw_take, hw_ej, hw_ek]
          · exact absurd (hw_ej.symm.trans hw_ek) hne_jk
          · subst hw_ej; simp [hw_take, hne_jk]
          · subst hw_ek; simp [hw_take, hw_ej]; omega
          · simp [hw_take, hw_ej, hw_ek]
        · omega
      have hres := cpPush rP.builder (.add r1.idx rP.idx) hval_add
        (by dsimp only [cpStepParam]; exact hP)
        (fun w => by
          rw [hineq_add]; dsimp only [pairSumIneq]
          have hek_notin : ek ∉ es.take (j + 2) := by
            intro hmem_j
            obtain ⟨t, ht, hget_t⟩ := List.mem_iff_getElem.mp hmem_j
            rw [List.length_take, Nat.min_eq_left (by omega : j + 2 ≤ es.length)] at ht
            rw [List.getElem_take] at hget_t
            have hne := list_getElem_ne_of_nodup (S.inc_nodup v) (by omega) hk (by omega : t ≠ k)
            exact hne (by simpa [ek, es, List.get_eq_getElem] using hget_t)
          by_cases h1 : w ∈ es.take (j + 2) <;> by_cases h2 : w == ek
          · exact absurd (beq_iff_eq.mp h2 ▸ h1) hek_notin
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega
          · simp [h1, h2])
        (by rw [hineq_add]; dsimp only [pairSumIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt,
        fun i hi => hres.mono i (lt_of_lt_of_le hi (le_trans r1.len_ge rP.len_ge)) |>.trans
          (rP.mono i (lt_of_lt_of_le hi r1.len_ge) |>.trans (r1.mono i hi)),
        hineq_add ▸ hres.get_eq, le_trans r1.len_ge (le_trans rP.len_ge hres.len_ge)⟩

private theorem derivePairSum_len_le {m C R P : Nat} (S : UniformCountSpec m) (v : Fin S.numV)
    (k : Nat) (hk : k < (S.inc v).length) (hC : k ≤ C) (hR : k ≤ R) (hP : 1 ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    ∀ (j : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k),
      (derivePairSum S v k hk hC hR hP b_in j hj1 hjk).builder.steps.length ≤
        b_in.steps.length + 2 * j - 1
  | 0, hj1, _ => absurd hj1 (by omega)
  | 1, _, _ => by
      dsimp only [derivePairSum, cpPush]
      simp only [List.length_append, List.length_singleton]
      omega
  | j + 2, _, hjk => by
      have ih := derivePairSum_len_le S v k hk hC hR hP b_in (j + 1) (by omega) (by omega)
      dsimp only [derivePairSum, cpPush] at ih ⊢
      simp only [List.length_append, List.length_singleton] at ih ⊢
      omega

private def derivePrefixNeg {m C R P : Nat} (S : UniformCountSpec m) (v : Fin S.numV)
    (hv_pos : 1 ≤ (S.inc v).length)
    (hC : 2 * (S.inc v).length ≤ C) (hR : 2 * (S.inc v).length ≤ R)
    (hP : (S.inc v).length ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    (k : Nat) → 1 ≤ k → k ≤ (S.inc v).length →
      CPRes b_in (listNegIneq ((S.inc v).take k))
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, _ => by
      let es := S.inc v
      have h0_lt : 0 < es.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hv_pos
      let e0 := es[0]'h0_lt
      have hval : (CPStep.axiomUpper e0).isValid (countCNF S) (cpRun [] b_in.steps) = true := rfl
      have hineq : (CPStep.axiomUpper e0).ineq (cpRun [] b_in.steps) =
          listNegIneq (es.take 1) := by
        dsimp only [CPStep.ineq, listNegIneq]
        have ht1 : es.take 1 = [e0] := by
          rw [show (1 : Nat) = 0 + 1 from rfl, List.take_succ_eq_append_getElem h0_lt,
            List.take_zero, List.nil_append]
        ext w
        · dsimp only [listNegIneq]; simp [ht1, e0]
        · rfl
      have hres := cpPush b_in (.axiomUpper e0) hval
        (by dsimp only [cpStepParam]; omega)
        (fun w => by rw [hineq]; dsimp only [listNegIneq]; split_ifs <;> omega)
        (by rw [hineq]; dsimp only [listNegIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt, hres.mono, hineq ▸ hres.get_eq, hres.len_ge⟩
  | k + 2, _, hk_le => by
      let es := S.inc v
      have hk1_lt : k + 1 < es.length := Nat.lt_of_lt_of_le (by omega) hk_le
      let ek := es.get ⟨k + 1, hk1_lt⟩
      let rK := derivePrefixNeg S v hv_pos hC hR hP b_in (k + 1) (by omega) (by omega)
      let rSum := derivePairSum S v (k + 1) hk1_lt (by omega) (by omega) (by omega) rK.builder
        (k + 1) (by omega) (Nat.le_refl _)
      have hidx_rK : rK.idx < rSum.builder.steps.length := lt_of_lt_of_le rK.idx_lt rSum.len_ge
      have hval_sc : (CPStep.scale k rK.idx).isValid
          (countCNF S) (cpRun [] rSum.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add, decide_eq_true hidx_rK]
      have hineq_sc : (CPStep.scale k rK.idx).ineq (cpRun [] rSum.builder.steps) =
          ⟨fun w => if w ∈ es.take (k + 1) then -((k : Nat) : Int) else 0, -((k : Nat) : Int)⟩ := by
        dsimp only [CPStep.ineq]
        rw [rSum.mono rK.idx rK.idx_lt, rK.get_eq]
        dsimp only [CPLineq.scale, listNegIneq]
        ext w <;> dsimp only
        · split_ifs <;> omega
        · omega
      have rSc := cpPush rSum.builder (.scale k rK.idx) hval_sc
        (by dsimp only [cpStepParam]; omega)
        (fun w => by rw [hineq_sc]; dsimp only; split_ifs <;> omega)
        (by rw [hineq_sc]; dsimp only; omega)
      have hidx_sum : rSum.idx < rSc.builder.steps.length := lt_of_lt_of_le rSum.idx_lt rSc.len_ge
      have hval_add : (CPStep.add rSum.idx rSc.idx).isValid
          (countCNF S) (cpRun [] rSc.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add, decide_eq_true hidx_sum,
          decide_eq_true rSc.idx_lt, Bool.true_and]
      have hek_notin : ek ∉ es.take (k + 1) := by
        simpa [ek, es, List.get_eq_getElem] using list_getElem_not_mem_take (S.inc_nodup v) hk1_lt
      have hineq_add : (CPStep.add rSum.idx rSc.idx).ineq (cpRun [] rSc.builder.steps) =
          ⟨fun w => if w ∈ es.take (k + 2) then -((k + 1 : Nat) : Int) else 0,
            -((2 * (k + 1) - 1 : Nat) : Int)⟩ := by
        dsimp only [CPStep.ineq]
        rw [rSc.mono rSum.idx rSum.idx_lt, rSum.get_eq, rSc.get_eq, hineq_sc]
        dsimp only [CPLineq.add, pairSumIneq]
        have htake : es.take (k + 2) = es.take (k + 1) ++ [ek] := by
          rw [List.take_succ_eq_append_getElem hk1_lt]
          simp [ek, List.get_eq_getElem]
        ext w <;> dsimp only [es]
        · have htake' : (S.inc v).take (k + 2) = (S.inc v).take (k + 1) ++ [ek] := htake
          have hek' : ek ∉ (S.inc v).take (k + 1) := hek_notin
          have h_ek_eq : (S.inc v).get ⟨k + 1, hk1_lt⟩ = ek := rfl
          simp only [htake', List.mem_append, List.mem_singleton, h_ek_eq]
          by_cases hw_take : w ∈ (S.inc v).take (k + 1) <;> by_cases hw_ek : w = ek
          · exact absurd (hw_ek ▸ hw_take) hek'
          · simp [hw_take, hw_ek]
          · subst hw_ek; simp [hw_take]
          · simp [hw_take, hw_ek]
        · omega
      have rAdd := cpPush rSc.builder (.add rSum.idx rSc.idx) hval_add
        (by dsimp only [cpStepParam]; exact le_trans (by omega) hP)
        (fun w => by rw [hineq_add]; dsimp only; split_ifs <;> omega)
        (by rw [hineq_add]; dsimp only; omega)
      have hval_div : (CPStep.div (k + 1) rAdd.idx).isValid
          (countCNF S) (cpRun [] rAdd.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add, decide_eq_true rAdd.idx_lt,
          decide_eq_true (Nat.zero_lt_succ k), Bool.true_and, Bool.true_and, List.all_eq_true]
        intro w _
        rw [rAdd.get_eq, hineq_add]
        dsimp only
        split_ifs
        · exact decide_eq_true (Int.neg_emod_self _)
        · simp
      have hineq_div : (CPStep.div (k + 1) rAdd.idx).ineq (cpRun [] rAdd.builder.steps) =
          listNegIneq (es.take (k + 2)) := by
        dsimp only [CPStep.ineq]
        rw [rAdd.get_eq, hineq_add]
        dsimp only [CPLineq.div, listNegIneq]
        ext w <;> dsimp only
        · split_ifs with hw
          · have hne : ((k + 1 : Nat) : Int) ≠ 0 := by omega
            have hdiv : (-((k + 1 : Nat) : Int)) / ((k + 1 : Nat) : Int) = -1 := by
              have : (-((k + 1 : Nat) : Int)) = ((k + 1 : Nat) : Int) * (-1) := by ring
              rw [this, Int.mul_ediv_cancel_left _ hne]
            exact hdiv
          · simp
        · exact ceilDiv_neg_two_mul_sub_one (by omega)
      have hres := cpPush rAdd.builder (.div (k + 1) rAdd.idx) hval_div
        (by dsimp only [cpStepParam]; exact le_trans (by omega) hP)
        (fun w => by rw [hineq_div]; dsimp only [listNegIneq]; split_ifs <;> omega)
        (by rw [hineq_div]; dsimp only [listNegIneq]; omega)
      have hmono : ∀ i < b_in.steps.length,
          (cpRun [] hres.builder.steps).getD i (.zero S.numE) =
            (cpRun [] b_in.steps).getD i (.zero S.numE) := fun i hi => by
        have h1 := lt_of_lt_of_le hi rK.len_ge
        have h2 := lt_of_lt_of_le h1 rSum.len_ge
        have h3 := lt_of_lt_of_le h2 rSc.len_ge
        have h4 := lt_of_lt_of_le h3 rAdd.len_ge
        rw [hres.mono i h4, rAdd.mono i h3, rSc.mono i h2, rSum.mono i h1, rK.mono i hi]
      exact ⟨hres.builder, hres.idx, hres.idx_lt, hmono, hineq_div ▸ hres.get_eq,
        le_trans rK.len_ge (le_trans rSum.len_ge (le_trans rSc.len_ge
          (le_trans rAdd.len_ge hres.len_ge)))⟩

private theorem derivePrefixNeg_len_le {m C R P : Nat} (S : UniformCountSpec m) (v : Fin S.numV)
    (hv_pos : 1 ≤ (S.inc v).length)
    (hC : 2 * (S.inc v).length ≤ C) (hR : 2 * (S.inc v).length ≤ R) (hP : (S.inc v).length ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hkl : k ≤ (S.inc v).length),
      (derivePrefixNeg S v hv_pos hC hR hP b_in k hk1 hkl).builder.steps.length ≤
        b_in.steps.length + 1 + (k - 1) * (2 * (S.inc v).length + 2)
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, _ => by
      dsimp only [derivePrefixNeg, cpPush]
      simp only [List.length_append, List.length_singleton]
      omega
  | k + 2, _, hkl => by
      have hk1_lt : k + 1 < (S.inc v).length := Nat.lt_of_lt_of_le (by omega) hkl
      have ihK := derivePrefixNeg_len_le S v hv_pos hC hR hP b_in (k + 1) (by omega) (by omega)
      have ihS := derivePairSum_len_le S v (k + 1) hk1_lt (by omega) (by omega) (by omega)
        (derivePrefixNeg S v hv_pos hC hR hP b_in (k + 1) (by omega) (by omega)).builder
        (k + 1) (by omega) (Nat.le_refl _)
      have hlen_step : (derivePrefixNeg S v hv_pos hC hR hP b_in (k + 2) (by omega) hkl).builder.steps.length =
          (derivePairSum S v (k + 1) hk1_lt (by omega) (by omega) (by omega)
            (derivePrefixNeg S v hv_pos hC hR hP b_in (k + 1) (by omega) (by omega)).builder
            (k + 1) (by omega) (Nat.le_refl _)).builder.steps.length + 3 := by
        dsimp only [derivePrefixNeg, cpPush]
        simp only [List.length_append, List.length_singleton]
      have h2k : 2 * (k + 1) + 2 ≤ 2 * (S.inc v).length + 2 := by omega
      have hmul : k * (2 * (S.inc v).length + 2) + (2 * (S.inc v).length + 2) =
          (k + 1) * (2 * (S.inc v).length + 2) := by ring
      have hksub1 : k + 1 - 1 = k := by omega
      have hksub2 : k + 2 - 1 = k + 1 := by omega
      rw [hksub1] at ihK
      rw [hksub2, ← hmul]
      omega

/-! ### Part 2C: Incidence-Count Invariants, Global Summation, & Final Collapse -/

private def prefixIncCount {m : Nat} (S : UniformCountSpec m) (t : Nat) (e : Fin S.numE) : Nat :=
  ((List.finRange S.numV).take t).countP (fun v => decide (e ∈ S.inc v))

private theorem prefixIncCount_succ {m : Nat} (S : UniformCountSpec m) {t : Nat}
    (ht : t < S.numV) (e : Fin S.numE) :
    prefixIncCount S (t + 1) e =
      prefixIncCount S t e + (if e ∈ S.inc ⟨t, ht⟩ then 1 else 0) := by
  dsimp only [prefixIncCount]
  rw [List.take_succ_eq_append_getElem (by simpa [List.length_finRange] using ht),
    List.countP_append, List.getElem_finRange]
  simp [List.countP_singleton]

private theorem prefixIncCount_all_eq {m : Nat} (S : UniformCountSpec m) (e : Fin S.numE) :
    prefixIncCount S S.numV e = m := by
  dsimp only [prefixIncCount]
  rw [List.take_of_length_le (by simp [List.length_finRange]), List.countP_eq_length_filter]
  have hnd : ((List.finRange S.numV).filter fun v => decide (e ∈ S.inc v)).Nodup :=
    (List.nodup_finRange S.numV).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.finRange S.numV).filter fun v => decide (e ∈ S.inc v)).toFinset =
      Finset.univ.filter fun v : Fin S.numV => e ∈ S.inc v := by
    ext v; simp
  rw [hset]
  exact S.card_vertices_containing_edge e

private theorem prefixIncCount_le_m {m : Nat} (S : UniformCountSpec m) (t : Nat)
    (e : Fin S.numE) :
    prefixIncCount S t e ≤ m := by
  refine le_of_le_of_eq ?_ (prefixIncCount_all_eq S e)
  dsimp only [prefixIncCount]
  have hpref : (List.finRange S.numV).take t <+: List.finRange S.numV := List.take_prefix t _
  obtain ⟨rest, hrest⟩ := hpref
  calc ((List.finRange S.numV).take t).countP (fun v => decide (e ∈ S.inc v))
      ≤ ((List.finRange S.numV).take t ++ rest).countP (fun v => decide (e ∈ S.inc v)) := by
          rw [List.countP_append]; exact Nat.le_add_right _ _
    _ = (List.finRange S.numV).countP (fun v => decide (e ∈ S.inc v)) := by rw [hrest]
    _ = ((List.finRange S.numV).take S.numV).countP (fun v => decide (e ∈ S.inc v)) := by
          rw [List.take_of_length_le (by simp [List.length_finRange])]

private def collectNegIdxs {m C R P : Nat} (S : UniformCountSpec m)
    (hpos : ∀ v : Fin S.numV, 1 ≤ (S.inc v).length)
    (hC : 2 * S.numE ≤ C) (hR : 2 * S.numE ≤ R) (hP : S.numE ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    (t : Nat) → (ht : t ≤ S.numV) →
      { q : CPUniformBuilder (countCNF S) C R P × List Nat //
        b_in.steps.length ≤ q.1.steps.length ∧
        (∀ i < b_in.steps.length,
          (cpRun [] q.1.steps).getD i (.zero S.numE) =
            (cpRun [] b_in.steps).getD i (.zero S.numE)) ∧
        q.2.length = t ∧
        (∀ j : Nat, (hj : j < t) →
          q.2.getD j 0 < q.1.steps.length ∧
          (cpRun [] q.1.steps).getD (q.2.getD j 0) (.zero S.numE) =
            listNegIneq (S.inc ⟨j, Nat.lt_of_lt_of_le hj ht⟩)) ∧
        q.1.steps.length ≤ b_in.steps.length + t * (1 + S.numE * (2 * S.numE + 2)) }
  | 0, _ =>
      ⟨(b_in, []), Nat.le_refl _, (fun _ _ => rfl), rfl,
        (fun _ hj => absurd hj (Nat.not_lt_zero _)), by simp⟩
  | t + 1, ht => by
      have q1 := collectNegIdxs S hpos hC hR hP b_in t (Nat.le_of_succ_le ht)
      let v : Fin S.numV := ⟨t, ht⟩
      have hv_pos := hpos v
      have hv_len : (S.inc v).length ≤ S.numE := inc_length_le_numE S v
      let rV := derivePrefixNeg S v hv_pos (by omega) (by omega) (by omega)
        q1.1.1 (S.inc v).length hv_pos (Nat.le_refl _)
      have hrV_eq : (cpRun [] rV.builder.steps).getD rV.idx (.zero S.numE) =
          listNegIneq (S.inc v) := by
        simpa [List.take_of_length_le (Nat.le_refl _)] using rV.get_eq
      have hlen_V : rV.builder.steps.length ≤
          q1.1.1.steps.length + (1 + S.numE * (2 * S.numE + 2)) := by
        have hl := derivePrefixNeg_len_le S v hv_pos (by omega) (by omega) (by omega)
          q1.1.1 (S.inc v).length hv_pos (Nat.le_refl _)
        have hmul : ((S.inc v).length - 1) * (2 * (S.inc v).length + 2) ≤
            S.numE * (2 * S.numE + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact le_trans hl (by omega)
      have hlen_q1 : q1.1.2.length = t := q1.2.2.2.1
      refine ⟨(rV.builder, q1.1.2 ++ [rV.idx]), le_trans q1.2.1 rV.len_ge, ?_,
        by simp [hlen_q1], ?_, ?_⟩
      · intro i hi
        rw [rV.mono i (lt_of_lt_of_le hi q1.2.1), q1.2.2.1 i hi]
      · intro j hj
        by_cases hjt : j < t
        · have hprev := q1.2.2.2.2.1 j hjt
          have hget : (q1.1.2 ++ [rV.idx]).getD j 0 = q1.1.2.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hlen_q1]; exact hjt)]
          rw [hget]
          refine ⟨lt_of_lt_of_le hprev.1 rV.len_ge, ?_⟩
          rw [rV.mono _ hprev.1, hprev.2]
        · have hjeq : j = t := by omega
          subst hjeq
          have hget : (q1.1.2 ++ [rV.idx]).getD j 0 = rV.idx := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hlen_q1]),
              hlen_q1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget]
          exact ⟨rV.idx_lt, hrV_eq⟩
      · have hq1 := q1.2.2.2.2.2
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only
        omega

private def sumPosIneq {m : Nat} (S : UniformCountSpec m) (t : Nat) : CPLineq S.numE :=
  ⟨fun e => (prefixIncCount S t e : Int), (t : Int)⟩

private def sumNegIneq {m : Nat} (S : UniformCountSpec m) (t : Nat) : CPLineq S.numE :=
  ⟨fun e => -((prefixIncCount S t e : Nat) : Int), -(t : Int)⟩

private def deriveSumPos {m C R P : Nat} (S : UniformCountSpec m)
    (hC : m ≤ C) (hR : S.numV ≤ R) (hP : 1 ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    (t : Nat) → 1 ≤ t → t ≤ S.numV →
      CPRes b_in (sumPosIneq S t)
  | 0, ht1, _ => absurd ht1 (by omega)
  | 1, _, ht_le => by
      let v0 : Fin S.numV := ⟨0, ht_le⟩
      let c0 : Clause S.numE := (S.inc v0).map fun e => ⟨e, true⟩
      have hmem : c0 ∈ countCNF S := posClause_mem_countCNF S v0
      have hval : (CPStep.axiomClause c0).isValid (countCNF S) (cpRun [] b_in.steps) = true :=
        decide_eq_true hmem
      have hineq : (CPStep.axiomClause c0).ineq (cpRun [] b_in.steps) = sumPosIneq S 1 := by
        dsimp only [CPStep.ineq, c0]
        rw [posClause_ineq]
        dsimp only [sumPosIneq]
        ext e <;> dsimp only
        · have hpref : prefixIncCount S 1 e = if e ∈ S.inc v0 then 1 else 0 := by
            have hz : prefixIncCount S 0 e = 0 := by simp [prefixIncCount]
            rw [prefixIncCount_succ S ht_le e, hz, Nat.zero_add]
          rw [hpref]
          split_ifs <;> rfl
        · rfl
      have hres := cpPush b_in (.axiomClause c0) hval
        (by dsimp only [cpStepParam]; exact hP)
        (fun e => by
          rw [hineq]; dsimp only [sumPosIneq]
          have hle := prefixIncCount_le_m S 1 e
          omega)
        (by rw [hineq]; dsimp only [sumPosIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt, hres.mono, hineq ▸ hres.get_eq, hres.len_ge⟩
  | t + 2, _, ht_le => by
      have ht1_lt : t + 1 < S.numV := ht_le
      let v : Fin S.numV := ⟨t + 1, ht1_lt⟩
      let r1 := deriveSumPos S hC hR hP b_in (t + 1) (by omega) (by omega)
      let ct : Clause S.numE := (S.inc v).map fun e => ⟨e, true⟩
      have hmem : ct ∈ countCNF S := posClause_mem_countCNF S v
      have hval_c : (CPStep.axiomClause ct).isValid (countCNF S) (cpRun [] r1.builder.steps) =
          true := decide_eq_true hmem
      have hineq_c : (CPStep.axiomClause ct).ineq (cpRun [] r1.builder.steps) =
          ⟨fun e => if e ∈ S.inc v then 1 else 0, 1⟩ := by
        dsimp only [CPStep.ineq, ct]; exact posClause_ineq S v
      have rC := cpPush r1.builder (.axiomClause ct) hval_c
        (by dsimp only [cpStepParam]; exact hP)
        (fun e => by
          rw [hineq_c]; dsimp only
          by_cases he : e ∈ S.inc v
          · have hm_pos : 1 ≤ m :=
              le_trans (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
                (le_of_eq (S.card_vertices_containing_edge e))
            simp [he]; omega
          · simp [he])
        (by rw [hineq_c]; dsimp only; omega)
      have hidx_r1 : r1.idx < rC.builder.steps.length := lt_of_lt_of_le r1.idx_lt rC.len_ge
      have hval_add : (CPStep.add r1.idx rC.idx).isValid
          (countCNF S) (cpRun [] rC.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add, decide_eq_true hidx_r1,
          decide_eq_true rC.idx_lt, Bool.true_and]
      have hineq_add : (CPStep.add r1.idx rC.idx).ineq (cpRun [] rC.builder.steps) =
          sumPosIneq S (t + 2) := by
        dsimp only [CPStep.ineq]
        rw [rC.mono r1.idx r1.idx_lt, r1.get_eq, rC.get_eq, hineq_c]
        dsimp only [CPLineq.add, sumPosIneq]
        ext e <;> dsimp only
        · rw [prefixIncCount_succ S ht1_lt e]
          split_ifs <;> omega
        · omega
      have hres := cpPush rC.builder (.add r1.idx rC.idx) hval_add
        (by dsimp only [cpStepParam]; exact hP)
        (fun e => by
          rw [hineq_add]; dsimp only [sumPosIneq]
          have hle := prefixIncCount_le_m S (t + 2) e
          omega)
        (by rw [hineq_add]; dsimp only [sumPosIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt,
        fun i hi => hres.mono i (lt_of_lt_of_le hi (le_trans r1.len_ge rC.len_ge)) |>.trans
          (rC.mono i (lt_of_lt_of_le hi r1.len_ge) |>.trans (r1.mono i hi)),
        hineq_add ▸ hres.get_eq, le_trans r1.len_ge (le_trans rC.len_ge hres.len_ge)⟩

private theorem deriveSumPos_len_le {m C R P : Nat} (S : UniformCountSpec m)
    (hC : m ≤ C) (hR : S.numV ≤ R) (hP : 1 ≤ P)
    (b_in : CPUniformBuilder (countCNF S) C R P) :
    ∀ (t : Nat) (ht1 : 1 ≤ t) (htv : t ≤ S.numV),
      (deriveSumPos S hC hR hP b_in t ht1 htv).builder.steps.length ≤ b_in.steps.length + 2 * t
  | 0, ht1, _ => absurd ht1 (by omega)
  | 1, _, _ => by
      dsimp only [deriveSumPos, cpPush]
      simp only [List.length_append, List.length_singleton]
      omega
  | t + 2, _, htv => by
      have ih := deriveSumPos_len_le S hC hR hP b_in (t + 1) (by omega) (by omega)
      dsimp only [deriveSumPos, cpPush] at ih ⊢
      simp only [List.length_append, List.length_singleton] at ih ⊢
      omega

private def deriveSumNeg {m C R P : Nat} (S : UniformCountSpec m)
    (negIdxs : List Nat) (b_in : CPUniformBuilder (countCNF S) C R P)
    (hneg : ∀ j : Nat, (hj : j < S.numV) →
      negIdxs.getD j 0 < b_in.steps.length ∧
      (cpRun [] b_in.steps).getD (negIdxs.getD j 0) (.zero S.numE) =
        listNegIneq (S.inc ⟨j, hj⟩))
    (hC : m ≤ C) (hR : S.numV ≤ R) (hP : 1 ≤ P) :
    (t : Nat) → 1 ≤ t → t ≤ S.numV →
      CPRes b_in (sumNegIneq S t)
  | 0, ht1, _ => absurd ht1 (by omega)
  | 1, _, ht_le =>
      let hi0 := hneg 0 ht_le
      ⟨b_in, negIdxs.getD 0 0, hi0.1, (fun _ _ => rfl), by
        rw [hi0.2]
        dsimp only [listNegIneq, sumNegIneq]
        ext e <;> dsimp only
        · have hpref : prefixIncCount S 1 e = if e ∈ S.inc ⟨0, ht_le⟩ then 1 else 0 := by
            have hz : prefixIncCount S 0 e = 0 := by simp [prefixIncCount]
            rw [prefixIncCount_succ S ht_le e, hz, Nat.zero_add]
          rw [hpref]; split_ifs <;> rfl
        · rfl, Nat.le_refl _⟩
  | t + 2, _, ht_le => by
      have ht1_lt : t + 1 < S.numV := ht_le
      let r1 := deriveSumNeg S negIdxs b_in hneg hC hR hP (t + 1) (by omega) (by omega)
      let hi_t := hneg (t + 1) ht1_lt
      let idx_t := negIdxs.getD (t + 1) 0
      have hidx_t : idx_t < r1.builder.steps.length := lt_of_lt_of_le hi_t.1 r1.len_ge
      have hval_add : (CPStep.add r1.idx idx_t).isValid
          (countCNF S) (cpRun [] r1.builder.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add, decide_eq_true r1.idx_lt,
          decide_eq_true hidx_t, Bool.true_and]
      have hineq_add : (CPStep.add r1.idx idx_t).ineq (cpRun [] r1.builder.steps) =
          sumNegIneq S (t + 2) := by
        dsimp only [CPStep.ineq]
        rw [r1.get_eq, r1.mono idx_t hi_t.1, hi_t.2]
        dsimp only [CPLineq.add, sumNegIneq, listNegIneq]
        ext e <;> dsimp only
        · rw [prefixIncCount_succ S ht1_lt e]
          split_ifs <;> omega
        · omega
      have hres := cpPush r1.builder (.add r1.idx idx_t) hval_add
        (by dsimp only [cpStepParam]; exact hP)
        (fun e => by
          rw [hineq_add]; dsimp only [sumNegIneq]
          have hle := prefixIncCount_le_m S (t + 2) e
          omega)
        (by rw [hineq_add]; dsimp only [sumNegIneq]; omega)
      exact ⟨hres.builder, hres.idx, hres.idx_lt,
        fun i hi => (hres.mono i (lt_of_lt_of_le hi r1.len_ge)).trans (r1.mono i hi),
        hineq_add ▸ hres.get_eq, le_trans r1.len_ge hres.len_ge⟩

private theorem deriveSumNeg_len_le {m C R P : Nat} (S : UniformCountSpec m)
    (negIdxs : List Nat) (b_in : CPUniformBuilder (countCNF S) C R P)
    (hneg : ∀ j : Nat, (hj : j < S.numV) →
      negIdxs.getD j 0 < b_in.steps.length ∧
      (cpRun [] b_in.steps).getD (negIdxs.getD j 0) (.zero S.numE) =
        listNegIneq (S.inc ⟨j, hj⟩))
    (hC : m ≤ C) (hR : S.numV ≤ R) (hP : 1 ≤ P) :
    ∀ (t : Nat) (ht1 : 1 ≤ t) (htv : t ≤ S.numV),
      (deriveSumNeg S negIdxs b_in hneg hC hR hP t ht1 htv).builder.steps.length ≤
        b_in.steps.length + t
  | 0, ht1, _ => absurd ht1 (by omega)
  | 1, _, _ => by dsimp only [deriveSumNeg]; omega
  | t + 2, _, htv => by
      have ih := deriveSumNeg_len_le S negIdxs b_in hneg hC hR hP (t + 1) (by omega) (by omega)
      dsimp only [deriveSumNeg, cpPush] at ih ⊢
      simp only [List.length_append, List.length_singleton] at ih ⊢
      omega

private theorem cnfSize_append {n : Nat} (c₁ c₂ : CNF n) :
    cnfSize (c₁ ++ c₂) = cnfSize c₁ + cnfSize c₂ := by
  induction c₁ with
  | nil => simp [cnfSize]
  | cons c cs ih => simp [cnfSize, ih, Nat.add_assoc]

/-- Polynomial upper bound on `cnfSize (countCNF S)` for any `UniformCountSpec m`:
`cnfSize (countCNF S) ≤ 4 * (S.numV + 1) * (S.numE + 1) ^ 2`. -/
theorem cnfSize_countCNF_le {m : Nat} (S : UniformCountSpec m) :
    cnfSize (countCNF S) ≤ 4 * (S.numV + 1) * (S.numE + 1) ^ 2 := by
  have hc_v : ∀ v : Fin S.numV,
      cnfSize (modPExactlyOneClauses (S.inc v)) ≤ 4 * (S.numE + 1) ^ 2 := fun v => by
    dsimp only [modPExactlyOneClauses, cnfSize]
    have hcov : ((S.inc v).map (fun e => ⟨e, true⟩) : Clause S.numE).length ≤ S.numE := by
      rw [List.length_map]; exact inc_length_le_numE S v
    have hpairs : cnfSize ((List.finRange (S.inc v).length).flatMap fun i =>
        (List.finRange (S.inc v).length).filterMap fun j =>
          if i.val < j.val then some [⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] else none) ≤
        3 * (S.inc v).length * (S.inc v).length := by
      have hflat : ∀ {α : Type} (xs : List α) (f : α → CNF S.numE) (B : Nat),
          (∀ x ∈ xs, cnfSize (f x) ≤ B) → cnfSize (xs.flatMap f) ≤ xs.length * B := by
        intro α xs f B hf
        induction xs with
        | nil => simp [cnfSize]
        | cons x xs ih =>
            rw [List.flatMap_cons, cnfSize_append, List.length_cons, Nat.add_mul, Nat.one_mul,
              Nat.add_comm (xs.length * B) B]
            exact Nat.add_le_add (hf x List.mem_cons_self)
              (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))
      have hinner : ∀ i ∈ List.finRange (S.inc v).length,
          cnfSize ((List.finRange (S.inc v).length).filterMap fun j =>
            if i.val < j.val then some [⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] else none) ≤
            3 * (S.inc v).length := fun i _ => by
        have hfm : ∀ (js : List (Fin (S.inc v).length)),
            cnfSize (js.filterMap fun j =>
              if i.val < j.val then some [⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] else none) ≤
            3 * js.length := by
          intro js; induction js with
          | nil => simp [cnfSize]
          | cons j js ih =>
              rw [List.filterMap_cons, List.length_cons]
              by_cases hij : i.val < j.val
              · simp only [hij, ↓reduceIte]
                dsimp only [cnfSize, List.length_cons, List.length_nil]
                omega
              · simp only [hij, ↓reduceIte]
                omega
        simpa [List.length_finRange] using hfm (List.finRange (S.inc v).length)
      have hfl := hflat (List.finRange (S.inc v).length) _ (3 * (S.inc v).length) hinner
      rw [List.length_finRange] at hfl
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using hfl
    have hlen : (S.inc v).length ≤ S.numE := inc_length_le_numE S v
    have hsq : 3 * (S.inc v).length * (S.inc v).length ≤ 3 * S.numE * S.numE :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hlen) hlen
    calc ((S.inc v).map (fun e => ⟨e, true⟩) : Clause S.numE).length + 1 + cnfSize _
        ≤ S.numE + 1 + 3 * S.numE * S.numE := by omega
      _ ≤ 4 * (S.numE + 1) ^ 2 := by nlinarith
  have hflat : ∀ (vs : List (Fin S.numV)),
      cnfSize (vs.flatMap fun v => modPExactlyOneClauses (S.inc v)) ≤
        vs.length * (4 * (S.numE + 1) ^ 2) := by
    intro vs; induction vs with
    | nil => simp [cnfSize]
    | cons v vs ih =>
        rw [List.flatMap_cons, cnfSize_append, List.length_cons, Nat.add_mul, Nat.one_mul,
          Nat.add_comm (vs.length * (4 * (S.numE + 1) ^ 2)) (4 * (S.numE + 1) ^ 2)]
        exact Nat.add_le_add (hc_v v) ih
  have hres := hflat (List.finRange S.numV)
  rw [List.length_finRange] at hres
  dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
  have hmul : S.numV * (4 * (S.numE + 1) ^ 2) ≤ (S.numV + 1) * (4 * (S.numE + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc cnfSize ((List.finRange S.numV).flatMap fun v => modPExactlyOneClauses (S.inc v))
      ≤ (S.numV + 1) * (4 * (S.numE + 1) ^ 2) := le_trans hres hmul
    _ = 4 * (S.numV + 1) * (S.numE + 1) ^ 2 := by ring

/-- **Constructive Polynomial-Size, Polynomial-Weight Cutting Planes Refutation of `Count_m^N`:**
for every `m ≥ 1`, every uniform counting principle `S : UniformCountSpec m` with `¬ (m ∣ S.numV)`,
constructs an explicit Cutting Planes refutation `π : CPProof (countCNF S)` satisfying:
- `π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2`, and
- `cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5`
(completely independent of `m`!). -/
theorem countCNF_cp_poly_refutation {m : Nat} (S : UniformCountSpec m)
    (hm : 1 ≤ m) (hndiv : ¬ (m ∣ S.numV)) :
    ∃ π : CPProof (countCNF S),
      π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
      cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5 := by
  have hN_pos : 1 ≤ S.numV := by
    by_contra h0
    have hN0 : S.numV = 0 := by omega
    exact hndiv (hN0 ▸ dvd_zero m)
  by_cases hall : ∀ v : Fin S.numV, 1 ≤ (S.inc v).length
  · have hE_pos : 1 ≤ S.numE := by
      have hv0 := hall ⟨0, hN_pos⟩
      have hl := inc_length_le_numE S ⟨0, hN_pos⟩
      omega
    have hm_le_N : m ≤ S.numV := by
      have hcnt := S.card_vertices_containing_edge ⟨0, hE_pos⟩
      have hcard : (Finset.univ.filter fun v : Fin S.numV => ⟨0, hE_pos⟩ ∈ S.inc v).card ≤
          S.numV :=
        le_trans (Finset.card_le_univ _) (by simp)
      exact le_of_eq_of_le hcnt.symm hcard
    let C := max m (2 * S.numE)
    let R := max (S.numV + 1) (2 * S.numE + 1)
    let P := max m S.numE
    let b0 : CPUniformBuilder (countCNF S) C R P :=
      { steps := []
        valid := rfl
        step_param_le := fun _ h => by cases h
        line_bounds := fun _ h => by cases h }
    let qNeg := collectNegIdxs S hall (le_max_right m (2 * S.numE))
      (le_trans (Nat.le_succ _) (le_max_right (S.numV + 1) (2 * S.numE + 1)))
      (le_max_right m S.numE) b0 S.numV (Nat.le_refl _)
    let rPos := deriveSumPos S (le_max_left m (2 * S.numE))
      (le_trans (Nat.le_succ _) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
      (le_trans hm (le_max_left m S.numE)) qNeg.1.1 S.numV hN_pos (Nat.le_refl _)
    have hneg_rPos : ∀ j : Nat, (hj : j < S.numV) →
        qNeg.1.2.getD j 0 < rPos.builder.steps.length ∧
        (cpRun [] rPos.builder.steps).getD (qNeg.1.2.getD j 0) (.zero S.numE) =
          listNegIneq (S.inc ⟨j, hj⟩) := fun j hj => by
      have hq := qNeg.2.2.2.2.1 j hj
      refine ⟨lt_of_lt_of_le hq.1 rPos.len_ge, ?_⟩
      rw [rPos.mono _ hq.1, hq.2]
    let rNeg := deriveSumNeg S qNeg.1.2 rPos.builder hneg_rPos
      (le_max_left m (2 * S.numE))
      (le_trans (Nat.le_succ _) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
      (le_trans hm (le_max_left m S.numE)) S.numV hN_pos (Nat.le_refl _)
    have hidx_pos : rPos.idx < rNeg.builder.steps.length := lt_of_lt_of_le rPos.idx_lt rNeg.len_ge
    have hrPos_eq : (cpRun [] rNeg.builder.steps).getD rPos.idx (.zero S.numE) =
        ⟨fun _ => (m : Int), (S.numV : Int)⟩ := by
      rw [rNeg.mono rPos.idx rPos.idx_lt, rPos.get_eq]
      dsimp only [sumPosIneq]
      ext e <;> dsimp only
      exact congrArg Int.ofNat (prefixIncCount_all_eq S e)
    have hrNeg_eq : (cpRun [] rNeg.builder.steps).getD rNeg.idx (.zero S.numE) =
        ⟨fun _ => -(m : Int), -(S.numV : Int)⟩ := by
      rw [rNeg.get_eq]
      dsimp only [sumNegIneq]
      ext e <;> dsimp only
      exact congrArg Neg.neg (congrArg Int.ofNat (prefixIncCount_all_eq S e))
    have hval_dPos : (CPStep.div m rPos.idx).isValid
        (countCNF S) (cpRun [] rNeg.builder.steps) = true := by
      dsimp only [CPStep.isValid]
      have hlen : (cpRun [] rNeg.builder.steps).length = rNeg.builder.steps.length := by
        rw [cpRun_length]; simp only [List.length_nil, Nat.zero_add]
      rw [hlen, decide_eq_true hidx_pos, decide_eq_true (by omega : 0 < m), Bool.true_and,
        Bool.true_and, List.all_eq_true]
      intro e _
      rw [hrPos_eq]
      exact decide_eq_true Int.emod_self
    have hineq_dPos : (CPStep.div m rPos.idx).ineq (cpRun [] rNeg.builder.steps) =
        ⟨fun _ => 1, ((S.numV / m : Nat) : Int) + 1⟩ := by
      dsimp only [CPStep.ineq]
      rw [hrPos_eq]
      dsimp only [CPLineq.div]
      ext e <;> dsimp only
      · exact Int.ediv_self (by omega : (m : Int) ≠ 0)
      · exact ceilDiv_nat_of_not_dvd hm hndiv
    let rDPos := cpPush rNeg.builder (.div m rPos.idx) hval_dPos
      (by dsimp only [cpStepParam]; exact le_max_left m S.numE)
      (fun _ => by rw [hineq_dPos]; dsimp only; exact le_trans hm (le_max_left m (2 * S.numE)))
      (by rw [hineq_dPos]; dsimp only
          have hdiv_le : S.numV / m ≤ S.numV := Nat.div_le_self _ _
          have hcast : ((S.numV / m : Nat) : Int) + 1 = ((S.numV / m + 1 : Nat) : Int) := by
            omega
          rw [hcast, Int.natAbs_natCast]
          exact le_trans (by omega) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
    have hidx_neg : rNeg.idx < rDPos.builder.steps.length := lt_of_lt_of_le rNeg.idx_lt rDPos.len_ge
    have hval_dNeg : (CPStep.div m rNeg.idx).isValid
        (countCNF S) (cpRun [] rDPos.builder.steps) = true := by
      dsimp only [CPStep.isValid]
      have hlen : (cpRun [] rDPos.builder.steps).length = rDPos.builder.steps.length := by
        rw [cpRun_length]; simp only [List.length_nil, Nat.zero_add]
      rw [hlen, decide_eq_true hidx_neg, decide_eq_true (by omega : 0 < m), Bool.true_and,
        Bool.true_and, List.all_eq_true]
      intro e _
      rw [rDPos.mono rNeg.idx rNeg.idx_lt, hrNeg_eq]
      exact decide_eq_true (Int.neg_emod_self _)
    have hineq_dNeg : (CPStep.div m rNeg.idx).ineq (cpRun [] rDPos.builder.steps) =
        ⟨fun _ => -1, -((S.numV / m : Nat) : Int)⟩ := by
      dsimp only [CPStep.ineq]
      rw [rDPos.mono rNeg.idx rNeg.idx_lt, hrNeg_eq]
      dsimp only [CPLineq.div]
      ext e <;> dsimp only
      · have hne : (m : Int) ≠ 0 := by omega
        have hmul : (-(m : Int)) = (m : Int) * (-1) := by ring
        rw [hmul, Int.mul_ediv_cancel_left _ hne]
      · exact ceilDiv_neg_nat
    let rDNeg := cpPush rDPos.builder (.div m rNeg.idx) hval_dNeg
      (by dsimp only [cpStepParam]; exact le_max_left m S.numE)
      (fun _ => by rw [hineq_dNeg]; dsimp only; exact le_trans hm (le_max_left m (2 * S.numE)))
      (by rw [hineq_dNeg]; dsimp only
          have hdiv_le : S.numV / m ≤ S.numV := Nat.div_le_self _ _
          rw [Int.natAbs_neg, Int.natAbs_natCast]
          exact le_trans hdiv_le (le_trans (Nat.le_succ _) (le_max_left (S.numV + 1) (2 * S.numE + 1))))
    have hidx_dp : rDPos.idx < rDNeg.builder.steps.length := lt_of_lt_of_le rDPos.idx_lt rDNeg.len_ge
    have hval_c : (CPStep.add rDPos.idx rDNeg.idx).isValid
        (countCNF S) (cpRun [] rDNeg.builder.steps) = true := by
      dsimp only [CPStep.isValid]
      have hlen : (cpRun [] rDNeg.builder.steps).length = rDNeg.builder.steps.length := by
        rw [cpRun_length]; simp only [List.length_nil, Nat.zero_add]
      rw [hlen, decide_eq_true hidx_dp, decide_eq_true rDNeg.idx_lt, Bool.true_and]
    have hineq_c : (CPStep.add rDPos.idx rDNeg.idx).ineq (cpRun [] rDNeg.builder.steps) =
        ⟨fun _ => 0, 1⟩ := by
      dsimp only [CPStep.ineq]
      have h_add_eq :
          ((CPStep.div m rPos.idx).ineq (cpRun [] rNeg.builder.steps)).add
            ((CPStep.div m rNeg.idx).ineq (cpRun [] rDPos.builder.steps)) =
          CPLineq.add ⟨fun _ => 1, ((S.numV / m : Nat) : Int) + 1⟩
            ⟨fun _ => -1, -((S.numV / m : Nat) : Int)⟩ :=
        congrArg₂ CPLineq.add hineq_dPos hineq_dNeg
      rw [rDNeg.mono rDPos.idx rDPos.idx_lt, rDPos.get_eq, rDNeg.get_eq, h_add_eq]
      dsimp only [CPLineq.add]
      ext e <;> dsimp only <;> omega
    let rFinal := cpPush rDNeg.builder (.add rDPos.idx rDNeg.idx) hval_c
      (by dsimp only [cpStepParam]; exact le_trans hm (le_max_left m S.numE))
      (fun _ => by rw [hineq_c]; simp)
      (by rw [hineq_c]; dsimp only
          have h1 : (1 : Int).natAbs = 1 := rfl
          rw [h1]
          exact le_trans (by omega) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
    have hne : rFinal.builder.steps ≠ [] :=
      List.ne_nil_of_length_pos (by have := rFinal.idx_lt; omega)
    have hlast_contra : ((cpRun [] rFinal.builder.steps).getD
        (rFinal.builder.steps.length - 1) (.zero S.numE)).isContradiction = true := by
      have heq : rFinal.builder.steps.length - 1 = rFinal.idx := by
        dsimp only [rFinal, cpPush]
        rw [List.length_append, List.length_singleton]; omega
      rw [heq, rFinal.get_eq, hineq_c]
      dsimp only [CPLineq.isContradiction]
      simp [List.all_eq_true]
    let π : CPProof (countCNF S) :=
      { steps := rFinal.builder.steps
        valid := rFinal.builder.valid
        nonempty := hne
        last_contra := hlast_contra }
    have hlen_tot : π.steps.length ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 := by
      have h1 := qNeg.2.2.2.2.2
      have h2 := deriveSumPos_len_le S (le_max_left m (2 * S.numE))
        (le_trans (Nat.le_succ _) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
        (le_trans hm (le_max_left m S.numE)) qNeg.1.1 S.numV hN_pos (Nat.le_refl _)
      have h3 := deriveSumNeg_len_le S qNeg.1.2 rPos.builder hneg_rPos
        (le_max_left m (2 * S.numE))
        (le_trans (Nat.le_succ _) (le_max_left (S.numV + 1) (2 * S.numE + 1)))
        (le_trans hm (le_max_left m S.numE)) S.numV hN_pos (Nat.le_refl _)
      have h4 : rDPos.builder.steps.length = rNeg.builder.steps.length + 1 := by
        dsimp only [rDPos, cpPush]
        rw [List.length_append, List.length_singleton]
      have h5 : rDNeg.builder.steps.length = rDPos.builder.steps.length + 1 := by
        dsimp only [rDNeg, cpPush]
        rw [List.length_append, List.length_singleton]
      have h6 : rFinal.builder.steps.length = rDNeg.builder.steps.length + 1 := by
        dsimp only [rFinal, cpPush]
        rw [List.length_append, List.length_singleton]
      have h0 : b0.steps.length = 0 := rfl
      have hb1 : S.numV * (1 + S.numE * (2 * S.numE + 2)) ≤
          2 * S.numV * (S.numE + 2) ^ 2 := by
        have hin : 1 + S.numE * (2 * S.numE + 2) ≤ 2 * (S.numE + 2) ^ 2 := by
          have hexp : 2 * (S.numE + 2) ^ 2 = 2 * S.numE * S.numE + 8 * S.numE + 8 := by ring
          have hm : S.numE * (2 * S.numE + 2) = 2 * S.numE * S.numE + 2 * S.numE := by ring
          omega
        calc S.numV * (1 + S.numE * (2 * S.numE + 2))
            ≤ S.numV * (2 * (S.numE + 2) ^ 2) := Nat.mul_le_mul_left S.numV hin
          _ = 2 * S.numV * (S.numE + 2) ^ 2 := by ring
      have h4_le : 4 ≤ (S.numE + 2) ^ 2 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ (S.numE + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h_v : 3 * S.numV ≤ S.numV * (S.numE + 2) ^ 2 := by
        calc 3 * S.numV ≤ S.numV * 4 := by omega
          _ ≤ S.numV * (S.numE + 2) ^ 2 := Nat.mul_le_mul_left S.numV h4_le
      have h_c : 3 ≤ 4 * (S.numE + 2) ^ 2 := by omega
      have hb2 : 3 * S.numV + 3 ≤ 4 * (S.numE + 2) ^ 2 + S.numV * (S.numE + 2) ^ 2 := by omega
      have h1' : qNeg.1.1.steps.length ≤ S.numV * (1 + S.numE * (2 * S.numE + 2)) :=
        le_trans h1 (by simp [b0])
      have h2' : rPos.builder.steps.length ≤ qNeg.1.1.steps.length + 2 * S.numV := h2
      have h3' : rNeg.builder.steps.length ≤ rPos.builder.steps.length + S.numV := h3
      have hlen_steps : π.steps.length ≤
          S.numV * (1 + S.numE * (2 * S.numE + 2)) + 3 * S.numV + 3 := by
        dsimp only [π]
        omega
      calc π.size
          = π.steps.length := rfl
        _ ≤ S.numV * (1 + S.numE * (2 * S.numE + 2)) + (3 * S.numV + 3) := by omega
        _ ≤ 2 * S.numV * (S.numE + 2) ^ 2 +
              (4 * (S.numE + 2) ^ 2 + S.numV * (S.numE + 2) ^ 2) := Nat.add_le_add hb1 hb2
        _ = (3 * S.numV + 4) * (S.numE + 2) ^ 2 := by ring
        _ ≤ (4 * S.numV + 4) * (S.numE + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (S.numV + 1) * (S.numE + 2) ^ 2 := by ring
    have hunary : cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5 := by
      have hu := cpUnarySize_le_of_uniform π (4 * (S.numV + 1) * (S.numE + 2) ^ 2) C R P
        hlen_tot rFinal.builder.step_param_le rFinal.builder.line_bounds
      have hC_le : C ≤ S.numV + 2 * S.numE := by dsimp only [C]; omega
      have hR_le : R ≤ S.numV + 2 * S.numE + 1 := by dsimp only [R]; omega
      have hP_le : P ≤ S.numV + S.numE := by dsimp only [P]; omega
      have hEC : 2 * S.numE * C ≤ 2 * S.numE * (S.numV + 2 * S.numE) :=
        Nat.mul_le_mul_left _ hC_le
      have hlin : 2 * S.numE * C + R + P + 2 ≤ 6 * (S.numV + S.numE + 2) ^ 2 := by
        have h1 : 2 * S.numE * C ≤ 2 * (S.numV * S.numE) + 4 * (S.numE * S.numE) := by
          calc 2 * S.numE * C
              ≤ 2 * S.numE * (S.numV + 2 * S.numE) := hEC
            _ = 2 * (S.numV * S.numE) + 4 * (S.numE * S.numE) := by ring
        have hexp : 6 * (S.numV + S.numE + 2) ^ 2 =
            6 * (S.numV * S.numV) + 12 * (S.numV * S.numE) + 6 * (S.numE * S.numE) +
              24 * S.numV + 24 * S.numE + 24 := by ring
        omega
      have hS_V : S.numV + 1 ≤ S.numV + S.numE + 2 := by omega
      have hS_E : S.numE + 2 ≤ S.numV + S.numE + 2 := by omega
      have hT_le : 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ≤ 4 * (S.numV + S.numE + 2) ^ 3 := by
        calc 4 * (S.numV + 1) * (S.numE + 2) ^ 2
            = 4 * ((S.numV + 1) * (S.numE + 2) ^ 2) := by ring
          _ ≤ 4 * ((S.numV + S.numE + 2) * (S.numV + S.numE + 2) ^ 2) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul hS_V (Nat.pow_le_pow_left hS_E 2))
          _ = 4 * (S.numV + S.numE + 2) ^ 3 := by ring
      calc cpUnarySize π
          ≤ (4 * (S.numV + 1) * (S.numE + 2) ^ 2) * (2 * S.numE * C + R + P + 2) := hu
        _ ≤ (4 * (S.numV + S.numE + 2) ^ 3) * (6 * (S.numV + S.numE + 2) ^ 2) :=
            Nat.mul_le_mul hT_le hlin
        _ = 24 * (S.numV + S.numE + 2) ^ 5 := by ring
        _ ≤ 48 * (S.numV + S.numE + 2) ^ 5 :=
            Nat.mul_le_mul_right ((S.numV + S.numE + 2) ^ 5) (by decide)
    exact ⟨π, hlen_tot, hunary⟩
  · have hex : ∃ v : Fin S.numV, S.inc v = [] := by
      by_contra hno
      apply hall
      intro v
      have hne : S.inc v ≠ [] := fun h => hno ⟨v, h⟩
      exact List.length_pos_of_ne_nil hne
    obtain ⟨v0, hv0⟩ := hex
    have hmem_nil : ([] : Clause S.numE) ∈ countCNF S := by
      have hpos := posClause_mem_countCNF S v0
      simpa [hv0] using hpos
    let π : CPProof (countCNF S) :=
      { steps := [.axiomClause []]
        valid := by simp [cpStepsValid, CPStep.isValid, hmem_nil]
        nonempty := by simp
        last_contra := by
          simp [cpRun, CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
            List.all_eq_true] }
    have hlen1 : π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 := by
      have h1 : 1 ≤ S.numV + 1 := by omega
      have h2 : 1 ≤ (S.numE + 2) ^ 2 := Nat.pow_pos (by omega)
      have h3 : 1 ≤ (S.numV + 1) * (S.numE + 2) ^ 2 := Nat.mul_pos h1 h2
      have h4 : 1 ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 := by
        rw [Nat.mul_assoc]; exact Nat.mul_pos (by omega) h3
      have hsz : π.size = 1 := rfl
      omega
    have hunary1 : cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5 := by
      have hu := cpUnarySize_le_of_uniform π 1 0 1 1 (by simp [π])
        (fun s hs => by rw [List.mem_singleton.mp hs]; simp [cpStepParam])
        (fun l hl => by
          dsimp only [π, cpRun, CPStep.ineq, clauseToCPLineq, intSum_nil] at hl
          rw [List.mem_singleton.mp hl]
          simp)
      have hpos : 1 ≤ (S.numV + S.numE + 2) ^ 5 := Nat.pow_pos (by omega)
      omega
    exact ⟨π, hlen1, hunary1⟩

/-- Specialization of `countCNF_cp_poly_refutation` to the complete-hypergraph counting
principles `countCompleteCNF m N` (`1 ≤ m`, `¬ (m ∣ N)`). -/
theorem countCompleteCNF_cp_poly_refutation (m N : Nat) (hm : 1 ≤ m) (hndiv : ¬ (m ∣ N)) :
    ∃ π : CPProof (countCompleteCNF m N),
      π.size ≤ 4 * (N + 1) * ((combLists m N).length + 2) ^ 2 ∧
      cpUnarySize π ≤ 48 * (N + (combLists m N).length + 2) ^ 5 :=
  countCNF_cp_poly_refutation (completeCountSpec m N) hm hndiv

/-- Specialization of `countCNF_cp_poly_refutation` to the cyclic counting principles
`countCycleCNF m N` (`1 ≤ m ≤ N`, `¬ (m ∣ N)`). -/
theorem countCycleCNF_cp_poly_refutation (m N : Nat) (hm : 1 ≤ m) (hN : m ≤ N)
    (hndiv : ¬ (m ∣ N)) :
    ∃ π : CPProof (countCycleCNF m N hm hN),
      π.size ≤ 4 * (N + 1) * (N + 2) ^ 2 ∧
      cpUnarySize π ≤ 48 * (2 * N + 2) ^ 5 := by
  obtain ⟨π, h1, h2⟩ := countCNF_cp_poly_refutation (cycleCountSpec m N hm hN) hm hndiv
  exact ⟨π, h1, by rw [show 2 * N = N + N from two_mul N]; exact h2⟩

/-- **Polynomial `TC⁰`-Frege Collapse on `Count_m^N`:**
for every `m ≥ 1`, depth `d ≥ 1`, and `S : UniformCountSpec m` with `¬ (m ∣ S.numV)`, lifting
`countCNF_cp_poly_refutation` via `cp_to_tc0_frege` gives an explicit depth-`d` `TC⁰`-Frege
(`PKT`) refutation of `countCNF S` of polynomial symbol size in `S.numV + S.numE`. -/
theorem countCNF_tc0Frege_poly_refutation {m d : Nat} (S : UniformCountSpec m)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hndiv : ¬ (m ∣ S.numV)) :
    ∃ π : PKTRefutation (countCNF S) d,
      π.symbolSize ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 := by
  obtain ⟨π_cp, _, hunary⟩ := countCNF_cp_poly_refutation S hm hndiv
  obtain ⟨π_pkt, hsz⟩ := cp_to_tc0_frege hd π_cp
  have hcnf := cnfSize_countCNF_le S
  have hS1 : S.numV + 1 ≤ S.numV + S.numE + 2 := by omega
  have hS2 : S.numE + 1 ≤ S.numV + S.numE + 2 := by omega
  have hS3 : S.numE + 2 ≤ S.numV + S.numE + 2 := by omega
  have hpow2 : (S.numE + 1) ^ 2 ≤ (S.numV + S.numE + 2) ^ 2 := Nat.pow_le_pow_left hS2 2
  have hpow3 : (S.numV + 1) * (S.numE + 1) ^ 2 ≤ (S.numV + S.numE + 2) ^ 3 := by
    calc (S.numV + 1) * (S.numE + 1) ^ 2
        ≤ (S.numV + S.numE + 2) * (S.numV + S.numE + 2) ^ 2 := Nat.mul_le_mul hS1 hpow2
      _ = (S.numV + S.numE + 2) ^ 3 := by ring
  have hpow35 : (S.numV + S.numE + 2) ^ 3 ≤ (S.numV + S.numE + 2) ^ 5 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h15 : S.numV + S.numE + 2 ≤ (S.numV + S.numE + 2) ^ 5 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ S.numV + S.numE + 2) (by decide : 1 ≤ 5)
  have hM : cpUnarySize π_cp + cnfSize (countCNF S) + S.numE + 2 ≤
      56 * (S.numV + S.numE + 2) ^ 5 := by
    have h1 : cnfSize (countCNF S) ≤ 4 * (S.numV + S.numE + 2) ^ 5 :=
      le_trans hcnf (by
        calc 4 * (S.numV + 1) * (S.numE + 1) ^ 2
            = 4 * ((S.numV + 1) * (S.numE + 1) ^ 2) := by ring
          _ ≤ 4 * (S.numV + S.numE + 2) ^ 5 := Nat.mul_le_mul_left 4 (le_trans hpow3 hpow35))
    have h2 : S.numE + 2 ≤ 4 * (S.numV + S.numE + 2) ^ 5 := by
      have h1' : S.numE + 2 ≤ (S.numV + S.numE + 2) ^ 5 := by simpa using le_trans hS3 h15
      omega
    omega
  exact ⟨π_pkt, le_trans hsz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 7))⟩

/-- **Polynomial Unrestricted `Frege` Collapse on `Count_m^N`:**
lifting `countCNF_tc0Frege_poly_refutation` via `tc0_frege_to_frege` gives an explicit
unrestricted propositional `Frege` (`PK`) refutation of `countCNF S` of polynomial symbol size
in `S.numV + S.numE` whenever `1 ≤ m` and `¬ (m ∣ S.numV)`. -/
theorem countCNF_frege_poly_refutation {m : Nat} (S : UniformCountSpec m)
    (hm : 1 ≤ m) (hndiv : ¬ (m ∣ S.numV)) :
    ∃ π : FregeRefutation (countCNF S),
      π.symbolSize ≤ 2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26 := by
  obtain ⟨π_pkt, hsz_pkt⟩ := countCNF_tc0Frege_poly_refutation S hm (Nat.le_refl 1) hndiv
  obtain ⟨π_f, hsz_f⟩ := tc0_frege_to_frege π_pkt
  simp only [pow_one, Nat.mul_one] at hsz_f
  have hbase : π_pkt.symbolSize + 2 ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2 := by omega
  exact ⟨π_f, le_trans hsz_f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 26))⟩

/-- **Unconditional `TC⁰`-Frege Collapse & Strict Hierarchy `V⁰[p] ⊊ VTC⁰` Across All Primes `p`:**
combines:
1. Polynomial-size `CP*`, depth-`1` `TC⁰`-Frege (`PKT`), and unrestricted `Frege` refutations of
   `Count_m^N` for ALL `m ≥ 1` and `m ∤ N` (independently of any prime divisor of `m`).
2. Exponential `AC⁰`-Frege lower bound (`countCompleteCNF_ac0Frege_exp_lower_bound`) and BIKPP
   `Ω(N / q²)` `QMatchTreeDeriv` height lower bound over `AC⁰ + Count_p` (`p ≠ q`).
3. For every prime `p`: faithful `V⁰[p] ⊆ VTC⁰` embedding (`satSigmaB0TC0_modPToTC0`), `V⁰[p]`
   unprovability of majority / `NUMONES` comprehension (`v0_modp_cannot_prove_majority_comprehension`),
   and syntactic `VTC⁰ ⊢ NUMONES` provability (`vtc0_proves_numOnes`), strictly extending the
   3-level `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` chain (`v0_strictly_below_v0_mod2_strictly_below_vtc0`). -/
theorem tc0_frege_counting_collapse_and_v0ModP_below_vtc0 :
    (∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
      (∃ π : CPProof (countCNF S),
        π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
        cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5) ∧
      (∀ d : Nat, 1 ≤ d → ∃ π : PKTRefutation (countCNF S) d,
        π.symbolSize ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7) ∧
      (∃ π : FregeRefutation (countCNF S),
        π.symbolSize ≤
          2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26)) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef 2).eval (fun _ => 0) (singleStr w)
        y.length = 2 * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 2) = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m S hm hndiv
    exact ⟨countCNF_cp_poly_refutation S hm hndiv,
      fun d hd => countCNF_tc0Frege_poly_refutation S hm hd hndiv,
      countCNF_frege_poly_refutation S hm hndiv⟩
  · intro p hp
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    exact ⟨fun φ ρ σ => satSigmaB0TC0_modPToTC0 hp1 σ φ ρ,
      v0_modp_cannot_prove_majority_comprehension p,
      ⟨vtc0_proves_numOnes⟩⟩
  · exact v0_strictly_below_v0_mod2_strictly_below_vtc0.2.1

end PNP.AC0ModPFregeCountingSeparations

