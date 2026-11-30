/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0FregePHPKEval
import PNP.ParisWilkieAC0FregeIndependence

/-!
# Exponential `AC⁰`-Frege Lower Bound for `PHP_n` & Unconditional Independence `V⁰ ⊬ PHP`

Establishes the Ajtai (1988) / Pitassi–Beame–Impagliazzo (1993) / Krajíček–Pudlák–Woods (1995)
unconditional exponential lower bound for constant-depth pure `AC⁰`-Frege refutations of the
propositional Pigeonhole Principle `PHP(n + 1, n)` and deduces the unconditional unprovability of
the relational Pigeonhole Principle in Cook–Nguyen's bounded arithmetic `V⁰` (`V⁰ ⊬ PHP`),
building directly on `PNP.AC0FregePHPKEval` and `PNP.ParisWilkieAC0FregeIndependence`:

1. **Exact Integer `e`-th Root & Headline Exponential / Superpolynomial Lower Bounds (`Section 1`):**
   - Defines computable integer floor root `natRoot (e n : Nat) : Nat` with exact bounds
     `natRoot_pow_le`, `natRoot_ge_of_pow_le`, and `lt_succ_natRoot_pow`.
   - Proves the unconditional exponential lower bound `ac0_frege_php_exponential_lower_bound`:
     for every fixed depth `d`, setting `E := 5 ^ (d + 2)` and `N₀ := 4 ^ E`, every `n ≥ N₀` and
     every depth-`d` pure `AC⁰`-Frege refutation `π : AC0FregeRefutation (phpCNF n) d` satisfies
     `2 ^ (natRoot E n) ≤ π.symbolSize` (equivalently `2 ^ m ≤ π.symbolSize` whenever `4 ≤ m` and
     `m ^ E ≤ n`).
   - Proves the superpolynomial lower bound `ac0_frege_php_superpoly_lower_bound`: for every fixed
     depth `d`, degree `k`, and constant `C`, there exists `n ≥ 2` such that every depth-`d`
     `AC⁰`-Frege refutation `π` of `phpCNF n` satisfies `C * (n + 2) ^ k < π.symbolSize`.

2. **Two-Sorted `V⁰` Formalization of `PHP` & Unconditional Independence `V⁰ ⊬ PHP` (`Section 2`):**
   - Encodes the relational Pigeonhole Principle directly as a closed two-sorted `Σ^B_0` sentence
     `phpSigmaB0Form : SigmaB0Form` over input string `X₀` asserting that for every `m < |X₀|`,
     `X₀` does not encode a total injective mapping from `{0, ..., m}` to `{0, ..., m - 1}`.
   - Proves `phpSigmaB0Form_true_standard`: `phpSigmaB0Form` holds in the standard model on every
     binary input word `w`.
   - Constructs a concrete polynomial-size depth-`max d 7` `AC⁰`-Frege reduction
     (`v0_php_derivation_to_phpCNF_refutation`) compiling any empty-CNF `AC⁰`-Frege derivation of
     `pwTranslate ((m + 1) * m) 0 phpSigmaB0Form` into an `AC0FregeRefutation (phpCNF m) (max d 7)`.
   - Composes `ac0_frege_php_superpoly_lower_bound` with
     `ParisWilkieAC0FregeIndependence.ac0_frege_superpoly_lb_implies_v0_unprovable` to conclude
     unconditionally `v0_cannot_prove_php : IsEmpty (V0Proof [] [phpSigmaB0Form])`.

3. **Unified Proof-Complexity & Bounded-Arithmetic Synthesis (`Section 3`):**
   - Bundles `php_switching_lemma`, `ac0_frege_php_exponential_lower_bound`,
     `ac0_frege_php_superpoly_lower_bound`, `phpSigmaB0Form_true_standard`, and
     `v0_cannot_prove_php` together with the complementary published pillars
     (`v0_cannot_prove_parity_comprehension`, `php_tree_resolution_exp_lower_bound`,
     `weakPhp_semantic_clause_width_lower_bound`, and `gridTseitin_dag_resolution_lower_bound`).
-/

namespace PNP.AC0FregePHPLowerBound

open PNP.FiniteSearch
open PNP.AC0FregePHPSwitching
open PNP.AC0FregePHPKEval
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ParallelKtAndWeakProofBarrier
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Integer Root & Headline Exponential / Superpolynomial `AC⁰`-Frege Lower Bounds -/

private def natRootAux (e n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) ^ e ≤ n then k + 1 else natRootAux e n k

private theorem natRootAux_spec (e n : Nat) (he : 1 ≤ e) :
    ∀ k : Nat, (natRootAux e n k) ^ e ≤ n ∧ ∀ m ≤ k, m ^ e ≤ n → m ≤ natRootAux e n k
  | 0 => by
    refine ⟨?_, fun m hm _ => by omega⟩
    dsimp only [natRootAux]
    have h0 : 0 ^ e = 0 := Nat.zero_pow (by omega)
    rw [h0]; exact Nat.zero_le n
  | k + 1 => by
    dsimp only [natRootAux]
    by_cases h : (k + 1) ^ e ≤ n
    · have hite : (if (k + 1) ^ e ≤ n then k + 1 else natRootAux e n k) = k + 1 :=
        ite_eq_left_iff.mpr fun hn => absurd h hn
      rw [hite]
      exact ⟨h, fun m hm _ => hm⟩
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2⟩ := natRootAux_spec e n he k
      refine ⟨h1, fun m hm hmp => ?_⟩
      by_cases hmk : m = k + 1
      · subst hmk; exact absurd hmp h
      · exact h2 m (by omega) hmp

/-- Computable exact integer floor `⌊n ^ (1 / e)⌋` for `e ≥ 1`. -/
def natRoot (e n : Nat) : Nat :=
  natRootAux e n n

/-- Upper bound: `(natRoot e n) ^ e ≤ n` for all `e ≥ 1`. -/
theorem natRoot_pow_le (e n : Nat) (he : 1 ≤ e) : (natRoot e n) ^ e ≤ n :=
  (natRootAux_spec e n he n).1

/-- Maximality: whenever `m ^ e ≤ n` (`e ≥ 1`), `m ≤ natRoot e n`. -/
theorem natRoot_ge_of_pow_le {e n m : Nat} (he : 1 ≤ e) (hle : m ^ e ≤ n) :
    m ≤ natRoot e n := by
  have hm_le_pow : m ≤ m ^ e := by
    cases e with
    | zero => omega
    | succ e' =>
      cases m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        exact Nat.le_self_pow (Nat.succ_ne_zero e') (m' + 1)
  exact (natRootAux_spec e n he n).2 m (Nat.le_trans hm_le_pow hle) hle

/-- Strict upper bound: `n < (natRoot e n + 1) ^ e` for all `e ≥ 1`. -/
theorem lt_succ_natRoot_pow (e n : Nat) (he : 1 ≤ e) : n < (natRoot e n + 1) ^ e := by
  by_contra hge
  have hle : (natRoot e n + 1) ^ e ≤ n := by omega
  have h := natRoot_ge_of_pow_le he hle
  omega

/-- **Exponential `AC⁰`-Frege Lower Bound (Power Form):**
For every depth `d`, every `m ≥ 4`, and every `n ≥ m ^ (5 ^ (d + 2))`, every depth-`d` pure
`AC⁰`-Frege refutation `π : AC0FregeRefutation (phpCNF n) d` satisfies `2 ^ m ≤ π.symbolSize`. -/
theorem ac0_frege_php_exp_lower_bound_of_pow (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (phpCNF n) d) :
    2 ^ m ≤ π.symbolSize := by
  have h64 : 64 * (m + 1) ≤ m ^ 5 := by
    have hm4 : 128 ≤ m ^ 4 := Nat.le_trans (by omega : 128 ≤ 4 ^ 4) (Nat.pow_le_pow_left hm 4)
    exact Nat.le_trans (by omega : 64 * (m + 1) ≤ 128 * m)
      ((Nat.pow_succ m 4).symm ▸ Nat.mul_le_mul_right m hm4)
  have hbound : (64 * (m + 1)) ^ (5 ^ (d + 1)) ≤ n := by
    have hp := Nat.pow_le_pow_left h64 (5 ^ (d + 1))
    rw [← Nat.pow_mul, Nat.mul_comm 5, ← Nat.pow_succ] at hp
    exact Nat.le_trans hp hn
  have hlb := ac0Frege_php_size_lower_bound_of_param d n (m + 1) (by omega) hbound π
  simpa only [Nat.add_sub_cancel] using hlb

/-- **Theorem 1 (Ajtai / Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods Exponential `AC⁰`-Frege
Lower Bound for `PHP_n`):**
For every fixed depth `d`, setting `E := 5 ^ (d + 2)` and `N₀ := 4 ^ E`, for every `n ≥ N₀` and
every depth-`d` pure `AC⁰`-Frege refutation `π : AC0FregeRefutation (phpCNF n) d`,
`2 ^ (natRoot E n) ≤ π.symbolSize` (with `4 ≤ natRoot E n`, i.e., `2 ^ ⌊n ^ (1 / 5 ^ (d + 2))⌋`). -/
theorem ac0_frege_php_exponential_lower_bound (d : Nat) :
    let E := 5 ^ (d + 2)
    let N₀ := 4 ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (phpCNF n) d),
      4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize := by
  intro E N₀ n hn π
  have hEpos : 1 ≤ E := Nat.pow_pos (by omega)
  have hm4 : 4 ≤ natRoot E n := natRoot_ge_of_pow_le hEpos hn
  have hpow : (natRoot E n) ^ E ≤ n := natRoot_pow_le E n hEpos
  exact ⟨hm4, ac0_frege_php_exp_lower_bound_of_pow d n (natRoot E n) hm4 hpow π⟩

private theorem sq_le_two_pow_of_ge_four : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | r + 5, _ => by
    have ih := sq_le_two_pow_of_ge_four (r + 4) (by omega)
    have hsq1 : (r + 5) ^ 2 = (r + 4) ^ 2 + 2 * (r + 4) + 1 := by
      have heq : r + 5 = (r + 4) + 1 := by omega
      rw [heq, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hsq2 : 2 * (r + 4) + 1 ≤ (r + 4) ^ 2 := by
      rw [Nat.pow_two]
      have hmul : 4 * (r + 4) ≤ (r + 4) * (r + 4) := Nat.mul_le_mul_right (r + 4) (by omega)
      omega
    rw [Nat.pow_succ 2 (r + 4)]
    omega

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [Nat.pow_succ]
    omega

/-- **Theorem 2 (Superpolynomial `AC⁰`-Frege Lower Bound for `PHP_n`):**
For every fixed depth `d`, polynomial degree `k`, and constant `C`, there exists `n ≥ 2` such that
every depth-`d` pure `AC⁰`-Frege refutation `π : AC0FregeRefutation (phpCNF n) d` (equivalently
`(ac0PKFregeSystem d).Proof (phpCNF n)`) satisfies `C * (n + 2) ^ k < π.symbolSize`. -/
theorem ac0_frege_php_superpoly_lower_bound (d k C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ (π : AC0FregeRefutation (phpCNF n) d),
      C * (n + 2) ^ k < π.symbolSize := by
  let E := 5 ^ (d + 2)
  let r := max 4 (C + k + E * k + 2)
  let m := 2 ^ r
  let n := m ^ E
  have hr4 : 4 ≤ r := Nat.le_max_left _ _
  have hm4 : 4 ≤ m := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_trans (by decide : 2 ≤ 4) hr4)
  have hEpos : 1 ≤ E := Nat.pow_pos (by omega)
  have hn2 : 2 ≤ n := Nat.le_trans (by omega : 2 ≤ m)
    ((Nat.pow_one m).symm ▸ Nat.pow_le_pow_right (by omega) hEpos)
  refine ⟨n, hn2, fun π => ?_⟩
  have hlb : 2 ^ m ≤ π.symbolSize :=
    ac0_frege_php_exp_lower_bound_of_pow d n m hm4 (Nat.le_refl n) π
  have hC : C < 2 ^ C := lt_two_pow_self C
  have hn2_le : n + 2 ≤ 2 * n := by omega
  have hpoly : C * (n + 2) ^ k < 2 ^ (C + k + r * E * k) := by
    have hpow_pos : 0 < (2 * n) ^ k := Nat.pow_pos (by omega)
    have h1 : (n + 2) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left hn2_le k
    have h2 : (2 * n) ^ k = 2 ^ k * 2 ^ (r * E * k) := by
      dsimp only [n, m]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]
    have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C h1) (Nat.mul_lt_mul_of_pos_right hC hpow_pos)
    rwa [h2, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at hlt
  have hexp_le : C + k + r * E * k ≤ m := by
    have hsq : r ^ 2 ≤ m := sq_le_two_pow_of_ge_four r hr4
    have hge : C + k + E * k + 2 ≤ r := Nat.le_max_right _ _
    have hmul : r * (E * k) + r ≤ r * r := by
      have h := Nat.mul_le_mul_left r (by omega : E * k + 1 ≤ r)
      rwa [Nat.mul_add, Nat.mul_one] at h
    have hr2 : r ^ 2 = r * r := Nat.pow_two r
    rw [Nat.mul_assoc]
    omega
  have hpow_le : 2 ^ (C + k + r * E * k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hexp_le
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpoly hpow_le) hlb

/-! ## Section 2: Two-Sorted `V⁰` Encoding of `PHP` & Unconditional Independence `V⁰ ⊬ PHP` -/

/-- `Σ^B_0` totality clause for `PHP(m + 1, m)` with `m = var 0` and bit-matrix in string `X₀`:
`∀ i < m + 1, ∃ j < m, (i * m + j) ∈ X₀`. -/
def phpTotalitySigmaB0 : SigmaB0Form :=
  .bAll 1 (.add (.var 0) .one)
    (.bEx 2 (.var 0) (.mem (.add (.mul (.var 1) (.var 0)) (.var 2)) 0))

/-- `Σ^B_0` injectivity clause for `PHP(m + 1, m)` with `m = var 0` and bit-matrix in string `X₀`:
`∀ i₁ < m + 1, ∀ i₂ < m + 1, ¬(i₁ < i₂) ∨ ∀ j < m, ¬((i₁ * m + j) ∈ X₀) ∨ ¬((i₂ * m + j) ∈ X₀)`. -/
def phpInjectivitySigmaB0 : SigmaB0Form :=
  .bAll 1 (.add (.var 0) .one)
    (.bAll 2 (.add (.var 0) .one)
      (.or (.neg (.lt (.var 1) (.var 2)))
        (.bAll 3 (.var 0)
          (.or (.neg (.mem (.add (.mul (.var 1) (.var 0)) (.var 3)) 0))
               (.neg (.mem (.add (.mul (.var 2) (.var 0)) (.var 3)) 0))))))

/-- Closed two-sorted `Σ^B_0` sentence expressing the relational Pigeonhole Principle in `V⁰`:
for every `m < |X₀|`, `X₀` does not encode a total injective mapping from `m + 1` pigeons into
`m` holes. -/
def phpSigmaB0Form : SigmaB0Form :=
  .bAll 0 (.len 0) (.neg (.and phpTotalitySigmaB0 phpInjectivitySigmaB0))

/-- **Standard-Model Truth of `phpSigmaB0Form`:**
`phpSigmaB0Form` evaluates to `true` on every finite binary input word `w`. -/
theorem phpSigmaB0Form_true_standard (w : Word) :
    satSigmaB0 (fun _ => 0) (singleStr w) phpSigmaB0Form = true := by
  dsimp only [phpSigmaB0Form, satSigmaB0, NumTerm.eval, NumTerm.evalLen, singleStr]
  rw [List.all_eq_true]
  intro m hm
  rw [Bool.not_eq_true']
  cases hand : (satSigmaB0 (updateEnv (fun _ => 0) 0 m) (singleStr w) phpTotalitySigmaB0 &&
      satSigmaB0 (updateEnv (fun _ => 0) 0 m) (singleStr w) phpInjectivitySigmaB0) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨htot, hinj⟩ := Bool.and_eq_true _ _ |>.mp hand
    let a : Assignment ((m + 1) * m) := fun v => OracleCircuit.lookup w v.val
    have hcnf : CNF.eval (phpCNF m) a = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rw [Clause.eval_eq_true_iff]
      dsimp only [phpCNF] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        dsimp only [phpTotalitySigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at htot
        rw [List.all_eq_true] at htot
        have hi := htot i.val (List.mem_range.mpr (by simpa [updateEnv] using i.isLt))
        rw [List.any_eq_true] at hi
        obtain ⟨j, hj, hjbit⟩ := hi
        have hjlt : j < m := by
          have := List.mem_range.mp hj
          simpa [updateEnv] using this
        refine ⟨⟨phpVar m i ⟨j, hjlt⟩, true⟩,
          List.mem_map.mpr ⟨⟨j, hjlt⟩, List.mem_finRange _, rfl⟩, ?_⟩
        dsimp only [Lit.eval, a, phpVar]
        simpa [updateEnv, singleStr] using hjbit
      · obtain ⟨i₁, _, h2a⟩ := List.mem_flatMap.mp h2
        obtain ⟨i₂, h2m, h2b⟩ := List.mem_flatMap.mp h2a
        have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp h2m).2
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2b
        dsimp only [phpInjectivitySigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hinj
        rw [List.all_eq_true] at hinj
        have h1' := hinj i₁.val (List.mem_range.mpr (by simpa [updateEnv] using i₁.isLt))
        rw [List.all_eq_true] at h1'
        have h2' := h1' i₂.val (List.mem_range.mpr (by simpa [updateEnv] using i₂.isLt))
        simp [updateEnv, hlt] at h2'
        have hj' := h2' j.val j.isLt
        simp [singleStr] at hj'
        rcases hj' with hf1 | hf2
        · refine ⟨⟨phpVar m i₁ j, false⟩, List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, a, phpVar]; rw [hf1]; rfl
        · refine ⟨⟨phpVar m i₂ j, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, a, phpVar]; rw [hf2]; rfl
    have hunsat := phpCNF_unsat m a
    rw [hcnf] at hunsat; cases hunsat

private theorem phpSigmaB0Form_qdepth : phpSigmaB0Form.qdepth = 7 := rfl

private theorem ac0FregeStepsValid_nil_to_cnf {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid [] prev steps = true →
      ac0FregeStepsValid cnf prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
    simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
    refine ⟨?_, ac0FregeStepsValid_nil_to_cnf cnf ss (prev ++ [s.sequent]) hv.2⟩
    cases s with
    | hyp _ => simp [AC0FregeStep.isValid] at hv
    | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _
    | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _ | orL _ _ _ _ | orR _ _ _ _ _ =>
        exact hv.1

private theorem ac0FregeRun_eq_append_map {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeRun prev steps = prev ++ steps.map AC0FregeStep.sequent
  | [], prev => (List.append_nil prev).symm
  | s :: ss, prev => by
    rw [ac0FregeRun, ac0FregeRun_eq_append_map ss (prev ++ [s.sequent]), List.map_cons,
      List.append_assoc, List.singleton_append]

private theorem foldl_sum_seqSize_add_lb {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (init : Nat),
      l.foldl (fun acc S => acc + S.size) init = init + l.foldl (fun acc S => acc + S.size) 0
  | [], init => by simp
  | S :: ss, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_seqSize_add_lb ss (init + S.size), foldl_sum_seqSize_add_lb ss S.size,
      Nat.add_assoc]

private theorem foldl_sum_seqSize_le_mul {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (B : Nat),
      (∀ S ∈ l, S.size ≤ B) →
      l.foldl (fun acc S => acc + S.size) 0 ≤ l.length * B
  | [], _, _ => Nat.zero_le _
  | S :: ss, B, hB => by
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [foldl_sum_seqSize_add_lb ss S.size]
    have h1 := hB S List.mem_cons_self
    have h2 := foldl_sum_seqSize_le_mul ss B fun T hT => hB T (List.mem_cons_of_mem _ hT)
    omega

private theorem pwTranslate_totality_clause_eq (m : Nat) (i : Fin (m + 1)) :
    pwTranslate ((m + 1) * m) (updateEnv (updateEnv (fun _ => 0) 0 m) 1 i.val)
      (.bEx 2 (.var 0) (.mem (.add (.mul (.var 1) (.var 0)) (.var 2)) 0)) =
      clauseToAC02 (phpTotalityClause m i) := by
  dsimp only [pwTranslate, clauseToAC02, phpTotalityClause, NumTerm.evalLen]
  simp only [updateEnv_ne _ _ Nat.zero_ne_one, updateEnv_same]
  congr 1
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
      litToAC02, ↓reduceIte, phpVar, Fin.cast,
      updateEnv_same, updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2),
      updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2),
      updateEnv_ne _ _ Nat.zero_ne_one]
    have hlt : i.val * m + j < (m + 1) * m := (phpVar m i ⟨j, h1⟩).isLt
    simp only [hlt, ↓reduceDIte]

private theorem pwTranslate_inj_clause_eq (m : Nat) (i₁ i₂ : Fin (m + 1)) (j : Fin m) :
    pwTranslate ((m + 1) * m)
      (updateEnv (updateEnv (updateEnv (updateEnv (fun _ => 0) 0 m) 1 i₁.val) 2 i₂.val) 3 j.val)
      (.or (.neg (.mem (.add (.mul (.var 1) (.var 0)) (.var 3)) 0))
           (.neg (.mem (.add (.mul (.var 2) (.var 0)) (.var 3)) 0))) =
      clauseToAC02 (phpInjectivityClause m i₁ i₂ j) := by
  dsimp only [pwTranslate, clauseToAC02, phpInjectivityClause, litToAC02, NumTerm.evalLen,
    List.map]
  simp only [updateEnv_same,
    updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2),
    updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3),
    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2),
    updateEnv_ne _ _ Nat.zero_ne_one]
  have h1 : i₁.val * m + j.val < (m + 1) * m := (phpVar m i₁ j).isLt
  have h2 : i₂.val * m + j.val < (m + 1) * m := (phpVar m i₂ j).isLt
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, phpVar]

private theorem pwTranslate_seq_size_le (m : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ (m + 1) * m + 2) (hφ : φ.sizeExp ≤ phpSigmaB0Form.sizeExp) :
    (AC0Sequent.mk [] [pwTranslate ((m + 1) * m) ρ φ]).size ≤
      ((m + 1) * m + 2) ^ phpSigmaB0Form.sizeExp + 10 ∧
    (AC0Sequent.mk [pwTranslate ((m + 1) * m) ρ φ] []).size ≤
      ((m + 1) * m + 2) ^ phpSigmaB0Form.sizeExp + 10 := by
  have h1 := pwTranslate_size_le_pow ((m + 1) * m) φ ((m + 1) * m + 2) (Nat.le_refl _) ρ hρ
  have h2 := Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hφ)
  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega

private theorem pwTranslate_seq_depth_le (n d : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (hq : φ.qdepth ≤ 7) :
    (AC0Sequent.mk [] [pwTranslate n ρ φ]).depth ≤ max d 7 ∧
    (AC0Sequent.mk [pwTranslate n ρ φ] []).depth ≤ max d 7 := by
  have h1 := pwTranslate_depth_le n φ ρ
  dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega

private def emitRangeAndR {n d maxSz : Nat} {cnf : CNF n} (stepBound B : Nat)
    (b : AC0FregeBuilder cnf d maxSz) (fs : List (AC02Formula n)) (hB : B ≤ maxSz)
    (emitItem : ∀ (k : Nat), (hk : k < fs.length) → (b' : AC0FregeBuilder cnf d maxSz) →
      { p : AC0FregeBuilder cnf d maxSz × Nat //
        (∃ ext, p.1.steps = b'.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ B)) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [fs[k]'hk]⟩ ∧
        p.1.steps.length ≤ b'.steps.length + stepBound })
    (hd_and : (AC0Sequent.mk [] [.andList fs]).depth ≤ d)
    (hs_and : (AC0Sequent.mk [] [.andList fs]).size ≤ B) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      (∃ ext, p.1.steps = b.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ B)) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.andList fs]⟩ ∧
      p.1.steps.length ≤ b.steps.length + fs.length * stepBound + 1 } := by
  have hloop : ∀ (k : Nat) (hk : k ≤ fs.length),
      { q : AC0FregeBuilder cnf d maxSz × List Nat //
        (∃ ext, q.1.steps = b.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ B)) ∧
        q.2.length = k ∧
        (∀ j : Nat, (hj : j < k) →
          ac0FregeGet (ac0FregeRun [] q.1.steps) (q.2.getD j 0) =
            some ⟨[], [fs[j]'(Nat.lt_of_lt_of_le hj hk)]⟩) ∧
        q.1.steps.length ≤ b.steps.length + k * stepBound } := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨(b, []), ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩, rfl,
        (fun _ hj => by cases hj), by dsimp only; omega⟩
    | succ k ih =>
      intro hk
      let r1 := ih (Nat.le_of_succ_le hk)
      let r2 := emitItem k hk r1.1.1
      refine ⟨(r2.1.1, r1.1.2 ++ [r2.1.2]), ?_, ?_, ?_, ?_⟩
      · obtain ⟨ext1, he1, hs1⟩ := r1.2.1
        obtain ⟨ext2, he2, hs2⟩ := r2.2.1
        refine ⟨ext1 ++ ext2, by rw [he2, he1, List.append_assoc], fun s hs => ?_⟩
        rcases List.mem_append.mp hs with h1 | h2
        · exact hs1 s h1
        · exact hs2 s h2
      · rw [List.length_append, List.length_singleton, r1.2.2.1]
      · intro j hj
        have hlen1 : r1.1.2.length = k := r1.2.2.1
        by_cases hjk : j < k
        · have hget : (r1.1.2 ++ [r2.1.2]).getD j 0 = r1.1.2.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hget]
          obtain ⟨ext2, he2, _⟩ := r2.2.1
          rw [he2]
          exact ac0FregeRun_mono_get _ ext2 _ _ (r1.2.2.2.1 j hjk)
        · have hjeq : j = k := by omega
          subst j
          have hget : (r1.1.2 ++ [r2.1.2]).getD k 0 = r2.1.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlen1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget]; exact r2.2.2.1
      · have h1 := r1.2.2.2.2; have h2 := r2.2.2.2
        dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
  let rAll := hloop fs.length (Nat.le_refl _)
  have hv : (AC0FregeStep.andR rAll.1.2 fs [] []).isValid cnf (ac0FregeRun [] rAll.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    simp only [rAll.2.2.1, decide_true, List.all_nil, Bool.true_and, List.all_eq_true]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, rAll.2.2.1, Nat.min_self] at hj
    simp only [List.getElem_zip]
    have hget := rAll.2.2.2.1 j hj
    have hjd : rAll.1.2.getD j 0 = rAll.1.2[j]'(by rw [rAll.2.2.1]; exact hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rAll.2.2.1]; exact hj),
        Option.getD_some]
    rw [hjd] at hget
    dsimp only [ac0FregeGet] at hget
    exact decide_eq_true hget
  let rFinal := rAll.1.1.push (.andR rAll.1.2 fs [] []) hv hd_and (Nat.le_trans hs_and hB)
  refine ⟨rFinal.1, ?_, rFinal.2.2.2, ?_⟩
  · obtain ⟨ext1, he1, hs1⟩ := rAll.2.1
    refine ⟨ext1 ++ [.andR rAll.1.2 fs [] []], by rw [rFinal.2.1, he1, List.append_assoc], fun s hs => ?_⟩
    rcases List.mem_append.mp hs with h1 | h2
    · exact hs1 s h1
    · rcases List.mem_singleton.mp h2 with rfl; exact hs_and
  · have hlen := rAll.2.2.2.2
    rw [rFinal.2.1, List.length_append, List.length_singleton]; omega

private theorem append_chain_3 {α : Type} {a b c d s1 s2 s3 : List α}
    (h1 : b = a ++ s1) (h2 : c = b ++ s2) (h3 : d = c ++ s3) :
    d = a ++ (s1 ++ s2 ++ s3) := by
  subst h3 h2 h1; simp only [List.append_assoc]

private theorem append_chain_5 {α : Type} {a b c d e f s1 s2 s3 s4 s5 : List α}
    (h1 : b = a ++ s1) (h2 : c = b ++ s2) (h3 : d = c ++ s3)
    (h4 : e = d ++ s4) (h5 : f = e ++ s5) :
    f = a ++ (s1 ++ s2 ++ (s3 ++ s4 ++ s5)) := by
  subst h5 h4 h3 h2 h1; simp only [List.append_assoc]

private theorem append_chain_6 {α : Type} {a b c d e f g s1 s2 s3 s4 s5 s6 : List α}
    (h1 : b = a ++ s1) (h2 : c = b ++ s2) (h3 : d = c ++ s3)
    (h4 : e = d ++ s4) (h5 : f = e ++ s5) (h6 : g = f ++ s6) :
    g = a ++ (s1 ++ s2 ++ (s3 ++ s4 ++ s5 ++ s6)) := by
  subst h6 h5 h4 h3 h2 h1; simp only [List.append_assoc]

private theorem ac0FregeRun_depth_le {n d d' : Nat} (hd : d ≤ d') (steps : List (AC0FregeStep n))
    (h : (ac0FregeRun [] steps).foldl (fun a S => max a S.depth) 0 ≤ d) :
    ∀ S ∈ ac0FregeRun [] steps, S.depth ≤ d' := by
  have hmax : ∀ (l : List (AC0Sequent n)) (acc : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ d → ∀ S ∈ l, S.depth ≤ d := by
    intro l; induction l with
    | nil => intro _ _ _ h; cases h
    | cons S ss ih =>
      intro acc hle T hT; rw [List.foldl_cons] at hle
      have hge : ∀ (xs : List (AC0Sequent n)) (a : Nat),
          a ≤ xs.foldl (fun x U => max x U.depth) a := by
        intro xs; induction xs with
        | nil => intro a; exact Nat.le_refl a
        | cons U us ihu => intro a; rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ihu _)
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right acc T.depth) (Nat.le_trans (hge ss _) hle)
      · exact ih (max acc S.depth) hle T hrest
  intro S hS; exact Nat.le_trans (hmax _ 0 h S hS) hd

private theorem ac0FregeRun_size_le {n maxSz : Nat} (steps : List (AC0FregeStep n))
    (h : (ac0FregeRun [] steps).foldl (fun acc T => acc + T.size) 0 + 1 ≤ maxSz) :
    ∀ S ∈ ac0FregeRun [] steps, S.size ≤ maxSz := by
  have hle_sum : ∀ (l : List (AC0Sequent n)) (S : AC0Sequent n),
      S ∈ l → S.size ≤ l.foldl (fun acc T => acc + T.size) 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons T ts ih =>
      intro S hS; simp only [List.foldl_cons, Nat.zero_add]; rw [foldl_sum_seqSize_add_lb ts T.size]
      rcases List.mem_cons.mp hS with rfl | hrest
      · omega
      · have := ih S hrest; omega
  intro S hS; exact Nat.le_trans (Nat.le_trans (hle_sum _ S hS) (Nat.le_succ _)) h

private abbrev phpBound (m : Nat) : Nat :=
  ((m + 1) * m + 2) ^ phpSigmaB0Form.sizeExp + 10

private abbrev phpRhoM (m : Nat) : Nat → Nat :=
  updateEnv (fun _ => 0) 0 m

private abbrev phpInjInnerForm : SigmaB0Form :=
  .bAll 3 (.var 0)
    (.or (.neg (.mem (.add (.mul (.var 1) (.var 0)) (.var 3)) 0))
         (.neg (.mem (.add (.mul (.var 2) (.var 0)) (.var 3)) 0)))

private abbrev phpInjPairForm : SigmaB0Form :=
  .or (.neg (.lt (.var 1) (.var 2))) phpInjInnerForm

private theorem php_rhom_le (m x : Nat) : phpRhoM m x ≤ (m + 1) * m + 2 := by
  have : m ≤ (m + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos m)
  dsimp only [phpRhoM, updateEnv]; split <;> omega

private theorem php_rho1_le {m i₁ : Nat} (hi₁ : i₁ ≤ m) (x : Nat) :
    updateEnv (phpRhoM m) 1 i₁ x ≤ (m + 1) * m + 2 := by
  have : m ≤ (m + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos m)
  dsimp only [phpRhoM, updateEnv]; split <;> [omega; (split <;> omega)]

private theorem php_rho2_le {m i₁ i₂ : Nat} (hi₁ : i₁ ≤ m) (hi₂ : i₂ ≤ m) (x : Nat) :
    updateEnv (updateEnv (phpRhoM m) 1 i₁) 2 i₂ x ≤ (m + 1) * m + 2 := by
  have : m ≤ (m + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos m)
  dsimp only [phpRhoM, updateEnv]; split <;> [omega; (split <;> [omega; (split <;> omega)])]

private theorem php_sz_le (m : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ (m + 1) * m + 2) (hφ : φ.sizeExp ≤ phpSigmaB0Form.sizeExp) :
    (AC0Sequent.mk [] [pwTranslate ((m + 1) * m) ρ φ]).size ≤ phpBound m :=
  (pwTranslate_seq_size_le m φ ρ hρ hφ).1

private theorem php_d_le (m d : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat) (hq : φ.qdepth ≤ 7) :
    (AC0Sequent.mk [] [pwTranslate ((m + 1) * m) ρ φ]).depth ≤ max d 7 :=
  (pwTranslate_seq_depth_le ((m + 1) * m) d φ ρ hq).1

private def pushHypBound {m d maxSz : Nat} (b : AC0FregeBuilder (phpCNF m) (max d 7) maxSz)
    (cl : Clause ((m + 1) * m)) (hmem : cl ∈ phpCNF m)
    (hd : (AC0Sequent.mk [] [clauseToAC02 cl]).depth ≤ max d 7)
    (hsz : (AC0Sequent.mk [] [clauseToAC02 cl]).size ≤ phpBound m) (hB : phpBound m ≤ maxSz) :
    { p : AC0FregeBuilder (phpCNF m) (max d 7) maxSz × Nat //
      (∃ ext, p.1.steps = b.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ phpBound m)) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [clauseToAC02 cl]⟩ ∧
      p.1.steps.length ≤ b.steps.length + 1 } :=
  let r := b.push (.hyp cl) (decide_eq_true hmem) hd (Nat.le_trans hsz hB)
  ⟨r.1, ⟨[_], r.2.1, fun _ hs => List.mem_singleton.mp hs ▸ hsz⟩, r.2.2.2,
    by rw [r.2.1, List.length_append, List.length_singleton]⟩

private def emitPHPTotality (m d maxSz : Nat) (b0 : AC0FregeBuilder (phpCNF m) (max d 7) maxSz)
    (hB_le : phpBound m ≤ maxSz) :
    { p : AC0FregeBuilder (phpCNF m) (max d 7) maxSz × Nat //
      (∃ ext, p.1.steps = b0.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ phpBound m)) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [pwTranslate ((m + 1) * m) (phpRhoM m) phpTotalitySigmaB0]⟩ ∧
      p.1.steps.length ≤ b0.steps.length + (m + 1) + 1 } := by
  let totForm : SigmaB0Form := .bEx 2 (.var 0) (.mem (.add (.mul (.var 1) (.var 0)) (.var 2)) 0)
  let totList := (List.range (m + 1)).map fun i => pwTranslate ((m + 1) * m) (updateEnv (phpRhoM m) 1 i) totForm
  have htot_eq : pwTranslate ((m + 1) * m) (phpRhoM m) phpTotalitySigmaB0 = .andList totList := by
    dsimp only [phpTotalitySigmaB0, pwTranslate, NumTerm.evalLen, phpRhoM, totList, totForm]; simp only [updateEnv_same]
  let rTot := emitRangeAndR 1 (phpBound m) b0 totList hB_le (fun i hi b' => by
    have hilt : i < m + 1 := by simp only [totList, List.length_map, List.length_range] at hi; exact hi
    have hget : totList[i]'hi = clauseToAC02 (phpTotalityClause m ⟨i, hilt⟩) := by
      dsimp only [totList, totForm]; simp only [List.getElem_map, List.getElem_range]
      exact pwTranslate_totality_clause_eq m ⟨i, hilt⟩
    have hcl_sz : (AC0Sequent.mk [] [clauseToAC02 (phpTotalityClause m ⟨i, hilt⟩)]).size ≤ phpBound m := by
      rw [← hget]; simpa only [totList, List.getElem_map, List.getElem_range] using
        php_sz_le m totForm (updateEnv (phpRhoM m) 1 i) (php_rho1_le (by omega)) (by decide)
    have hcl_d : (AC0Sequent.mk [] [clauseToAC02 (phpTotalityClause m ⟨i, hilt⟩)]).depth ≤ max d 7 := by
      dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; rw [clauseToAC02_depth]; omega
    have r := pushHypBound b' _ (phpTotalityClause_mem_phpCNF m ⟨i, hilt⟩) hcl_d hcl_sz hB_le
    exact ⟨r.1, r.2.1, by rw [hget]; exact r.2.2.1, r.2.2.2⟩)
    (htot_eq ▸ php_d_le m d phpTotalitySigmaB0 (phpRhoM m) (by decide))
    (htot_eq ▸ php_sz_le m phpTotalitySigmaB0 (phpRhoM m) (php_rhom_le m) (by decide))
  exact ⟨rTot.1, rTot.2.1, htot_eq.symm ▸ rTot.2.2.1,
    by simpa only [totList, List.length_map, List.length_range, Nat.mul_one] using rTot.2.2.2⟩

private def emitPHPInjPair (m d maxSz i₁ i₂ : Nat) (hm : 2 ≤ m) (hi₁lt : i₁ < m + 1) (hi₂lt : i₂ < m + 1)
    (b₂ : AC0FregeBuilder (phpCNF m) (max d 7) maxSz) (hB_le : phpBound m ≤ maxSz) :
    let ρ2 := updateEnv (updateEnv (phpRhoM m) 1 i₁) 2 i₂
    { p : AC0FregeBuilder (phpCNF m) (max d 7) maxSz × Nat //
      (∃ ext, p.1.steps = b₂.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ phpBound m)) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [pwTranslate ((m + 1) * m) ρ2 phpInjPairForm]⟩ ∧
      p.1.steps.length ≤ b₂.steps.length + (m + 2) } := by
  let d' := max d 7; let ρ2 := updateEnv (updateEnv (phpRhoM m) 1 i₁) 2 i₂
  let innerBody := pwTranslate ((m + 1) * m) ρ2 phpInjInnerForm
  let orPair : List (AC02Formula ((m + 1) * m)) := [.neg (.const (decide (i₁ < i₂))), innerBody]
  have hor_pw : pwTranslate ((m + 1) * m) ρ2 phpInjPairForm = .orList orPair := by
    dsimp only [phpInjPairForm, pwTranslate, NumTerm.evalLen, orPair, innerBody, ρ2, phpRhoM]
    simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2)]
  have hor_sz : (AC0Sequent.mk [] [.orList orPair]).size ≤ phpBound m :=
    hor_pw ▸ php_sz_le m phpInjPairForm ρ2 (php_rho2_le (by omega) (by omega)) (by decide)
  have hor_d : (AC0Sequent.mk [] [.orList orPair]).depth ≤ d' :=
    hor_pw ▸ php_d_le m d phpInjPairForm ρ2 (by decide)
  have hor_nox : orPair.all AC02Formula.hasNoXor = true := by
    dsimp only [orPair, innerBody]
    simp only [List.all_cons, List.all_nil, AC02Formula.hasNoXor, pwTranslate_hasNoXor, Bool.and_true]
  by_cases hlt12 : i₁ < i₂
  · let injIn := (List.range m).map fun j =>
      pwTranslate ((m + 1) * m) (updateEnv ρ2 3 j)
        (.or (.neg (.mem (.add (.mul (.var 1) (.var 0)) (.var 3)) 0))
             (.neg (.mem (.add (.mul (.var 2) (.var 0)) (.var 3)) 0)))
    have hin_eq : innerBody = .andList injIn := by
      dsimp only [innerBody, phpInjInnerForm, pwTranslate, NumTerm.evalLen, ρ2, phpRhoM, injIn]
      simp only [updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2), updateEnv_ne _ _ Nat.zero_ne_one, updateEnv_same]
    let rIn := emitRangeAndR 1 (phpBound m) b₂ injIn hB_le (fun j hj b₃ => by
      have hjlt : j < m := by simp only [injIn, List.length_map, List.length_range] at hj; exact hj
      let cl := phpInjectivityClause m ⟨i₁, hi₁lt⟩ ⟨i₂, hi₂lt⟩ ⟨j, hjlt⟩
      have hget : injIn[j]'hj = clauseToAC02 cl := by
        dsimp only [injIn, cl]; simp only [List.getElem_map, List.getElem_range]
        exact pwTranslate_inj_clause_eq m ⟨i₁, hi₁lt⟩ ⟨i₂, hi₂lt⟩ ⟨j, hjlt⟩
      have hcsz : (AC0Sequent.mk [] [clauseToAC02 cl]).size ≤ phpBound m := by
        simp only [AC0Sequent.size, cl, clauseToAC02, phpInjectivityClause, litToAC02,
          AC02Formula.size.sumSize, AC02Formula.size, List.map, Bool.false_eq_true, ↓reduceIte, phpBound]; omega
      have hcd : (AC0Sequent.mk [] [clauseToAC02 cl]).depth ≤ d' := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; rw [clauseToAC02_depth]; dsimp only [d']; omega
      have r := pushHypBound b₃ cl (phpInjectivityClause_mem_phpCNF hlt12 ⟨j, hjlt⟩) hcd hcsz hB_le
      exact ⟨r.1, r.2.1, by rw [hget]; exact r.2.2.1, r.2.2.2⟩)
      (hin_eq ▸ php_d_le m d phpInjInnerForm ρ2 (by decide))
      (hin_eq ▸ php_sz_le m phpInjInnerForm ρ2 (php_rho2_le (by omega) (by omega)) (by decide))
    have hvOr : (AC0FregeStep.orR rIn.1.2 1 orPair [] []).isValid (phpCNF m)
        (ac0FregeRun [] rIn.1.1.steps) = true := by
      dsimp only [AC0FregeStep.isValid]; rw [hor_nox]
      have hgetIn : ac0FregeGet (ac0FregeRun [] rIn.1.1.steps) rIn.1.2 = some ⟨[], [innerBody]⟩ :=
        rIn.2.2.1.trans (congrArg (fun f => some (AC0Sequent.mk [] [f])) hin_eq.symm)
      dsimp only [ac0FregeGet] at hgetIn
      simp only [orPair, List.length_cons, List.length_nil, (by decide : (1 : Nat) < 2),
        List.getD_cons_succ, List.getD_cons_zero, hgetIn, decide_true, Bool.and_true]
    let rOr := rIn.1.1.push (.orR rIn.1.2 1 orPair [] []) hvOr hor_d (Nat.le_trans hor_sz hB_le)
    refine ⟨rOr.1, ?_, hor_pw.symm ▸ rOr.2.2.2, ?_⟩
    · obtain ⟨ext1, he1, hs1⟩ := rIn.2.1
      refine ⟨ext1 ++ [.orR rIn.1.2 1 orPair [] []], (by rw [rOr.2.1, he1, List.append_assoc]), fun s hs => ?_⟩
      rcases List.mem_append.mp hs with h1 | h2
      · exact hs1 s h1
      · exact List.mem_singleton.mp h2 ▸ hor_sz
    · have h1 := rIn.2.2.2; simp only [injIn, List.length_map, List.length_range, Nat.mul_one] at h1
      rw [rOr.2.1, List.length_append, List.length_singleton]; omega
  · have hcf_sz : (AC0Sequent.mk [AC02Formula.const (n := (m + 1) * m) false] []).size ≤ phpBound m := by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, phpBound]; omega
    have hncf_sz : (AC0Sequent.mk [] [.neg (AC02Formula.const (n := (m + 1) * m) false)]).size ≤ phpBound m := by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, phpBound]; omega
    let rA := b₂.push .constFalseL rfl (Nat.zero_le d') (Nat.le_trans hcf_sz hB_le)
    let rB := rA.1.1.push (.negR rA.1.2 (.const false) [] []) (decide_eq_true rA.2.2.2)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
      (Nat.le_trans hncf_sz hB_le)
    have hdec : decide (i₁ < i₂) = false := decide_eq_false hlt12
    have hvOr : (AC0FregeStep.orR rB.1.2 0 orPair [] []).isValid (phpCNF m)
        (ac0FregeRun [] rB.1.1.steps) = true := by
      dsimp only [AC0FregeStep.isValid]; rw [hor_nox]; have hgetB := rB.2.2.2
      dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hgetB
      simp only [orPair, hdec, List.length_cons, List.length_nil, (by decide : (0 : Nat) < 2),
        List.getD_cons_zero, hgetB, decide_true, Bool.and_true]
    let rOr := rB.1.1.push (.orR rB.1.2 0 orPair [] []) hvOr hor_d (Nat.le_trans hor_sz hB_le)
    have hstepsOr : rOr.1.1.steps =
        b₂.steps ++ [.constFalseL, .negR rA.1.2 (.const false) [] [], .orR rB.1.2 0 orPair [] []] :=
      append_chain_3 rA.2.1 rB.2.1 rOr.2.1
    refine ⟨rOr.1, ?_, hor_pw.symm ▸ rOr.2.2.2, ?_⟩
    · refine ⟨[.constFalseL, .negR rA.1.2 (.const false) [] [], .orR rB.1.2 0 orPair [] []], hstepsOr, fun s hs => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    · rw [hstepsOr, List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_nil]; omega

private def emitPHPInj (m d maxSz : Nat) (hm : 2 ≤ m) (bTot : AC0FregeBuilder (phpCNF m) (max d 7) maxSz)
    (hB_le : phpBound m ≤ maxSz) :
    { p : AC0FregeBuilder (phpCNF m) (max d 7) maxSz × Nat //
      (∃ ext, p.1.steps = bTot.steps ++ ext ∧ (∀ s ∈ ext, s.sequent.size ≤ phpBound m)) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [pwTranslate ((m + 1) * m) (phpRhoM m) phpInjectivitySigmaB0]⟩ ∧
      p.1.steps.length ≤ bTot.steps.length + (m + 1) * ((m + 1) * (m + 2) + 1) + 1 } := by
  let injMidForm : SigmaB0Form := .bAll 2 (.add (.var 0) .one) phpInjPairForm
  let injOuter := (List.range (m + 1)).map fun i₁ =>
    pwTranslate ((m + 1) * m) (updateEnv (phpRhoM m) 1 i₁) injMidForm
  have hinj_eq : pwTranslate ((m + 1) * m) (phpRhoM m) phpInjectivitySigmaB0 = .andList injOuter := by
    dsimp only [phpInjectivitySigmaB0, pwTranslate, NumTerm.evalLen, phpRhoM, injOuter, injMidForm,
      phpInjPairForm, phpInjInnerForm]; simp only [updateEnv_same]
  let rInj := emitRangeAndR ((m + 1) * (m + 2) + 1) (phpBound m) bTot injOuter hB_le (fun i₁ hi₁ b₁ => by
    have hi₁lt : i₁ < m + 1 := by simp only [injOuter, List.length_map, List.length_range] at hi₁; exact hi₁
    let ρ1 := updateEnv (phpRhoM m) 1 i₁
    let injMid := (List.range (m + 1)).map fun i₂ => pwTranslate ((m + 1) * m) (updateEnv ρ1 2 i₂) phpInjPairForm
    have hmid_pw : pwTranslate ((m + 1) * m) ρ1 injMidForm = .andList injMid := by
      dsimp only [injMidForm, pwTranslate, NumTerm.evalLen, ρ1, phpRhoM, injMid]
      simp only [updateEnv_ne _ _ Nat.zero_ne_one, updateEnv_same]
    have hmid_eq : injOuter[i₁]'hi₁ = .andList injMid := by
      dsimp only [injOuter]; simp only [List.getElem_map, List.getElem_range]; exact hmid_pw
    let rMid := emitRangeAndR (m + 2) (phpBound m) b₁ injMid hB_le (fun i₂ hi₂ b₂ => by
      have hi₂lt : i₂ < m + 1 := by simp only [injMid, List.length_map, List.length_range] at hi₂; exact hi₂
      let rPair := emitPHPInjPair m d maxSz i₁ i₂ hm hi₁lt hi₂lt b₂ hB_le
      refine ⟨rPair.1, rPair.2.1, ?_, rPair.2.2.2⟩
      dsimp only [injMid]; simp only [List.getElem_map, List.getElem_range]; exact rPair.2.2.1)
      (hmid_pw ▸ php_d_le m d injMidForm ρ1 (by decide))
      (hmid_pw ▸ php_sz_le m injMidForm ρ1 (php_rho1_le (by omega)) (by decide))
    exact ⟨rMid.1, rMid.2.1, by rw [hmid_eq]; exact rMid.2.2.1,
      by have h1 := rMid.2.2.2; simp only [injMid, List.length_map, List.length_range] at h1; exact h1⟩)
    (hinj_eq ▸ php_d_le m d phpInjectivitySigmaB0 (phpRhoM m) (by decide))
    (hinj_eq ▸ php_sz_le m phpInjectivitySigmaB0 (phpRhoM m) (php_rhom_le m) (by decide))
  exact ⟨rInj.1, rInj.2.1, hinj_eq.symm ▸ rInj.2.2.1,
    by simpa only [injOuter, List.length_map, List.length_range] using rInj.2.2.2⟩

private theorem php_refutation_size_le {m d : Nat} (hm : 2 ≤ m)
    {D : AC0FregeDerivation ([] : CNF ((m + 1) * m)) d
      ⟨[], [pwTranslate ((m + 1) * m) (fun _ => 0) phpSigmaB0Form]⟩}
    {R : AC0FregeRefutation (phpCNF m) (max d 7)}
    {extTot extInj : List (AC0FregeStep ((m + 1) * m))} {s1 s2 s3 s4 : AC0FregeStep ((m + 1) * m)}
    (hsteps_eq : R.steps = D.steps ++ (extTot ++ extInj ++ [s1, s2, s3, s4]))
    (hsTot : ∀ s ∈ extTot, s.sequent.size ≤ phpBound m) (hsInj : ∀ s ∈ extInj, s.sequent.size ≤ phpBound m)
    (hs1 : s1.sequent.size ≤ phpBound m) (hs2 : s2.sequent.size ≤ phpBound m)
    (hs3 : s3.sequent.size ≤ phpBound m) (hs4 : s4.sequent.size ≤ phpBound m)
    (hlenTot : extTot.length ≤ m + 2) (hlenInj : extInj.length ≤ (m + 1) * ((m + 1) * (m + 2) + 1) + 1) :
    R.symbolSize ≤ D.symbolSize + (m + 2) ^ 4 * phpBound m := by
  let extAll := extTot ++ extInj ++ [s1, s2, s3, s4]
  have hext_sz : ∀ s ∈ extAll, s.sequent.size ≤ phpBound m := fun s hs => by
    simp only [extAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ((h1 | h2) | rfl | rfl | rfl | rfl)
    · exact hsTot s h1
    · exact hsInj s h2
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
  have hext_len : extAll.length ≤ (m + 2) ^ 4 := by
    have htot_ext : extAll.length = extTot.length + extInj.length + 4 := by
      dsimp only [extAll]; simp only [List.length_append, List.length_cons, List.length_nil]
    have h4 : (m + 2) ^ 4 = (m + 2) * (m + 2) * (m + 2) * (m + 2) := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
    have hstep1 : (m + 1) * (m + 2) + 1 ≤ (m + 2) * (m + 2) := by
      have : (m + 1) * (m + 2) + (m + 2) = (m + 2) * (m + 2) := by rw [← Nat.succ_mul]
      omega
    have hstep2 := Nat.mul_le_mul_left (m + 1) hstep1
    have hstep3 : (m + 1) * ((m + 2) * (m + 2)) + (m + 2) * (m + 2) = (m + 2) * ((m + 2) * (m + 2)) := by
      rw [← Nat.succ_mul]
    have hstep4 : (m + 2) + 1 + 6 ≤ (m + 2) * (m + 2) := by
      have : 4 * (m + 2) ≤ (m + 2) * (m + 2) := Nat.mul_le_mul_right (m + 2) (by omega)
      omega
    have hstep5 : (m + 2) * ((m + 2) * (m + 2)) ≤ (m + 2) * (m + 2) * (m + 2) * (m + 2) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((m + 2) * ((m + 2) * (m + 2))) (by omega : 1 ≤ m + 2)
    rw [h4]; omega
  dsimp only [AC0FregeDerivation.symbolSize]
  rw [hsteps_eq, ac0FregeRun_append, ac0FregeRun_eq_append_map, List.foldl_append, foldl_sum_seqSize_add_lb]
  have hmap_sz : (extAll.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 ≤
      extAll.length * phpBound m := by
    have h := foldl_sum_seqSize_le_mul (extAll.map AC0FregeStep.sequent) (phpBound m) fun S hS => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS; exact hext_sz s hs
    rwa [List.length_map] at h
  have htot_le := Nat.le_trans hmap_sz (Nat.mul_le_mul_right (phpBound m) hext_len)
  dsimp only [extAll] at htot_le
  omega

/-- **Concrete Polynomial-Size Depth-`max d 7` Bridge from `V⁰` `PHP` Translation to `phpCNF m`:**
Given any `m ≥ 2` (`N := (m + 1) * m`) and any empty-CNF depth-`d` `AC⁰`-Frege derivation
`D : AC0FregeDerivation [] d ⟨[], [pwTranslate N 0 phpSigmaB0Form]⟩`, compiles `D` into an
`AC0FregeRefutation (phpCNF m) (max d 7)` of symbol size at most
`D.symbolSize + (m + 2) ^ 4 * ((N + 2) ^ phpSigmaB0Form.sizeExp + 10)`. -/
def v0_php_derivation_to_phpCNF_refutation (m d : Nat) (hm : 2 ≤ m)
    (D : AC0FregeDerivation ([] : CNF ((m + 1) * m)) d
      ⟨[], [pwTranslate ((m + 1) * m) (fun _ => 0) phpSigmaB0Form]⟩) :
    { R : AC0FregeRefutation (phpCNF m) (max d 7) //
      R.symbolSize ≤ D.symbolSize + (m + 2) ^ 4 * phpBound m } := by
  let d' := max d 7; let maxSz := max D.symbolSize (phpBound m)
  have hB_le : phpBound m ≤ maxSz := Nat.le_max_right _ _
  have hmN : m < (m + 1) * m := by rw [Nat.succ_mul]; have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm; omega
  let b0 : AC0FregeBuilder (phpCNF m) d' maxSz :=
    { steps := D.steps
      valid := ac0FregeStepsValid_nil_to_cnf (phpCNF m) D.steps [] D.valid
      depth_le := ac0FregeRun_depth_le (Nat.le_max_left d 7) D.steps D.depth_le
      size_le := ac0FregeRun_size_le D.steps (Nat.le_trans (Nat.le_refl D.symbolSize) (Nat.le_max_left _ _)) }
  have hD_pos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hD_last : ac0FregeGet (ac0FregeRun [] b0.steps) (D.steps.length - 1) =
      some ⟨[], [pwTranslate ((m + 1) * m) (fun _ => 0) phpSigmaB0Form]⟩ := by
    dsimp only [b0, ac0FregeGet]
    have hlt : D.steps.length - 1 < (ac0FregeRun [] D.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    have hl := D.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hl
    rw [List.getElem?_eq_getElem hlt, hl]
  let rTot := emitPHPTotality m d maxSz b0 hB_le
  let rInj := emitPHPInj m d maxSz hm rTot.1.1 hB_le
  let A_tot := pwTranslate ((m + 1) * m) (phpRhoM m) phpTotalitySigmaB0
  let A_inj := pwTranslate ((m + 1) * m) (phpRhoM m) phpInjectivitySigmaB0
  let A_and := AC02Formula.andList [A_tot, A_inj]
  have hAnd_eq : pwTranslate ((m + 1) * m) (phpRhoM m) (.and phpTotalitySigmaB0 phpInjectivitySigmaB0) = A_and := rfl
  have hAnd_sz : (AC0Sequent.mk [] [A_and]).size ≤ phpBound m :=
    hAnd_eq ▸ php_sz_le m (.and phpTotalitySigmaB0 phpInjectivitySigmaB0) (phpRhoM m) (php_rhom_le m) (by decide)
  have hAnd_d : (AC0Sequent.mk [] [A_and]).depth ≤ d' :=
    hAnd_eq ▸ php_d_le m d (.and phpTotalitySigmaB0 phpInjectivitySigmaB0) (phpRhoM m) (by decide)
  have hTot_at_inj : ac0FregeGet (ac0FregeRun [] rInj.1.1.steps) rTot.1.2 = some ⟨[], [A_tot]⟩ := by
    obtain ⟨extInj, heInj, _⟩ := rInj.2.1; rw [heInj]; exact ac0FregeRun_mono_get _ extInj _ _ rTot.2.2.1
  have hvAnd : (AC0FregeStep.andR [rTot.1.2, rInj.1.2] [A_tot, A_inj] [] []).isValid (phpCNF m)
      (ac0FregeRun [] rInj.1.1.steps) = true := by
    have hInj_at_inj := rInj.2.2.1
    dsimp only [AC0FregeStep.isValid, ac0FregeGet, A_tot, A_inj] at hTot_at_inj hInj_at_inj ⊢
    simp only [List.length_cons, List.length_nil, List.all_nil, List.zip_cons_cons,
      List.zip_nil_right, List.all_cons, hTot_at_inj, hInj_at_inj, decide_true, Bool.and_true]
  let rAnd := rInj.1.1.push (.andR [rTot.1.2, rInj.1.2] [A_tot, A_inj] [] [])
    hvAnd hAnd_d (Nat.le_trans hAnd_sz hB_le)
  have hNegA_sz : (AC0Sequent.mk [.neg A_and] []).size ≤ phpBound m :=
    (pwTranslate_seq_size_le m (.neg (.and phpTotalitySigmaB0 phpInjectivitySigmaB0)) (phpRhoM m)
      (php_rhom_le m) (by decide)).2
  have hNegA_d : (AC0Sequent.mk [.neg A_and] []).depth ≤ d' :=
    (pwTranslate_seq_depth_le ((m + 1) * m) d (.neg (.and phpTotalitySigmaB0 phpInjectivitySigmaB0))
      (phpRhoM m) (by decide)).2
  let rNegA := rAnd.1.1.push (.negL rAnd.1.2 A_and [] [])
    (decide_eq_true rAnd.2.2.2) hNegA_d (Nat.le_trans hNegA_sz hB_le)
  let allFs := (List.range ((m + 1) * m)).map fun k =>
    pwTranslate ((m + 1) * m) (updateEnv (fun _ => 0) 0 k) (.neg (.and phpTotalitySigmaB0 phpInjectivitySigmaB0))
  have hall_eq : pwTranslate ((m + 1) * m) (fun _ => 0) phpSigmaB0Form = .andList allFs := by
    dsimp only [phpSigmaB0Form, pwTranslate, NumTerm.evalLen, singleLen, allFs]; simp only [↓reduceIte]
  have hall_sz : (AC0Sequent.mk [.andList allFs] []).size ≤ phpBound m :=
    hall_eq ▸ (pwTranslate_seq_size_le m phpSigmaB0Form (fun _ => 0) (fun _ => Nat.zero_le _) (Nat.le_refl _)).2
  have hall_d : (AC0Sequent.mk [.andList allFs] []).depth ≤ d' :=
    hall_eq ▸ (pwTranslate_seq_depth_le ((m + 1) * m) d phpSigmaB0Form (fun _ => 0) (by decide)).2
  have hvAll : (AC0FregeStep.andL rNegA.1.2 m allFs [] []).isValid (phpCNF m)
      (ac0FregeRun [] rNegA.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    have hmlen : m < allFs.length := by simp only [allFs, List.length_map, List.length_range]; exact hmN
    have hnox : allFs.all AC02Formula.hasNoXor = true := by
      rw [List.all_eq_true]; intro f hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf; exact pwTranslate_hasNoXor ((m + 1) * m) _ _
    have hgetm : allFs.getD m (.const false) = .neg A_and := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlen, Option.getD_some]
      dsimp only [allFs]; simp only [List.getElem_map, List.getElem_range]; rfl
    have hneg := rNegA.2.2.2; dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hneg
    rw [hnox, hgetm, hneg]; simp only [decide_eq_true hmlen, decide_true, Bool.and_true]
  let rAll := rNegA.1.1.push (.andL rNegA.1.2 m allFs [] []) hvAll hall_d (Nat.le_trans hall_sz hB_le)
  have hD_at_all : ac0FregeGet (ac0FregeRun [] rAll.1.1.steps) (D.steps.length - 1) =
      some ⟨[], [.andList allFs]⟩ := by
    obtain ⟨extTot, heTot, _⟩ := rTot.2.1; obtain ⟨extInj, heInj, _⟩ := rInj.2.1
    rw [append_chain_5 heTot heInj rAnd.2.1 rNegA.2.1 rAll.2.1]
    exact (ac0FregeRun_mono_get _ _ _ _ hD_last).trans
      (congrArg (fun f => some (AC0Sequent.mk [] [f])) hall_eq)
  have hvCut : (AC0FregeStep.cut (D.steps.length - 1) rAll.1.2 (.andList allFs) [] []).isValid
      (phpCNF m) (ac0FregeRun [] rAll.1.1.steps) = true := by
    have hall_get := rAll.2.2.2
    dsimp only [AC0FregeStep.isValid, ac0FregeGet, AC0FregeStep.sequent] at hD_at_all hall_get ⊢
    rw [hD_at_all, hall_get]; simp only [decide_true, Bool.and_true]
  have hempty_sz : (AC0Sequent.mk ([] : List (AC02Formula ((m + 1) * m))) []).size ≤ phpBound m := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, phpBound]; omega
  let rCut := rAll.1.1.push (.cut (D.steps.length - 1) rAll.1.2 (.andList allFs) [] [])
    hvCut (Nat.zero_le d') (Nat.le_trans hempty_sz hB_le)
  have hne : rCut.1.1.steps ≠ [] := by
    rw [rCut.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : ac0FregeGet (ac0FregeRun [] rCut.1.1.steps) (rCut.1.1.steps.length - 1) = some ⟨[], []⟩ := by
    have hlen : rCut.1.1.steps.length - 1 = rCut.1.2 := by
      rw [rCut.2.1, rCut.2.2.1, List.length_append, List.length_singleton]; omega
    rw [hlen]; exact rCut.2.2.2
  let R : AC0FregeRefutation (phpCNF m) d' := rCut.1.1.toDerivation hne hlast
  refine ⟨R, ?_⟩
  obtain ⟨extTot, heTot, hsTot⟩ := rTot.2.1
  obtain ⟨extInj, heInj, hsInj⟩ := rInj.2.1
  have h1 := rTot.2.2.2; rw [heTot, List.length_append] at h1
  have h2 := rInj.2.2.2; rw [heInj, List.length_append] at h2
  exact php_refutation_size_le hm (append_chain_6 heTot heInj rAnd.2.1 rNegA.2.1 rAll.2.1 rCut.2.1) hsTot hsInj
    hAnd_sz hNegA_sz hall_sz hempty_sz (by omega) (by omega)

/-- **Theorem 3 (Ajtai 1988 Unconditional Independence `V⁰ ⊬ PHP`):**
The closed two-sorted `Σ^B_0` sentence `phpSigmaB0Form` expressing the relational Pigeonhole
Principle is true in the standard model on every binary input word, yet is unconditionally
unprovable in `V⁰` (`IsEmpty (V0Proof [] [phpSigmaB0Form])`). -/
theorem v0_cannot_prove_php : IsEmpty (V0Proof [] [phpSigmaB0Form]) := by
  apply ac0_frege_superpoly_lb_implies_v0_unprovable phpSigmaB0Form
  intro d k
  let d' := max d 7
  let k' := max k (phpSigmaB0Form.sizeExp + 6)
  obtain ⟨m, hm2, hlb⟩ := ac0_frege_php_superpoly_lower_bound d' (2 * k') 4
  let N := (m + 1) * m
  refine ⟨N, fun D => ?_⟩
  by_contra hle
  have hDsz : D.symbolSize ≤ (N + 2) ^ k := by omega
  let Rsub := v0_php_derivation_to_phpCNF_refutation m d hm2 D
  have hN2_le : N + 2 ≤ (m + 2) ^ 2 := by
    dsimp only [N]
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have hN_pow : (N + 2) ^ k' ≤ (m + 2) ^ (2 * k') :=
    (Nat.pow_mul (m + 2) 2 k').symm ▸ Nat.pow_le_pow_left hN2_le k'
  have hD_le : D.symbolSize ≤ (N + 2) ^ k' :=
    Nat.le_trans hDsz (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hbr_le : (m + 2) ^ 4 * ((N + 2) ^ phpSigmaB0Form.sizeExp + 10) ≤ 2 * (N + 2) ^ k' := by
    have hm_le_N : m + 2 ≤ N + 2 := by
      dsimp only [N]; have : 2 * m ≤ (m + 1) * m := Nat.mul_le_mul_right m (by omega); omega
    have h4 : (m + 2) ^ 4 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left hm_le_N 4
    have h10 : 10 ≤ (N + 2) ^ 2 := Nat.le_trans (by decide : 10 ≤ 4 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    have hpos_e : 1 ≤ (N + 2) ^ phpSigmaB0Form.sizeExp := Nat.pow_pos (by omega)
    have hsum : (N + 2) ^ phpSigmaB0Form.sizeExp + 10 ≤ 2 * (N + 2) ^ (phpSigmaB0Form.sizeExp + 2) := by
      have hle2 : (N + 2) ^ phpSigmaB0Form.sizeExp ≤ (N + 2) ^ (phpSigmaB0Form.sizeExp + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle10 : 10 ≤ (N + 2) ^ (phpSigmaB0Form.sizeExp + 2) :=
        Nat.le_trans h10 (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hexp : 4 + (phpSigmaB0Form.sizeExp + 2) ≤ k' := by dsimp only [k']; omega
    have hmul := Nat.mul_le_mul h4 hsum
    rw [Nat.mul_left_comm, ← Nat.pow_add] at hmul
    exact Nat.le_trans hmul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hexp))
  have hR_le : Rsub.1.symbolSize ≤ 4 * (m + 2) ^ (2 * k') := by
    have h1 := Rsub.2
    change Rsub.1.symbolSize ≤ D.symbolSize + (m + 2) ^ 4 * ((N + 2) ^ phpSigmaB0Form.sizeExp + 10) at h1
    omega
  exact Nat.not_lt_of_ge hR_le (hlb Rsub.1)

/-! ## Section 3: Unified Proof-Complexity & Bounded-Arithmetic Synthesis -/

/-- **Theorem 4 (Unified Ajtai / Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods Synthesis):**
Bundles the complete unconditional PHP-Switching Lemma, exponential and superpolynomial `AC⁰`-Frege
lower bounds for `PHP_n`, standard-model truth and unconditional `V⁰` unprovability of `PHP`
(`V⁰ ⊬ PHP`), alongside the complementary published separations (`V⁰` `Σ^B_1` parity-comprehension
unprovability, exponential Tree-Resolution lower bound for `PHP_n`, linear semantic clause-width
lower bound for weak `PHP`, and exponential `DAG`-Resolution lower bound for grid Tseitin). -/
theorem ajtai_kpw_php_independence_synthesis :
    (∀ (n ℓ s t : Nat), 1 ≤ s → s ≤ ℓ → ℓ ≤ n → ∀ (F : List (PMatch n)),
      (∀ C ∈ F, C.size ≤ t) →
      ((allMatchings n ℓ).filter fun ρ => decide (2 * s ≤ (canonPHPTree F ρ).height)).length *
          (n - ℓ + 1) ^ s ≤
        (allMatchings n ℓ).length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s) ∧
    (∀ d : Nat,
      let E := 5 ^ (d + 2)
      let N₀ := 4 ^ E
      ∀ n : Nat, N₀ ≤ n → ∀ π : AC0FregeRefutation (phpCNF n) d,
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
    (∀ d k C : Nat, ∃ n : Nat, 2 ≤ n ∧ ∀ π : AC0FregeRefutation (phpCNF n) d,
      C * (n + 2) ^ k < π.symbolSize) ∧
    (∀ w : Word, satSigmaB0 (fun _ => 0) (singleStr w) phpSigmaB0Form = true) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
    IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    (∀ (n : Nat) (t : TreeResTree ((n + 1) * n)),
      t.isValid (phpCNF n) = true → t.rootClause = [] →
      2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size) ∧
    (∀ (m n : Nat), 3 ≤ n → n + 1 ≤ m →
      ∀ (π : SemanticRefutation (clauseLineLang (m * n)) (weakPhpCNF m n)),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → n / 3 < π.maxMeasure) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size) :=
  ⟨php_switching_lemma,
   ac0_frege_php_exponential_lower_bound,
   ac0_frege_php_superpoly_lower_bound,
   phpSigmaB0Form_true_standard,
   v0_cannot_prove_php,
   v0_cannot_prove_parity_comprehension,
   php_tree_resolution_exp_lower_bound,
   weakPhp_semantic_clause_width_lower_bound,
   gridTseitin_dag_resolution_lower_bound⟩

end PNP.AC0FregePHPLowerBound
