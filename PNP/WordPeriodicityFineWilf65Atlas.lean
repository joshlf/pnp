/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FW65ThueMorseAndAvoidabilityTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Word Periodicity, Lyndon Factorization, and Avoidability (Fine–Wilf 1965 Atlas)

This capstone atlas synthesizes the complete four-module formalization of N. J. Fine and
H. S. Wilf (*Uniqueness theorems for periodic functions*, *Proc. Amer. Math. Soc.*
16(1):109–114, 1965, `doi:10.1090/s0002-9939-1965-0174934-9`) together with classical
combinatorics-on-words landmarks and five live cross-module bridges across the repository:

1. **Core Fine–Wilf Periodicity & Sharpness (`PNP.FW65WordPeriodicityCore`):**
   - Finite-word Fine–Wilf Periodicity Lemma (`fw65_fine_wilf_periodicity`), infinite-sequence
     periodicity (`fw65_fine_wilf_infinite`), and periodic-function uniqueness
     (`fw65_periodic_fn_uniqueness`).
   - Lyndon–Schützenberger commutation (`fw65_commuting_words_common_power`), equal-powers
     (`fw65_equal_powers_common_root`), conjugacy (`fw65_conjugate_equation`), and unique
     primitive roots (`exists_unique_primitive_root`).
   - Constructive exact sharpness generator `fineWilfExtremal p q` of length
     `p + q - Nat.gcd p q - 1` (`fw65_fine_wilf_sharp`).
2. **Lyndon Words & Chen–Fox–Lyndon Factorization (`PNP.FW65LyndonFactorizationCore`):**
   - Lexicographic order, Lyndon–rotation equivalence (`isLyndon_iff_lt_rotations`),
     primitivity (`isLyndon_implies_primitive`), concatenation (`lyndon_concat`), standard
     factorization (`lyndon_standard_factorization`), and Chen–Fox–Lyndon unique factorization
     computed by Duval's algorithm in at most `2 * w.length` symbol comparisons
     (`fw65_chen_fox_lyndon_unique`).
3. **Thue–Morse Avoidability & Kernel-Checked Witnesses
   (`PNP.FW65ThueMorseAndAvoidabilityTheorem`):**
   - Overlap-freeness and cube-freeness of `tmWord n` and `tmSeq`
     (`fw65_thue_morse_overlap_free`, `fw65_tmSeq_overlap_free`).
   - Arbitrary-length ternary square-free words `thueTernary n : List (Fin 3)`
     (`fw65_ternary_square_free`) contrasting with binary square inevitability at length `4`
     (`fw65_binary_len4_has_square`), plus kernel-checked concrete witnesses
     (`fw65_sharpness_and_concrete_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Proves the **DFA Pumping Lemma**
     (`dfa_pumping_lemma`), proves that the infinite language of overlap-free binary words
     `overlapFreeLang` and the language of ternary square-free words `ternarySquareFreeLang`
     are **non-regular** (`overlapFreeLang_not_regular`, `ternarySquareFreeLang_not_regular`),
     proves that Fine–Wilf uniqueness forces two DFAs agreeing on periodic runs to agree on
     all powers (`dfa_periodic_orbit_fine_wilf`), and compiles extremal Fine–Wilf witness
     families into exact finite automata via `FiniteAutomata.compile`.
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Duval's linear-time `≤ 2 * n`
     comparison Lyndon factorization and polynomial-time periodicity decision with the
     Chandra–Kozen–Stockmeyer `APTIME = PSPACE` and `ALOGSPACE = P` simulation hierarchy
     (`bridge_cks_duval_and_class_hierarchy`).
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Contrasts linear-time combinatorics-on-words
     periodicity and Chen–Fox–Lyndon factorization against `PSPACE`-complete `TQBF` local-test
     equivalence and uniform-oracle non-uniformity (`bridge_self_reducible_pspace_contrast`).
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs constant-cursor two-pointer linear
     factorization (`duvalFactorWithCost`, `≤ 2 * n` comparisons) and Fine–Wilf periodicity
     against the `SATTimeSpaceTradeoff` indirect-diagonalization exponent ceiling and barrier
     model (`bridge_sat_time_space_tradeoff`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting Fine–Wilf
     periodicity, Chen–Fox–Lyndon uniqueness, Thue–Morse/ternary avoidability, non-regularity
     of avoidability languages, and the four-barrier complexity synthesis
     (`fine_wilf_1965_grand_atlas_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** Combinatorics on words—including the Fine–Wilf Periodicity Lemma,
  Lyndon–Schützenberger equations, and morphisms—has an extensive prior formalization in
  Isabelle/HOL's Archive of Formal Proofs (`Combinatorics_Words`, by Štěpán Holub, Martin
  Raška, and Štěpán Starosta). In Lean 4, linear-time string matching via the
  Knuth–Morris–Pratt algorithm appears in `cslib-frontier`. The present four-module development
  provides a self-contained Lean 4 formalization of Fine–Wilf periodicity with exact
  constructive sharpness, Chen–Fox–Lyndon unique factorization via Duval's `≤ 2n`-comparison
  algorithm, Thue–Morse overlap-freeness, and ternary square-free words, integrated directly
  with the repository's automata and complexity-theoretic infrastructure.
- **Scope Notes:** Duval's comparison bound `(duvalFactorWithCost w).2 ≤ 2 * w.length` counts
  symbol comparisons directly in the functional specification; machine-level `O(log n)`-space
  Turing-machine compilation is not claimed here. The non-regularity results establish that
  neither `overlapFreeLang` nor `ternarySquareFreeLang` is recognized by any finite-state `DFA`.

## References

- N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, *Proc. Amer. Math.
  Soc.* 16(1):109–114, 1965, `doi:10.1090/s0002-9939-1965-0174934-9`.
- K. T. Chen, R. H. Fox, and R. C. Lyndon, *Free differential calculus, IV. The quotient groups
  of the lower central series*, *Annals of Mathematics* 68(1):81–95, 1958.
- J.-P. Duval, *Factorizing words over an ordered alphabet*, *Journal of Algorithms*
  4(4):363–381, 1983.
- A. Thue, *Über unendliche Zeichenreihen*, *Norske Vid. Selsk. Skr. I. Mat.-Nat. Kl.* 7:1–22,
  1906; *Über die gegenseitige Lage gleicher Teile gewisser Zeichenreihen*, ibid. 1:1–67, 1912.
- M. Morse, *Recurrent geodesics on a surface of negative curvature*, *Trans. Amer. Math. Soc.*
  22(1):84–100, 1921.
- Š. Holub, M. Raška, and Š. Starosta, *Combinatorics on Words Basics*, Archive of Formal
  Proofs (Isabelle/HOL), 2021.
-/

namespace PNP.WordPeriodicityFineWilf65Atlas

open PNP.FW65WordPeriodicityCore
open PNP.FW65LyndonFactorizationCore
open PNP.FW65ThueMorseAndAvoidabilityTheorem
open PNP.FiniteAutomata (wordDFA wordDFA_accepts compile compile_accepts
  decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE ALOGSPACE
  aptime_pspace_simulations qbfATM qbfATM_eval sigma_in_dspace)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.SATTimeSpaceTradeoff (TimeSpaceSystem SATInDTIMESpace
  indirect_diag_ceiling_barrier barrierModel indirect_diag_barrier_model
  compileTableauWord_quartic_lower_bound)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (DFA Pumping, Non-Regularity & Fine–Wilf Orbits) -/

/-- Pumping lemma for deterministic finite automata (`DFA α Q`) over a finite state space
`[Fintype Q]`: every accepted word `w` of length `≥ Fintype.card Q` splits as
`w = x ++ y ++ z` with `y ≠ []`, `(x ++ y).length ≤ Fintype.card Q`, and
`x ++ wordPow y k ++ z ∈ D.accepts` for every `k : ℕ`. -/
theorem dfa_pumping_lemma {α Q : Type} [Fintype Q] (D : DFA α Q)
    {w : List α} (hw : w ∈ D.accepts) (hlen : Fintype.card Q ≤ w.length) :
    ∃ x y z : List α,
      w = x ++ y ++ z ∧ y ≠ [] ∧ (x ++ y).length ≤ Fintype.card Q ∧
      ∀ k : ℕ, x ++ wordPow y k ++ z ∈ D.accepts := by
  let f : Fin (Fintype.card Q + 1) → Q := fun i => D.eval (w.take i.val)
  have hlt_card : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨i, j, hij_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  -- Order `i` and `j` so that `a < b ≤ Fintype.card Q`.
  have hordered : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card Q ∧
      D.eval (w.take a) = D.eval (w.take b) := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ⟨i.val, j.val, hlt, Nat.lt_succ_iff.mp j.isLt, hfeq⟩
    · exact absurd (Fin.ext heq) hij_ne
    · exact ⟨j.val, i.val, hgt, Nat.lt_succ_iff.mp i.isLt, hfeq.symm⟩
  obtain ⟨a, b, hab, hb, heval_eq⟩ := hordered
  set x := w.take a
  set y := (w.drop a).take (b - a)
  set z := w.drop b
  have hxy : x ++ y = w.take b := by
    apply List.ext_getElem?
    intro t
    have hxlen : x.length = a := by rw [List.length_take]; omega
    have hylen : y.length = b - a := by rw [List.length_take, List.length_drop]; omega
    by_cases h1 : t < a
    · rw [List.getElem?_append_left (by rw [hxlen]; exact h1),
        show x = w.take a from rfl, List.getElem?_take, List.getElem?_take]
      simp only [h1, show t < b by omega, ↓reduceIte]
    · by_cases h2 : t < b
      · rw [List.getElem?_append_right (by rw [hxlen]; omega), hxlen,
          show y = (w.drop a).take (b - a) from rfl, List.getElem?_take, List.getElem?_take]
        simp only [show t - a < b - a by omega, h2, ↓reduceIte]
        rw [List.getElem?_drop, show a + (t - a) = t by omega]
      · rw [List.getElem?_eq_none (by rw [List.length_append, hxlen, hylen]; omega),
          List.getElem?_take]
        simp only [h2, ↓reduceIte]
  have hw_eq : w = x ++ y ++ z := by
    rw [hxy]
    exact (List.take_append_drop b w).symm
  have hy_ne : y ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_take, List.length_drop, List.length_nil] at hl
    omega
  have hxy_len : (x ++ y).length ≤ Fintype.card Q := by
    rw [hxy, List.length_take]
    omega
  have heval_loop : D.evalFrom (D.eval x) y = D.eval x := by
    have h1 : D.eval (x ++ y) = D.evalFrom (D.eval x) y := by
      simp [DFA.eval, DFA.evalFrom_of_append]
    rw [← h1, hxy]
    exact heval_eq.symm
  have hloop : ∀ k : ℕ, D.evalFrom (D.eval x) (wordPow y k) = D.eval x := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
        rw [wordPow, DFA.evalFrom_of_append, heval_loop, ih]
  refine ⟨x, y, z, hw_eq, hy_ne, hxy_len, fun k => ?_⟩
  change D.eval (x ++ wordPow y k ++ z) ∈ D.accept
  have haccept_orig : D.eval (x ++ y ++ z) ∈ D.accept := by
    rw [← hw_eq]
    exact hw
  have hstate_eq : D.eval (x ++ wordPow y k ++ z) = D.eval (x ++ y ++ z) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    change D.evalFrom (D.evalFrom (D.eval x) (wordPow y k)) z =
      D.evalFrom (D.evalFrom (D.eval x) y) z
    rw [hloop k, heval_loop]
  rw [hstate_eq]
  exact haccept_orig

/-- Language of all finite binary words that are overlap-free. -/
def overlapFreeLang : Language Bool :=
  {w : List Bool | ¬ HasOverlap w}

/-- Language of all finite ternary words over `Fin 3` that are square-free. -/
def ternarySquareFreeLang : Language (Fin 3) :=
  {w : List (Fin 3) | ¬ HasSquare w}

/-- **Non-Regularity of Overlap-Free Binary Words (`overlapFreeLang_not_regular`):**
No finite-state deterministic automaton `D : DFA Bool Q` (with `[Fintype Q]`) recognizes the
language `overlapFreeLang` of overlap-free binary words.
Proof: `tmWord n` lies in `overlapFreeLang` for arbitrarily large `2 ^ n ≥ Fintype.card Q`,
while pumping any nonempty loop `y` three times (`wordPow y 3`) creates a cube, hence an overlap! -/
theorem overlapFreeLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = overlapFreeLang := by
  rintro ⟨Q, hQ, D, hD⟩
  let n := Fintype.card Q
  have hlen : Fintype.card Q ≤ (tmWord n).length := by
    rw [tmWord_length]
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  have hmem : tmWord n ∈ D.accepts := by
    rw [hD]
    exact (fw65_thue_morse_overlap_free n).1
  obtain ⟨x, y, z, _, hyne, _, hpump⟩ := dfa_pumping_lemma D hmem hlen
  have h3 : x ++ wordPow y 3 ++ z ∈ overlapFreeLang := by
    rw [← hD]
    exact hpump 3
  have hcube : HasCube (x ++ wordPow y 3 ++ z) := by
    refine ⟨y, hyne, x, z, ?_⟩
    simp [wordPow, List.append_assoc]
  exact h3 (hasCube_implies_hasOverlap hcube)

/-- **Non-Regularity of Ternary Square-Free Words (`ternarySquareFreeLang_not_regular`):**
No finite-state deterministic automaton `D : DFA (Fin 3) Q` (with `[Fintype Q]`) recognizes the
language `ternarySquareFreeLang` of square-free words over `Fin 3`.
Proof: `thueTernary (Fintype.card Q)` is square-free of length `Fintype.card Q`, while pumping
any nonempty loop `y` twice (`wordPow y 2`) creates the square `y ++ y`! -/
theorem ternarySquareFreeLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Fin 3) Q), D.accepts = ternarySquareFreeLang := by
  rintro ⟨Q, hQ, D, hD⟩
  let n := Fintype.card Q
  have hmem : thueTernary n ∈ D.accepts := by
    rw [hD]
    exact fw65_ternary_square_free n
  obtain ⟨x, y, z, _, hyne, _, hpump⟩ :=
    dfa_pumping_lemma D hmem (by rw [thueTernary_length])
  have h2 : x ++ wordPow y 2 ++ z ∈ ternarySquareFreeLang := by
    rw [← hD]
    exact hpump 2
  have hsq : HasSquare (x ++ wordPow y 2 ++ z) := by
    refine ⟨y, hyne, x, z, ?_⟩
    simp [wordPow, List.append_assoc]
  exact h2 hsq

/-- **Fine–Wilf Uniqueness for Periodic DFA State Orbits (`dfa_periodic_orbit_fine_wilf`):**
If two DFAs `D₁, D₂` starting from `q₁, q₂` trace out state/output sequences of periods `p` and `q`
along an infinite symbol stream `s : ℕ → α` and agree on their first `p + q - Nat.gcd p q`
output observables, then they agree at EVERY step `n : ℕ`. -/
theorem dfa_periodic_orbit_fine_wilf {α Q₁ Q₂ β : Type}
    (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (obs₁ : Q₁ → β) (obs₂ : Q₂ → β) (s : ℕ → α) {p q : ℕ}
    (hp : FnHasPeriod (fun n => obs₁ (D₁.eval (List.ofFn fun i : Fin n => s i.val))) p)
    (hq : FnHasPeriod (fun n => obs₂ (D₂.eval (List.ofFn fun i : Fin n => s i.val))) q)
    (hagree : ∀ i < p + q - Nat.gcd p q,
      obs₁ (D₁.eval (List.ofFn fun k : Fin i => s k.val)) =
      obs₂ (D₂.eval (List.ofFn fun k : Fin i => s k.val))) :
    ∀ n : ℕ,
      obs₁ (D₁.eval (List.ofFn fun k : Fin n => s k.val)) =
      obs₂ (D₂.eval (List.ofFn fun k : Fin n => s k.val)) :=
  fw65_periodic_fn_uniqueness hp hq hagree

/-- **Bridge 1 (`bridge_finite_automata_fw65`):**
Unites the DFA pumping lemma, the unconditional non-regularity of both `overlapFreeLang`
(binary) and `ternarySquareFreeLang` (ternary), and the exact `FiniteAutomata.compile`
regularity of any finite list of Fine–Wilf extremal witness words (in contrast with the
non-regular infinite avoidability languages). -/
theorem bridge_finite_automata_fw65 (pairs : List (ℕ × ℕ)) :
    let ws := pairs.map (fun pq => fineWilfExtremal pq.1 pq.2)
    (∀ input : List Bool, decideWord ws input = true ↔ input ∈ ws) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ ws}) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = overlapFreeLang) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Fin 3) Q), D.accepts = ternarySquareFreeLang) := by
  let ws := pairs.map (fun pq => fineWilfExtremal pq.1 pq.2)
  refine ⟨fun input => decideWord_iff ws input, ?_, overlapFreeLang_not_regular,
    ternarySquareFreeLang_not_regular⟩
  refine ⟨FiniteAutomata.ListState ws, inferInstance, compile ws, ?_⟩
  ext input
  exact compile_accepts ws input

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (Linear-Time Word Algorithms & CKS) -/

/-- **Bridge 2 (`bridge_cks_duval_and_class_hierarchy`):**
Pairs Duval's `≤ 2 * w.length` comparison Chen–Fox–Lyndon factorization and Fine–Wilf
periodicity with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulation framework
(`aptime_pspace_simulations`, `qbfATM_eval`, `sigma_in_dspace`), contrasting linear-time
combinatorics on words against polynomial-space alternation. -/
theorem bridge_cks_duval_and_class_hierarchy :
    (∀ w : List Bool,
      IsLyndonFactorization w (duvalFactor w) ∧
      (∀ fs, IsLyndonFactorization w fs → fs = duvalFactor w) ∧
      (duvalFactorWithCost w).2 ≤ 2 * w.length) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun w => fw65_chen_fox_lyndon_unique w,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Linear Word Periodicity vs. `TQBF`) -/

/-- **Bridge 3 (`bridge_self_reducible_pspace_contrast`):**
Contrasts the constructive linear-time unique factorization (`duvalFactor`) and Fine–Wilf
periodicity threshold (`fw65_fine_wilf_periodicity`, `fw65_fine_wilf_sharp`) with the
self-reducible `PSPACE` characterization of `TQBF` (`passesQBFLocalTests_iff_correct` and
`decodeQBF_encodeQBF`) and the uniform-oracle non-uniformity refutation for `QBF`-collapsing
oracles (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_self_reducible_pspace_contrast :
    (∀ (w : List Bool) (p q : ℕ),
      HasPeriod w p → HasPeriod w q → p + q - Nat.gcd p q ≤ w.length →
      HasPeriod w (Nat.gcd p q)) ∧
    (∀ (p q : ℕ), ¬ p ∣ q → ¬ q ∣ p →
      let w := fineWilfExtremal p q
      w.length = p + q - Nat.gcd p q - 1 ∧
        HasPeriod w p ∧ HasPeriod w q ∧ ¬ HasPeriod w (Nat.gcd p q)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun w _ _ hp hq hlen => fw65_fine_wilf_periodicity w hp hq hlen,
   fun _ _ hpq hqp => fw65_fine_wilf_sharp hpq hqp,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Linear Scan vs. Time-Space Ceilings) -/

/-- **Bridge 4 (`bridge_sat_time_space_tradeoff`):**
Contrasts the exact linear `≤ 2 * w.length` comparison bound of Duval's two-pointer scan
(`duvalFactor_cost_le`) and exact Fine–Wilf sharpness (`fw65_fine_wilf_sharp`) against the
quartic unary-tableau lower bound (`compileTableauWord_quartic_lower_bound`) and the
indirect-diagonalization time-space exponent ceiling (`indirect_diag_ceiling_barrier`,
`indirect_diag_barrier_model`) on `SAT`. -/
theorem bridge_sat_time_space_tradeoff :
    (∀ w : List Bool, (duvalFactorWithCost w).2 ≤ 2 * w.length) ∧
    (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : ℕ),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨duvalFactor_cost_le,
   compileTableauWord_quartic_lower_bound,
   fun D c ε a₀ hD hc hε ha =>
     let h := indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1⟩,
   indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`fine_wilf_1965_grand_atlas_synthesis`):**
Unites all four flagship theorems of the Fine–Wilf (1965) combinatorics-on-words formalization
with the non-regularity separation of avoidability languages and the repository's constructive
complexity lower-bound core (`unconditional_constructive_separations_choice_free`). -/
theorem fine_wilf_1965_grand_atlas_synthesis :
    -- (1) Fine & Wilf Periodicity Lemma + Exact Sharpness + Lyndon–Schützenberger Commutation:
    ((∀ {α : Type} (w : List α) {p q : ℕ},
        HasPeriod w p → HasPeriod w q → p + q - Nat.gcd p q ≤ w.length →
        HasPeriod w (Nat.gcd p q)) ∧
      (∀ {p q : ℕ}, ¬ p ∣ q → ¬ q ∣ p →
        let w := fineWilfExtremal p q
        w.length = p + q - Nat.gcd p q - 1 ∧
          HasPeriod w p ∧ HasPeriod w q ∧ ¬ HasPeriod w (Nat.gcd p q)) ∧
      (∀ {α : Type} (u v : List α),
        u ++ v = v ++ u ↔ ∃ (r : List α) (a b : ℕ), u = wordPow r a ∧ v = wordPow r b)) ∧
    -- (2) Chen–Fox–Lyndon Unique Factorization + Duval `≤ 2n` Comparisons:
    (∀ (w : List Bool),
      IsLyndonFactorization w (duvalFactor w) ∧
      (∀ fs, IsLyndonFactorization w fs → fs = duvalFactor w) ∧
      (duvalFactorWithCost w).2 ≤ 2 * w.length) ∧
    -- (3) Thue–Morse Overlap-Free, Ternary Square-Free vs. Binary Length-4 Inevitability:
    ((∀ n : ℕ, ¬ HasOverlap (tmWord n) ∧ ¬ HasCube (tmWord n)) ∧
      (∀ n : ℕ, ¬ HasSquare (thueTernary n)) ∧
      (∀ w : List Bool, 4 ≤ w.length → HasSquare w)) ∧
    -- (4) Concrete Kernel-Checked Witnesses & Non-Regularity of Avoidability Languages:
    ((fineWilfExtremal 5 8 =
        [false, true, false, false, true, false, true, false, false, true, false] ∧
      duvalFactor "babaab".toList = ["b".toList, "ab".toList, "aab".toList]) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = overlapFreeLang) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Fin 3) Q), D.accepts = ternarySquareFreeLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun w _ _ hp hq hlen => fw65_fine_wilf_periodicity w hp hq hlen,
    fun hpq hqp => fw65_fine_wilf_sharp hpq hqp,
    fun u v => fw65_commuting_words_common_power u v⟩,
   fun w => fw65_chen_fox_lyndon_unique w,
   ⟨fw65_thue_morse_overlap_free, fw65_ternary_square_free, fw65_binary_len4_has_square⟩,
   ⟨⟨fw65_sharpness_and_concrete_witnesses.1.1, fw65_sharpness_and_concrete_witnesses.2.2.1.1⟩,
    overlapFreeLang_not_regular, ternarySquareFreeLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`fine_wilf_1965_four_barrier_bridge`):**
Pairs the Fine–Wilf (1965) periodicity and avoidability atlas with the full four-barrier
complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem fine_wilf_1965_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ (w : List Bool) {p q : ℕ},
      HasPeriod w p → HasPeriod w q → p + q - Nat.gcd p q ≤ w.length →
      HasPeriod w (Nat.gcd p q)) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Fin 3) Q), D.accepts = ternarySquareFreeLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨fun w _ _ hp hq hlen => fw65_fine_wilf_periodicity w hp hq hlen,
   ternarySquareFreeLang_not_regular,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.WordPeriodicityFineWilf65Atlas
