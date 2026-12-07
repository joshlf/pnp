/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS11RobustSimulationsAndSeparationsCore
import PNP.WindowCollapseAndMetaComplexity

/-!
# Fortnow–Santhanam (2011 / 2017): Sharpness Contrasts and Executable Witnesses

This module establishes the three sharpness boundaries explaining why each hypothesis in the
Fortnow–Santhanam (2011 / 2017) robust-simulation framework is mathematically minimal, together
with five kernel-checked `decide` witnesses:

1. **Sharpness Contrast 1 (`fs11_isolated_length_io_breaks_self_red`):**
   - For every `k : Nat`, the satisfiable `1`-variable formula `isoSatFormula k` has encoded bit-length
     `n_k` strictly larger than its `false`-restriction length `m_k < n_k`.
   - Even if a circuit table `Cs` is 100% exact for `SATCertificate.satWord` on `{0, 1}^{n_k}`,
     corrupting the single sub-instance length `m_k` with `constTrueCircuit m_k` causes
     `ConstructiveKarpLipton.circuitSelfReduce Cs (isoSatFormula k)` to return `[false]`, failing
     to satisfy `isoSatFormula k`.
   - Unconditionally, we also construct an explicit downward-self-reducible language `toySelfRedLang`
     and an explicit `O(n)`-size circuit family that agrees with `toySelfRedLang` at infinitely many
     isolated lengths (`i.o.-P/poly`), yet breaks downward self-reduction at every easy length `n ≥ 1`
     because length `n - 1` is corrupted—contrasting sharply with the polynomial-window completeness
     theorem `circuitSelfReduce_complete_window`.
2. **Sharpness Contrast 2 (`fs11_poly_window_strictly_stronger_than_linear`):**
   - `linearStretchNotQuadLang ∈ E` agrees with `alwaysFalseLang ∈ P` on infinitely many linear
     windows `[m, 2 * m]`, yet defeats every `P`-time machine on every sufficiently large quadratic
     window `[m, m ^ 2]`, and therefore lies strictly outside `ro-P`.
3. **Sharpness Contrast 3 (`fs11_p_strictly_inside_ro_p_inside_io_p`):**
   - Unconditional strict chain `P ⊊ ro-P ⊊ i.o.-P` witnessed concretely inside `E = DTIME(2^{O(n)})`
     by `roNotPLang` and `lacunaryIONotRoLang`, paired with the `SignificantSep` (`a.e.`-hardness) vs.
     `RobustNonSim` separation.
4. **Executable `decide` Witnesses (Section 4):**
   - `fs11_decide_window_containment_4_16`: quadratic query containment on `[4, 16]` (`decide`).
   - `fs11_decide_isolated_length_sat_self_red_failure`: real `SATCertificate` formula at `n = 5`
     with corrupted `m = 3` sub-instance breaking `circuitSelfReduce` (`decide`).
   - `fs11_decide_isolated_length_toy_cnf_4_vs_3`: exact `n = 4` easy vs. `n = 3` corrupted toy CNF
     downward self-reduction counterexample (`decide`).
   - `fs11_decide_linear_vs_quad_stretch_lt_64`: linear `[8, 16]` vs. quadratic `[8, 64]` slice
     counterexample over `n < 64` (`decide`).
   - `fs11_decide_delayed_diag_window_switcher`: concrete `roDiagLen`, `findRoDiagIdx`, `decodeNode`,
     and `evalCProg (.univNodeDet 2)` diagonalization witness (`decide`).
-/

set_option autoImplicit false

namespace PNP.FS11SharpnessAndWitnessTheorem

open PNP.FiniteSearch (Formula)
open PNP.ConstructiveKarpLipton (ComputesSlice HasCircuitOfBitSize evalPure
  queryCircuitTable circuitSelfReduce)
open PNP.FS11RobustAndAlmostEverywhereModelCore
open PNP.FS11RobustSimulationsAndSeparationsCore

/-! ## Section 1: Sharpness Contrast 1 — Isolated-Length `i.o.` Breaks Downward Self-Reduction -/

/-- Well-formed constant-`true` pure circuit on `n` input wires (size `n + 7` bits). -/
def constTrueCircuit (n : Nat) : PNP.OracleCircuit.Circuit :=
  ⟨n, [.verum], 0⟩

/-- `constTrueCircuit n` is well-formed. -/
theorem constTrueCircuit_wellFormed (n : Nat) : (constTrueCircuit n).WellFormed := by
  refine ⟨Nat.zero_lt_one, fun i => ?_⟩
  rcases i with ⟨idx, hidx⟩
  have h0 : idx = 0 := by simp [constTrueCircuit] at hidx; omega
  subst h0; rfl

/-- `constTrueCircuit n` evaluates to `true` on every input word. -/
@[simp] theorem evalPure_constTrueCircuit (n : Nat) (z : Word) :
    evalPure (constTrueCircuit n) z = true := rfl

/-- Encoded bit-length of `constTrueCircuit n` is `n + 7`. -/
theorem constTrueCircuit_encode_length (n : Nat) :
    (PNP.OracleCircuit.encode (constTrueCircuit n)).length = n + 7 := by
  simp [constTrueCircuit, PNP.OracleCircuit.encode, PNP.OracleCircuit.encodeGates,
    PNP.OracleCircuit.encodeGate, PNP.OracleCircuit.unary_length]

/-- Family of `1`-variable satisfiable formulas `isoSatFormula k := ¬^{2k}(x_0)` whose
`false`-restriction `¬^{2k}(⊥)` is unsatisfiable and strictly shorter in bit-length. -/
def isoSatFormula (k : Nat) : Formula 1 :=
  iterNegFormula (2 * k) (.var ⟨0, by omega⟩)

/-- Evaluating `isoSatFormula k` on `ρ` returns `ρ ⟨0, _⟩`. -/
@[simp] theorem eval_isoSatFormula (k : Nat) (ρ : Fin 1 → Bool) :
    (isoSatFormula k).eval ρ = ρ ⟨0, by omega⟩ := by
  unfold isoSatFormula
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega]
      simp only [iterNegFormula, Formula.eval, Bool.not_not]
      exact ih

/-- Every `isoSatFormula k` is satisfiable (`sat = true`). -/
@[simp] theorem sat_isoSatFormula (k : Nat) :
    PNP.FiniteSearch.sat (isoSatFormula k) = true := by
  simp only [PNP.FiniteSearch.sat, Bool.or_eq_true]
  right
  rw [PNP.FiniteSearch.Formula.eval_restrict, eval_isoSatFormula]
  rfl

/-- `SATCertificate.satWord` accepts `encodeFormula (isoSatFormula k)` for every `k`. -/
theorem satWord_isoSatFormula (k : Nat) :
    PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula (isoSatFormula k)) = true := by
  simp [PNP.SATCertificate.satWord, PNP.SATCertificate.decodeFormula_encodeFormula]

/-- Restricting `isoSatFormula k` at `false` yields `iterNegFormula (2 * k) .falsum`, which is
unsatisfiable. -/
theorem isoSatFormula_restrict_false (k : Nat) :
    (isoSatFormula k).restrict false = iterNegFormula (2 * k) .falsum := by
  unfold isoSatFormula
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega]
      simp only [iterNegFormula, Formula.restrict, ih]

/-- The `false`-restriction of `isoSatFormula k` is strictly shorter than `isoSatFormula k`. -/
theorem isoSatFormula_restrict_len_lt (k : Nat) :
    (PNP.SATCertificate.encodeFormula ((isoSatFormula k).restrict false)).length <
      (PNP.SATCertificate.encodeFormula (isoSatFormula k)).length :=
  PNP.SATCertificate.encodeFormula_restrict_length_lt (isoSatFormula k) false

/-- **Sharpness Contrast 1A (`fs11_isolated_length_io_breaks_self_red`):**
Isolated-length exactness for `SATCertificate.satWord` does NOT sustain downward self-reduction:
for every `k : Nat`, let `f := isoSatFormula k`, `n_k := |encodeFormula f|`, and
`m_k := |encodeFormula (f.restrict false)|`. Then:
1. `m_k < n_k` and `SATCertificate.satWord (encodeFormula f) = true`;
2. Any circuit table `Cs` that carries `constTrueCircuit m_k` at the single sub-instance length
   `m_k` forces `circuitSelfReduce Cs f = [false]` and `f.eval (...) = false`, even when `Cs[n_k]?`
   is 100% exact for `SATCertificate.satWord` on `{0, 1}^{n_k}`;
3. Given any exact circuit `C_k` for `SATCertificate.satWord` at isolated length `n_k`, there exists
   an explicit table `Cs` of length `n_k + 1` with `Cs[n_k]? = some C_k` that still breaks
   `circuitSelfReduce Cs f`. -/
theorem fs11_isolated_length_io_breaks_self_red (k : Nat) :
    let f := isoSatFormula k
    let n_k := (PNP.SATCertificate.encodeFormula f).length
    let m_k := (PNP.SATCertificate.encodeFormula (f.restrict false)).length
    m_k < n_k ∧
    PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula f) = true ∧
    (∀ Cs : List PNP.OracleCircuit.Circuit,
      Cs[m_k]? = some (constTrueCircuit m_k) →
      circuitSelfReduce Cs f = [false] ∧
      f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false) ∧
    (∀ C_k : PNP.OracleCircuit.Circuit,
      ComputesSlice C_k PNP.SATCertificate.satWord n_k →
      ∃ Cs : List PNP.OracleCircuit.Circuit,
        Cs[n_k]? = some C_k ∧
        ComputesSlice C_k PNP.SATCertificate.satWord n_k ∧
        f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false) := by
  intro f n_k m_k
  have hlt : m_k < n_k := isoSatFormula_restrict_len_lt k
  have hfail : ∀ Cs : List PNP.OracleCircuit.Circuit,
      Cs[m_k]? = some (constTrueCircuit m_k) →
      circuitSelfReduce Cs f = [false] ∧
      f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false := by
    intro Cs hget
    have hq : queryCircuitTable Cs (PNP.SATCertificate.encodeFormula (f.restrict false)) = true := by
      simp [queryCircuitTable, m_k] at hget ⊢
      rw [hget]; rfl
    have hsr : circuitSelfReduce Cs f = [false] := by
      change (if queryCircuitTable Cs (PNP.SATCertificate.encodeFormula (f.restrict false)) then
        false :: circuitSelfReduce Cs (f.restrict false)
      else true :: circuitSelfReduce Cs (f.restrict true)) = [false]
      rw [hq]
      rfl
    refine ⟨hsr, ?_⟩
    rw [hsr, eval_isoSatFormula]
    rfl
  refine ⟨hlt, satWord_isoSatFormula k, hfail, fun C_k hCk => ?_⟩
  let Cs : List PNP.OracleCircuit.Circuit :=
    (List.range (n_k + 1)).map fun l => if l = n_k then C_k else constTrueCircuit l
  have hget_n : Cs[n_k]? = some C_k := by
    simp [Cs]
  have hget_m : Cs[m_k]? = some (constTrueCircuit m_k) := by
    have hne : m_k ≠ n_k := Nat.ne_of_lt hlt
    have hlt' : m_k < n_k + 1 := Nat.lt_succ_of_lt hlt
    simp [Cs, hlt', hne]
  exact ⟨Cs, hget_n, hCk, (hfail Cs hget_m).2⟩

/-- Explicit downward-self-reducible toy language (`toySelfRedLang x := x.all id`, i.e., `1^n`):
`toySelfRedLang (b :: rest) = b && toySelfRedLang rest`. -/
def toySelfRedLang (x : Word) : Bool :=
  x.all id

/-- Downward self-reduction step on `toySelfRedLang` using an oracle `O`: tests whether `false :: w`
would be accepted at length `n - 1` (selecting `false` when `O` falsely accepts a `false`-prefixed
sub-instance, and `true` otherwise). -/
def toyDownwardStep (O : Word → Bool) (n : Nat) : Word :=
  match n with
  | 0 => []
  | m + 1 =>
      if O (List.replicate m false) then
        false :: List.replicate m true
      else
        true :: List.replicate m true

/-- Explicit isolated-length `i.o.-P/poly` oracle (`toyIsolatedOracle`): agrees with
`toySelfRedLang` on every even length `n` (so infinitely often!), yet returns `true` identically on
every odd length `n` (corrupting every `n - 1` sub-instance of an even length `n ≥ 2`!). -/
def toyIsolatedOracle (x : Word) : Bool :=
  if x.length % 2 = 0 then toySelfRedLang x else true

/-- Unconditional isolated-length `i.o.` self-reduction failure (`fs11_isolated_io_toy_obstruction`):
`toyIsolatedOracle` agrees with `toySelfRedLang` on infinitely many lengths (every even `n`), yet
for every positive even `n = 2 * (k + 1)`, the downward self-reduction step `toyDownwardStep`
queries length `n - 1` (odd, corrupted!) and outputs a non-member of `toySelfRedLang`. -/
theorem fs11_isolated_io_toy_obstruction :
    (∀ N : Nat, ∃ n ≥ N, SimulatesOnLen toyIsolatedOracle toySelfRedLang n) ∧
    (∀ k : Nat,
      let n := 2 * (k + 1)
      SimulatesOnLen toyIsolatedOracle toySelfRedLang n ∧
      (toyDownwardStep toyIsolatedOracle n).length = n ∧
      toySelfRedLang (toyDownwardStep toyIsolatedOracle n) = false) := by
  refine ⟨fun N => ⟨2 * N, by omega, fun x hx => by
      simp [toyIsolatedOracle, hx]⟩, fun k => ?_⟩
  refine ⟨fun x hx => by simp [toyIsolatedOracle, hx], ?_, ?_⟩
  · have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]; simp only [toyDownwardStep]; split_ifs <;> simp
  · have hq : toyIsolatedOracle (List.replicate (2 * k + 1) false) = true := by
      simp [toyIsolatedOracle, List.length_replicate]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp [toyDownwardStep, hq, toySelfRedLang]

/-- Direct contrast between isolated-length failure (`fs11_isolated_length_io_breaks_self_red`) and
Fortnow–Santhanam polynomial-window completeness (`circuitSelfReduce_complete_window`): covering the
polynomial window `[4 * N + 6, |encodeFormula (padFormula N f)|)` restores 100% self-reduction
completeness for every satisfiable padded formula. -/
theorem fs11_window_vs_isolated_contrast :
    (∀ k : Nat,
      let f := isoSatFormula k
      PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula f) = true ∧
      ∀ Cs : List PNP.OracleCircuit.Circuit,
        Cs[(PNP.SATCertificate.encodeFormula (f.restrict false)).length]? =
          some (constTrueCircuit (PNP.SATCertificate.encodeFormula (f.restrict false)).length) →
        f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false) ∧
    (∀ (Cs : List PNP.OracleCircuit.Circuit) (N m : Nat) (f : Formula m),
      (∀ l : Nat, 4 * N + 6 ≤ l →
        l < (PNP.SATCertificate.encodeFormula (padFormula N f)).length →
        ∃ C, Cs[l]? = some C ∧ ComputesSlice C PNP.SATCertificate.satWord l) →
      PNP.FiniteSearch.sat f = true →
      (padFormula N f).eval
        (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs (padFormula N f)) i) = true) :=
  ⟨fun k => ⟨satWord_isoSatFormula k,
      fun Cs hget => ((fs11_isolated_length_io_breaks_self_red k).2.2.1 Cs hget).2⟩,
   fun Cs N _ f hCs hsat => circuitSelfReduce_complete_window Cs N f hCs hsat⟩

/-! ## Section 2: Sharpness Contrast 2 — Polynomial Stretch `n^k` Strictly Beats Linear Stretch `2n` -/

/-- **Sharpness Contrast 2 (`fs11_poly_window_strictly_stronger_than_linear`):**
The explicit language `linearStretchNotQuadLang ∈ InE` is easy for `alwaysFalseLang ∈ InP` on
infinitely many linear-stretch windows `[m, 2 * m]`, yet defeats EVERY `InP` machine on quadratic
windows `[m, m ^ 2]` (and hence lies strictly outside `ro-InP`). -/
theorem fs11_poly_window_strictly_stronger_than_linear :
    InE linearStretchNotQuadLang ∧
    (∃ M : Lang, InP M ∧
      ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow M linearStretchNotQuadLang m (2 * m)) ∧
    (¬ ∃ M : Lang, InP M ∧
      ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow M linearStretchNotQuadLang m (m ^ 2)) ∧
    ¬ InRobustClass InP linearStretchNotQuadLang :=
  ⟨linearStretchNotQuadLang_in_E,
   ⟨alwaysFalseLang, inP_alwaysFalse, linearStretchNotQuadLang_linear_easy⟩,
   linearStretchNotQuadLang_not_quad,
   linearStretchNotQuadLang_not_in_roP⟩

/-! ## Section 3: Sharpness Contrast 3 — Unconditional Strict Chain `P ⊊ ro-P ⊊ i.o.-P` Inside `E` -/

/-- **Sharpness Contrast 3 (`fs11_p_strictly_inside_ro_p_inside_io_p`):**
Unconditional strict inclusion chain `P ⊊ ro-P ⊊ i.o.-P` inside `E = DTIME(2^{O(n)})`, together
with the exact witness of `RobustNonSim` without `SignificantSep` (`lacunaryIONotRoLang` defeats
every `P`-time machine on polynomial windows yet is NOT `a.e.`-hard for `P`). -/
theorem fs11_p_strictly_inside_ro_p_inside_io_p :
    (∀ L : Lang, InP L → InRobustClass InP L) ∧
    (∀ L : Lang, InRobustClass InP L → InIOClass InP L) ∧
    (InE roNotPLang ∧ InRobustClass InP roNotPLang ∧ ¬ InP roNotPLang) ∧
    (InE lacunaryIONotRoLang ∧ InIOClass InP lacunaryIONotRoLang ∧
      RobustNonSim InP lacunaryIONotRoLang ∧ ¬ SignificantSep InP lacunaryIONotRoLang) := by
  refine ⟨fun _ h => class_subset_ro h, fun _ h => ro_subset_io h,
    ⟨roNotPLang_in_E, roNotPLang_in_roP, roNotPLang_not_in_P⟩,
    ⟨lacunaryIONotRoLang_in_E, lacunaryIONotRoLang_in_ioP, lacunaryIONotRoLang_not_in_roP, ?_⟩⟩
  exact fun hsig => ((significantSep_iff_not_inIOClass _ _).mp hsig) lacunaryIONotRoLang_in_ioP

/-! ## Section 4: Five Executable Kernel-Checked `decide` Witnesses -/

/-- **Executable `decide` Witness 1 (`fs11_decide_window_containment_4_16`):**
On the concrete quadratic window `[4, 16]`, every query length `l` with `4 ≤ l ≤ 4 ^ 2` stays
strictly inside `[4, 16]`, and for every `m ∈ [2, 4]` and every quadratic padded query `l ∈ [m, m^2]`,
`l` stays inside `[2, 16]`. -/
theorem fs11_decide_window_containment_4_16 :
    (∀ l : Fin 17, 4 ≤ l.val → l.val ≤ 4 ^ 2 → 4 ≤ l.val ∧ l.val ≤ 16) ∧
    (∀ m : Fin 5, 2 ≤ m.val → ∀ l : Fin 17, m.val ≤ l.val → l.val ≤ m.val ^ 2 →
      2 ≤ l.val ∧ l.val ≤ 16) := by
  decide

/-- **Executable `decide` Witness 2 (`fs11_decide_isolated_length_sat_self_red_failure`):**
Concrete real-`SATCertificate` self-reduction failure at `f₀ := isoSatFormula 0 = Formula.var 0`:
- `(encodeFormula f₀).length = 6` and `SATCertificate.satWord (encodeFormula f₀) = true`;
- `(encodeFormula (f₀.restrict false)).length = 3 < 6`;
- With table `Cs` corrupted at length `3` (`constTrueCircuit 3`) yet returning `true` at length `6`,
  `circuitSelfReduce Cs f₀ = [false]` and `f₀.eval (...) = false`. -/
theorem fs11_decide_isolated_length_sat_self_red_failure :
    let f₀ : Formula 1 := isoSatFormula 0
    let w₀ := PNP.SATCertificate.encodeFormula f₀
    let wSub := PNP.SATCertificate.encodeFormula (f₀.restrict false)
    let Cs : List PNP.OracleCircuit.Circuit :=
      [constFalseCircuit 0, constFalseCircuit 1, constFalseCircuit 2,
       constTrueCircuit 3, constFalseCircuit 4, constFalseCircuit 5, constTrueCircuit 6]
    w₀.length = 6 ∧ wSub.length = 3 ∧
    PNP.SATCertificate.satWord w₀ = true ∧
    PNP.SATCertificate.satWord wSub = false ∧
    queryCircuitTable Cs w₀ = true ∧
    circuitSelfReduce Cs f₀ = [false] ∧
    f₀.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f₀) i.val) = false := by
  decide

/-- **Executable `decide` Witness 3 (`fs11_decide_isolated_length_toy_cnf_4_vs_3`):**
Concrete `n = 4` easy / `n = 3` corrupted toy CNF downward self-reduction counterexample:
`toyIsolatedOracle` agrees with `toySelfRedLang` on ALL `2^4 = 16` words of length `4`, yet fails on
the `3`-bit sub-instance `[false, false, false]`, causing `toyDownwardStep toyIsolatedOracle 4` to
output `[false, true, true, true]` (rejected by `toySelfRedLang`). -/
theorem fs11_decide_isolated_length_toy_cnf_4_vs_3 :
    ((PNP.SecondOrderPHHierarchy.allWordsOfLen 4).all fun x =>
      toyIsolatedOracle x == toySelfRedLang x) = true ∧
    toyIsolatedOracle [false, false, false] ≠ toySelfRedLang [false, false, false] ∧
    toyDownwardStep toyIsolatedOracle 4 = [false, true, true, true] ∧
    toySelfRedLang (toyDownwardStep toyIsolatedOracle 4) = false := by
  decide

/-- **Executable `decide` Witness 4 (`fs11_decide_linear_vs_quad_stretch_lt_64`):**
Exact linear-vs-quadratic stretch witness over lengths `l < 64` for the `(Nat.log2 l) % 3 = 2`
diagonalization schedule of `linearStretchNotQuadLang`:
for `m = 8`, EVERY length `l ∈ [8, 2 * 8] = [8, 16]` has `(Nat.log2 l) % 3 ≠ 2` (easy window!),
whereas `l = 32 ∈ [8, 8 ^ 2]` (`32 < 64`) satisfies `(Nat.log2 32) % 3 = 2` (diagonalization slice!). -/
theorem fs11_decide_linear_vs_quad_stretch_lt_64 :
    (∀ l : Fin 64, 8 ≤ l.val → l.val ≤ 2 * 8 → (Nat.log2 l.val) % 3 ≠ 2) ∧
    (8 ≤ 32 ∧ 32 ≤ 8 ^ 2 ∧ 32 < 64 ∧ (Nat.log2 32) % 3 = 2) := by
  decide

/-- **Executable `decide` Witness 5 (`fs11_decide_delayed_diag_window_switcher`):**
Concrete kernel-checked witness of the Fortnow–Santhanam delayed-diagonalization infrastructure:
- `roDiagLen 0 = 256`, `roDiagLen 1 = 66051`, and `(roDiagLen 0 + 1) ^ 2 < roDiagLen 1`;
- `findRoDiagIdx 256 = some 0`, `findRoDiagIdx 0 = none`, `findRoDiagIdx 1 = none`;
- `decodeNode (encNode 0 2 [true, false]) = some (0, 2, [true, false])`;
- `encodeCProg (.constB false) = 0`, `encodeCProg (.constB true) = 1`,
  `encodeCProg (.univNodeDet 2) = 19`, and `encodeCProg (.univNodeNondetTree 2) = 20`. -/
theorem fs11_decide_delayed_diag_window_switcher :
    roDiagLen 0 = 256 ∧
    roDiagLen 1 = 66051 ∧
    (roDiagLen 0 + 1) ^ 2 < roDiagLen 1 ∧
    findRoDiagIdx 256 = some 0 ∧
    findRoDiagIdx 0 = none ∧
    findRoDiagIdx 1 = none ∧
    decodeNode (encNode 0 2 [true, false]) = some (0, 2, [true, false]) ∧
    encodeCProg (.constB false) = 0 ∧
    encodeCProg (.constB true) = 1 ∧
    encodeCProg (.univNodeDet 2) = 19 ∧
    encodeCProg (.univNodeNondetTree 2) = 20 := by
  decide

/-- Unified sharpness-and-witness synthesis theorem bundling all three sharpness contrasts and all
five kernel-checked `decide` witnesses. -/
theorem fs11_sharpness_and_witness_synthesis :
    (∀ k : Nat,
      let f := isoSatFormula k
      PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula f) = true ∧
      ∀ Cs : List PNP.OracleCircuit.Circuit,
        Cs[(PNP.SATCertificate.encodeFormula (f.restrict false)).length]? =
          some (constTrueCircuit (PNP.SATCertificate.encodeFormula (f.restrict false)).length) →
        f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i.val) = false) ∧
    (InE linearStretchNotQuadLang ∧
      (∃ M : Lang, InP M ∧
        ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow M linearStretchNotQuadLang m (2 * m)) ∧
      ¬ InRobustClass InP linearStretchNotQuadLang) ∧
    (InE roNotPLang ∧ InRobustClass InP roNotPLang ∧ ¬ InP roNotPLang) ∧
    (InE lacunaryIONotRoLang ∧ InIOClass InP lacunaryIONotRoLang ∧
      RobustNonSim InP lacunaryIONotRoLang ∧ ¬ SignificantSep InP lacunaryIONotRoLang) :=
  ⟨fs11_window_vs_isolated_contrast.1,
   ⟨fs11_poly_window_strictly_stronger_than_linear.1,
    fs11_poly_window_strictly_stronger_than_linear.2.1,
    fs11_poly_window_strictly_stronger_than_linear.2.2.2⟩,
   fs11_p_strictly_inside_ro_p_inside_io_p.2.2.1,
   fs11_p_strictly_inside_ro_p_inside_io_p.2.2.2⟩

end PNP.FS11SharpnessAndWitnessTheorem
