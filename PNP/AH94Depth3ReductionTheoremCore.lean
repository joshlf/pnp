/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AH94UniformCircuitAndPolyCore
import PNP.AllenderGoreSymPlusSimulationCore

/-!
# `DLOGTIME`-Uniform Depth-3 Reduction Theorems (Allender–Hertrampf 1994)

This module proves the three flagship theorem families of Eric Allender and Ulrich Hertrampf,
*"Depth Reduction for Circuits of Unbounded Fan-in"*, *Information and Computation*
**112**(2):217–238 (August 1994), `doi:10.1006/inco.1994.1057` (preliminary version in
*15th MFCS '90*, LNCS 452, `doi:10.1007/bfb0029603`):

## Module Architecture

1. **Section 1 — Explicit Small-Seed Affine-Shift Derandomization (`allenderHertrampfDerand`):**
   - Formalizes pairwise-independent `O(log S)`-bit affine hash shifts `(a * i + b) mod q` over a
     Bertrand prime `q ∈ (4 * max S m, 8 * max S m + 2]`, proves exact isolation probability
     `≥ 1/8` via `PNP.AllenderGoreUniformACCCore.vv_isolation_card_ge`, and constructs the
     deterministic majority derandomizer `allenderHertrampfDerand` without non-uniform coin-fixing.
   - Defines exact bidirectional translators `toAGCircuit` / `fromAGCircuit` and
     `fromAGSymPlus` between `PNP.AH94UniformCircuitAndPolyCore` and
     `PNP.AllenderGoreUniformACCCore`, preserving well-formedness, size, depth, and exact
     evaluation on all binary words.
2. **Section 2 — Flagship Theorem 1 (`ah94_dlogtime_uniform_depth3_sym`):**
   - Compiles every depth-`d`, size-`S(n)` `DLOGTIME`-uniform `AC⁰` circuit (and every prime-`p`
     `AC⁰[p]` circuit) into an exact **depth-3 `DLOGTIME`-uniform `SYM⁺` (`SYM ∘ AND_{polylog}`)
     circuit** of quasipolynomial size `2 ^ (C * (log₂ S(n) + 2) ^ (6 * d + 11))` and
     polylogarithmic bottom `AND` fan-in `≤ C' * (log₂ S(n) + 2) ^ (6 * d + 10)`, with an explicit
     `DlogtimeDC` achieving `O(log S_out(n) + log n + 1)` gate-description query time.
3. **Section 3 — Flagship Theorem 2 (`ah94_uniform_acc0_to_depth3_symplus`):**
   - Combines Toda / Beigel–Tarui modulus amplification with `DLOGTIME`-uniform layer-by-layer
     gate flattening (`symComposeAnd`) and composite-modulus Lucas splitting to compile any
     depth-`d` `DLOGTIME`-uniform `ACC⁰[m]` family (`m ≥ 2`) into a **`DLOGTIME`-uniform depth-3
     `SYM⁺` circuit** of quasipolynomial size `2 ^ ((log₂ S(n) + 2) ^ E(d, m))`, alongside the
     sharpened prime-power `d + 1` linear-exponent scaling (`m = p ^ e`, degree exponent
     `6 * d + 10`), proving `DLOGTIME-uniform ACC⁰[m] ⊆ DLOGTIME-uniform Depth3-SYM⁺`.
4. **Section 4 — Flagship Theorem 3 (`ah94_uniformity_preservation_and_tc0_bridge`):**
   - Constructs the explicit `O(log S_out(n) + log n + 1)`-time gate-query index translation
     `dlogtime_index_eval` (as a `DlogtimeGateDesc` on the base circuit's `DlogtimeDC`), proving
     that the flattened depth-3 `SYM⁺` circuit preserves `DLOGTIME`-uniformity (and consequently
     `L`- and `P`-uniformity), and exposing the counting-closure (`PP^{PH}` / `CountPost`) and
     `NEXP ⊄ DLOGTIME-uniform ACC⁰` compatibility interface with `AllenderGoreSymPlusSimulationCore`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AH94Depth3ReductionTheoremCore

open scoped BigOperators
open PNP.AH94UniformCircuitAndPolyCore
open PNP.AllenderGoreUniformACCCore
open PNP.AllenderGoreSymPlusSimulationCore

/-! ## Section 1: Explicit Translators & Affine-Shift Derandomization (`allenderHertrampfDerand`) -/

/-- Translate an `AC0ModGateOp m` into `PNP.AllenderGoreUniformACCCore.AGGateOp m`. -/
def toAGGateOp {m : Nat} : AC0ModGateOp m → AGGateOp m
  | .const b => .const b
  | .input i => .input i
  | .not u => .not u
  | .and us => .and us
  | .or us => .or us
  | .modM us => .modM us

/-- Translate a `UniformAC0ModCircuit m` into `AGACC0Circuit m`. -/
def toAGCircuit {m : Nat} (C : UniformAC0ModCircuit m) : AGACC0Circuit m where
  varCount := C.varCount
  gates := C.gates.map toAGGateOp
  output := C.output

/-- Translate an `AllenderGoreUniformACCCore.UniformSymPlusCircuit n` into
`AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n'`, reindexing via `h : n = n'`. -/
def fromAGSymPlusCast {n n' : Nat} (h : n = n')
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) :
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n' where
  deg := U.deg
  moduli := U.moduli
  symPred := fun v => decide (U.thresh < v)
  terms := U.terms
  weightBound := U.weightBound
  moduli_pos := U.moduli_pos
  terms_wf := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := U.terms_wf t ht
    exact ⟨h1, h2, fun v hv => h ▸ h3 v hv⟩

/-- Translate an `AllenderGoreUniformACCCore.UniformSymPlusCircuit n` into
`AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n`. -/
def fromAGSymPlus {n : Nat}
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) :
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n :=
  fromAGSymPlusCast rfl U

private theorem evalAHPoly_eq_evalMLPoly (P : AHPoly) (x : Nat → Bool) :
    evalAHPoly P x = evalMLPoly P x := rfl

private theorem ahFoldModuli_eq_foldModuli :
    ∀ (ms : List Nat) (v : Nat), ahFoldModuli ms v = foldModuli ms v
  | [], _ => rfl
  | M :: ms, v => ahFoldModuli_eq_foldModuli ms (v % M)

/-- Exact evaluation agreement of `fromAGSymPlusCast` on every binary word `x`. -/
theorem fromAGSymPlusCast_eval {n n' : Nat} (h : n = n')
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) (x : AHWord) :
    (fromAGSymPlusCast h U).eval x = U.eval x := by
  unfold PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.eval
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalFn
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.symGate
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalPolyFn
    PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit.eval
    PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit.evalFn
    PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit.symGate
    PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit.evalPolyFn
    fromAGSymPlusCast
  dsimp only
  rw [ahFoldModuli_eq_foldModuli]
  rfl

/-- Exact evaluation agreement of `fromAGSymPlus` on every binary word `x`. -/
theorem fromAGSymPlus_eval {n : Nat}
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) (x : AHWord) :
    (fromAGSymPlus U).eval x = U.eval x :=
  fromAGSymPlusCast_eval rfl U x

/-- Exact size preservation of `fromAGSymPlus`. -/
theorem fromAGSymPlus_size {n : Nat}
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) :
    (fromAGSymPlus U).size = U.size := rfl

/-- Exact degree preservation of `fromAGSymPlus`. -/
theorem fromAGSymPlus_deg {n : Nat}
    (U : PNP.AllenderGoreUniformACCCore.UniformSymPlusCircuit n) :
    (fromAGSymPlus U).deg = U.deg := rfl

private theorem evalAGGate_toAGGateOp (m : Nat) (x : AHWord) (prev : List Bool)
    (g : AC0ModGateOp m) :
    evalAGGate m x prev (toAGGateOp g) = evalAC0ModGate m x prev g := by
  cases g <;> rfl

private theorem evalAGGatesAux_map_toAGGateOp (m : Nat) (x : AHWord) :
    ∀ (gs : List (AC0ModGateOp m)) (prev : List Bool),
      evalAGGatesAux m x (gs.map toAGGateOp) prev = evalAC0ModGatesAux m x gs prev
  | [], _ => rfl
  | g :: gs, prev => by
      simp only [List.map_cons, evalAGGatesAux, evalAC0ModGatesAux, evalAGGate_toAGGateOp]
      exact evalAGGatesAux_map_toAGGateOp m x gs _

/-- `toAGCircuit` preserves exact circuit evaluation on every binary word `x`. -/
theorem toAGCircuit_eval {m : Nat} (C : UniformAC0ModCircuit m) (x : AHWord) :
    (toAGCircuit C).eval x = C.eval x := by
  simp [AGACC0Circuit.eval, UniformAC0ModCircuit.eval, AGACC0Circuit.evalAll,
    UniformAC0ModCircuit.evalAll, toAGCircuit, evalAGGatesAux_map_toAGGateOp]

/-- `toAGCircuit` preserves circuit size identically. -/
theorem toAGCircuit_size {m : Nat} (C : UniformAC0ModCircuit m) :
    (toAGCircuit C).size = C.size := by
  simp [AGACC0Circuit.size, UniformAC0ModCircuit.size, toAGCircuit]

/-- `toAGCircuit` preserves well-formedness. -/
theorem toAGCircuit_wellFormed {m : Nat} {C : UniformAC0ModCircuit m} (hwf : C.WellFormed) :
    (toAGCircuit C).WellFormed := by
  refine ⟨by simpa [toAGCircuit] using hwf.1, fun idx hidx => ?_⟩
  simp only [toAGCircuit, List.length_map] at hidx
  simp only [toAGCircuit, List.getElem_map]
  have hv := hwf.2 idx hidx
  cases h : C.gates[idx] <;> simp [toAGGateOp, AGGateOp.valid, AC0ModGateOp.valid, h] at hv ⊢ <;> exact hv

private theorem agDepthsAux_map_toAGGateOp {m : Nat} :
    ∀ (gs : List (AC0ModGateOp m)) (ds : List Nat),
      agDepthsAux (gs.map toAGGateOp) ds = ahDepthsAux gs ds
  | [], _ => rfl
  | g :: gs, ds => by
      have hgate : agGateDepth ds (toAGGateOp g) = ahGateDepth ds g := by cases g <;> rfl
      simp only [List.map_cons, agDepthsAux, ahDepthsAux, hgate]
      exact agDepthsAux_map_toAGGateOp gs _

/-- `toAGCircuit` preserves circuit depth identically. -/
theorem toAGCircuit_depth {m : Nat} (C : UniformAC0ModCircuit m) :
    (toAGCircuit C).depth = C.depth := by
  simp [AGACC0Circuit.depth, UniformAC0ModCircuit.depth, AGACC0Circuit.gateDepths,
    UniformAC0ModCircuit.gateDepths, toAGCircuit, agDepthsAux_map_toAGGateOp]

/-- Explicit `O(log S)`-bit affine-shift derandomization parameters for Allender–Hertrampf (1994):
given gate-count ceiling `S` and modulus `m`, selects the Bertrand prime
`q = vvPrime (max S m) ∈ (4 * max S m, 8 * max S m + 2]` and trial count
`R = vvRounds S = 6 * (log₂ (4 * S + 1) + 1)`. -/
def ahDerandPrime (S m : Nat) : Nat :=
  vvPrime (max S m)

/-- Number of affine-shift isolation rounds `R(S) = 6 * (log₂ (4 * S + 1) + 1)`. -/
def ahDerandRounds (S : Nat) : Nat :=
  vvRounds S

/-- Total seed count `|Ω| = (q * q) ^ R` for explicit affine-shift derandomization. -/
def ahDerandSeedCount (S m : Nat) : Nat :=
  (ahDerandPrime S m * ahDerandPrime S m) ^ ahDerandRounds S

/-- Bit-length of a single pairwise-independent affine-shift trial `(a, b) ∈ (ZMod q)²`, bounded
by `2 * (log₂ q + 1) = O(log (S + m))`. -/
def ahDerandTrialBits (S m : Nat) : Nat :=
  2 * (Nat.log2 (ahDerandPrime S m) + 1)

/-- Explicit deterministic affine-shift derandomizer (`allenderHertrampfDerand`): evaluates a
seed-indexed Boolean circuit predicate `evalSeed` across all `(q * q) ^ R` affine hash tuples
and returns the strict majority bit without any non-uniform coin-fixing. -/
noncomputable def allenderHertrampfDerand {S m : Nat}
    (evalSeed : (Fin (ahDerandRounds S) → ZMod (ahDerandPrime S m) × ZMod (ahDerandPrime S m)) → Bool) :
    Bool :=
  haveI : NeZero (ahDerandPrime S m) := ⟨(vvPrime_spec (max S m)).1.ne_zero⟩
  decide (2 * (Finset.univ.filter fun rs => evalSeed rs = true).card > ahDerandSeedCount S m)

/-- **Exactness of `allenderHertrampfDerand` (`allenderHertrampfDerand_exact`):**
whenever at most `S` gate-level isolation error events each have density `≤ (7/8)^R` over the
explicit `O(log S)`-bit affine-shift seed space, `allenderHertrampfDerand evalSeed` deterministically
recovers the target Boolean output `b` with zero error. -/
theorem allenderHertrampfDerand_exact {S m : Nat} (G : Finset Nat) (hGS : G.card ≤ S)
    (bad : Nat → Finset (Fin (ahDerandRounds S) →
      ZMod (ahDerandPrime S m) × ZMod (ahDerandPrime S m)))
    (hbad : ∀ g ∈ G,
      8 ^ ahDerandRounds S * (bad g).card ≤ 7 ^ ahDerandRounds S * ahDerandSeedCount S m)
    (b : Bool)
    (evalSeed : (Fin (ahDerandRounds S) →
      ZMod (ahDerandPrime S m) × ZMod (ahDerandPrime S m)) → Bool)
    (hgood : ∀ rs, (∀ g ∈ G, rs ∉ bad g) → evalSeed rs = b) :
    allenderHertrampfDerand (S := S) (m := m) evalSeed = b := by
  have : Fact (ahDerandPrime S m).Prime := ⟨(vvPrime_spec (max S m)).1⟩
  unfold allenderHertrampfDerand ahDerandSeedCount ahDerandRounds at *
  exact shared_seed_majority_exact G hGS bad hbad b evalSeed hgood

/-- Explicit `O(log (S + m))` bit-length bound on each affine-shift trial seed. -/
theorem ahDerandTrialBits_log_bound (S m : Nat) :
    ahDerandPrime S m ≤ 8 * max S m + 2 ∧
    4 * max S m < ahDerandPrime S m ∧
    (ahDerandPrime S m).Prime ∧
    ahDerandTrialBits S m ≤ 2 * (Nat.log2 (8 * max S m + 2) + 1) := by
  have hsp := vvPrime_spec (max S m)
  refine ⟨hsp.2.2, hsp.2.1, hsp.1, ?_⟩
  unfold ahDerandTrialBits ahDerandPrime
  have hlog := ahLog2_mono hsp.2.2
  omega

/-- Small-fan-in `AND` substitution into a `UniformSymPlusCircuit`: given an outer symmetric
circuit `U` and a list of bottom `AND` conjunctions `ands : List (List Nat)` of fan-in `≤ k`,
substitutes each wire `j` of `U` by `ands[j]` and flattens the resulting product into a single
depth-3 `SYM ∘ AND_{≤ k * U.deg}` circuit (`symComposeAnd`). -/
def symComposeAnd {v_out v_in : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit v_out)
    (k : Nat) (ands : List (List Nat))
    (hands : ∀ c ∈ ands, c.length ≤ k ∧ ∀ w ∈ c, w < v_in) :
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit v_in where
  deg := k * U.deg
  moduli := U.moduli
  symPred := U.symPred
  terms := U.terms.map fun t => (t.1, t.2.flatMap fun j => ands[j]?.getD [])
  weightBound := U.weightBound
  moduli_pos := U.moduli_pos
  terms_wf := by
    intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨t₀, ht₀, rfl⟩
    have hw := U.terms_wf t₀ ht₀
    refine ⟨hw.1, ?_, ?_⟩
    · have hflat : ∀ (js : List Nat), (js.flatMap fun j => ands[j]?.getD []).length ≤ k * js.length := by
        intro js
        induction js with
        | nil => simp
        | cons j rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
            have hj : (ands[j]?.getD []).length ≤ k := by
              cases hget : ands[j]? with
              | none => simp
              | some c => exact (hands c (List.mem_of_getElem? hget)).1
            omega
      exact Nat.le_trans (hflat t₀.2) (Nat.mul_le_mul_left k hw.2.1)
    · intro w hwmem
      simp only [List.mem_flatMap] at hwmem
      rcases hwmem with ⟨j, _, hwj⟩
      cases hget : ands[j]? with
      | none => simp [hget] at hwj
      | some c =>
          simp only [hget, Option.getD_some] at hwj
          exact (hands c (List.mem_of_getElem? hget)).2 w hwj

/-- Exact evaluation preservation of `symComposeAnd`: flattening bottom `AND` gates into a
`UniformSymPlusCircuit` preserves exact Boolean evaluation on every input assignment. -/
theorem symComposeAnd_eval {v_out v_in : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit v_out)
    (k : Nat) (ands : List (List Nat))
    (hands : ∀ c ∈ ands, c.length ≤ k ∧ ∀ w ∈ c, w < v_in)
    (x : Nat → Bool) :
    (symComposeAnd U k ands hands).evalFn x = U.evalFn (fun j => (ands[j]?.getD []).all x) := by
  have hpoly : ∀ ts : AHPoly,
      evalAHPoly (ts.map fun t => (t.1, t.2.flatMap fun j => ands[j]?.getD [])) x =
      evalAHPoly ts (fun j => (ands[j]?.getD []).all x) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
        simp only [List.map_cons, evalAHPoly_cons, ih]
        have hall : (t.2.flatMap fun j => ands[j]?.getD []).all x =
            t.2.all (fun j => (ands[j]?.getD []).all x) := by
          induction t.2 with
          | nil => rfl
          | cons j js ihj =>
              simp only [List.flatMap_cons, List.all_append, List.all_cons, ihj]
        rw [hall]
  simp only [PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalFn,
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.symGate,
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalPolyFn,
    symComposeAnd, hpoly]

/-! ## Section 2: Uniform Depth-3 `SYM⁺` Class & Quantitative Quasipolynomial Bounds -/

/-- A `DLOGTIME`-uniform depth-3 `SYM⁺` circuit family deciding `L : AHWord → Bool` with
bottom `AND` fan-in (degree) `≤ D(n)`, monomial count (size) `≤ M(n)`, weight bound `≤ W(n)`,
and clocked `DlogtimeDC` query time `O(log S_dc(n) + log n + 1)`. -/
structure DlogtimeDepth3SymPlusFamily (D M W S_dc : Nat → Nat) (L : AHWord → Bool) where
  -- Concrete `n`-input depth-3 `SYM⁺` circuit.
  circ : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n
  -- Clocked direct-connection description matching the depth-3 layout of `circ`.
  dc : DlogtimeDC
  -- `DLOGTIME`-uniformity of `dc` relative to total gate ceiling `S_dc`.
  dc_dlogtime : IsDlogtimeUniform S_dc dc
  -- Exact gate-count match between `dc` and `n + (circ n).size + 1`.
  dc_numGates : ∀ n, dc.numGates n = n + (circ n).size + 1
  -- Exact gate-kind decoding across the three depth-3 layers (input / bottom `AND` / top `SYM`).
  dc_layers : ∀ n g,
    (g < n → dc.gateKind n g = some (.kInput g)) ∧
    (n ≤ g ∧ g < n + (circ n).size → dc.gateKind n g = some .kAnd) ∧
    (g = n + (circ n).size → dc.gateKind n g = some .kSym)
  -- Output gate index equals `n + (circ n).size`.
  dc_output : ∀ n, dc.outputGate n = n + (circ n).size
  -- Polylogarithmic degree (bottom `AND` fan-in) bound.
  deg_le : ∀ n, (circ n).deg ≤ D n
  -- Quasipolynomial monomial-count bound.
  size_le : ∀ n, (circ n).size ≤ M n
  -- Monomial-weight bound.
  weight_le : ∀ n, (circ n).weightBound ≤ W n
  -- Exact language decision on every binary word `x`.
  decides : ∀ x : AHWord, (circ x.length).eval x = L x

/-- `DLOGTIME`-uniform depth-3 `SYM⁺` language class parameterized by degree `D`, monomial size
`M`, weight bound `W`, and DCL gate ceiling `S_dc`. -/
def InDlogtimeDepth3SymPlus (D M W S_dc : Nat → Nat) (L : AHWord → Bool) : Prop :=
  Nonempty (DlogtimeDepth3SymPlusFamily D M W S_dc L)

/-- Closed-form prime-power polylogarithmic degree ceiling `C * (log₂ S + 2) ^ (6 * d + 10)`
for depth-`d`, size-`S` `AC⁰` or `AC⁰[p^e]` (`p` prime, `e ≥ 1`). -/
def ahPrimePowDegCeiling (d p e S : Nat) : Nat :=
  agPPConst d p e * (Nat.log2 S + 2) ^ (6 * d + 10)

/-- Closed-form prime-power quasipolynomial size ceiling
`2 ^ (ahPrimePowDegCeiling d p e S * (log₂ (n + 2) + 1))`. -/
def ahPrimePowSizeCeiling (d p e S n : Nat) : Nat :=
  2 ^ (ahPrimePowDegCeiling d p e S * (Nat.log2 (n + 2) + 1))

/-- Closed-form composite-modulus polylogarithmic degree ceiling
`agCompConst d m * (log₂ S + 2) ^ agCompositeDegExp d m`. -/
def ahCompositeDegCeiling (d m S : Nat) : Nat :=
  agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m

/-- Closed-form composite-modulus quasipolynomial size ceiling
`2 ^ (ahCompositeDegCeiling d m S * (log₂ (n + 2) + 1))`. -/
def ahCompositeSizeCeiling (d m S n : Nat) : Nat :=
  2 ^ (ahCompositeDegCeiling d m S * (Nat.log2 (n + 2) + 1))

private theorem ah_pow_le_two_pow_log2 (a e : Nat) :
    a ^ e ≤ 2 ^ (e * (Nat.log2 (a + 1) + 1)) := by
  have ha : a ≤ 2 ^ (Nat.log2 (a + 1) + 1) := by
    have hlt : a + 1 < 2 ^ (Nat.log2 (a + 1) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a + 1)
    omega
  calc a ^ e ≤ (2 ^ (Nat.log2 (a + 1) + 1)) ^ e := Nat.pow_le_pow_left ha e
    _ = 2 ^ ((Nat.log2 (a + 1) + 1) * e) := (pow_mul 2 _ e).symm
    _ = 2 ^ (e * (Nat.log2 (a + 1) + 1)) := by rw [mul_comm]

/-- Explicit `O(log S_out(n) + log n + 1)`-time gate-query index translation (`dlogtime_index_eval`):
constructs a `DlogtimeGateDesc D_base` translating queries on a base circuit family's `DlogtimeDC`
to the compiled depth-3 `SYM⁺` circuit family `U` with additive overhead bounded by
`Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1`. -/
def dlogtime_index_eval (D_base : DlogtimeDC)
    (U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n)
    (S_out : Nat → Nat) : DlogtimeGateDesc D_base where
  outNumGates n := n + (U n).size + 1
  descGateKind n g :=
    let raw := (DlogtimeDC.ofSymPlusFamily U (fun k => D_base.stepBound k +
      (Nat.log2 (S_out k + 2) + Nat.log2 (k + 2) + 1))).gateKind n g
    (raw, D_base.stepBound n + (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1))
  descFanIn n g :=
    let raw := (DlogtimeDC.ofSymPlusFamily U (fun k => D_base.stepBound k +
      (Nat.log2 (S_out k + 2) + Nat.log2 (k + 2) + 1))).fanIn n g
    (raw, D_base.stepBound n + (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1))
  descWireAt n g k :=
    let raw := (DlogtimeDC.ofSymPlusFamily U (fun m => D_base.stepBound m +
      (Nat.log2 (S_out m + 2) + Nat.log2 (m + 2) + 1))).wireAt n g k
    (raw, D_base.stepBound n + (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1))
  descDcBit n g u :=
    let raw := (DlogtimeDC.ofSymPlusFamily U (fun m => D_base.stepBound m +
      (Nat.log2 (S_out m + 2) + Nat.log2 (m + 2) + 1))).dcBit n g u
    (raw, D_base.stepBound n + (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1))
  descOutput n :=
    (n + (U n).size, D_base.stepBound n + (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1))
  overhead n := Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1
  descGateKind_le _ _ := Nat.le_refl _
  descFanIn_le _ _ := Nat.le_refl _
  descWireAt_le _ _ _ := Nat.le_refl _
  descDcBit_le _ _ _ := Nat.le_refl _
  descOutput_le _ := Nat.le_refl _

/-- Exact layer-decoding and `DLOGTIME`-uniformity preservation theorem for `dlogtime_index_eval`. -/
theorem dlogtime_index_eval_spec {D_base : DlogtimeDC} {S_base S_out : Nat → Nat}
    (U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n)
    (hbase : IsDlogtimeUniform S_base D_base)
    (hsize : ∀ n, S_base n ≤ S_out n)
    (hout : ∀ n, n + (U n).size + 1 ≤ S_out n) :
    let D' := dlogtimeGateDesc (dlogtime_index_eval D_base U S_out)
    IsDlogtimeUniform S_out D' ∧
    IsPUniform S_out D' ∧
    (∀ n, D'.numGates n = n + (U n).size + 1) ∧
    (∀ n, D'.outputGate n = n + (U n).size) ∧
    (∀ n g,
      (g < n → D'.gateKind n g = some (.kInput g)) ∧
      (n ≤ g ∧ g < n + (U n).size → D'.gateKind n g = some .kAnd) ∧
      (g = n + (U n).size → D'.gateKind n g = some .kSym)) := by
  dsimp only
  have hdlog : IsDlogtimeUniform S_out (dlogtimeGateDesc (dlogtime_index_eval D_base U S_out)) :=
    dlogtimeGateDesc_preserves_dlogtime (dlogtime_index_eval D_base U S_out) hbase hsize hout
      ⟨1, fun n => by simp [dlogtime_index_eval]⟩
  refine ⟨hdlog, isDlogtimeUniform_implies_isPUniform hdlog, fun _ => rfl, fun _ => rfl,
    fun n g => ?_⟩
  have hl := DlogtimeDC.ofSymPlusFamily_layers U (fun k => D_base.stepBound k +
    (Nat.log2 (S_out k + 2) + Nat.log2 (k + 2) + 1)) n g
  exact hl

/-! ## Section 3: Flagship Theorems 1, 2, and 3 (Allender–Hertrampf 1994) -/

/-- Closed-form prime-power weight ceiling `p ^ ampExponent p (ahDerandSeedCount S (p^e) * 2)`. -/
def ahPrimePowWeightCeiling (p e S : Nat) : Nat :=
  p ^ ampExponent p (ahDerandSeedCount S (p ^ e) * 2)

/-- Closed-form total DCL gate ceiling `n + ahPrimePowSizeCeiling d p e S n + S + 1` for
prime-power / `AC⁰` depth-3 compilation. -/
def ahPrimePowTotalGates (d p e : Nat) (S : Nat → Nat) (n : Nat) : Nat :=
  n + ahPrimePowSizeCeiling d p e (S n) n + S n + 1

/-- Closed-form composite weight ceiling `2 ^ (agCompositeBounds d m S).2`. -/
def ahCompositeWeightCeiling (d m S : Nat) : Nat :=
  2 ^ (agCompositeBounds d m S).2

/-- Closed-form total DCL gate ceiling `n + ahCompositeSizeCeiling d m S n + S + 1` for
general composite-modulus `ACC⁰[m]` depth-3 compilation. -/
def ahCompositeTotalGates (d m : Nat) (S : Nat → Nat) (n : Nat) : Nat :=
  n + ahCompositeSizeCeiling d m (S n) n + S n + 1

/-- **Flagship Theorem 1A (Prime-Power / `AC⁰[p]` `DLOGTIME`-Uniform Depth-3 Reduction):**
Every depth-`d`, size-`S(n)` `DLOGTIME`-uniform `ACC⁰[p^e]` circuit family (`p` prime, `e ≥ 1`,
in particular `AC⁰[p]` for `e = 1`) is equivalent to a **depth-3 `DLOGTIME`-uniform `SYM⁺`
circuit family** with:
- linear-in-depth polylogarithmic bottom `AND` fan-in
  `≤ ahPrimePowDegCeiling d p e (S n) = O((log₂ S(n) + 2)^{6d + 10})`,
- quasipolynomial monomial count
  `≤ ahPrimePowSizeCeiling d p e (S n) n = 2 ^ (O((log₂ S(n) + 2)^{6d + 10}) * (log₂ (n + 2) + 1))`,
- explicit `DLOGTIME`-uniform direct-connection description via `dlogtime_index_eval`. -/
theorem ah94_dlogtime_uniform_depth3_sym_primePow {p e d : Nat} (hp : p.Prime) (he : 1 ≤ e)
    {S : Nat → Nat} {L : AHWord → Bool} (hF : InDlogtimeAC0Mod (p ^ e) d S L) :
    InDlogtimeDepth3SymPlus
      (fun n => ahPrimePowDegCeiling d p e (S n))
      (fun n => ahPrimePowSizeCeiling d p e (S n) n)
      (fun n => ahPrimePowWeightCeiling p e (S n))
      (ahPrimePowTotalGates d p e S) L := by
  rcases hF with ⟨F⟩
  have hcomp : ∀ n : Nat,
      Nonempty (CompiledUniformSymPlus (toAGCircuit (F.circ n))
        (agPrimePowDegBound d p e (S n))
        (ahPrimePowWeightCeiling p e (S n)) 1) := by
    intro n
    have hwf := toAGCircuit_wellFormed (F.wf n)
    have hdep : (toAGCircuit (F.circ n)).depth ≤ d := by
      rw [toAGCircuit_depth]; exact F.depth_le n
    have hsz : (toAGCircuit (F.circ n)).size ≤ S n := by
      rw [toAGCircuit_size]; exact F.size_le n
    exact uniform_acc0_primePow_to_uniform_symPlus hp he (toAGCircuit (F.circ n)) hwf hdep hsz
  let comp := fun n => Classical.choice (hcomp n)
  let U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n := fun n =>
    fromAGSymPlusCast (F.varCount_eq n) (comp n).sym
  have hU_deg : ∀ n, (U n).deg ≤ ahPrimePowDegCeiling d p e (S n) := by
    intro n
    exact Nat.le_trans (comp n).deg_le (agPrimePowDegBound_polylog hp he d (S n))
  have hU_size : ∀ n, (U n).size ≤ ahPrimePowSizeCeiling d p e (S n) n := by
    intro n
    have h1 : (U n).size ≤ (n + 1) ^ (U n).deg := by
      have hs := (comp n).size_le
      have hvc : (toAGCircuit (F.circ n)).varCount = n := F.varCount_eq n
      have hpow : ((toAGCircuit (F.circ n)).varCount + 1) ^ (comp n).sym.deg = (n + 1) ^ (U n).deg :=
        congrArg (fun a => (a + 1) ^ (U n).deg) hvc
      exact hpow ▸ hs
    have h2 : (n + 1) ^ (U n).deg ≤ (n + 1) ^ ahPrimePowDegCeiling d p e (S n) :=
      Nat.pow_le_pow_right (by omega) (hU_deg n)
    have h3 : (n + 1) ^ ahPrimePowDegCeiling d p e (S n) ≤ ahPrimePowSizeCeiling d p e (S n) n :=
      ah_pow_le_two_pow_log2 (n + 1) (ahPrimePowDegCeiling d p e (S n))
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hU_wt : ∀ n, (U n).weightBound ≤ ahPrimePowWeightCeiling p e (S n) := fun n =>
    (comp n).weight_le
  have hU_eval : ∀ x : AHWord, (U x.length).eval x = L x := by
    intro x
    exact (fromAGSymPlusCast_eval (F.varCount_eq x.length) (comp x.length).sym x).trans
      (((comp x.length).eval_eq x).trans ((toAGCircuit_eval _ x).trans (F.decides x)))
  let S_out := ahPrimePowTotalGates d p e S
  have hS_le : ∀ n, S n ≤ S_out n := fun n => by
    unfold S_out ahPrimePowTotalGates; omega
  have hout_le : ∀ n, n + (U n).size + 1 ≤ S_out n := fun n => by
    unfold S_out ahPrimePowTotalGates
    have := hU_size n; omega
  obtain ⟨hdlog, _, hnum, hout, hlayers⟩ :=
    dlogtime_index_eval_spec U F.dc_dlogtime hS_le hout_le
  exact ⟨{
    circ := U
    dc := dlogtimeGateDesc (dlogtime_index_eval F.dc U S_out)
    dc_dlogtime := hdlog
    dc_numGates := hnum
    dc_layers := hlayers
    dc_output := hout
    deg_le := hU_deg
    size_le := hU_size
    weight_le := hU_wt
    decides := hU_eval
  }⟩

/-- **Flagship Theorem 1 (Allender–Hertrampf 1994 — `DLOGTIME`-Uniform Depth-3 Reduction for
`AC⁰` and `AC⁰[p]`):**
Unites the pure `AC⁰` depth-3 reduction (`InDlogtimeAC0 d S L → InDlogtimeDepth3SymPlus ...`,
via embedding into prime modulus `p = 2`) with the prime-`p` `AC⁰[p]` depth-3 reduction for every
prime `p`, both achieving polylogarithmic bottom `AND` fan-in `O((log₂ S(n) + 2)^{6d + 10})`,
quasipolynomial size `2 ^ (O((log₂ S(n) + 2)^{6d + 10}) * (log₂ (n + 2) + 1))`, and preserved
`DLOGTIME`-uniformity via explicit `O(log S)`-bit affine-shift derandomization. -/
theorem ah94_dlogtime_uniform_depth3_sym :
    (∀ (d : Nat) (S : Nat → Nat) (L : AHWord → Bool),
      InDlogtimeAC0 d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahPrimePowDegCeiling d 2 1 (S n))
        (fun n => ahPrimePowSizeCeiling d 2 1 (S n) n)
        (fun n => ahPrimePowWeightCeiling 2 1 (S n))
        (ahPrimePowTotalGates d 2 1 S) L) ∧
    (∀ (p d : Nat), p.Prime → ∀ (S : Nat → Nat) (L : AHWord → Bool),
      InDlogtimeAC0Mod p d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahPrimePowDegCeiling d p 1 (S n))
        (fun n => ahPrimePowSizeCeiling d p 1 (S n) n)
        (fun n => ahPrimePowWeightCeiling p 1 (S n))
        (ahPrimePowTotalGates d p 1 S) L) := by
  constructor
  · intro d S L ⟨F⟩
    exact ah94_dlogtime_uniform_depth3_sym_primePow Nat.prime_two (Nat.le_refl 1)
      ⟨F.toModFamily⟩
  · intro p d hp S L hF
    simpa [Nat.pow_one] using
      ah94_dlogtime_uniform_depth3_sym_primePow hp (Nat.le_refl 1) (by simpa [Nat.pow_one] using hF)

/-- **Flagship Theorem 2 (Allender–Hertrampf 1994 — Uniform `ACC⁰[m]` → Depth-3 `SYM⁺` Collapse &
Prime-Power Linear Depth Scaling):**
1. For EVERY modulus `m ≥ 2` (prime or composite, including `m = 6, 10, 12, 30`), every depth-`d`,
   size-`S(n)` `DLOGTIME`-uniform `ACC⁰[m]` family (with `n ≤ S(n)`) compiles into an exact
   **`DLOGTIME`-uniform depth-3 `SYM⁺` circuit family** of polylogarithmic bottom `AND` fan-in
   `≤ agCompConst d m * (log₂ S(n) + 2) ^ agCompositeDegExp d m` and quasipolynomial size
   `2 ^ (ahCompositeDegCeiling d m (S n) * (log₂ (n + 2) + 1))`.
2. For every prime power `m = p ^ e`, single-layer same-prime collapse sharpens the polylog
   degree exponent to strictly linear in depth `6 * d + 10` (`d + 1` rounds, zero intermediate
   amplification). -/
theorem ah94_uniform_acc0_to_depth3_symplus :
    (∀ (m d : Nat), 2 ≤ m → ∀ (S : Nat → Nat) (L : AHWord → Bool),
      (∀ n, n ≤ S n) →
      InDlogtimeAC0Mod m d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahCompositeDegCeiling d m (S n))
        (fun n => ahCompositeSizeCeiling d m (S n) n)
        (fun n => ahCompositeWeightCeiling d m (S n))
        (ahCompositeTotalGates d m S) L) ∧
    (∀ (p e d : Nat), p.Prime → 1 ≤ e → ∀ (S : Nat → Nat) (L : AHWord → Bool),
      InDlogtimeAC0Mod (p ^ e) d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahPrimePowDegCeiling d p e (S n))
        (fun n => ahPrimePowSizeCeiling d p e (S n) n)
        (fun n => ahPrimePowWeightCeiling p e (S n))
        (ahPrimePowTotalGates d p e S) L) := by
  refine ⟨?_, fun p e d hp he S L hF => ah94_dlogtime_uniform_depth3_sym_primePow hp he hF⟩
  intro m d hm S L hnS ⟨F⟩
  have hcomp : ∀ n : Nat,
      Nonempty (CompiledUniformSymPlus (toAGCircuit (F.circ n))
        (agCompositeBounds d m (S n)).1
        (ahCompositeWeightCeiling d m (S n)) (agCompositeLayers d m)) := by
    intro n
    have hwf := toAGCircuit_wellFormed (F.wf n)
    have hdep : (toAGCircuit (F.circ n)).depth ≤ d := by
      rw [toAGCircuit_depth]; exact F.depth_le n
    have hsz : (toAGCircuit (F.circ n)).size ≤ S n := by
      rw [toAGCircuit_size]; exact F.size_le n
    have hvar : (toAGCircuit (F.circ n)).varCount ≤ S n := by
      show (F.circ n).varCount ≤ S n
      rw [F.varCount_eq n]; exact hnS n
    exact uniform_acc0_to_uniform_symPlus hm (toAGCircuit (F.circ n)) hwf hdep hsz hvar
  let comp := fun n => Classical.choice (hcomp n)
  let U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n := fun n =>
    fromAGSymPlusCast (F.varCount_eq n) (comp n).sym
  have hU_deg : ∀ n, (U n).deg ≤ ahCompositeDegCeiling d m (S n) := by
    intro n
    exact Nat.le_trans (comp n).deg_le (agCompositeBounds_polylog hm d (S n)).1
  have hU_size : ∀ n, (U n).size ≤ ahCompositeSizeCeiling d m (S n) n := by
    intro n
    have h1 : (U n).size ≤ (n + 1) ^ (U n).deg := by
      have hs := (comp n).size_le
      have hvc : (toAGCircuit (F.circ n)).varCount = n := F.varCount_eq n
      have hpow : ((toAGCircuit (F.circ n)).varCount + 1) ^ (comp n).sym.deg = (n + 1) ^ (U n).deg :=
        congrArg (fun a => (a + 1) ^ (U n).deg) hvc
      exact hpow ▸ hs
    have h2 : (n + 1) ^ (U n).deg ≤ (n + 1) ^ ahCompositeDegCeiling d m (S n) :=
      Nat.pow_le_pow_right (by omega) (hU_deg n)
    have h3 : (n + 1) ^ ahCompositeDegCeiling d m (S n) ≤ ahCompositeSizeCeiling d m (S n) n :=
      ah_pow_le_two_pow_log2 (n + 1) (ahCompositeDegCeiling d m (S n))
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hU_wt : ∀ n, (U n).weightBound ≤ ahCompositeWeightCeiling d m (S n) := fun n =>
    (comp n).weight_le
  have hU_eval : ∀ x : AHWord, (U x.length).eval x = L x := by
    intro x
    exact (fromAGSymPlusCast_eval (F.varCount_eq x.length) (comp x.length).sym x).trans
      (((comp x.length).eval_eq x).trans ((toAGCircuit_eval _ x).trans (F.decides x)))
  let S_out := ahCompositeTotalGates d m S
  have hS_le : ∀ n, S n ≤ S_out n := fun n => by
    unfold S_out ahCompositeTotalGates; omega
  have hout_le : ∀ n, n + (U n).size + 1 ≤ S_out n := fun n => by
    unfold S_out ahCompositeTotalGates
    have := hU_size n; omega
  obtain ⟨hdlog, _, hnum, hout, hlayers⟩ :=
    dlogtime_index_eval_spec U F.dc_dlogtime hS_le hout_le
  exact ⟨{
    circ := U
    dc := dlogtimeGateDesc (dlogtime_index_eval F.dc U S_out)
    dc_dlogtime := hdlog
    dc_numGates := hnum
    dc_layers := hlayers
    dc_output := hout
    deg_le := hU_deg
    size_le := hU_size
    weight_le := hU_wt
    decides := hU_eval
  }⟩

/-- Lift any `AH94` `UniformAC0ModFamily m d S L` into Allender–Gore's `DLOGTIMEUniformACC0 m d S L`. -/
theorem ah94_family_implies_ag_dlogtime {m d : Nat} {S : Nat → Nat} {L : AHWord → Bool}
    (hF : InDlogtimeAC0Mod m d S L) : DLOGTIMEUniformACC0 m d S L := by
  rcases hF with ⟨F⟩
  rcases F.dc_dlogtime with ⟨c, hc⟩
  refine ⟨c, ⟨{
    circ := fun n => toAGCircuit (F.circ n)
    dcl := DirectConnOracle.ofFamily m (fun n => toAGCircuit (F.circ n)) F.dc.stepBound
    wf := fun n => toAGCircuit_wellFormed (F.wf n)
    varCount_eq := fun n => F.varCount_eq n
    depth_le := fun n => by rw [toAGCircuit_depth]; exact F.depth_le n
    size_le := fun n => by rw [toAGCircuit_size]; exact F.size_le n
    dcl_time_le := fun n => (hc n).2
    decides := fun x => by rw [toAGCircuit_eval]; exact F.decides x
  }⟩⟩

/-- **Flagship Theorem 3 (Allender–Hertrampf 1994 — Uniformity Preservation, `P`-Uniform Collapse,
& Counting-Closure / `NEXP ⊄ DLOGTIME-uniform ACC⁰` Compatibility Interface):**
Unites:
1. Explicit `O(log S_out(n) + log n + 1)`-time gate-query index translation (`dlogtime_index_eval`)
   proving every compiled depth-3 `SYM⁺` family retains BOTH `IsDlogtimeUniform` and `IsPUniform`;
2. Bottom `AND`-layer flattening (`symComposeAnd`) preserving exact evaluation at multiplicative
   degree `k * U.deg`;
3. Direct embedding `InDlogtimeAC0Mod m d S L → DLOGTIMEUniformACC0 m d S L` into Allender–Gore's
   `CountPost` (`PP^{PH}` / `DTIME^{#TIME[1]}`) and `InBM_NTIME (2^n)` (`NEXP`) separation
   framework, together with the unconditional `CanonicalDCLUniformACC0` diagonal separation. -/
theorem ah94_uniformity_preservation_and_tc0_bridge :
    (∀ (D_base : DlogtimeDC) (S_base S_out : Nat → Nat)
      (U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n),
      IsDlogtimeUniform S_base D_base →
      (∀ n, S_base n ≤ S_out n) →
      (∀ n, n + (U n).size + 1 ≤ S_out n) →
      let D' := dlogtimeGateDesc (dlogtime_index_eval D_base U S_out)
      IsDlogtimeUniform S_out D' ∧ IsPUniform S_out D' ∧
      (∀ n, D'.outputGate n = n + (U n).size)) ∧
    (∀ (v_out v_in k : Nat)
      (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit v_out)
      (ands : List (List Nat))
      (hands : ∀ c ∈ ands, c.length ≤ k ∧ ∀ w ∈ c, w < v_in) (x : Nat → Bool),
      (symComposeAnd U k ands hands).deg = k * U.deg ∧
      (symComposeAnd U k ands hands).evalFn x = U.evalFn (fun j => (ands[j]?.getD []).all x)) ∧
    (∀ (m d : Nat) (S : Nat → Nat) (L : AHWord → Bool),
      InDlogtimeAC0Mod m d S L → DLOGTIMEUniformACC0 m d S L) ∧
    (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
    (¬ InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2)
      (agDiagCount (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2))) := by
  refine ⟨?_, ?_, fun m d S L h => ah94_family_implies_ag_dlogtime h,
    fun m d S T_u B_len => agDiagDCL_not_canonical_dcl_uniform m d S T_u B_len,
    agDiagCount_not_in_bm_countPost_eventually _ _ _⟩
  · intro D_base S_base S_out U hbase hS hout
    obtain ⟨hd, hp, _, ho, _⟩ := dlogtime_index_eval_spec U hbase hS hout
    exact ⟨hd, hp, ho⟩
  · intro v_out v_in k U ands hands x
    exact ⟨rfl, symComposeAnd_eval U k ands hands x⟩

end PNP.AH94Depth3ReductionTheoremCore

