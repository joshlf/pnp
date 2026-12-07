/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AAR98SharpnessAndWitnessTheorem
import PNP.AC0ParityLowerBound
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Agrawal–Allender–Rudich (1998) `AC⁰` Isomorphism and Gap Atlas

Unified atlas and five live repository bridges for Manindra Agrawal, Eric Allender, and Steven
Rudich, *"Reductions in Circuit Complexity: An Isomorphism Theorem and a Gap Theorem"*,
*Journal of Computer and System Sciences* **57**(2):127–143 (1998),
`doi:10.1006/jcss.1998.1583` (preliminary version in *11th IEEE CCC '96*, pp. 2–11,
`doi:10.1109/ccc.1996.507663`).

## Module Architecture

1. **Section 1 (Pure Fan-In-`2` Compiler `AC0Formula n → OracleCircuit.Circuit` & `AC⁰ ⊆ P/poly`):**
   Compiles every `AC0Formula n` into a well-formed pure `PNP.OracleCircuit.Circuit`
   (`ac0FormulaToPureCircuit`) with at most `6 * f.size` gates and exact `evalPure` semantics,
   establishing `inAC0Pred_implies_inPPoly` (`AC⁰ ⊆ P/poly`), `diagonalHardLang_not_inAC0Pred`,
   and `diagonalHardLang_not_inNC0Fn`.
2. **Section 2 (Finite Regular Word Lists Inside Depth-`2` `AC⁰`):**
   Compiles any finite list of words `words : List Word` into a depth-`≤ 2` `AC0PredFamily`
   matching `PNP.FiniteAutomata.decideWord words` (`finiteList_inAC0Pred`), and witnesses that
   the sharpness target `unitTrueLang` (`{[true]}`) is simultaneously regular (`wordDFA [true]`),
   in depth-`0` `AC⁰`, and in `P/poly`.
3. **Section 3 (Peano-Free Master Theorem `aar98_isomorphism_gap_and_sharpness_master`):**
   Bundles Flagship Theorem 1 (`aar98_ac0_cantor_bernstein_isomorphism`,
   `aar98_ac0_isomorphism_of_bounded_chain_red`, `aar98_quad_stretch_chain_length_le_loglog`),
   Flagship Theorem 2 (`aar98_ac0_to_nc0_gap_theorem`,
   `aar98_all_ac0_complete_paddable_sets_ac0_isomorphic`, `aar98_gap_and_isomorphism_combined`),
   all three sharpness contrasts, and all four kernel-checked `decide` witnesses.
4. **Section 4 (Five Live Public `PNP` Bridges):**
   - Bridge 1 (`PNP.AC0ParityLowerBound`): unites `PARITY ∈ P ∩ NP \ AC⁰`, `parityBool`
     block-parity `AC⁰`-paddability, `NC⁰ ⊊ AC⁰`, and the chain-parity obstruction.
   - Bridge 2 (`PNP.ConstructiveKarpLipton`): unites `AC⁰ ⊆ P/poly`, `P ⊆ P/poly`, `orLang` and
     `parityWord` in `P/poly`, and `diagonalHardLang` outside `P/poly`, `AC⁰`, and `NC⁰`.
   - Bridge 3 (`PNP.FiniteAutomata`): unites regular finite-list DFAs with depth-`≤ 2` `AC⁰` and
     `P/poly`, plus `unitTrueLang` regularity and `diagonal_language_regular`.
   - Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`): places `NC⁰ ⊊ AC⁰ ⊆ P/poly` and `PARITY ∈ P ∩ NP`
     within `ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`, and `TQBF ∈ DSPACE`.
   - Bridge 5 (`PNP.GrandBarrierSynthesis`): isolates `[FFL.Entailment.Consistent
     FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the unified atlas, uniting the
     AAR98 isomorphism, gap, and sharpness theorems with the active-variable SAT and constructive
     Shannon conjuncts of `unconditional_constructive_separations_choice_free` and the four-barrier
     synthesis `four_barrier_and_escape_route_synthesis`.
5. **Section 5 (Unified Atlas `ac0_isomorphism_gap_aar98_atlas`):**
   Single entry-point theorem uniting the Peano-free master theorem with all five bridges.
-/

namespace PNP.AC0IsomorphismGapAAR98Atlas

open PNP.AAR98AC0AndNC0ReductionModelCore
open PNP.AAR98AC0IsomorphismAndGapCore
open PNP.AAR98SharpnessAndWitnessTheorem

/-! ## Section 1: Pure Circuit Compiler `AC0Formula n → OracleCircuit.Circuit` & `AC⁰ ⊆ P/poly` -/

/-- Runs a list of pure-gate compilers sequentially onto gate prefix `prev`, collecting the final
gate list and output wire indices in order. -/
def runPureCompilers (fs : List (List PNP.OracleCircuit.Gate → List PNP.OracleCircuit.Gate × Nat))
    (prev : List PNP.OracleCircuit.Gate) : List PNP.OracleCircuit.Gate × List Nat :=
  match fs with
  | [] => (prev, [])
  | g :: rest =>
      let r1 := g prev
      let r2 := runPureCompilers rest r1.1
      (r2.1, r1.2 :: r2.2)

/-- Folds a list of wire indices into a sequential conjunction chain using `Gate.conj`, starting
from accumulator wire `acc`. -/
def emitPureAndFold (ws : List Nat) (acc : Nat) (prev : List PNP.OracleCircuit.Gate) :
    List PNP.OracleCircuit.Gate × Nat :=
  match ws with
  | [] => (prev, acc)
  | w :: rest =>
      let prev' := prev ++ [.conj acc w]
      emitPureAndFold rest prev.length prev'

/-- Folds a list of wire indices into a sequential disjunction chain via De Morgan encoding
`a ∨ b = ¬(¬a ∧ ¬b)`, starting from accumulator wire `acc`. -/
def emitPureOrFold (ws : List Nat) (acc : Nat) (prev : List PNP.OracleCircuit.Gate) :
    List PNP.OracleCircuit.Gate × Nat :=
  match ws with
  | [] => (prev, acc)
  | w :: rest =>
      let k := prev.length
      let prev' := prev ++ [.neg acc, .neg w, .conj k (k + 1), .neg (k + 2)]
      emitPureOrFold rest (k + 3) prev'

private theorem list_attach_map_atlas {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg (f a :: ·) ih

/-- Compiles an `AC0Formula n` into a sequential list of pure `PNP.OracleCircuit.Gate`s appended
to `prev`, returning `(gates', outWire)`. -/
def compileAC0ToPureAux {n : Nat} (f : AC0Formula n) (prev : List PNP.OracleCircuit.Gate) :
    List PNP.OracleCircuit.Gate × Nat :=
  match f with
  | .const false => (prev ++ [.falsum], prev.length)
  | .const true => (prev ++ [.verum], prev.length)
  | .lit i false => (prev ++ [.input i.1], prev.length)
  | .lit i true => (prev ++ [.input i.1, .neg prev.length], prev.length + 1)
  | .andGate cs =>
      let res := runPureCompilers (cs.attach.map fun c => compileAC0ToPureAux c.1) prev
      let prev0 := res.1 ++ [.verum]
      emitPureAndFold res.2 res.1.length prev0
  | .orGate cs =>
      let res := runPureCompilers (cs.attach.map fun c => compileAC0ToPureAux c.1) prev
      let prev0 := res.1 ++ [.falsum]
      emitPureOrFold res.2 res.1.length prev0
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

private theorem compileAC0ToPureAux_andGate {n : Nat} (cs : List (AC0Formula n))
    (prev : List PNP.OracleCircuit.Gate) :
    compileAC0ToPureAux (.andGate cs) prev =
      let res := runPureCompilers (cs.map compileAC0ToPureAux) prev
      emitPureAndFold res.2 res.1.length (res.1 ++ [.verum]) := by
  conv_lhs => rw [compileAC0ToPureAux]
  rw [list_attach_map_atlas]

private theorem compileAC0ToPureAux_orGate {n : Nat} (cs : List (AC0Formula n))
    (prev : List PNP.OracleCircuit.Gate) :
    compileAC0ToPureAux (.orGate cs) prev =
      let res := runPureCompilers (cs.map compileAC0ToPureAux) prev
      emitPureOrFold res.2 res.1.length (res.1 ++ [.falsum]) := by
  conv_lhs => rw [compileAC0ToPureAux]
  rw [list_attach_map_atlas]

/-- Compiles an `AC0Formula n` into a standalone pure `PNP.OracleCircuit.Circuit`. -/
def ac0FormulaToPureCircuit {n : Nat} (f : AC0Formula n) : PNP.OracleCircuit.Circuit :=
  let res := compileAC0ToPureAux f []
  ⟨n, res.1, res.2⟩

private theorem pureEvalGates_len (x : Word) (gs : List PNP.OracleCircuit.Gate) (prev : List Bool) :
    (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs prev).length =
      prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [PNP.OracleCircuit.evalGates]
  | cons g gs ih =>
      simp only [PNP.OracleCircuit.evalGates, ih, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem pureEvalGates_app (x : Word) (gs₁ gs₂ : List PNP.OracleCircuit.Gate)
    (prev : List Bool) :
    PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs₁ ++ gs₂) prev =
      PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs₂
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs₁ prev) := by
  induction gs₁ generalizing prev with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, PNP.OracleCircuit.evalGates, ih]

private theorem pureEvalGates_lookup_pref (x : Word) (gs₁ gs₂ : List PNP.OracleCircuit.Gate)
    (prev : List Bool) (i : Nat) (hi : i < prev.length + gs₁.length) :
    PNP.OracleCircuit.lookup
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs₁ ++ gs₂) prev) i =
      PNP.OracleCircuit.lookup
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, pureEvalGates_app]
      simp only [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.lookup]
      have hlen : i < (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
          (gs₁ ++ gs') prev).length := by
        rw [pureEvalGates_len, List.length_append]; omega
      rw [List.getElem?_append_left hlen]
      exact ih

private theorem pureEvalGates_lookup_last (x : Word) (gs : List PNP.OracleCircuit.Gate)
    (g : PNP.OracleCircuit.Gate) :
    PNP.OracleCircuit.lookup
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs ++ [g]) [])
        gs.length =
      g.eval PNP.ConstructiveKarpLipton.emptyOracle x
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []) := by
  rw [pureEvalGates_app]
  simp only [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.lookup]
  have hlen : (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []).length =
      gs.length := by rw [pureEvalGates_len]; simp
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

private theorem aar98_list_all_congr {α : Type*} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.all_cons, h a (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem aar98_list_any_congr {α : Type*} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem emitPureAndFold_spec (n : Nat) (ws : List Nat) :
    ∀ (acc : Nat) (prev : List PNP.OracleCircuit.Gate),
      acc < prev.length →
      (∀ w ∈ ws, w < prev.length) →
      let r := emitPureAndFold ws acc prev
      (∃ suf, r.1 = prev ++ suf) ∧
      r.2 < r.1.length ∧
      r.1.length = prev.length + ws.length ∧
      (∀ i (hi : i < r.1.length), prev.length ≤ i → (r.1[i]'hi).valid n i = true) ∧
      (∀ x : Word,
        PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 []) r.2 =
        (PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) acc &&
         ws.all (PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev [])))) := by
  induction ws with
  | nil =>
      intro acc prev hacc _
      refine ⟨⟨[], by simp [emitPureAndFold]⟩, hacc, by simp [emitPureAndFold],
        fun _ hi hge => by simp [emitPureAndFold] at hi; omega,
        fun x => by simp [emitPureAndFold]⟩
  | cons w rest ih =>
      intro acc prev hacc hws
      have hw : w < prev.length := hws w (List.mem_cons_self ..)
      let p1 : List PNP.OracleCircuit.Gate := prev ++ [.conj acc w]
      have hlen1 : p1.length = prev.length + 1 := by simp [p1]
      have hrest : ∀ u ∈ rest, u < p1.length := by
        intro u hu
        have := hws u (List.mem_cons_of_mem _ hu)
        omega
      have hstep := ih prev.length p1 (by omega) hrest
      rcases hstep.1 with ⟨suf, hsuf⟩
      dsimp only [emitPureAndFold]
      refine ⟨⟨.conj acc w :: suf, by
          change (emitPureAndFold rest prev.length p1).1 = prev ++ (.conj acc w :: suf)
          rw [hsuf]; simp [p1]⟩,
        hstep.2.1, ?_, ?_, ?_⟩
      · have hlen := hstep.2.2.1
        change (emitPureAndFold rest prev.length p1).1.length = prev.length + (rest.length + 1)
        omega
      · intro i hi hge
        by_cases h0 : i = prev.length
        · subst h0
          have hlt : prev.length < p1.length := by omega
          have hget : (emitPureAndFold rest prev.length p1).1[prev.length]'hi =
              p1[prev.length]'hlt := by
            simp only [hsuf]; exact List.getElem_append_left hlt
          rw [hget]
          simp only [p1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton, PNP.OracleCircuit.Gate.valid, decide_eq_true_eq]
          exact ⟨hacc, hw⟩
        · exact hstep.2.2.2.1 i hi (by omega)
      · intro x
        change PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (emitPureAndFold rest prev.length p1).1 [])
            (emitPureAndFold rest prev.length p1).2 = _
        rw [hstep.2.2.2.2 x]
        have hlast := pureEvalGates_lookup_last x prev (.conj acc w)
        simp only [p1, hlast, PNP.OracleCircuit.Gate.eval, List.all_cons]
        have hall : rest.all (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (prev ++ [.conj acc w]) [])) =
            rest.all (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev [])) := by
          apply aar98_list_all_congr
          intro u hu
          have hu_lt : u < prev.length := hws u (List.mem_cons_of_mem _ hu)
          exact pureEvalGates_lookup_pref x prev [.conj acc w] [] u (by simp [hu_lt])
        rw [hall, Bool.and_assoc]

private theorem emitPureOrFold_spec (n : Nat) (ws : List Nat) :
    ∀ (acc : Nat) (prev : List PNP.OracleCircuit.Gate),
      acc < prev.length →
      (∀ w ∈ ws, w < prev.length) →
      let r := emitPureOrFold ws acc prev
      (∃ suf, r.1 = prev ++ suf) ∧
      r.2 < r.1.length ∧
      r.1.length = prev.length + 4 * ws.length ∧
      (∀ i (hi : i < r.1.length), prev.length ≤ i → (r.1[i]'hi).valid n i = true) ∧
      (∀ x : Word,
        PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 []) r.2 =
        (PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) acc ||
         ws.any (PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev [])))) := by
  induction ws with
  | nil =>
      intro acc prev hacc _
      refine ⟨⟨[], by simp [emitPureOrFold]⟩, hacc, by simp [emitPureOrFold],
        fun _ hi hge => by simp [emitPureOrFold] at hi; omega,
        fun x => by simp [emitPureOrFold]⟩
  | cons w rest ih =>
      intro acc prev hacc hws
      have hw : w < prev.length := hws w (List.mem_cons_self ..)
      let k := prev.length
      let g4 : List PNP.OracleCircuit.Gate := [.neg acc, .neg w, .conj k (k + 1), .neg (k + 2)]
      let prev' := prev ++ g4
      have hlen' : prev'.length = k + 4 := by simp [prev', g4, k]
      have hrest : ∀ u ∈ rest, u < prev'.length := by
        intro u hu; have := hws u (List.mem_cons_of_mem _ hu); omega
      have hstep := ih (k + 3) prev' (by omega) hrest
      rcases hstep.1 with ⟨suf, hsuf⟩
      dsimp only [emitPureOrFold]
      refine ⟨⟨g4 ++ suf, by rw [hsuf, List.append_assoc]⟩, hstep.2.1, ?_, ?_, ?_⟩
      · have hlen := hstep.2.2.1
        change (emitPureOrFold rest (k + 3) prev').1.length = k + 4 * (rest.length + 1)
        omega
      · intro i hi hge
        by_cases hlt : i < prev'.length
        · have hget : (emitPureOrFold rest (k + 3) prev').1[i]'hi = prev'[i]'hlt := by
            simp only [hsuf]; exact List.getElem_append_left hlt
          rw [hget]
          rw [List.getElem_append_right (by omega)]
          have : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simp [g4, PNP.OracleCircuit.Gate.valid, k, hacc]
          · simp [g4, PNP.OracleCircuit.Gate.valid, k]; omega
          · simp [g4, PNP.OracleCircuit.Gate.valid, k]
          · simp [g4, PNP.OracleCircuit.Gate.valid, k]
        · exact hstep.2.2.2.1 i hi (by omega)
      · intro x
        change PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (emitPureOrFold rest (k + 3) prev').1 [])
            (emitPureOrFold rest (k + 3) prev').2 = _
        rw [hstep.2.2.2.2 x]
        have hstep_val :
            PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev' [])
              (k + 3) =
            (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) acc ||
             PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) w) := by
          let p1 : List PNP.OracleCircuit.Gate := prev ++ [.neg acc]
          let p2 : List PNP.OracleCircuit.Gate := p1 ++ [.neg w]
          let p3 : List PNP.OracleCircuit.Gate := p2 ++ [.conj k (k + 1)]
          have hp' : prev' = p3 ++ [.neg (k + 2)] := by simp [prev', p3, p2, p1, g4]
          have hlen1 : p1.length = k + 1 := by simp [p1, k]
          have hlen2 : p2.length = k + 2 := by simp [p2, p1, k]
          have hlen3 : p3.length = k + 3 := by simp [p3, p2, p1, k]
          rw [hp', ← hlen3, pureEvalGates_lookup_last]
          simp only [PNP.OracleCircuit.Gate.eval]
          rw [← hlen2, pureEvalGates_lookup_last]
          simp only [PNP.OracleCircuit.Gate.eval]
          have hl1 : PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x p2 []) k =
              !(PNP.OracleCircuit.lookup
                (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev [])
                acc) := by
            rw [show p2 = p1 ++ [.neg w] from rfl,
              pureEvalGates_lookup_pref x p1 [.neg w] [] k (by simp [hlen1])]
            exact pureEvalGates_lookup_last x prev (.neg acc)
          have hl2 : PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x p2 [])
              (k + 1) =
              !(PNP.OracleCircuit.lookup
                (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) w) := by
            rw [← hlen1, pureEvalGates_lookup_last]
            simp only [PNP.OracleCircuit.Gate.eval]
            congr 1
            exact pureEvalGates_lookup_pref x prev [.neg acc] [] w (by simp [hw])
          rw [hl1, hl2]
          cases PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) acc <;>
            cases PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev []) w <;>
            rfl
        have hany : rest.any (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev' [])) =
            rest.any (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x prev [])) := by
          apply aar98_list_any_congr
          intro u hu
          have hu_lt : u < prev.length := hws u (List.mem_cons_of_mem _ hu)
          exact pureEvalGates_lookup_pref x prev g4 [] u (by simp [hu_lt])
        rw [hstep_val, hany, List.any_cons, Bool.or_assoc]

private structure PureCompileInv {n : Nat} (f : AC0Formula n)
    (prev : List PNP.OracleCircuit.Gate) (res : List PNP.OracleCircuit.Gate × Nat) : Prop where
  ext : ∃ suf, res.1 = prev ++ suf
  wire_lt : res.2 < res.1.length
  len_le : res.1.length + 4 ≤ prev.length + 6 * f.size
  valid_new : ∀ i (hi : i < res.1.length), prev.length ≤ i → (res.1[i]'hi).valid n i = true
  eval_ok : ∀ x : Word, x.length = n →
    PNP.OracleCircuit.lookup
      (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x res.1 []) res.2 =
      f.eval (wordToVec x)

private theorem runPureCompilers_spec {n : Nat} (cs : List (AC0Formula n))
    (hsub : ∀ c ∈ cs, ∀ p, PureCompileInv c p (compileAC0ToPureAux c p)) :
    ∀ prev : List PNP.OracleCircuit.Gate,
      let r := runPureCompilers (cs.map compileAC0ToPureAux) prev
      (∃ suf, r.1 = prev ++ suf) ∧
      r.1.length + 4 * cs.length ≤ prev.length + 6 * listNatSum (cs.map AC0Formula.size) ∧
      r.2.length = cs.length ∧
      (∀ i (hi : i < r.1.length), prev.length ≤ i → (r.1[i]'hi).valid n i = true) ∧
      (∀ w ∈ r.2, w < r.1.length) ∧
      (∀ x : Word, x.length = n →
        r.2.map (PNP.OracleCircuit.lookup
          (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 [])) =
        cs.map (fun c => c.eval (wordToVec x))) := by
  induction cs with
  | nil =>
      intro prev
      refine ⟨⟨[], by simp [runPureCompilers]⟩, by simp [runPureCompilers, listNatSum],
        by simp [runPureCompilers],
        fun _ hi hge => by simp [runPureCompilers] at hi; omega,
        fun _ hw => by simp [runPureCompilers] at hw,
        fun _ _ => by simp [runPureCompilers]⟩
  | cons c rest ih =>
      intro prev
      have hc := hsub c (List.mem_cons_self ..) prev
      have hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
        (compileAC0ToPureAux c prev).1
      rcases hc.ext with ⟨suf1, hsuf1⟩
      rcases hrest.1 with ⟨suf2, hsuf2⟩
      have hlen1 : prev.length ≤ (compileAC0ToPureAux c prev).1.length := by
        rw [hsuf1, List.length_append]; omega
      simp only [List.map_cons, runPureCompilers]
      refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := hc.len_le
        have h2 := hrest.2.1
        simp only [listNatSum, List.length_cons]
        omega
      · simp [hrest.2.2.1]
      · intro i hi hge
        by_cases hmid : i < (compileAC0ToPureAux c prev).1.length
        · have hget : (runPureCompilers (rest.map compileAC0ToPureAux)
              (compileAC0ToPureAux c prev).1).1[i]'hi =
              (compileAC0ToPureAux c prev).1[i]'hmid := by
            simp only [hsuf2]; exact List.getElem_append_left hmid
          rw [hget]
          exact hc.valid_new i hmid hge
        · exact hrest.2.2.2.1 i hi (by omega)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · have := hc.wire_lt
          rw [hsuf2, List.length_append]
          omega
        · exact hrest.2.2.2.2.1 w hw'
      · intro x hx
        congr 1
        · rw [hsuf2, pureEvalGates_lookup_pref x _ suf2 [] _ (by simp [hc.wire_lt])]
          exact hc.eval_ok x hx
        · exact hrest.2.2.2.2.2 x hx

private theorem compileAC0ToPureAux_spec {n : Nat} (f : AC0Formula n) :
    ∀ prev : List PNP.OracleCircuit.Gate, PureCompileInv f prev (compileAC0ToPureAux f prev) := by
  induction f using AC0Formula.recOnList with
  | hconst b =>
      cases b with
      | false =>
          intro prev
          unfold compileAC0ToPureAux
          refine ⟨⟨[.falsum], rfl⟩, by simp, by simp, ?_, ?_⟩
          · intro i hi hge
            have heq : i = prev.length := by simp at hi; omega
            subst heq; simp [PNP.OracleCircuit.Gate.valid]
          · intro x _
            rw [pureEvalGates_lookup_last]; simp [PNP.OracleCircuit.Gate.eval]
      | true =>
          intro prev
          unfold compileAC0ToPureAux
          refine ⟨⟨[.verum], rfl⟩, by simp, by simp, ?_, ?_⟩
          · intro i hi hge
            have heq : i = prev.length := by simp at hi; omega
            subst heq; simp [PNP.OracleCircuit.Gate.valid]
          · intro x _
            rw [pureEvalGates_lookup_last]; simp [PNP.OracleCircuit.Gate.eval]
  | hlit idx neg =>
      cases neg with
      | false =>
          intro prev
          unfold compileAC0ToPureAux
          refine ⟨⟨[.input idx.1], rfl⟩, by simp, by simp, ?_, ?_⟩
          · intro i hi hge
            have heq : i = prev.length := by simp at hi; omega
            subst heq; simp [PNP.OracleCircuit.Gate.valid, idx.2]
          · intro x _
            rw [pureEvalGates_lookup_last]
            simp [PNP.OracleCircuit.Gate.eval, PNP.OracleCircuit.lookup,
              wordToVec, List.getD_eq_getElem?_getD]
      | true =>
          intro prev
          unfold compileAC0ToPureAux
          refine ⟨⟨[.input idx.1, .neg prev.length], rfl⟩, by simp, by simp, ?_, ?_⟩
          · intro i hi hge
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            by_cases h0 : i = prev.length
            · subst h0
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp [PNP.OracleCircuit.Gate.valid, idx.2]
            · have h1 : i = prev.length + 1 := by omega
              subst h1
              rw [List.getElem_append_right (by omega)]
              simp [PNP.OracleCircuit.Gate.valid]
          · intro x _
            have hassoc : prev ++
                [PNP.OracleCircuit.Gate.input idx.1, .neg prev.length] =
                (prev ++ [.input idx.1]) ++ [.neg prev.length] := by simp
            rw [hassoc]
            have hlen1 :
                (prev ++ [PNP.OracleCircuit.Gate.input idx.1]).length = prev.length + 1 := by simp
            rw [← hlen1, pureEvalGates_lookup_last]
            simp only [PNP.OracleCircuit.Gate.eval, pureEvalGates_lookup_last]
            simp [PNP.OracleCircuit.lookup, wordToVec, List.getD_eq_getElem?_getD]
  | hand cs ih =>
      intro prev
      rw [compileAC0ToPureAux_andGate]
      have hrun := runPureCompilers_spec cs ih prev
      set r := runPureCompilers (cs.map compileAC0ToPureAux) prev
      dsimp only
      rcases hrun.1 with ⟨suf1, hsuf1⟩
      let p0 : List PNP.OracleCircuit.Gate := r.1 ++ [.verum]
      have hw' : ∀ w ∈ r.2, w < p0.length := by
        intro w hw; have := hrun.2.2.2.2.1 w hw; simp [p0]; omega
      have hfold := emitPureAndFold_spec n r.2 r.1.length p0 (by simp [p0]) hw'
      rcases hfold.1 with ⟨suf2, hsuf2⟩
      refine ⟨⟨suf1 ++ [.verum] ++ suf2, by
          change (emitPureAndFold r.2 r.1.length p0).1 = _
          rw [hsuf2]; simp [p0, hsuf1, List.append_assoc]⟩,
        hfold.2.1, ?_, ?_, ?_⟩
      · have h1 := hrun.2.1
        have h2 := hfold.2.2.1
        have h3 := hrun.2.2.1
        change (emitPureAndFold r.2 r.1.length p0).1.length + 4 ≤ _
        simp only [p0, List.length_append, List.length_singleton, AC0Formula.size_andGate] at h2 ⊢
        omega
      · intro i hi hge
        by_cases hlt1 : i < r.1.length
        · have hlt2 : i < p0.length := by simp [p0]; omega
          have hget : (emitPureAndFold r.2 r.1.length p0).1[i]'hi = r.1[i]'hlt1 := by
            simp only [hsuf2]
            rw [List.getElem_append_left hlt2]
            exact List.getElem_append_left hlt1
          rw [hget]
          exact hrun.2.2.2.1 i hlt1 hge
        · by_cases heq : i = r.1.length
          · subst heq
            have hlt2 : r.1.length < p0.length := by simp [p0]
            have hget : (emitPureAndFold r.2 r.1.length p0).1[r.1.length]'hi =
                p0[r.1.length]'hlt2 := by
              simp only [hsuf2]; exact List.getElem_append_left hlt2
            rw [hget]
            simp [p0, List.getElem_append_right (Nat.le_refl _), PNP.OracleCircuit.Gate.valid]
          · exact hfold.2.2.2.1 i hi (by simp [p0]; omega)
      · intro x hx
        change PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (emitPureAndFold r.2 r.1.length p0).1 [])
            (emitPureAndFold r.2 r.1.length p0).2 = _
        rw [hfold.2.2.2.2 x]
        have hlast := pureEvalGates_lookup_last x r.1 .verum
        simp only [p0, hlast, PNP.OracleCircuit.Gate.eval, Bool.true_and, AC0Formula.eval_andGate]
        have hall_pref : r.2.all (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (r.1 ++ [.verum]) [])) =
            r.2.all (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 [])) := by
          apply aar98_list_all_congr
          intro w hw
          exact pureEvalGates_lookup_pref x r.1 [.verum] [] w
            (by simp [hrun.2.2.2.2.1 w hw])
        rw [hall_pref]
        have hmap := hrun.2.2.2.2.2 x hx
        have hall1 : r.2.all (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 [])) =
            (r.2.map (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 []))).all id := by
          rw [List.all_map]; rfl
        have hall2 : cs.all (fun c => c.eval (wordToVec x)) =
            (cs.map (fun c => c.eval (wordToVec x))).all id := by
          rw [List.all_map]; rfl
        rw [hall1, hall2, hmap]
  | hor cs ih =>
      intro prev
      rw [compileAC0ToPureAux_orGate]
      have hrun := runPureCompilers_spec cs ih prev
      set r := runPureCompilers (cs.map compileAC0ToPureAux) prev
      dsimp only
      rcases hrun.1 with ⟨suf1, hsuf1⟩
      let p0 : List PNP.OracleCircuit.Gate := r.1 ++ [.falsum]
      have hw' : ∀ w ∈ r.2, w < p0.length := by
        intro w hw; have := hrun.2.2.2.2.1 w hw; simp [p0]; omega
      have hfold := emitPureOrFold_spec n r.2 r.1.length p0 (by simp [p0]) hw'
      rcases hfold.1 with ⟨suf2, hsuf2⟩
      refine ⟨⟨suf1 ++ [.falsum] ++ suf2, by
          change (emitPureOrFold r.2 r.1.length p0).1 = _
          rw [hsuf2]; simp [p0, hsuf1, List.append_assoc]⟩,
        hfold.2.1, ?_, ?_, ?_⟩
      · have h1 := hrun.2.1
        have h2 := hfold.2.2.1
        have h3 := hrun.2.2.1
        change (emitPureOrFold r.2 r.1.length p0).1.length + 4 ≤ _
        simp only [p0, List.length_append, List.length_singleton, AC0Formula.size_orGate] at h2 ⊢
        omega
      · intro i hi hge
        by_cases hlt1 : i < r.1.length
        · have hlt2 : i < p0.length := by simp [p0]; omega
          have hget : (emitPureOrFold r.2 r.1.length p0).1[i]'hi = r.1[i]'hlt1 := by
            simp only [hsuf2]
            rw [List.getElem_append_left hlt2]
            exact List.getElem_append_left hlt1
          rw [hget]
          exact hrun.2.2.2.1 i hlt1 hge
        · by_cases heq : i = r.1.length
          · subst heq
            have hlt2 : r.1.length < p0.length := by simp [p0]
            have hget : (emitPureOrFold r.2 r.1.length p0).1[r.1.length]'hi =
                p0[r.1.length]'hlt2 := by
              simp only [hsuf2]; exact List.getElem_append_left hlt2
            rw [hget]
            simp [p0, List.getElem_append_right (Nat.le_refl _), PNP.OracleCircuit.Gate.valid]
          · exact hfold.2.2.2.1 i hi (by simp [p0]; omega)
      · intro x hx
        change PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (emitPureOrFold r.2 r.1.length p0).1 [])
            (emitPureOrFold r.2 r.1.length p0).2 = _
        rw [hfold.2.2.2.2 x]
        have hlast := pureEvalGates_lookup_last x r.1 .falsum
        simp only [p0, hlast, PNP.OracleCircuit.Gate.eval, Bool.false_or, AC0Formula.eval_orGate]
        have hany_pref : r.2.any (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x
              (r.1 ++ [.falsum]) [])) =
            r.2.any (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 [])) := by
          apply aar98_list_any_congr
          intro w hw
          exact pureEvalGates_lookup_pref x r.1 [.falsum] [] w
            (by simp [hrun.2.2.2.2.1 w hw])
        rw [hany_pref]
        have hmap := hrun.2.2.2.2.2 x hx
        have hany1 : r.2.any (PNP.OracleCircuit.lookup
            (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 [])) =
            (r.2.map (PNP.OracleCircuit.lookup
              (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x r.1 []))).any id := by
          rw [List.any_map]; rfl
        have hany2 : cs.any (fun c => c.eval (wordToVec x)) =
            (cs.map (fun c => c.eval (wordToVec x))).any id := by
          rw [List.any_map]; rfl
        rw [hany1, hany2, hmap]

private theorem encodeGate_len_of_noOracle {vc bound : Nat} {g : PNP.OracleCircuit.Gate}
    (hno : ∀ is, g ≠ .oracle is) (hv : g.valid vc bound = true) :
    (PNP.OracleCircuit.encodeGate g).length ≤ 5 + 2 * max vc bound := by
  cases g with
  | falsum => simp [PNP.OracleCircuit.encodeGate]; omega
  | verum => simp [PNP.OracleCircuit.encodeGate]; omega
  | input i =>
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, PNP.OracleCircuit.unary_length]
      have := Nat.le_max_left vc bound
      omega
  | neg i =>
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, PNP.OracleCircuit.unary_length]
      have := Nat.le_max_right vc bound
      omega
  | conj i j =>
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, PNP.OracleCircuit.unary_length]
      have := Nat.le_max_right vc bound
      omega
  | oracle is => exact absurd rfl (hno is)

private theorem emitPureAndFold_noOracle (ws : List Nat) :
    ∀ (acc : Nat) (prev : List PNP.OracleCircuit.Gate),
      (∀ g ∈ prev, ∀ is, g ≠ .oracle is) →
      ∀ g ∈ (emitPureAndFold ws acc prev).1, ∀ is, g ≠ .oracle is := by
  induction ws with
  | nil => intro acc prev h; exact h
  | cons w rest ih =>
      intro acc prev h
      apply ih
      intro g hg is
      rcases List.mem_append.mp hg with hg | hg
      · exact h g hg is
      · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq

private theorem emitPureOrFold_noOracle (ws : List Nat) :
    ∀ (acc : Nat) (prev : List PNP.OracleCircuit.Gate),
      (∀ g ∈ prev, ∀ is, g ≠ .oracle is) →
      ∀ g ∈ (emitPureOrFold ws acc prev).1, ∀ is, g ≠ .oracle is := by
  induction ws with
  | nil => intro acc prev h; exact h
  | cons w rest ih =>
      intro acc prev h
      apply ih
      intro g hg is
      rcases List.mem_append.mp hg with hg | hg
      · exact h g hg is
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> intro heq <;> cases heq

private theorem runPureCompilers_noOracle {n : Nat} (cs : List (AC0Formula n))
    (hsub : ∀ c ∈ cs, ∀ prev, (∀ g ∈ prev, ∀ is, g ≠ .oracle is) →
      ∀ g ∈ (compileAC0ToPureAux c prev).1, ∀ is, g ≠ .oracle is) :
    ∀ prev, (∀ g ∈ prev, ∀ is, g ≠ .oracle is) →
      ∀ g ∈ (runPureCompilers (cs.map compileAC0ToPureAux) prev).1, ∀ is, g ≠ .oracle is := by
  induction cs with
  | nil => intro prev h; exact h
  | cons c rest ih =>
      intro prev h
      simp only [List.map_cons, runPureCompilers]
      exact ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) _
        (hsub c (List.mem_cons_self ..) prev h)

private theorem compileAC0ToPureAux_noOracle {n : Nat} (f : AC0Formula n) :
    ∀ prev, (∀ g ∈ prev, ∀ is, g ≠ .oracle is) →
      ∀ g ∈ (compileAC0ToPureAux f prev).1, ∀ is, g ≠ .oracle is := by
  induction f using AC0Formula.recOnList with
  | hconst b =>
      cases b <;> intro prev h g hg is <;> unfold compileAC0ToPureAux at hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact h g hg is
        · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq
      · rcases List.mem_append.mp hg with hg | hg
        · exact h g hg is
        · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq
  | hlit idx neg =>
      cases neg <;> intro prev h g hg is <;> unfold compileAC0ToPureAux at hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact h g hg is
        · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq
      · rcases List.mem_append.mp hg with hg | hg
        · exact h g hg is
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> intro heq <;> cases heq
  | hand cs ih =>
      intro prev h
      rw [compileAC0ToPureAux_andGate]
      dsimp only
      apply emitPureAndFold_noOracle
      intro g hg is
      rcases List.mem_append.mp hg with hg | hg
      · exact runPureCompilers_noOracle cs ih prev h g hg is
      · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq
  | hor cs ih =>
      intro prev h
      rw [compileAC0ToPureAux_orGate]
      dsimp only
      apply emitPureOrFold_noOracle
      intro g hg is
      rcases List.mem_append.mp hg with hg | hg
      · exact runPureCompilers_noOracle cs ih prev h g hg is
      · rcases List.mem_singleton.mp hg with rfl; intro heq; cases heq

private theorem flatMap_length_le_mul {α β : Type*} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * K) K]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (flatMap_length_le_mul f K xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Exact specification of `ac0FormulaToPureCircuit`: well-formedness, `varCount = n`, exact
pure evaluation agreement on length-`n` words, gate count `≤ 6 * f.size`, and quadratic encoded
bit-length bound `(encode C).length ≤ (n + 6 * f.size + 4) * (2 * n + 12 * f.size + 8)`. -/
theorem ac0FormulaToPureCircuit_spec {n : Nat} (f : AC0Formula n) :
    let C := ac0FormulaToPureCircuit f
    C.WellFormed ∧
    C.varCount = n ∧
    C.gates.length ≤ 6 * f.size ∧
    (PNP.OracleCircuit.encode C).length ≤
      (n + 6 * f.size + 4) * (2 * n + 12 * f.size + 8) ∧
    ∀ x : Word, x.length = n →
      PNP.ConstructiveKarpLipton.evalPure C x = f.eval (wordToVec x) := by
  have h := compileAC0ToPureAux_spec f []
  have hno := compileAC0ToPureAux_noOracle f [] (fun _ hg => by cases hg)
  set C := ac0FormulaToPureCircuit f
  have hwf : C.WellFormed := ⟨h.wire_lt, fun i => h.valid_new i.1 i.2 (Nat.zero_le _)⟩
  have hglen : C.gates.length ≤ 6 * f.size := by
    have hle := h.len_le
    simp only [List.length_nil, Nat.zero_add] at hle
    change (compileAC0ToPureAux f []).1.length ≤ 6 * f.size
    omega
  refine ⟨hwf, rfl, hglen, ?_, h.eval_ok⟩
  have hgate_le : ∀ g ∈ C.gates,
      (PNP.OracleCircuit.encodeGate g).length ≤ 5 + 2 * (n + C.gates.length) := by
    intro g hg
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hv : (C.gates[i]'hi).valid n i = true := hwf.2 ⟨i, hi⟩
    have h1 := encodeGate_len_of_noOracle (hno _ hg) hv
    have hmax : max n i ≤ n + C.gates.length := Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  have hflat := flatMap_length_le_mul PNP.OracleCircuit.encodeGate
    (5 + 2 * (n + C.gates.length)) C.gates hgate_le
  have hcode : (PNP.OracleCircuit.encode C).length =
      (n + 1) + (C.gates.length + 1) + (C.output + 1) +
        (PNP.OracleCircuit.encodeGates C.gates).length := by
    simp [PNP.OracleCircuit.encode, C, ac0FormulaToPureCircuit]
    omega
  have hout : C.output < C.gates.length := hwf.1
  have hflat' : (PNP.OracleCircuit.encodeGates C.gates).length ≤
      C.gates.length * (5 + 2 * (n + C.gates.length)) := hflat
  have hstep1 : (PNP.OracleCircuit.encode C).length ≤
      (n + C.gates.length + 4) * (5 + 2 * (n + C.gates.length)) := by
    have hmul : (n + C.gates.length + 4) * (5 + 2 * (n + C.gates.length)) =
        (n + 4) * (5 + 2 * (n + C.gates.length)) +
          C.gates.length * (5 + 2 * (n + C.gates.length)) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega
    have hhead : (n + 1) + (C.gates.length + 1) + (C.output + 1) ≤
        (n + 4) * (5 + 2 * (n + C.gates.length)) := by
      have h1 : 5 + 2 * (n + C.gates.length) ≥ 5 := by omega
      have h2 : (n + 4) * 5 ≤ (n + 4) * (5 + 2 * (n + C.gates.length)) :=
        Nat.mul_le_mul_left _ h1
      have h3 : 4 * (2 * (n + C.gates.length)) ≤ (n + 4) * (2 * (n + C.gates.length)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (n + 4) * (5 + 2 * (n + C.gates.length)) =
          (n + 4) * 5 + (n + 4) * (2 * (n + C.gates.length)) := Nat.mul_add _ _ _
      omega
    omega
  have hstep2 : (n + C.gates.length + 4) * (5 + 2 * (n + C.gates.length)) ≤
      (n + 6 * f.size + 4) * (2 * n + 12 * f.size + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact hstep1.trans hstep2

/-- **Inclusion `AC⁰ ⊆ P/poly` (`inAC0Pred_implies_inPPoly`):** Every constant-depth polynomial-size
`AC0PredFamily` compiles into polynomial bit-size `PNP.OracleCircuit.Circuit`s, placing `AC⁰`
unconditionally inside `PNP.ConstructiveKarpLipton.InPPoly`. -/
theorem inAC0Pred_implies_inPPoly {L : Word → Bool} (hL : InAC0Pred L) :
    PNP.ConstructiveKarpLipton.InPPoly L := by
  rcases hL with ⟨F, hF⟩
  let deg := max 1 F.sizeDeg
  let M := 6 * F.sizeCoeff + 5
  refine ⟨2 * M * M, 2 * deg, fun n => ?_⟩
  refine ⟨ac0FormulaToPureCircuit (F.form n), ?_, ?_⟩
  · have hspec := ac0FormulaToPureCircuit_spec (F.form n)
    have hpow1 : n + 1 ≤ (n + 1) ^ deg := by
      have := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left 1 F.sizeDeg)
      simpa using this
    have hpow2 : (n + 1) ^ F.sizeDeg ≤ (n + 1) ^ deg :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right 1 F.sizeDeg)
    have hfs : (F.form n).size ≤ F.sizeCoeff * (n + 1) ^ deg :=
      (F.size_le n).trans (Nat.mul_le_mul_left _ hpow2)
    have hA : n + 6 * (F.form n).size + 4 ≤ M * (n + 1) ^ deg := by
      have h1 : 1 ≤ (n + 1) ^ deg := Nat.pow_pos (Nat.succ_pos n)
      have h2 : M * (n + 1) ^ deg =
          6 * F.sizeCoeff * (n + 1) ^ deg + 5 * (n + 1) ^ deg := by
        dsimp only [M]; rw [Nat.add_mul]
      have h3 : 6 * (F.form n).size ≤ 6 * F.sizeCoeff * (n + 1) ^ deg := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 hfs
      omega
    have hB : 2 * n + 12 * (F.form n).size + 8 ≤ 2 * (M * (n + 1) ^ deg) := by omega
    have hprod : (n + 6 * (F.form n).size + 4) * (2 * n + 12 * (F.form n).size + 8) ≤
        (M * (n + 1) ^ deg) * (2 * (M * (n + 1) ^ deg)) :=
      Nat.mul_le_mul hA hB
    have hrhs : (M * (n + 1) ^ deg) * (2 * (M * (n + 1) ^ deg)) =
        2 * M * M * (n + 1) ^ (2 * deg) := by
      rw [show 2 * deg = deg + deg by omega, Nat.pow_add]
      ac_rfl
    exact hspec.2.2.2.1.trans (hprod.trans_eq hrhs)
  · have hspec := ac0FormulaToPureCircuit_spec (F.form n)
    refine ⟨hspec.1, hspec.2.1, fun z hz => ?_⟩
    rw [hspec.2.2.2.2 z hz]
    have hev := hF z
    unfold AC0PredFamily.eval at hev
    rw [hz] at hev
    exact hev

/-- Constructive Shannon lower bound lifted into `AC⁰`: `diagonalHardLang ∉ AC⁰`. -/
theorem diagonalHardLang_not_inAC0Pred :
    ¬ InAC0Pred PNP.ConstructiveKarpLipton.diagonalHardLang :=
  fun h => PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly (inAC0Pred_implies_inPPoly h)

/-- Constructive Shannon lower bound lifted into `NC⁰`: `diagonalHardLang ∉ NC⁰`. -/
theorem diagonalHardLang_not_inNC0Fn :
    ¬ InNC0Fn (fun x => [PNP.ConstructiveKarpLipton.diagonalHardLang x]) := by
  intro h
  apply diagonalHardLang_not_inAC0Pred
  rcases nc0_subset_ac0_fixed h with ⟨F, hFix, hEval⟩
  refine ⟨{
    depthBound := F.depthBound
    sizeCoeff := F.sizeCoeff
    sizeDeg := F.sizeDeg
    form := fun n =>
      if h0 : 0 < F.outBound n then (F.circ n).bits ⟨0, h0⟩ else .const false
    depth_le := fun n => by
      split_ifs with h0
      · exact ((F.circ n).bits_depth_le ⟨0, h0⟩).trans (F.depth_le n)
      · simp
    size_le := fun n => by
      split_ifs with h0
      · exact ((F.circ n).bits_size_le ⟨0, h0⟩).trans (F.size_le n)
      · have h1 : (AC0Formula.const (n := n) false).size ≤ (F.circ n).size := by
          unfold AC0Fn.size; simp only [AC0Formula.size_const]; omega
        exact h1.trans (F.size_le n)
  }, fun x => ?_⟩
  unfold AC0PredFamily.eval
  have h1 := hEval x
  unfold AC0FnFamily.eval at h1
  have hfix_n : F.circ x.length = AC0Fn.ofFixed (F.circ x.length).bits := by
    cases hc : F.circ x.length with
    | mk act bits =>
        unfold AC0Fn.ofFixed; congr 1; funext j
        have h' := hFix x.length j; simpa [hc] using h'
  rw [hfix_n, evalAC0Fn_ofFixed] at h1
  have hout : F.outBound x.length = 1 := by
    have hlen := congrArg List.length h1
    simpa using hlen
  have h0 : 0 < F.outBound x.length := by omega
  simp only [h0, ↓reduceDIte]
  have hget := congrArg (fun l => l.getD 0 false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h0, ↓reduceDIte,
    List.getElem?_cons_zero, Option.getD_some] at hget
  exact hget

/-! ## Section 2: Regular Finite Word Lists Inside Depth-`2` `AC⁰` -/

/-- Exact word-matching conjunction `AC0Formula n` testing `vecToWord x = w` (for `w.length = n`). -/
def eqWordFormula (n : Nat) (w : Word) : AC0Formula n :=
  if h : w.length = n then
    .andGate (List.ofFn fun i : Fin n => .lit i (!(w[i.1]'(by omega))))
  else
    .const false

private theorem eval_eqWordFormula (n : Nat) (w : Word) (x : Word) (hx : x.length = n) :
    (eqWordFormula n w).eval (wordToVec x) = decide (x = w) := by
  unfold eqWordFormula
  split_ifs with hw
  · rw [AC0Formula.eval_andGate]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have hmem : AC0Formula.lit ⟨i, by omega⟩ (!(w[i]'hi2)) ∈
          List.ofFn (fun j : Fin n => AC0Formula.lit j (!(w[j.1]'(by omega)))) :=
        List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩
      have hbi := hall _ hmem
      simp only [AC0Formula.eval_lit, wordToVec, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi1, Option.getD_some] at hbi
      generalize x[i]'hi1 = bx at hbi ⊢
      generalize w[i]'hi2 = bw at hbi ⊢
      cases bx <;> cases bw <;> simp at hbi ⊢
    · rintro rfl c hc
      rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩
      simp only [AC0Formula.eval_lit, wordToVec, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j.1 < x.length), Option.getD_some]
      cases x[j.1]'(by omega) <;> rfl
  · simp only [AC0Formula.eval_const]
    symm
    rw [decide_eq_false_iff_not]
    intro hxw
    exact hw (by rw [← hxw, hx])

private theorem depth_eqWordFormula_le (n : Nat) (w : Word) : (eqWordFormula n w).depth ≤ 1 := by
  unfold eqWordFormula
  split_ifs
  · rw [AC0Formula.depth_andGate]
    have h0 : listNatMax ((List.ofFn fun i : Fin n =>
        AC0Formula.lit i (!(w[i.1]'(by omega)))).map AC0Formula.depth) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
      rcases List.mem_ofFn.mp hc with ⟨_, rfl⟩
      simp
    rw [h0]
  · simp

private theorem size_eqWordFormula_le (n : Nat) (w : Word) :
    (eqWordFormula n w).size ≤ n + 1 := by
  unfold eqWordFormula
  split_ifs
  · rw [AC0Formula.size_andGate]
    have hle := listNatSum_le_length_mul
      (xs := (List.ofFn fun i : Fin n =>
        AC0Formula.lit i (!(w[i.1]'(by omega)))).map AC0Formula.size) (B := 1)
      (fun a ha => by
        rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
        rcases List.mem_ofFn.mp hc with ⟨_, rfl⟩
        simp)
    simp only [List.length_map, List.length_ofFn, Nat.mul_one] at hle
    omega
  · simp

/-- Compiles a finite list of words `words : List Word` into a depth-`≤ 2` DNF `AC0Formula n`
deciding membership `x ∈ words` on length-`n` inputs. -/
def finiteListFormula (words : List Word) (n : Nat) : AC0Formula n :=
  .orGate (words.map (eqWordFormula n))

/-- Every finite word list language (`PNP.FiniteAutomata.decideWord words`) lies in depth-`≤ 2`
linear-size `AC⁰` (`InAC0Pred`). -/
theorem finiteList_inAC0Pred (words : List Word) :
    InAC0Pred (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨{
    depthBound := 2
    sizeCoeff := words.length + 1
    sizeDeg := 1
    form := finiteListFormula words
    depth_le := fun n => by
      unfold finiteListFormula
      rw [AC0Formula.depth_orGate]
      have hmax : listNatMax ((words.map (eqWordFormula n)).map AC0Formula.depth) ≤ 1 := by
        rw [listNatMax_le_iff]
        intro a ha
        rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
        rcases List.mem_map.mp hc with ⟨w, _, rfl⟩
        exact depth_eqWordFormula_le n w
      omega
    size_le := fun n => by
      unfold finiteListFormula
      rw [AC0Formula.size_orGate]
      have hle := listNatSum_le_length_mul
        (xs := (words.map (eqWordFormula n)).map AC0Formula.size) (B := n + 1)
        (fun a ha => by
          rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
          rcases List.mem_map.mp hc with ⟨w, _, rfl⟩
          exact size_eqWordFormula_le n w)
      simp only [List.length_map, Nat.pow_one] at hle ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
  }, fun x => ?_⟩
  unfold AC0PredFamily.eval finiteListFormula
  rw [AC0Formula.eval_orGate]
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hev⟩
    rw [eval_eqWordFormula x.length w x rfl, decide_eq_true_eq] at hev
    rwa [hev]
  · intro hx
    refine ⟨eqWordFormula x.length x, ⟨x, hx, rfl⟩, ?_⟩
    rw [eval_eqWordFormula x.length x x rfl]
    simp

/-- `unitTrueLang` (`{[true]}`) equals `PNP.FiniteAutomata.decideWord [[true]]` and therefore lies
in depth-`≤ 2` `AC⁰`, `P/poly`, and is recognized by `PNP.FiniteAutomata.wordDFA [true]`. -/
theorem unitTrueLang_regular_and_ac0 :
    (∀ x : Word, x ∈ (PNP.FiniteAutomata.wordDFA [true]).accepts ↔ unitTrueLang x = true) ∧
    Language.IsRegular ({x : Word | unitTrueLang x = true} : Language Bool) ∧
    InAC0Pred unitTrueLang ∧
    PNP.ConstructiveKarpLipton.InPPoly unitTrueLang := by
  have hdec : ∀ x : Word, PNP.FiniteAutomata.decideWord [[true]] x = unitTrueLang x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    simp [unitTrueLang]
  have hac0 : InAC0Pred unitTrueLang := by
    rcases finiteList_inAC0Pred [[true]] with ⟨F, hF⟩
    exact ⟨F, fun x => (hF x).trans (hdec x)⟩
  have hreg : Language.IsRegular ({x : Word | unitTrueLang x = true} : Language Bool) := by
    have hset : ({x : Word | unitTrueLang x = true} : Language Bool) =
        {x : Word | x ∈ ([[true]] : List Word)} := by
      ext x; simp [unitTrueLang]
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular [[true]]
  refine ⟨fun x => ?_, hreg, hac0, inAC0Pred_implies_inPPoly hac0⟩
  rw [PNP.FiniteAutomata.wordDFA_accepts]
  simp [unitTrueLang]

/-! ## Section 3: Peano-Free Master Theorem -/

/-- **Peano-Free AAR98 Master Theorem (`aar98_isomorphism_gap_and_sharpness_master`):**
Unites both flagship theorems of Agrawal–Allender–Rudich (1998) — the unconditional `AC⁰`
Cantor–Bernstein Isomorphism Theorem (`aar98_ac0_cantor_bernstein_isomorphism`), bounded-depth
lifting (`aar98_ac0_isomorphism_of_bounded_chain_red`), quadratic-stretch `O(log log n)` chain
depth (`aar98_quad_stretch_chain_length_le_loglog`), the `AC⁰ → NC⁰` Gap Theorem on block-parity-
paddable sets (`aar98_ac0_to_nc0_gap_theorem`), and the unconditional Berman–Hartmanis theorem in
`AC⁰` (`aar98_all_ac0_complete_paddable_sets_ac0_isomorphic`) — with all three sharpness contrasts
and all four executable `decide` witnesses, with zero dependence on Peano consistency. -/
theorem aar98_isomorphism_gap_and_sharpness_master :
    -- (1) Flagship Theorem 1a: Unconditional `AC⁰` Cantor–Bernstein Isomorphism (projection-inv):
    (∀ {A B : Word → Bool} (P : CBPair) (Sg Sf : ProjInvSpec),
      InAC0Fn P.f → InAC0Fn P.g →
      (∀ w, P.gInv w = Sg.eval w) → (∀ w, P.fInv w = Sf.eval w) →
      (∀ x, A x = B (P.f x)) → (∀ y, B y = A (P.g y)) → IsAC0Isomorphic A B) ∧
    -- (2) Flagship Theorem 1b: Bounded-depth `AC⁰`-invertible Cantor–Bernstein Isomorphism:
    (∀ {A B : Word → Bool} (P : CBPair) (K : Nat),
      InAC0Fn P.f → InAC0Fn P.g → InAC0Fn P.fInv → InAC0Fn P.gInv →
      (∀ x, P.chainLenA x ≤ K) → (∀ y, P.chainLenB y ≤ K) →
      (∀ x, A x = B (P.f x)) → (∀ y, B y = A (P.g y)) → IsAC0Isomorphic A B) ∧
    -- (3) Flagship Theorem 1c: Quadratic-stretch `O(log log n)` ancestor-chain bound:
    (∀ (P : CBPair),
      (∀ x, 2 ≤ x.length → x.length ^ 2 ≤ (P.f x).length) →
      (∀ y, 2 ≤ y.length → y.length ^ 2 ≤ (P.g y).length) →
      ∀ side w, P.chainLen side w ≤ Nat.log 2 (Nat.log 2 w.length) + 3) ∧
    -- (4) Flagship Theorem 2a: `AC⁰ → NC⁰` Gap Theorem on block-parity-paddable sets:
    (∀ {A B : Word → Bool}, HasBlockParitySelfRed A → IsAC0FixedRed A B → IsNC0Red A B) ∧
    -- (5) Flagship Theorem 2b: Unconditional Berman–Hartmanis Isomorphism in `AC⁰`:
    (∀ {A B : Word → Bool}, IsAC0ProjPaddable A → IsAC0ProjPaddable B →
      IsAC0FixedRed A B → IsAC0FixedRed B A → IsAC0Isomorphic A B) ∧
    -- (6) Sharpness Contrast 1: `NC⁰ ⊊ AC⁰` unconditionally (`OR_n` & `PARITY_n`):
    ((∀ {n m d : Nat} (C : NC0Fn n m), C.depth ≤ d → 2 ^ d < n → ∀ j : Fin m,
      (∃ x : Fin n → Bool, (C.bits j).eval x ≠ orVec x) ∧
      (∃ x : Fin n → Bool, (C.bits j).eval x ≠ parityVec x)) ∧
     InAC0Pred orLang ∧ ¬ InNC0Fn (fun x => [orLang x])) ∧
    -- (7) Sharpness Contrast 2: Chain-parity escapes `AC⁰` & non-`AC⁰`-invertible `NC⁰` bijection:
    (¬ InAC0Pred chainParitySteps ∧
     ¬ InAC0Pred (fun w => decide (parityStepPair.chainLenA w % 2 = 1)) ∧
     Function.Bijective adjXor ∧ InNC0Fn adjXor ∧ ¬ IsAC0Invertible adjXor) ∧
    -- (8) Sharpness Contrast 3: Paddability is essential (`{1^n}` separates `≤_m^{AC⁰}` & `≤_m^{NC⁰}`):
    (IsAC0FixedRed allOnesLang unitTrueLang ∧ ¬ IsNC0Red allOnesLang unitTrueLang ∧
     ¬ Nonempty (HasBlockParitySelfRed allOnesLang)) ∧
    -- (9) Executable `decide` Witnesses (all 4):
    ((∀ x : Fin 8, witnessCBBwd8 (witnessCBFwd8 x) = x) ∧
     (witnessNC0Or5.depth = 2 ∧ witnessNC0Or5.support.card = 4) ∧
     (numFree witnessRestr6 = 2 ∧ witnessCollapsedNC0.depth = 1) ∧
     (quadChainDepth 10 256 = 3 ∧ log2Fuel 10 (log2Fuel 10 256) = 3)) :=
  ⟨fun P Sg Sf hf hg hSg hSf hAB hBA =>
      aar98_ac0_cantor_bernstein_isomorphism P Sg Sf hf hg hSg hSf hAB hBA,
   fun P K hf hg hfI hgI hA hB hAB hBA =>
      aar98_ac0_isomorphism_of_bounded_chain_red P K hf hg hfI hgI hAB hBA hA hB,
   fun P hf2 hg2 side w => aar98_quad_stretch_chain_length_le_loglog P hf2 hg2 side w,
   fun hBP hRed => aar98_ac0_to_nc0_gap_theorem hBP hRed,
   fun hPA hPB hAB hBA => aar98_all_ac0_complete_paddable_sets_ac0_isomorphic hPA hPB hAB hBA,
   ⟨aar98_nc0_cannot_compute_or_or_parity.1,
    aar98_nc0_cannot_compute_or_or_parity.2.1,
    aar98_nc0_cannot_compute_or_or_parity.2.2.2.1⟩,
   ⟨aar98_parity_chain_escapes_ac0.2.1,
    aar98_parity_chain_escapes_ac0.2.2.1,
    aar98_parity_chain_escapes_ac0.2.2.2.1,
    aar98_parity_chain_escapes_ac0.2.2.2.2.1,
    aar98_parity_chain_escapes_ac0.2.2.2.2.2⟩,
   ⟨aar98_non_paddable_separates_ac0_nc0_red.1,
    aar98_non_paddable_separates_ac0_nc0_red.2.2.1,
    aar98_non_paddable_separates_ac0_nc0_red.2.2.2.1⟩,
   ⟨aar98_witness_cb_bijection_fin8.2.2.2.2.1,
    ⟨aar98_witness_nc0_or5_separation.1, aar98_witness_nc0_or5_separation.2.1⟩,
    ⟨aar98_witness_restriction_collapse.2.1, aar98_witness_restriction_collapse.2.2.1⟩,
    ⟨aar98_witness_quad_stretch_depth.2.2.2.2.2.2.1,
     aar98_witness_quad_stretch_depth.2.2.2.2.2.2.2.2.1⟩⟩⟩

/-! ## Section 4: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.AC0ParityLowerBound`):** Connects `PARITY ∈ P ∩ NP \ AC⁰` directly with
AAR98's chain-parity obstruction, `parityBool`'s block-parity `AC⁰ → NC⁰` gap collapse, and the
unconditional hierarchy `NC⁰ ⊊ AC⁰ ⊊ P` (witnessed by `orLang ∈ AC⁰ \ NC⁰` and
`parityWord ∈ (P ∩ NP) \ AC⁰`). -/
theorem aar98_bridge_ac0_parity_lower_bound :
    PNP.SATCertificate.InP PNP.AC0ParityLowerBound.parityWord ∧
    PNP.SATCertificate.InNP PNP.AC0ParityLowerBound.parityWord ∧
    ¬ InAC0Pred PNP.AC0ParityLowerBound.parityWord ∧
    ¬ InAC0Pred chainParitySteps ∧
    (∀ B : Word → Bool, IsAC0FixedRed parityBool B → IsNC0Red parityBool B) ∧
    (InAC0Pred orLang ∧ ¬ InNC0Fn (fun x => [orLang x])) ∧
    (Function.Bijective adjXor ∧ InNC0Fn adjXor ∧ ¬ IsAC0Invertible adjXor) :=
  ⟨PNP.AC0ParityLowerBound.parityWord_inP,
   PNP.AC0ParityLowerBound.parityWord_inNP,
   parityWord_not_inAC0Pred,
   chainParitySteps_not_inAC0Pred,
   fun _ hRed => aar98_ac0_to_nc0_gap_theorem hasBlockParitySelfRed_parity hRed,
   ⟨orLang_inAC0Pred, orLang_not_inNC0Fn⟩,
   ⟨adjXor_bijective, adjXor_inNC0Fn, adjXor_not_ac0Invertible⟩⟩

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):** Connects our constant-depth `AC⁰`/`NC⁰` circuit
model directly to `PNP.OracleCircuit.Circuit` and `PNP.ConstructiveKarpLipton.InPPoly`:
1. `∀ L, InAC0Pred L → InPPoly L` (via `ac0FormulaToPureCircuit`);
2. `∀ L, SATCertificate.InP L → InPPoly L`;
3. `InPPoly orLang ∧ InPPoly parityWord`;
4. `diagonalHardLang` escapes `InPPoly`, `InAC0Pred`, and `InNC0Fn` simultaneously. -/
theorem aar98_bridge_constructive_karp_lipton :
    (∀ L : Word → Bool, InAC0Pred L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    PNP.ConstructiveKarpLipton.InPPoly orLang ∧
    PNP.ConstructiveKarpLipton.InPPoly PNP.AC0ParityLowerBound.parityWord ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬ InAC0Pred PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬ InNC0Fn (fun x => [PNP.ConstructiveKarpLipton.diagonalHardLang x]) :=
  ⟨fun _ h => inAC0Pred_implies_inPPoly h,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   inAC0Pred_implies_inPPoly orLang_inAC0Pred,
   PNP.ConstructiveKarpLipton.inP_implies_inPPoly PNP.AC0ParityLowerBound.parityWord_inP,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   diagonalHardLang_not_inAC0Pred,
   diagonalHardLang_not_inNC0Fn⟩

/-- **Bridge 3 (`PNP.FiniteAutomata`):** Connects regular finite-word-list DFAs with constant-depth
`AC⁰` and `P/poly`: every `PNP.FiniteAutomata.decideWord words` is simultaneously regular, in
depth-`≤ 2` `AC⁰`, and in `P/poly`; `unitTrueLang` (`{[true]}`) is regular and separates
`IsAC0FixedRed allOnesLang unitTrueLang` from `¬ IsNC0Red allOnesLang unitTrueLang`; and
`diagonal_language_regular` holds unconditionally. -/
theorem aar98_bridge_finite_automata :
    (∀ words : List Word,
      Language.IsRegular ({x : Word | x ∈ words} : Language Bool) ∧
      InAC0Pred (PNP.FiniteAutomata.decideWord words) ∧
      PNP.ConstructiveKarpLipton.InPPoly (PNP.FiniteAutomata.decideWord words)) ∧
    (Language.IsRegular ({x : Word | unitTrueLang x = true} : Language Bool) ∧
      InAC0Pred unitTrueLang ∧
      IsAC0FixedRed allOnesLang unitTrueLang ∧
      ¬ IsNC0Red allOnesLang unitTrueLang) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({x : Word | PNP.FiniteDiagonal.language run p x = true} : Language Bool)) :=
  ⟨fun words =>
      ⟨PNP.FiniteAutomata.list_language_regular words,
       finiteList_inAC0Pred words,
       inAC0Pred_implies_inPPoly (finiteList_inAC0Pred words)⟩,
   ⟨unitTrueLang_regular_and_ac0.2.1,
    unitTrueLang_regular_and_ac0.2.2.1,
    allOnesLang_ac0FixedRed_unitTrueLang,
    allOnesLang_not_nc0Red_unitTrueLang⟩,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects the constant-depth circuit separation
`NC⁰ ⊊ AC⁰ ⊆ P/poly` and `PARITY ∈ P ∩ NP \ AC⁰` with the Chandra–Kozen–Stockmeyer alternating
class identities `ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`, and `TQBF ∈ DSPACE`,
situating AAR98's `AC⁰`-isomorphism and `AC⁰ → NC⁰` gap theorems for `NP`/`PSPACE`/`EXP`-complete
paddable sets inside the full complexity hierarchy. -/
theorem aar98_bridge_cks_aptime_eq_pspace :
    -- Constant-depth vs. uniform polynomial separation:
    (InAC0Pred orLang ∧ ¬ InNC0Fn (fun x => [orLang x]) ∧
      PNP.SATCertificate.InP PNP.AC0ParityLowerBound.parityWord ∧
      PNP.SATCertificate.InNP PNP.AC0ParityLowerBound.parityWord ∧
      ¬ InAC0Pred PNP.AC0ParityLowerBound.parityWord) ∧
    -- `APTIME = PSPACE` two-way simulation & `APTIME` complement closure:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- `TQBF ∈ DSPACE` via path replay:
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    -- `ALOGSPACE ⊆ P` & `APSPACE ⊆ EXPTIME` simulation witnesses:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
          (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c : ℕ),
          ∀ x : List Bool,
            L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (c * Nat.log 2 x.length + c)).card)) := by
  refine ⟨⟨orLang_inAC0Pred, orLang_not_inNC0Fn,
    PNP.AC0ParityLowerBound.parityWord_inP, PNP.AC0ParityLowerBound.parityWord_inNP,
    parityWord_not_inAC0Pred⟩,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
    ⟨fun L hL => ?_, fun L hL => ?_⟩⟩
  · rcases PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval hL with ⟨Q, Γ, M, k, _, hM⟩
    exact ⟨Q, Γ, M, k, fun x => (hM x).1⟩
  · rcases PNP.CKSAPTimeEqPSPACETheorem.alogspace_subset_p_fixpoint hL with
      ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, _, hM⟩
    exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, fun x => (hM x).1⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Peano-Isolated):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
the unified atlas, uniting the AAR98 `AC⁰` Cantor–Bernstein Isomorphism Theorem, the `AC⁰ → NC⁰`
Gap Theorem on paddable sets, and `NC⁰ ⊊ AC⁰` sharpness with:
1. Active-variable SAT equivalence and constructive Shannon lower bound `diagonalHardLang ∉ P/poly`
   (the non-hierarchy conjuncts of `unconditional_constructive_separations_choice_free`);
2. Relativization vs. non-extensional tableau compilation, Razborov–Rudich natural proofs vs.
   anti-largeness, indirect-diagonalization quartic tableau ceiling, and Williams/meta-complexity
   thresholds (`four_barrier_and_escape_route_synthesis`). -/
theorem aar98_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- AAR98 core isomorphism, gap, and `NC⁰ ⊊ AC⁰` sharpness:
    ((∀ {A B : Word → Bool} (P : CBPair) (Sg Sf : ProjInvSpec),
        InAC0Fn P.f → InAC0Fn P.g →
        (∀ w, P.gInv w = Sg.eval w) → (∀ w, P.fInv w = Sf.eval w) →
        (∀ x, A x = B (P.f x)) → (∀ y, B y = A (P.g y)) → IsAC0Isomorphic A B) ∧
     (∀ {A B : Word → Bool}, HasBlockParitySelfRed A → IsAC0FixedRed A B → IsNC0Red A B) ∧
     (InAC0Pred orLang ∧ ¬ InNC0Fn (fun x => [orLang x]))) ∧
    -- Constructive `Classical.choice`-free separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier & escape-route synthesis from `GrandBarrierSynthesis`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun P Sg Sf hf hg hSg hSf hAB hBA =>
            aar98_ac0_cantor_bernstein_isomorphism P Sg Sf hf hg hSg hSf hAB hBA,
          fun hBP hRed => aar98_ac0_to_nc0_gap_theorem hBP hRed,
          ⟨orLang_inAC0Pred, orLang_not_inNC0Fn⟩⟩,
         ⟨hcf.1, hcf.2.1⟩,
         ⟨⟨hfb.1.1.1, hfb.1.1.2.2.2.2.2.2⟩,
          hfb.2.1.1,
          hfb.2.2.1.1,
          hfb.2.2.2.1⟩⟩

/-! ## Section 5: Unified Atlas Theorem -/

/-- **Unified Agrawal–Allender–Rudich (1998) Atlas (`ac0_isomorphism_gap_aar98_atlas`):**
Top-level theorem combining the Peano-free AAR98 master theorem (Flagship Theorems 1 & 2, all 3
sharpness contrasts, and all 4 kernel-checked `decide` witnesses) with all five live repository
bridges (`PNP.AC0ParityLowerBound`, `PNP.ConstructiveKarpLipton`, `PNP.FiniteAutomata`,
`PNP.CKSAPTimeEqPSPACETheorem`, and the Peano-isolated `PNP.GrandBarrierSynthesis` bridge). -/
theorem ac0_isomorphism_gap_aar98_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) AAR98 Flagship Isomorphism, Gap, & Berman–Hartmanis in `AC⁰`:
    ((∀ {A B : Word → Bool} (P : CBPair) (Sg Sf : ProjInvSpec),
        InAC0Fn P.f → InAC0Fn P.g →
        (∀ w, P.gInv w = Sg.eval w) → (∀ w, P.fInv w = Sf.eval w) →
        (∀ x, A x = B (P.f x)) → (∀ y, B y = A (P.g y)) → IsAC0Isomorphic A B) ∧
     (∀ {A B : Word → Bool}, HasBlockParitySelfRed A → IsAC0FixedRed A B → IsNC0Red A B) ∧
     (∀ {A B : Word → Bool}, IsAC0ProjPaddable A → IsAC0ProjPaddable B →
        IsAC0FixedRed A B → IsAC0FixedRed B A → IsAC0Isomorphic A B)) ∧
    -- (2) Sharpness & Executable Witnesses:
    ((InAC0Pred orLang ∧ ¬ InNC0Fn (fun x => [orLang x])) ∧
     (¬ InAC0Pred chainParitySteps ∧ ¬ IsAC0Invertible adjXor) ∧
     (IsAC0FixedRed allOnesLang unitTrueLang ∧ ¬ IsNC0Red allOnesLang unitTrueLang) ∧
     ((∀ x : Fin 8, witnessCBBwd8 (witnessCBFwd8 x) = x) ∧
      witnessNC0Or5.support.card = 4 ∧
      numFree witnessRestr6 = 2 ∧
      quadChainDepth 10 256 = 3)) ∧
    -- (3) Five Live Public `PNP` Bridges:
    --   Bridge 1 (`AC0ParityLowerBound`):
    ((PNP.SATCertificate.InP PNP.AC0ParityLowerBound.parityWord ∧
      ¬ InAC0Pred PNP.AC0ParityLowerBound.parityWord) ∧
    --   Bridge 2 (`ConstructiveKarpLipton`):
     ((∀ L : Word → Bool, InAC0Pred L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
      ¬ InAC0Pred PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    --   Bridge 3 (`FiniteAutomata`):
     (∀ words : List Word,
        Language.IsRegular ({x : Word | x ∈ words} : Language Bool) ∧
        InAC0Pred (PNP.FiniteAutomata.decideWord words)) ∧
    --   Bridge 4 (`CKSAPTimeEqPSPACETheorem`):
     ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    --   Bridge 5 (`GrandBarrierSynthesis`):
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hm := aar98_isomorphism_gap_and_sharpness_master
  have hb1 := aar98_bridge_ac0_parity_lower_bound
  have hb2 := aar98_bridge_constructive_karp_lipton
  have hb3 := aar98_bridge_finite_automata
  have hb4 := aar98_bridge_cks_aptime_eq_pspace
  have hb5 := aar98_bridge_grand_barrier_synthesis
  exact ⟨⟨hm.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
         ⟨⟨hm.2.2.2.2.2.1.2.1, hm.2.2.2.2.2.1.2.2⟩,
          ⟨hm.2.2.2.2.2.2.1.1, hm.2.2.2.2.2.2.1.2.2.2.2⟩,
          ⟨hm.2.2.2.2.2.2.2.1.1, hm.2.2.2.2.2.2.2.1.2.1⟩,
          ⟨hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1.2,
           hm.2.2.2.2.2.2.2.2.2.2.1.1, hm.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
         ⟨⟨hb1.1, hb1.2.2.1⟩,
          ⟨hb2.1, hb2.2.2.2.2.2.1⟩,
          fun words => ⟨(hb3.1 words).1, (hb3.1 words).2.1⟩,
          ⟨hb4.2.1.1, hb4.2.2.1⟩,
          ⟨hb5.2.1.2, hb5.2.2.1.2⟩⟩⟩

end PNP.AC0IsomorphismGapAAR98Atlas
