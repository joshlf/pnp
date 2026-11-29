import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.TreeCPDensityCore
import PNP.TreeCPVsDAGCP
import PNP.MonotoneNCHierarchyCore
import PNP.PyramidPebblingAndDARTCore

/-!
# The Raz–McKenzie (`1997`/`1999`) Query-to-Communication Lifting Theorem

This module proves the full Raz–McKenzie (*FOCS 1997*, pp. 234–243; *Combinatorica*
19(3):403–435, 1999) structured `DART` / query-to-Karchmer–Wigderson communication lifting
theorem over the pyramid pebbling search problem `pebIndCNF h (M^5)` and lifted monotone
generation function `pyrGenEval h (M^5)`.

## Main Results

- `pebIndCNF_binComm_depth_lb`: every deterministic binary communication protocol solving the
  falsified-clause search problem of `pebIndCNF h (M^5)` (`4 ≤ h`, `256 * tri h ≤ M`) has
  depth at least `(h - 1) * Nat.log 2 M / 2` (`(h - 1) * Nat.log 2 M ≤ 2 * P.depth`).
- `razMcKenzie_kw_pyrGen_depth_lb`: every deterministic monotone `KWProtocol` for
  `pyrGenEval h (M^5)` satisfies `(h - 1) * Nat.log 2 M ≤ 2 * π.depth`.
- `razMcKenzie_monoFormula_pyrGen_depth_lb`: every `MonoFormula` computing `pyrGenEval h (M^5)`
  has depth satisfying `(h - 1) * Nat.log 2 M ≤ 2 * φ.depth`.
- `razMcKenzie_monotoneCircuit_pyrGen_depth_lb`: every well-formed `MonotoneCircuit` computing
  `pyrGenEval h (M^5)` has longest-path DAG depth satisfying
  `(h - 1) * Nat.log 2 M ≤ 2 * circuitDepth C`.
- `razMcKenzie_lifted_kw_lifting`: tight characterization of `pyrGenEval h (M^5)` matching
  the `O(h · log M)` circuit upper bound from `pyrGenCircuit_spec` against the
  `Ω(h · log M)` lifting lower bound and `pebPyrCNF` decision-tree hardness.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazMcKenzieLiftingTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP (indCombXY)
open PNP.MonotoneNCHierarchyCore
open PNP.PyramidPebblingAndDARTCore

/-! ## Section 1: Well-Founded DART Walk Contradiction & `pebIndCNF` Lifting -/

/-- Well-founded DART walk contradiction: no `DARTState` can exist when
`2 * (t + P.depth) < (h - 1) * Nat.log 2 M`. -/
theorem dart_walk_contra (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M) :
    ∀ (d t : Nat)
      (P : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
        (Clause (2 * tri h * M ^ 5)))
      (I : List (Fin (tri h))) (α : XDom (tri h) (M ^ 5)) (ρ : Fin (tri h) → Bool)
      (A : List (XDom (tri h) (M ^ 5))) (B : List (YDom (tri h) (M ^ 5))),
      P.depth ≤ d →
      DARTState h M hh hM t P I α ρ A B →
      2 * (t + P.depth) < (h - 1) * Nat.log 2 M →
      False
  | 0, t, P, I, α, ρ, A, B, hd, hstate, _ => by
      have hN1 : 1 ≤ tri h := tri_pos (by omega)
      have hM1 : 1 ≤ M := by omega
      have hM2 : 2 ≤ M := by omega
      have hm : 1 ≤ M ^ 5 := Nat.pow_pos hM1
      have hAne : A ≠ [] := by
        intro hnil
        have hlen0 := hstate.a_large
        rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
        have : 0 < M ^ (5 * tri h - 4 * I.length) := Nat.pow_pos hM1
        omega
      have hBne : B ≠ [] := by
        intro hnil
        have hlen0 := hstate.b_large
        rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
        have hpos_yf := yFiber_length_pos I hstate.ind_nodup α ρ
        omega
      cases P with
      | leaf C =>
          obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
          obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B hBne
          have hCsol := hstate.solves x₀ hx₀ y₀ hy₀
          dsimp only [BinCommProtocol.eval] at hCsol
          have hnoBase : ∀ D ∈ pebPyrCNF h (by omega),
              ¬ clauseFalsifiedBy D (fun v => if v ∈ I then some (ρ v) else none) :=
            fun D hD => not_clauseFalsified_of_hasDTBool_false hstate.no_short_dt D hD
          obtain ⟨x, hxA, y, hyB, hsat⟩ := pebIndCNF_leaf_contradiction (by omega) hm hM2
            I α ρ A B hAne hBne hstate.a_fixed hstate.a_dense hstate.b_sub hnoBase C hCsol.1
          have hfal := (hstate.solves x hxA y hyB).2
          dsimp only [BinCommProtocol.eval] at hfal
          rw [hsat] at hfal
          cases hfal
      | alice _ _ _ =>
          dsimp only [BinCommProtocol.depth] at hd
          omega
      | bob _ _ _ =>
          dsimp only [BinCommProtocol.depth] at hd
          omega
  | d + 1, t, P, I, α, ρ, A, B, hd, hstate, hbudget => by
      by_cases hP0 : P.depth = 0
      · exact dart_walk_contra h M hh hM 0 t P I α ρ A B (by omega) hstate hbudget
      · have hpos : 0 < P.depth := Nat.pos_of_ne_zero hP0
        have hstep_budget : 2 * (t + 1) < (h - 1) * Nat.log 2 M := by omega
        obtain ⟨P', I', α', ρ', A', B', hlt_dep, hnext⟩ :=
          dart_step_preservation hh hM hstate hpos hstep_budget
        have hP'd : P'.depth ≤ d := by omega
        have hnext_budget : 2 * ((t + 1) + P'.depth) < (h - 1) * Nat.log 2 M := by omega
        exact dart_walk_contra h M hh hM d (t + 1) P' I' α' ρ' A' B' hP'd hnext hnext_budget

/-- Binary communication complexity lower bound for `pebIndCNF h (M^5)`: every deterministic
protocol solving the search problem requires depth at least `(h - 1) * Nat.log 2 M / 2`
(`(h - 1) * Nat.log 2 M ≤ 2 * P.depth`). -/
theorem pebIndCNF_binComm_depth_lb (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (P : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
      (Clause (2 * tri h * M ^ 5)))
    (hsolv : ∀ x y,
      P.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
      (P.eval x y).eval (indCombXY (tri h) (M ^ 5)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false) :
    (h - 1) * Nat.log 2 M ≤ 2 * P.depth := by
  by_contra hlt
  have hbudget : 2 * (0 + P.depth) < (h - 1) * Nat.log 2 M := by omega
  have hinit := dart_init_state h M hh hM P hsolv
  exact dart_walk_contra h M hh hM P.depth 0 P _ _ _ _ _ (Nat.le_refl _) hinit hbudget

/-! ## Section 2: Raz–McKenzie Lifting on `PyrGen(h, M^5)` -/

/-- Monotone Karchmer–Wigderson lower bound for `pyrGenEval h (M^5)`: any `KWProtocol`
computing the monotone KW relation of `pyrGenEval h (M^5)` has depth satisfying
`(h - 1) * Nat.log 2 M ≤ 2 * π.depth`. -/
theorem razMcKenzie_kw_pyrGen_depth_lb (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (π : KWProtocol (pyrGenVars h (M ^ 5)))
    (hsol : π.SolvesMonoKW (pyrGenEval h (M ^ 5) (by omega)
      (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)))) :
    (h - 1) * Nat.log 2 M ≤ 2 * π.depth := by
  have hm : 1 ≤ M ^ 5 := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  let P := kwProtocol_to_binComm h (M ^ 5) (by omega) hm π
  have hPsolv := kwProtocol_to_binComm_solves h (M ^ 5) (by omega) hm π hsol
  have hlb := pebIndCNF_binComm_depth_lb h M hh hM P hPsolv
  simpa [P, kwProtocol_to_binComm_depth h (M ^ 5) (by omega) hm π] using hlb

/-- Monotone formula depth lower bound for `pyrGenEval h (M^5)`: every `MonoFormula`
computing `pyrGenEval h (M^5)` has depth satisfying `(h - 1) * Nat.log 2 M ≤ 2 * φ.depth`. -/
theorem razMcKenzie_monoFormula_pyrGen_depth_lb (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (φ : MonoFormula (pyrGenVars h (M ^ 5)))
    (hcomp : ∀ z : Assignment (pyrGenVars h (M ^ 5)),
      φ.eval z = pyrGenEval h (M ^ 5) (by omega)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) z) :
    (h - 1) * Nat.log 2 M ≤ 2 * φ.depth := by
  have hm : 1 ≤ M ^ 5 := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  have hvars : 0 < pyrGenVars h (M ^ 5) := pyrGenVars_pos (by omega) hm
  obtain ⟨π, hπ_dep, hπ_sol⟩ :=
    (kw_monotone_depth_iff hvars (pyrGenEval h (M ^ 5) (by omega) hm) φ.depth).mpr
      ⟨φ, Nat.le_refl _, hcomp⟩
  have hlb := razMcKenzie_kw_pyrGen_depth_lb h M hh hM π hπ_sol
  omega

/-- Monotone circuit DAG-depth lower bound for `pyrGenEval h (M^5)`: every well-formed
`MonotoneCircuit` computing `pyrGenEval h (M^5)` has `circuitDepth C` satisfying
`(h - 1) * Nat.log 2 M ≤ 2 * circuitDepth C`. -/
theorem razMcKenzie_monotoneCircuit_pyrGen_depth_lb (h M : Nat) (hh : 4 ≤ h)
    (hM : 256 * tri h ≤ M) (C : MonotoneCircuit (pyrGenVars h (M ^ 5)))
    (hcomp : ComputesMonoFn C (pyrGenEval h (M ^ 5) (by omega)
      (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)))) :
    (h - 1) * Nat.log 2 M ≤ 2 * circuitDepth C := by
  have hm : 1 ≤ M ^ 5 := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  have hvars : 0 < pyrGenVars h (M ^ 5) := pyrGenVars_pos (by omega) hm
  obtain ⟨π, hπ_dep, hπ_sol⟩ := monotoneCircuit_to_kwProtocol hvars C hcomp.1
  have hπ_sol' : π.SolvesMonoKW (pyrGenEval h (M ^ 5) (by omega) hm) := by
    intro x y hx hy
    have hx' : C.eval x = true := by rw [hcomp.2 x]; exact hx
    have hy' : (fun z => !C.eval z) y = true := by
      dsimp only at hy ⊢; rw [hcomp.2 y]; exact hy
    exact hπ_sol x y hx' hy'
  have hlb := razMcKenzie_kw_pyrGen_depth_lb h M hh hM π hπ_sol'
  omega

/-! ## Section 3: Packaged Query-to-KW Lifting Theorem & Circuit Tightness -/

/-- Packaged Raz–McKenzie structured query-to-KW lifting theorem for `PyrGen(h, M^5)`:
pairs the `pebPyrCNF` decision-tree query hardness (`hasDTBool = false` at budget `h - 2`),
the `O(h · log M)` polynomial-size `MonotoneCircuit` upper bound (`pyrGenCircuit_spec`), and
the tight `Ω(h · log M)` monotone circuit, formula, and `KWProtocol` lower bounds. -/
theorem razMcKenzie_lifted_kw_lifting (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M) :
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    let C0 := pyrGenCircuit h m (by omega) hm
    hasDTBool (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) = false ∧
    ComputesMonoFn C0 (pyrGenEval h m (by omega) hm) ∧
    C0.size ≤ 3 * tri (h - 1) * m ^ 3 + 2 * m ∧
    circuitDepth C0 ≤
      (h - 1) * (Nat.log 2 (m ^ 2 + 1) + 3) + (Nat.log 2 (m + 1) + 2) ∧
    (∀ π : KWProtocol (pyrGenVars h m),
      π.SolvesMonoKW (pyrGenEval h m (by omega) hm) →
      (h - 1) * Nat.log 2 M ≤ 2 * π.depth) ∧
    (∀ φ : MonoFormula (pyrGenVars h m),
      (∀ z, φ.eval z = pyrGenEval h m (by omega) hm z) →
      (h - 1) * Nat.log 2 M ≤ 2 * φ.depth) ∧
    (∀ C : MonotoneCircuit (pyrGenVars h m),
      ComputesMonoFn C (pyrGenEval h m (by omega) hm) →
      (h - 1) * Nat.log 2 M ≤ 2 * circuitDepth C) := by
  have hm : 1 ≤ M ^ 5 := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨hWF, hev, hsz, hdep⟩ := pyrGenCircuit_spec h (M ^ 5) (by omega) hm
  refine ⟨pebPyrCNF_no_short_dt h (by omega), ⟨hWF, hev⟩, hsz, hdep, ?_, ?_, ?_⟩
  · intro π hπ; exact razMcKenzie_kw_pyrGen_depth_lb h M hh hM π hπ
  · intro φ hφ; exact razMcKenzie_monoFormula_pyrGen_depth_lb h M hh hM φ hφ
  · intro C hC; exact razMcKenzie_monotoneCircuit_pyrGen_depth_lb h M hh hM C hC

end PNP.RazMcKenzieLiftingTheorem
