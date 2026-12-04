/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS72RegexWithSquaringCore
import PNP.MS72ExpSpaceTableauEncodingCore
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.ObliviousTMCircuitPF79Atlas
import PNP.GrandBarrierSynthesis

/-!
# Regular Expressions with Squaring and `EXPSPACE`-Completeness: Meyer–Stockmeyer (1972) Atlas

This module integrates the four-part formalization of A. R. Meyer and L. J. Stockmeyer,
*The equivalence problem for regular expressions with squaring requires exponential space*,
*13th Annual Symposium on Switching and Automata Theory (SWAT 1972)*, pp. 125–129 (1972),
`doi:10.1109/swat.1972.29`, with four live modules in the repository:

1. **Bridge 1 — `PSPACE` (`QBF` & Squaring-Free `RegExp`) vs. `EXPSPACE` (`SqRegex`)
   (`ms72_pspace_qbf_vs_expspace_sqregex_bridge`):**
   connects `PNP.SelfReduciblePSPACE` (`passesQBFLocalTests_iff_correct`,
   `no_uniform_qbf_collapsing_solver`) with the `PSPACE`-completeness of squaring-free regular
   expression universality (`ms72_plain_regex_univ_pspace_complete`) and the `EXPSPACE` jump
   triggered by adding a single squaring operator (`ms72_sqregex_univ_expspace_complete`,
   `ms72_iterSquare_succinctness_gap`).
2. **Bridge 2 — `EXPSPACE` Regex Compression vs. `SAT` Time–Space Tableau Tradeoffs
   (`ms72_expspace_vs_sat_timespace_bridge`):**
   contrasts the exponential compression of `2^k`-width space tableaux via `SqRegex` squaring
   against the quartic $\Theta(T^4)$ unary Cook–Levin tableau bounds and indirect-diagonalization
   exponent ceilings of `PNP.SATTimeSpaceTradeoff` (`quartic_tseitin_tableau`,
   `compileTableauWord_quartic_lower_bound`, `indirect_diag_ceiling_barrier`,
   `indirect_diag_barrier_model`).
3. **Bridge 3 — Space-Bounded Computation Tableaux and Oblivious Multi-Tape Circuits
   (`ms72_tableau_vs_oblivious_circuit_bridge`):**
   links the deterministic 3-cell local window encoding of `ExpSpaceTM` computation histories
   (`trace_shift_eq_localNext`, `ms72_nonAcceptRegex_univ_iff_not_accepts`) with the
   Pippenger–Fischer oblivious multi-tape TM-to-circuit compilation of
   `PNP.ObliviousTMCircuitPF79Atlas` (`pippenger_fischer_atlas`, `multitape_polytime_in_ppoly`).
4. **Bridge 4 — Grand Complexity Atlas Synthesis
   (`ms72_grand_complexity_atlas_bridge`, `meyer_stockmeyer_1972_atlas`):**
   situates Meyer–Stockmeyer's unconditional `EXPSPACE`-completeness, exponential succinctness
   separation, concrete non-vacuity witnesses, and space-hierarchy collapse refutation alongside
   `PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`).

## Honest Scope & Follow-Up Boundaries

- **Reduction model:** the Meyer–Stockmeyer compilers `nonAcceptRegex` and `nonAcceptPlainRegex`
  are explicit, constructively characterized AST transformations with proved polynomial AST-size
  upper bounds (`O(k² · |Σ|⁴ + |x| · |Σ|)` with squaring; `O(L · |Σ|⁴)` without squaring) over
  deterministic single-tape fixed-width `ExpSpaceTM Q Γ` machines. Compiling the AST builders
  themselves into log-space tape-transducer transition tables is the standard unformalized step.
- **Upper-bound model:** `savitchUnivCheck` and `savitchEquivCheck` are executable deterministic
  Savitch midpoint-reachability deciders with exact language equivalence and explicit stack-frame
  bit accounting (`3 * N * (N + 1)` bits: `O(|e|²)` for `RegExp`, `O(4 ^ |e|)` for `SqRegex`).
- **Hierarchy interface:** `poly_eventually_lt_two_pow` is proved unconditionally, while the
  diagonalization separation `PSPACE ⊊ EXPSPACE` (`space_hierarchy_pspace_ne_expspace`,
  `ms72_sqregex_univ_outside_pspace`) is factored cleanly through `UniversalSpaceSim` (an
  indexed universal space-bounded simulator interface).
- **Non-elementary extension (distinct follow-up):** adding complementation (`¬E`) alongside
  concatenation and union (star-free / extended regular expressions, Stockmeyer 1974) yields a
  non-elementary $\mathrm{Tower}(n)$ space lower bound, which is outside the squaring-only
  `EXPSPACE`-completeness theorem formalized here.
-/

namespace PNP.RegexSquaringExpSpaceMS72Atlas

open PNP.MS72RegexWithSquaringCore
open PNP.MS72ExpSpaceTableauEncodingCore
open PNP.MS72RegexSquaringExpSpaceTheorem
open PNP.SelfReduciblePSPACE
open PNP.SATTimeSpaceTradeoff
open PNP.ObliviousTMCircuitPF79Atlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to `PNP.SelfReduciblePSPACE` (`PSPACE` vs. `EXPSPACE`) -/

/-- **Bridge 1 (`SelfReduciblePSPACE`):** contrasts the `PSPACE` regime — self-reducible `QBF`
(`passesQBFLocalTests_iff_correct`, uniform oracle refutation `no_uniform_qbf_collapsing_solver`)
and squaring-free regular expression universality (`ms72_plain_regex_univ_pspace_complete`) —
against the exponential jump to `EXPSPACE`-completeness caused by adding `square`
(`ms72_sqregex_univ_expspace_complete`, `ms72_iterSquare_succinctness_gap`). -/
theorem ms72_pspace_qbf_vs_expspace_sqregex_bridge :
    -- (1) Self-reducible `QBF` local-test characterization and uniform-oracle barrier:
    ((∀ run : BoundedQBFCandidate,
        (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool, QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleQBF.Sat A x)) ∧
    -- (2) Squaring-free `RegExp` universality is `PSPACE`-complete (`O(|e|²)` Savitch bits):
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e : RegExp α),
        (savitchUnivCheck (toNFA e) = true ↔ PlainRegexUniversality e) ∧
          savitchSpaceBits (toNFA e).numStates ≤ 12 * e.size ^ 2 + 6 * e.size) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f : List Γ → RegExp A) (C D : ℕ),
          (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ PlainRegexUniversality (f x)))) ∧
    -- (3) Adding squaring lifts universality to `EXPSPACE`-completeness (`O(4^|e|)` Savitch bits)
    --     with an unconditional `k + 1` vs `2^k` succinctness separation:
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e : SqRegex α),
        (savitchUnivCheck (toNFA (expandSq e)) = true ↔ SqRegexUniversality e) ∧
          savitchSpaceBits (toNFA (expandSq e)).numStates ≤ 18 * 4 ^ e.size) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f : List Γ → SqRegex A) (C D : ℕ),
          (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ SqRegexUniversality (f x))) ∧
      (∀ (k : ℕ),
        let a0 : Fin 2 := ⟨0, by omega⟩
        (iterSquare k (.char a0)).size = k + 1 ∧
          (iterSquare k (.char a0)).lang = {List.replicate (2 ^ k) a0} ∧
          ∀ r : RegExp (Fin 2), r.lang = (iterSquare k (.char a0)).lang → 2 ^ k ≤ r.size)) :=
  ⟨⟨passesQBFLocalTests_iff_correct, no_uniform_qbf_collapsing_solver⟩,
   ms72_plain_regex_univ_pspace_complete,
   ⟨ms72_sqregex_univ_expspace_complete.1,
    ms72_sqregex_univ_expspace_complete.2,
    ms72_concrete_exponential_compression⟩⟩

/-! ## Section 2: Bridge to `PNP.SATTimeSpaceTradeoff` (Tableau Compression vs. `SAT` Tradeoffs) -/

/-- **Bridge 2 (`SATTimeSpaceTradeoff`):** contrasts the Meyer–Stockmeyer polynomial-size `SqRegex`
encoding of `2^k`-wide computation tableaux (and polynomial-vs-exponential domination
`poly_eventually_lt_two_pow`) against the tight $\Theta(T^4)$ unary Cook–Levin `SAT` tableau bounds
and the finite-round indirect-diagonalization ceiling (`c ≥ 2`) for `SAT`. -/
theorem ms72_expspace_vs_sat_timespace_bridge :
    -- (1) Meyer–Stockmeyer `SqRegex` equivalence is `EXPSPACE`-complete and polynomials are
    --     eventually strictly dominated by `2 ^ n`:
    ((∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f₁ f₂ : List Γ → SqRegex A) (C D : ℕ),
          (∀ x : List Γ, (f₁ x).size + (f₂ x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ SqRegexEquivalence (f₁ x) (f₂ x))) ∧
      (∀ c d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n + 1) ^ d < 2 ^ n)) ∧
    -- (2) Unary Cook–Levin `SAT` tableaux obey tight `Θ(T^4)` upper and lower bounds:
    (∀ (p : BinaryMachine.Program) (x : SATTimeSpaceTradeoff.Word) (m T : Nat),
      (SATCertificate.compileTableauWord p x m T).length ≤
        1630000 * (p.length + 1) ^ 4 * (T + x.length + m + 2) ^ 4 ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    -- (3) Indirect-diagonalization time–space barrier model satisfies `SAT ∈ DTIME_SPACE(n^2, O(1))`:
    ((∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      SATInDTIMESpace barrierModel 2 0) :=
  ⟨⟨ms72_sqregex_equiv_expspace_complete.2, poly_eventually_lt_two_pow⟩,
   fun p x m T =>
     ⟨(quartic_tseitin_tableau p x m T).2.1,
      (compileTableauWord_quartic_lower_bound p x m T).2⟩,
   ⟨fun D c ε a₀ hD hc hε ha =>
      let h := indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    indirect_diag_barrier_model⟩⟩

/-! ## Section 3: Bridge to `PNP.ObliviousTMCircuitPF79Atlas` (TM Tableaux & Oblivious Circuits) -/

/-- **Bridge 3 (`ObliviousTMCircuitPF79Atlas`):** juxtaposes the two Turing-machine tableau
compilation paradigms formalized in the repository:
1. **Local 3-cell window tableau compilation (`ExpSpaceTM` → `SqRegex`):** every `2^k`-space
   computation trace obeys `trace_shift_eq_localNext` and compiles into a polynomial-size `SqRegex`
   whose universality holds iff `M` does not accept `x` in space `2^k`.
2. **Oblivious circuit compilation (`MultiTapeTM` → `OracleCircuit`):** Pippenger–Fischer's
   `O(T log T)` oblivious simulation and circuit compilation placing polynomial-time multi-tape
   machines in `InPPoly`. -/
theorem ms72_tableau_vs_oblivious_circuit_bridge :
    -- (1) Deterministic 3-cell local window transition law and bidirectional `SqRegex` compiler:
    ((∀ {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L) (x : List Γ) {p : ℕ},
        1 ≤ p →
        M.trace hL x (p + (L + 1)) =
          M.localNext (M.trace hL x (p - 1)) (M.trace hL x p) (M.trace hL x (p + 1))) ∧
      (∀ {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
        (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ), x.length ≤ 2 ^ k →
        ((nonAcceptRegex M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k)))) ∧
    -- (2) Pippenger–Fischer multi-tape oblivious `O(T log T)` circuits and `P ⊆ P/poly`:
    (∀ {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : PippengerFischerObliviousTMCore.MultiTapeTM k Q Γ) (T : ℕ → ℕ)
      (L : OracleCircuit.Word → Bool) (c e : ℕ),
      (∀ n, T n ≤ c * (n + 1) ^ e) →
      (∀ x, L x = M.accepts x (T x.length)) →
      ConstructiveKarpLipton.InPPoly L) :=
  ⟨⟨fun M _ hL x _ hp => M.trace_shift_eq_localNext hL x hp,
    fun M x k hx => ms72_nonAcceptRegex_univ_iff_not_accepts M x k hx⟩,
   fun M T L c e hT hL => multitape_polytime_in_ppoly M T L c e hT hL⟩

/-! ## Section 4: Bridge to `PNP.GrandBarrierSynthesis` and Unified MS72 Atlas -/

/-- **Bridge 4 (`GrandBarrierSynthesis`):** situates the unconditional Meyer–Stockmeyer (1972)
`EXPSPACE`-completeness, squaring succinctness separation, and `UniversalSpaceSim` collapse
refutation alongside the repository's constructive circuit-lower-bound core
(`diagonalHardLang ∉ P/poly`, Kannan `Σ₃^p` and single-language `Σ₂^p` lower bounds). -/
theorem ms72_grand_complexity_atlas_bridge :
    -- (1) Constructive non-uniform and uniform circuit lower bounds from `GrandBarrierSynthesis`:
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        KannanTheorem.InPolySigma3 (KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
            (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    -- (2) Meyer–Stockmeyer `EXPSPACE`-completeness of `SqRegex` universality and equivalence:
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e : SqRegex α),
        (savitchUnivCheck (toNFA (expandSq e)) = true ↔ SqRegexUniversality e) ∧
          savitchSpaceBits (toNFA (expandSq e)).numStates ≤ 18 * 4 ^ e.size) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f₁ f₂ : List Γ → SqRegex A) (C D : ℕ),
          (∀ x : List Γ, (f₁ x).size + (f₂ x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ SqRegexEquivalence (f₁ x) (f₂ x)))) ∧
    -- (3) Space-hierarchy separation (`PSPACE ⊊ EXPSPACE` and `SqRegexUniversality ∉ PSPACE`)
    --     under any universal space-bounded simulator `U : UniversalSpaceSim`:
    (∀ U : UniversalSpaceSim,
      InExpSpace U.diagLang ∧ ¬ InPSpace U.diagLang ∧
        ¬ (∀ (A : Type) [Fintype A] [DecidableEq A] (f : List Bool → SqRegex A) (C D : ℕ),
            (∀ x : List Bool, (f x).size ≤ C * (x.length + 1) ^ D) →
            InPSpace (fun x => SqRegexUniversality (f x)))) :=
  ⟨⟨unconditional_constructive_separations_choice_free.2.1,
    unconditional_constructive_separations_choice_free.2.2.1⟩,
   ⟨ms72_sqregex_univ_expspace_complete.1,
    ms72_sqregex_equiv_expspace_complete.2⟩,
   fun U =>
     let h := space_hierarchy_pspace_ne_expspace U
     ⟨h.1, h.2, ms72_sqregex_univ_outside_pspace U⟩⟩

/-- **Meyer–Stockmeyer (1972) Master Atlas (`meyer_stockmeyer_1972_atlas`):**
collects all five pillars of the formalization in a single kernel-checked conjunction:
1. `SqRegex` universality is `EXPSPACE`-complete (`ms72_sqregex_univ_expspace_complete`).
2. `SqRegex` equivalence is `EXPSPACE`-complete (`ms72_sqregex_equiv_expspace_complete`).
3. Ordinary squaring-free `RegExp` universality and equivalence are `PSPACE`-complete
   (`ms72_plain_regex_univ_pspace_complete`, `ms72_plain_regex_equiv_pspace_complete`).
4. Exponential succinctness gap `k + 1` vs `2 ^ k` (`ms72_concrete_exponential_compression`).
5. Concrete `k = 2` (`L = 4`) non-vacuity witnesses (`flipFirstBitTM` and `moveRightAcceptTM`). -/
theorem meyer_stockmeyer_1972_atlas :
    -- Pillar 1: `SqRegex` universality `EXPSPACE`-completeness
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e : SqRegex α),
        (savitchUnivCheck (toNFA (expandSq e)) = true ↔ SqRegexUniversality e) ∧
          savitchSpaceBits (toNFA (expandSq e)).numStates ≤ 18 * 4 ^ e.size) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f : List Γ → SqRegex A) (C D : ℕ),
          (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ SqRegexUniversality (f x)))) ∧
    -- Pillar 2: `SqRegex` equivalence `EXPSPACE`-completeness
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e₁ e₂ : SqRegex α),
        (savitchEquivCheck (toNFA (expandSq e₁)) (toNFA (expandSq e₂)) = true ↔
            SqRegexEquivalence e₁ e₂) ∧
          savitchPairSpaceBits (toNFA (expandSq e₁)).numStates (toNFA (expandSq e₂)).numStates ≤
            18 * (2 ^ e₁.size + 2 ^ e₂.size) ^ 2) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f₁ f₂ : List Γ → SqRegex A) (C D : ℕ),
          (∀ x : List Γ, (f₁ x).size + (f₂ x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ SqRegexEquivalence (f₁ x) (f₂ x)))) ∧
    -- Pillar 3: Squaring-free `RegExp` universality `PSPACE`-completeness
    ((∀ (α : Type) [Fintype α] [DecidableEq α] (e : RegExp α),
        (savitchUnivCheck (toNFA e) = true ↔ PlainRegexUniversality e) ∧
          savitchSpaceBits (toNFA e).numStates ≤ 12 * e.size ^ 2 + 6 * e.size) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
        ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
          (f : List Γ → RegExp A) (C D : ℕ),
          (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
          (∀ x : List Γ, L x ↔ PlainRegexUniversality (f x)))) ∧
    -- Pillar 4: Unconditional `k + 1` vs `2 ^ k` succinctness separation
    (∀ k : ℕ,
      let a0 : Fin 2 := ⟨0, by omega⟩
      (iterSquare k (.char a0)).size = k + 1 ∧
        (iterSquare k (.char a0)).lang = {List.replicate (2 ^ k) a0} ∧
        ∀ r : RegExp (Fin 2), r.lang = (iterSquare k (.char a0)).lang → 2 ^ k ≤ r.size) ∧
    -- Pillar 5: Concrete `k = 2` non-vacuity witnesses (`flipFirstBitTM` & `moveRightAcceptTM`)
    ((let eYes := nonAcceptRegexWith bin3Chars flipFirstBitTM [true, false] 2
      let eNo := nonAcceptRegexWith bin3Chars flipFirstBitTM [false, true] 2
      let wAcc := flipFirstBitTM.historyWord (by omega : 0 < 4) [true, false] 1
      wAcc.length = 11 ∧ wAcc ∉ eYes.lang ∧ eYes.lang ≠ Set.univ ∧
        eNo.lang = Set.univ ∧ eYes.size ≤ 100000) ∧
      (let e := nonAcceptRegexWith bin3Chars moveRightAcceptTM [false, true] 2
       let wAcc := moveRightAcceptTM.historyWord (by omega : 0 < 4) [false, true] 2
       wAcc.length = 16 ∧ wAcc ∉ e.lang ∧ e.lang ≠ Set.univ)) :=
  ⟨ms72_sqregex_univ_expspace_complete,
   ms72_sqregex_equiv_expspace_complete,
   ms72_plain_regex_univ_pspace_complete,
   ms72_concrete_exponential_compression,
   ⟨ms72_concrete_flipFirstBit_k2_witness, ms72_concrete_moveRight_k2_witness⟩⟩

end PNP.RegexSquaringExpSpaceMS72Atlas
