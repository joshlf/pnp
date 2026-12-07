import PNP.SATCertificate
import PNP.SATPerturbation
import PNP.ComputableTableCompiler
import PNP.ConstructiveKarpLipton
import PNP.WhiteBoxTableauDiagonal
import PNP.BinaryCrossingLowerBound
import PNP.SATTimeSpaceTradeoff
import PNP.KannanTheorem
import PNP.EasyWitnessWilliamsBridge
import PNP.NaturalProofsBarrier
import PNP.CoNPQuestionsAndKPT
import PNP.UniformSATRefuter
import PNP.WindowCollapseAndMetaComplexity
import PNP.BinarySubroutineComposition
import PNP.OracleCounterexample
import PNP.AbstractBehavioralSwitch
import PNP.Pi2AdviceVsSigma2Uniform
import PNP.SelfReduciblePSPACE
import PNP.TFNPUniversalQ4
import PNP.UnextractableInvariants

/-!
# Cross-Module Barrier Synthesis and `¬InP satWord` Equivalences

This module assembles results from across the repository into three unified
capstones without introducing custom axioms or claiming a resolution of
unrelativized `InP satWord`:

1. **Capstone 1 — Unconditional Separations & Proof-Theoretic Conservativity
   (`unconditional_constructive_separations_choice_free`,
   `unconditional_proved_separations_and_conservativity_panorama`):**
   Separates the strictly `Classical.choice`-free constructive core (verified in
   `[propext, Quot.sound]`: active-variable SAT equivalence, constructive Shannon
   non-uniform lower bound `diagonalHardLang ∉ P/poly`, uniform `Σ₃^p` circuit
   lower bound, and single-language constructive Kannan `Σ₂^p` infinitely-often
   lower bound) from the full classical panorama (linear `|x| + 1` finite-table
   `BinaryMachine` compilation, subexponential $2^{\lfloor\sqrt{2N}\rfloor}$
   active-variable SAT, `BinaryMachine` crossing-sequence lower bounds, uniform
   Friedman $\Pi_2^0$ conservativity, `ClassLevelPolyAdvice` $\Sigma_2^0$
   unextractability, syntactic `PPP^O` search-problem separation, $k$-induction
   invariants, and `QBF`-collapsing oracle non-uniformity).
2. **Capstone 2 — Seven-Way `¬InP satWord` Equivalence:**
   Establishes a 7-way equivalence between `¬InP satWord`, `¬satExists.Evalb ![]`,
   `HasComputableBound satCheck`, `ComputablePred (Correct satCheck)`, uniform
   SAT refutation (`UniformSATRefuter`), infinite-error horizon
   (`WindowCollapseAndMetaComplexity`), and unbounded-length local defects
   `hasLocalDefect w xs = true`, proved via an explicit linear-time
   `BinaryMachine` tautology-padding subroutine (`padTautPreClean` /
   `padTautProg`).
3. **Capstone 3 — Four-Barrier & Escape-Route Synthesis:**
   Unites relativization (`OracleCounterexample`) vs. non-extensional tableau
   compilation (`compileTableauWord_non_extensional`), Razborov–Rudich natural
   proofs (`NaturalProofsBarrier`) vs. anti-large usefulness
   (`firstHardTable_useful_yet_anti_large`), indirect-diagonalization time-space
   tradeoffs ($\Theta(T^4)$ / $c^* < 2$), and Williams / meta-complexity
   thresholds.

**Scope boundary.** Every capstone here packages previously proved unconditional
separations, conditional equivalences, and barrier results; unrelativized
`P vs NP` remains open.
-/

namespace PNP.GrandBarrierSynthesis

open PNP.FiniteSearch (Formula)
open PNP.ClockedSearch (Executes)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Alias avoiding parser precedence issues on `(expr)[i]?`, reducing directly to `p[i]?`. -/
@[simp] def progAt (p : BinaryMachine.Program) (i : Nat) : Option (List BinaryMachine.Instruction) :=
  p[i]?

/-! ## Capstone 1: Unconditional Separations & Conservativity Panorama -/

/-- **Constructive Core (`Classical.choice`-free `[propext, Quot.sound]`):**
Constructive circuit lower bounds and active-variable SAT equivalence that avoid `Classical.choice`
and `LEM` entirely (verified strictly in `[propext, Quot.sound]`). -/
theorem unconditional_constructive_separations_choice_free :
    -- (1) Active-variable SAT equivalence (`C2.T`):
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    -- (2) Constructive Shannon non-uniform lower bound (`B1a`):
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (3) Constructive `Σ₃^p` uniform circuit lower bound (`B2.T`):
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    -- (4) Constructive single-language `Σ₂^p` Kannan infinitely-often lower bound (`B4.C`):
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
      ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) :=
  ⟨fun f => PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat f,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.KannanTheorem.b2t_sigma3_circuit_lower_bound,
   PNP.KannanTheorem.constructive_single_kannan_io_theorem⟩

/-- **Capstone 1 (`unconditional_proved_separations_and_conservativity_panorama`):**
Full unconditional panorama uniting the `[propext, Quot.sound]` constructive core
(`unconditional_constructive_separations_choice_free`) with finite-table `|x|+1` compilation,
subexponential $2^{\lfloor\sqrt{2N}\rfloor}$ active-variable SAT, `BinaryMachine` crossing-sequence
lower bounds (`C1`), uniform `Friedman Π₂⁰` conservativity & `Peano`/`Heyting` phase transitions
(`Pi2AdviceVsSigma2Uniform`, `TFNPUniversalQ4`, `UnextractableInvariants`, `AbstractBehavioralSwitch`),
and `QBF`-collapsing oracle non-uniformity (`SelfReduciblePSPACE`). -/
theorem unconditional_proved_separations_and_conservativity_panorama
    [Entailment.Consistent Peano] :
    -- Constructive `[propext, Quot.sound]` core (`B1a`, `B2.T`, `B4.C`) + upper-bound companions:
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ c k : Nat,
          PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
          ∀ n ≥ 2 ^ (c + k + 5),
            ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
        (∀ c k : Nat,
          PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
          ∀ N₀ : Nat,
            let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
            N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
              ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
                (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
      (∀ (ws : List Word) (input : Word) (fuel : Nat), input.length + 1 ≤ fuel →
        BinaryMachine.evalCode (PNP.ComputableTableCompiler.computableTableCode ws) input fuel =
          some (decide (input ∈ ws))) ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f ∧
        SATCertificate.satWord (SATCertificate.encodeFormula f) =
          PNP.WhiteBoxTableauDiagonal.satActiveVars f ∧
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) ≤
            2 ^ Nat.sqrt (2 * (SATCertificate.encodeFormula f).length))) ∧
    -- Physical `BinaryMachine` lower bounds on `SATCertificate.satWord` (`C1`):
    ((¬∃ (p : BinaryMachine.Program) (c : Nat),
        ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 0) =
          some (SATCertificate.satWord x)) ∧
      (¬∃ (p : BinaryMachine.Program) (c : Nat),
        ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 1) =
          some (SATCertificate.satWord x)) ∧
      (¬∃ (p : BinaryMachine.Program) (c : Nat),
        ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
          some (SATCertificate.satWord x))) ∧
    -- Uniform `Friedman Π₂⁰` conservativity vs `Σ₂⁰` `ClassLevelPolyAdvice` unextractability:
    ((∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
      (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
      (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
      (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
    -- Syntactic `PPP^O` `TFNP_Q4` vs `¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3`:
    (PNP.TFNPUniversalQ4.TFNP_Q4 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬PNP.TFNPUniversalQ4.TFNP_Q1 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬PNP.TFNPUniversalQ4.TFNP_Q2 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬PNP.TFNPUniversalQ4.TFNP_Q3 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    -- `k`-induction phase transition & `QBF` collapsing-oracle refutation:
    ((∀ k : Nat, Peano ⊬
        PNP.UnextractableInvariants.kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) ∧
      ¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hcore := unconditional_constructive_separations_choice_free
  have hadv := PNP.Pi2AdviceVsSigma2Uniform.classLevelPolyAdvice_separation
  have htfnp := PNP.TFNPUniversalQ4.tfnp_headline_separation
  have hminv := PNP.UnextractableInvariants.mInv_invariant_phase_transition
  refine ⟨⟨⟨hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩,
      fun ws input fuel hf => PNP.ComputableTableCompiler.computableTableCode_correct ws input fuel hf,
      fun f => let h := PNP.WhiteBoxTableauDiagonal.subexponential_active_var_sat_nat_sqrt f
        ⟨h.1, h.2.1, h.2.2.2⟩⟩,
    ⟨PNP.BinaryCrossingLowerBound.not_constant_time_satWord,
      PNP.BinaryCrossingLowerBound.not_linear_time_satWord,
      PNP.BinaryCrossingLowerBound.not_nlogn_time_satWord⟩,
    ⟨fun R hR => PNP.Pi2AdviceVsSigma2Uniform.friedman_pi2_conservativity R hR,
      hadv.2.1, hadv.2.2.1, hadv.2.2.2.2.2.1⟩,
    ⟨htfnp.2.2.2.1, htfnp.2.2.2.2.2.1, htfnp.2.2.2.2.2.2.1, htfnp.2.2.2.2.2.2.2.1⟩,
    ⟨hminv.2.2.2.2.1, PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Capstone 2: Seven-Way `¬InP satWord` Equivalence (`BinaryMachine` Tautology-Pad Reduction) -/

/-- Tautological variable-free prefix formula `¬^{2N₀ + 1} ⊥` (`sat = true`, body length `4*N₀ + 4`). -/
def iterNeg : Nat → {n : Nat} → Formula n → Formula n
  | 0, _, f => f
  | k + 1, _, f => .neg (iterNeg k f)

/-- Variable-free tautology `¬^{2N₀ + 1} ⊥` of encoded body length `4*N₀ + 4`,
used to pad any encoded formula past a target length `N₀` while preserving
satisfiability. -/
def tautFormula (N₀ : Nat) : Formula 0 :=
  iterNeg (2 * N₀ + 1) .falsum

/-- `tautFormula N₀` is always satisfiable (an odd number of negations applied
to `⊥`). -/
theorem sat_tautFormula (N₀ : Nat) : PNP.FiniteSearch.sat (tautFormula N₀) = true := by
  have heven : ∀ k : Nat, PNP.FiniteSearch.sat (iterNeg (2 * k) (.falsum : Formula 0)) = false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by clear * -; omega]
        simp only [iterNeg, PNP.FiniteSearch.sat, PNP.FiniteSearch.Formula.eval, Bool.not_not] at ih ⊢
        exact ih
  dsimp only [tautFormula]
  have hk := heven N₀
  simp only [iterNeg, PNP.FiniteSearch.sat, PNP.FiniteSearch.Formula.eval] at hk ⊢
  rw [hk]; rfl

/-- Binary body encoding of `tautFormula N₀` under `SATCertificate.encodeBody`. -/
def tautBody (N₀ : Nat) : Word :=
  SATCertificate.encodeBody (tautFormula N₀)

/-- Prefix bits `[true, false] ++ encodeBody (tautFormula N₀)` spliced into `encodeBody (.conj _ _)`. -/
def tautBits (N₀ : Nat) : Word :=
  [true, false] ++ tautBody N₀

/-- Length lower bound: the spliced tautology prefix `tautBits N₀` adds at least
`N₀` bits to any encoded formula. -/
theorem tautBits_length_ge (N₀ : Nat) : N₀ ≤ (tautBits N₀).length := by
  have hlen : ∀ (k : Nat) (f : Formula 0),
      2 * k + (SATCertificate.encodeBody f).length = (SATCertificate.encodeBody (iterNeg k f)).length := by
    intro k f
    induction k with
    | zero => exact Nat.zero_add _
    | succ k ih =>
        simp only [iterNeg, SATCertificate.encodeBody, List.length_cons, List.length_nil,
          List.length_append] at ih ⊢
        clear * - ih; omega
  have h1 := hlen (2 * N₀ + 1) .falsum
  simp only [tautBits, tautBody, tautFormula, List.length_append, List.length_cons,
    List.length_nil] at h1 ⊢
  clear * - h1; omega

/-- Single-bit rightward body-shifter block (`6` states per inserted bit). -/
def shiftBitBlock (bit : Bool) (nextOnNone : Nat) (base : Nat) : BinaryMachine.Program :=
  let s1 := base + 1
  let s2 := base + 2
  let s3 := base + 3
  let s4 := base + 4
  let s5 := base + 5
  let firstCarry := if bit then s3 else s1
  [ [(firstCarry, 2), (firstCarry, 2), (firstCarry, 2)],
    [(s5, 4), (s2, 4), (s4, 4)],
    [(s1, 2), (s1, 2), (s1, 2)],
    [(s5, 5), (s2, 5), (s4, 5)],
    [(s3, 2), (s3, 2), (s3, 2)],
    [(nextOnNone, 3), (s5, 1), (s5, 1)] ]

/-- Sequentially inserts `bits` immediately right of the `none` marker, returning to `doneState`
with the `none` marker and left tape `l` completely intact. -/
def shiftInsertProg : Word → Nat → Nat → BinaryMachine.Program
  | [], _, _ => []
  | [b], base, doneState => shiftBitBlock b doneState base
  | b :: bs, base, doneState =>
      shiftBitBlock b (base + 6) base ++ shiftInsertProg bs (base + 6) doneState

/-- Each single-bit shifter block occupies exactly 6 states. -/
@[simp] theorem shiftBitBlock_length (bit : Bool) (nextOnNone base : Nat) :
    (shiftBitBlock bit nextOnNone base).length = 6 := rfl

/-- `shiftInsertProg bits` occupies exactly `6 * bits.length` states. -/
@[simp] theorem shiftInsertProg_length (bits : Word) (base doneState : Nat) :
    (shiftInsertProg bits base doneState).length = 6 * bits.length := by
  induction bits generalizing base with
  | nil => rfl
  | cons b bs ih =>
      cases bs with
      | nil => rfl
      | cons b2 bs2 =>
          simp only [shiftInsertProg, List.length_append, shiftBitBlock_length, ih,
            List.length_cons]
          clear * -; omega

/-- Clean indexed `padTautPreClean N₀` (`length = 7 + 12 * L`):
- `0`: start (`none ↦ haltFalse(6)`, `some false ↦ (baseZero, 3)`, `some true ↦ (1, 3)`)
- `1`: step right off cell `0` `none` marker (`any ↦ (2, 2)`)
- `2`: `n > 0` scan right across `true^{n-1}` until `some false` (`none ↦ haltFalse(6)`, `some false ↦ (baseSucc, 3)`, `some true ↦ (2, 2)`)
- `3`: `exitZero`: write `some false`, jump to `preLen` (`7 + 12*L`)
- `4`: `exitSucc`: write `some false`, jump to `exitRewind(5)`
- `5`: `exitRewind`: step `left` over `true^{n-1}` until cell `0` (`none`), write `some true` -> `preLen`
- `6`: `haltFalse`: `[(0,0),(0,0),(0,0)]`
- `7 .. 6 + 6*L`: `shiftInsertProg bits 7 3`
- `7 + 6*L .. 6 + 12*L`: `shiftInsertProg bits (7 + 6*L) 4` -/
def padTautPreClean (N₀ : Nat) : BinaryMachine.Program :=
  let L := (tautBits N₀).length
  let bits := (tautBits N₀).reverse
  let baseZero := 7
  let baseSucc := 7 + 6 * L
  let preLen := 7 + 12 * L
  let p0 : BinaryMachine.Program :=
    [ [(6, 4), (baseZero, 3), (1, 3)],
      [(2, 2), (2, 2), (2, 2)],
      [(6, 4), (baseSucc, 3), (2, 2)],
      [(preLen, 4), (preLen, 4), (preLen, 4)],
      [(5, 4), (5, 4), (5, 4)],
      [(preLen, 5), (5, 1), (5, 1)],
      [(0, 0), (0, 0), (0, 0)] ]
  p0 ++ shiftInsertProg bits baseZero 3 ++ shiftInsertProg bits baseSucc 4

/-- Exact state count of `padTautPreClean N₀`: `7 + 12 * (tautBits N₀).length`. -/
@[simp] theorem padTautPreClean_length (N₀ : Nat) :
    (padTautPreClean N₀).length = 7 + 12 * (tautBits N₀).length := by
  simp only [padTautPreClean, List.length_append, List.length_cons, List.length_nil,
    shiftInsertProg_length, List.length_reverse]
  omega

/-- Combined `BinaryMachine` program that splices `tautBits N₀` into the encoded
formula body (making its length at least `N₀`) and then runs `pMain`. -/
def padTautProg (N₀ : Nat) (pMain : BinaryMachine.Program) : BinaryMachine.Program :=
  PNP.BinarySubroutineComposition.linked (padTautPreClean N₀) pMain []

private theorem executes_trans {α : Type} {step : α → Option α} {a b c : α} {t₁ t₂ : Nat}
    (h₁ : Executes step a t₁ b) (h₂ : Executes step b t₂ c) :
    Executes step a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => rw [Nat.zero_add]; exact h₂
  | next hs _ ih => rw [Nat.add_right_comm]; exact Executes.next hs (ih h₂)

private theorem step_of_row {p : BinaryMachine.Program} {q : Nat}
    {row : List BinaryMachine.Instruction} {l : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol}
    {r : List BinaryMachine.Symbol} {next op : Nat} {t' : BinaryMachine.TapeData}
    (hq : p[q]? = some row)
    (hi : row[Encodable.encode s]? = some (next, op))
    (ha : BinaryMachine.action op (l, s, r) = some t')
    (hn : next < p.length) :
    BinaryMachine.step p (q, l, s, r) = some (next, t') := by
  simp only [BinaryMachine.step, BinaryMachine.lookup, hq, hi, Option.bind_some, hn, ↓reduceIte, ha, Option.map_some]

private theorem step_shiftBitBlock {prog : BinaryMachine.Program} {bit : Bool} {nextOnNone base : Nat}
    (hsub : ∀ j < 6, prog[base + j]? = progAt (shiftBitBlock bit nextOnNone base) j)
    {j : Nat} (hj : j < 6) {l : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol}
    {r : List BinaryMachine.Symbol} {next op : Nat} {t' : BinaryMachine.TapeData}
    (hi : let row := (progAt (shiftBitBlock bit nextOnNone base) j).getD []
      row[Encodable.encode s]? = some (next, op))
    (ha : BinaryMachine.action op (l, s, r) = some t')
    (hn : next < prog.length) :
    BinaryMachine.step prog (base + j, l, s, r) = some (next, t') := by
  have hrow := hsub j hj
  simp only [progAt] at hrow hi
  cases hbl : progAt (shiftBitBlock bit nextOnNone base) j with
  | none =>
      have hnone : j < (shiftBitBlock bit nextOnNone base).length := hj
      simp only [progAt, List.getElem?_eq_none_iff] at hbl
      clear * - hnone hbl; omega
  | some row =>
      simp only [progAt] at hbl
      rw [hbl] at hrow
      rw [hbl, Option.getD_some] at hi
      exact step_of_row hrow hi ha hn

private theorem getElem?_padTautPreClean_lt (N₀ : Nat) (q : Nat) (hq : q < 7) :
    progAt (padTautPreClean N₀) q =
      progAt [ [(6, 4), (7, 3), (1, 3)],
         [(2, 2), (2, 2), (2, 2)],
         [(6, 4), (7 + 6 * (tautBits N₀).length, 3), (2, 2)],
         [(7 + 12 * (tautBits N₀).length, 4), (7 + 12 * (tautBits N₀).length, 4),
           (7 + 12 * (tautBits N₀).length, 4)],
         [(5, 4), (5, 4), (5, 4)],
         [(7 + 12 * (tautBits N₀).length, 5), (5, 1), (5, 1)],
         [(0, 0), (0, 0), (0, 0)] ] q := by
  simp only [progAt]; unfold padTautPreClean
  rw [List.append_assoc, List.getElem?_append_left (by simp only [List.length_cons, List.length_nil]; exact hq)]

private theorem getElem?_shiftInsertProg (bits : Word) (base doneState : Nat)
    (k j : Nat) (hk : k < bits.length) (hj : j < 6) :
    progAt (shiftInsertProg bits base doneState) (6 * k + j) =
      (let next := if k + 1 = bits.length then doneState else base + 6 * (k + 1)
       progAt (shiftBitBlock (bits[k]'hk) next (base + 6 * k)) j) := by
  induction bits generalizing base k j with
  | nil => cases hk
  | cons b bs ih =>
      cases bs with
      | nil =>
          have hk0 : k = 0 := by simp only [List.length_singleton] at hk; clear * - hk; omega
          subst hk0
          simp only [shiftInsertProg, List.length_singleton, Nat.zero_add, ↓reduceIte,
            Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      | cons b2 bs2 =>
          cases k with
          | zero =>
              simp only [progAt, shiftInsertProg]
              have hne : ¬(0 + 1 = (b :: b2 :: bs2).length) := by
                simp only [List.length_cons]; clear * -; omega
              rw [List.getElem?_append_left (by rw [shiftBitBlock_length, Nat.mul_zero, Nat.zero_add]; exact hj),
                Nat.mul_zero, Nat.add_zero, Nat.zero_add]
              simp only [hne, ↓reduceIte]; rfl
          | succ k' =>
              simp only [progAt, shiftInsertProg]
              rw [List.getElem?_append_right (by rw [shiftBitBlock_length]; clear * -; omega), shiftBitBlock_length]
              have hsub6 : 6 * (k' + 1) + j - 6 = 6 * k' + j := by clear * -; omega
              rw [hsub6]
              have hk' : k' < (b2 :: bs2).length := by
                simp only [List.length_cons] at hk ⊢; clear * - hk; omega
              have ihk := ih (base + 6) k' j hk' hj
              simp only [progAt] at ihk
              rw [ihk]
              simp only [List.getElem_cons_succ]
              have h1 : (if k' + 1 = (b2 :: bs2).length then doneState else base + 6 + 6 * (k' + 1)) =
                  (if k' + 1 + 1 = (b :: b2 :: bs2).length then doneState else base + 6 * (k' + 1 + 1)) := by
                simp only [List.length_cons]
                split_ifs <;> omega
              have h2 : base + 6 + 6 * k' = base + 6 * (k' + 1) := by clear * -; omega
              rw [h1, h2]

private theorem shiftBitBlock_sweep (prog : BinaryMachine.Program) (bit : Bool) (nextOnNone base : Nat)
    (hsub : ∀ j < 6, prog[base + j]? = progAt (shiftBitBlock bit nextOnNone base) j)
    (hbase : base + 5 < prog.length) :
    ∀ (suf : Word) (b_carry : Bool) (l : List BinaryMachine.Symbol),
      ∃ (revLeft : Word) (hd : Bool),
        revLeft.reverse ++ [hd] = b_carry :: suf ∧
        Executes (BinaryMachine.step prog)
          (base + (if b_carry then 3 else 1), l, (suf.map some).head?.getD none, (suf.map some).tail)
          (2 * suf.length + 1)
          (base + 5, revLeft.map some ++ l, some hd, []) := by
  intro suf
  induction suf with
  | nil =>
      intro b_carry l
      refine ⟨[], b_carry, rfl, Executes.next ?_ (Executes.refl _)⟩
      cases b_carry
      · apply step_shiftBitBlock hsub (j := 1) (Nat.succ_lt_succ (Nat.succ_pos 4)) rfl rfl
        clear * - hbase; omega
      · apply step_shiftBitBlock hsub (j := 3) (Nat.lt_succ_of_le (Nat.le_add_right 3 2)) rfl rfl
        clear * - hbase; omega
  | cons a rest ih =>
      intro b_carry l
      have ha_lt : base + (if a then 4 else 2) < prog.length := by
        split_ifs <;> clear * - hbase <;> omega
      have ha3_lt : base + (if a then 3 else 1) < prog.length := by
        split_ifs <;> clear * - hbase <;> omega
      have h1 : BinaryMachine.step prog
          (base + (if b_carry then 3 else 1), l, some a, rest.map some) =
          some (base + (if a then 4 else 2), l, some b_carry, rest.map some) := by
        cases b_carry <;> cases a
        · exact step_shiftBitBlock hsub (j := 1) (Nat.succ_lt_succ (Nat.succ_pos 4)) rfl rfl ha_lt
        · exact step_shiftBitBlock hsub (j := 1) (Nat.succ_lt_succ (Nat.succ_pos 4)) rfl rfl ha_lt
        · exact step_shiftBitBlock hsub (j := 3) (Nat.lt_succ_of_le (Nat.le_add_right 3 2)) rfl rfl ha_lt
        · exact step_shiftBitBlock hsub (j := 3) (Nat.lt_succ_of_le (Nat.le_add_right 3 2)) rfl rfl ha_lt
      have h2 : BinaryMachine.step prog
          (base + (if a then 4 else 2), l, some b_carry, rest.map some) =
          some (base + (if a then 3 else 1), some b_carry :: l,
            (rest.map some).head?.getD none, (rest.map some).tail) := by
        cases a <;> cases b_carry
        · exact step_shiftBitBlock hsub (j := 2) (Nat.lt_succ_of_le (Nat.le_add_right 2 3)) rfl rfl ha3_lt
        · exact step_shiftBitBlock hsub (j := 2) (Nat.lt_succ_of_le (Nat.le_add_right 2 3)) rfl rfl ha3_lt
        · exact step_shiftBitBlock hsub (j := 4) (Nat.lt_succ_of_le (Nat.le_succ 4)) rfl rfl ha3_lt
        · exact step_shiftBitBlock hsub (j := 4) (Nat.lt_succ_of_le (Nat.le_succ 4)) rfl rfl ha3_lt
      obtain ⟨revLeft', hd, hrev, hex⟩ := ih a (some b_carry :: l)
      refine ⟨revLeft' ++ [b_carry], hd, ?_, ?_⟩
      · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
        exact congrArg (b_carry :: ·) hrev
      · have hlen : 2 * (a :: rest).length + 1 = (2 * rest.length + 1) + 1 + 1 := by
          rw [List.length_cons]; clear * -; omega
        rw [hlen]
        have hex' := Executes.next h1 (Executes.next h2 hex)
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] at hex' ⊢
        exact hex'

private theorem shiftBitBlock_returnLeft (prog : BinaryMachine.Program) (bit : Bool)
    (nextOnNone base : Nat)
    (hsub : ∀ j < 6, prog[base + j]? = progAt (shiftBitBlock bit nextOnNone base) j)
    (hnext : nextOnNone < prog.length) (hbase : base + 5 < prog.length) :
    ∀ (revLeft : Word) (l0 : List BinaryMachine.Symbol) (hd : Bool) (r : List BinaryMachine.Symbol),
      Executes (BinaryMachine.step prog)
        (base + 5, revLeft.map some ++ none :: l0, some hd, r)
        (revLeft.length + 2)
        (nextOnNone, l0, none, (revLeft.reverse ++ [hd]).map some ++ r) := by
  intro revLeft
  induction revLeft with
  | nil =>
      intro l0 hd r
      have h1 : BinaryMachine.step prog (base + 5, none :: l0, some hd, r) =
          some (base + 5, l0, none, some hd :: r) := by
        cases hd <;> exact step_shiftBitBlock hsub (j := 5) (Nat.lt_succ_self 5) rfl rfl hbase
      have h2 : BinaryMachine.step prog (base + 5, l0, none, some hd :: r) =
          some (nextOnNone, l0, none, some hd :: r) :=
        step_shiftBitBlock hsub (j := 5) (Nat.lt_succ_self 5) rfl rfl hnext
      exact Executes.next h1 (Executes.next h2 (Executes.refl _))
  | cons x xs ih =>
      intro l0 hd r
      have h1 : BinaryMachine.step prog
          (base + 5, some x :: (xs.map some ++ none :: l0), some hd, r) =
          some (base + 5, xs.map some ++ none :: l0, some x, some hd :: r) := by
        cases hd <;> exact step_shiftBitBlock hsub (j := 5) (Nat.lt_succ_self 5) rfl rfl hbase
      have hex := ih l0 x (some hd :: r)
      rw [List.length_cons]
      have hex' := Executes.next h1 hex
      simp only [List.reverse_cons, List.append_assoc, List.map_append, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append] at hex' ⊢
      exact hex'

private theorem shiftBitBlock_exec (prog : BinaryMachine.Program) (bit : Bool)
    (nextOnNone base : Nat)
    (hsub : ∀ j < 6, prog[base + j]? = progAt (shiftBitBlock bit nextOnNone base) j)
    (hnext : nextOnNone < prog.length) (hbase : base + 5 < prog.length)
    (l0 : List BinaryMachine.Symbol) (suf : Word) :
    Executes (BinaryMachine.step prog)
      (base, l0, none, suf.map some)
      (1 + (2 * suf.length + 1) + (suf.length + 2))
      (nextOnNone, l0, none, (bit :: suf).map some) := by
  have hstep0 : BinaryMachine.step prog (base, l0, none, suf.map some) =
      some (base + (if bit then 3 else 1), none :: l0,
        (suf.map some).head?.getD none, (suf.map some).tail) := by
    rw [← Nat.add_zero base]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact step_shiftBitBlock hsub (j := 0) (Nat.succ_pos 5) rfl rfl (by clear * - hbase; omega)
    · simp only [↓reduceIte]
      exact step_shiftBitBlock hsub (j := 0) (Nat.succ_pos 5) rfl rfl (by clear * - hbase; omega)
  obtain ⟨revLeft, hd, hrev, hsweep⟩ := shiftBitBlock_sweep prog bit nextOnNone base hsub hbase suf bit (none :: l0)
  have hret := shiftBitBlock_returnLeft prog bit nextOnNone base hsub hnext hbase revLeft l0 hd []
  have hlen : revLeft.length = suf.length := by
    have := congrArg List.length hrev
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
    clear * - this; omega
  have hrev_eq : revLeft.reverse ++ [hd] = bit :: suf := hrev
  rw [hrev_eq, List.append_nil] at hret
  have htot := executes_trans (Executes.next hstep0 hsweep) hret
  have hsum : 1 + (2 * suf.length + 1) + (suf.length + 2) =
      ((2 * suf.length + 1) + 1) + (revLeft.length + 2) := by clear * - hlen; omega
  exact hsum ▸ htot

private theorem shiftInsertProg_exec (prog : BinaryMachine.Program) (_base doneState : Nat)
    (hd : doneState < prog.length) :
    ∀ (bits : Word) (off : Nat),
      off + 6 * bits.length ≤ prog.length →
      (∀ k j, (hk : k < bits.length) → (hj : j < 6) →
        prog[off + 6 * k + j]? =
          (let next := if k + 1 = bits.length then doneState else off + 6 * (k + 1)
           progAt (shiftBitBlock (bits[k]'hk) next (off + 6 * k)) j)) →
      ∀ (l0 : List BinaryMachine.Symbol) (suf : Word),
        ∃ t : Nat, t ≤ bits.length * (3 * (suf.length + bits.length) + 4) ∧
          Executes (BinaryMachine.step prog)
            (if bits = [] then doneState else off, l0, none, suf.map some) t
            (doneState, l0, none, (bits.reverse ++ suf).map some) := by
  intro bits
  induction bits with
  | nil =>
      intro off _ _ l0 suf
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [↓reduceIte, List.reverse_nil, List.nil_append]
      exact Executes.refl _
  | cons b bs ih =>
      intro off hlen hsub l0 suf
      have hb0 : ∀ j < 6, prog[off + j]? =
          progAt (shiftBitBlock b (if bs = [] then doneState else off + 6) off) j := by
        intro j hj
        have h0 := hsub 0 j (Nat.succ_pos _) hj
        rw [Nat.mul_zero, Nat.add_zero] at h0
        cases bs <;> exact h0
      have hnext : (if bs = [] then doneState else off + 6) < prog.length := by
        cases bs
        · exact hd
        · simp only [List.length_cons, Nat.mul_succ, reduceCtorEq, ↓reduceIte] at hlen ⊢
          clear * - hlen; omega
      have hb5 : off + 5 < prog.length := by
        simp only [List.length_cons, Nat.mul_succ] at hlen; clear * - hlen; omega
      have hfirst := shiftBitBlock_exec prog b (if bs = [] then doneState else off + 6) off hb0 hnext hb5 l0 suf
      obtain ⟨t2, ht2, hrec⟩ := ih (off + 6) (by simp only [List.length_cons, Nat.mul_succ] at hlen; clear * - hlen; omega) (fun k j hk hj => by
        have hk' := hsub (k + 1) j (Nat.succ_lt_succ hk) hj
        have hidx : off + 6 * (k + 1) + j = off + 6 + 6 * k + j := by clear * -; omega
        rw [hidx] at hk'
        rw [hk']
        simp only [List.getElem_cons_succ]
        have h1 : (if k + 1 = bs.length then doneState else off + 6 + 6 * (k + 1)) =
            (if k + 1 + 1 = (b :: bs).length then doneState else off + 6 * (k + 1 + 1)) := by
          simp only [List.length_cons]
          split_ifs <;> omega
        have h2 : off + 6 + 6 * k = off + 6 * (k + 1) := by clear * -; omega
        rw [h1, h2]) l0 (b :: suf)
      refine ⟨(1 + (2 * suf.length + 1) + (suf.length + 2)) + t2, ?_, ?_⟩
      · let K := 3 * (suf.length + (bs.length + 1)) + 4
        have h1 : 1 + (2 * suf.length + 1) + (suf.length + 2) ≤ K := by
          dsimp only [K]; clear * -; omega
        have h2 : t2 ≤ bs.length * K := by
          simp only [List.length_cons] at ht2
          refine Nat.le_trans ht2 (Nat.mul_le_mul_left bs.length ?_)
          dsimp only [K]; clear * -; omega
        refine Nat.le_trans (Nat.add_le_add h1 h2) ?_
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · have hexc := executes_trans hfirst hrec
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hexc ⊢
        exact hexc

private theorem padTaut_rewindToZero (prog : BinaryMachine.Program) (N₀ : Nat)
    (hpre5 : prog[5]? = some [(7 + 12 * (tautBits N₀).length, 5), (5, 1), (5, 1)])
    (hnext : 7 + 12 * (tautBits N₀).length < prog.length) :
    ∀ (k : Nat) (s_cur : Bool) (r : List BinaryMachine.Symbol),
      Executes (BinaryMachine.step prog)
        (5, List.replicate k (some true) ++ [none], some s_cur, r)
        (k + 2)
        (7 + 12 * (tautBits N₀).length, [], some true,
          List.replicate k (some true) ++ some s_cur :: r) := by
  intro k
  induction k with
  | zero =>
      intro s_cur r
      have h1 : BinaryMachine.step prog (5, [none], some s_cur, r) =
          some (5, [], none, some s_cur :: r) := by
        cases s_cur <;> exact step_of_row hpre5 rfl rfl (by clear * - hnext; omega)
      have h2 : BinaryMachine.step prog (5, [], none, some s_cur :: r) =
          some (7 + 12 * (tautBits N₀).length, [], some true, some s_cur :: r) :=
        step_of_row hpre5 rfl rfl hnext
      exact Executes.next h1 (Executes.next h2 (Executes.refl _))
  | succ k ih =>
      intro s_cur r
      have h1 : BinaryMachine.step prog
          (5, some true :: (List.replicate k (some true) ++ [none]), some s_cur, r) =
          some (5, List.replicate k (some true) ++ [none], some true, some s_cur :: r) := by
        cases s_cur <;> exact step_of_row hpre5 rfl rfl (by clear * - hnext; omega)
      have htot := Executes.next h1 (ih true (some s_cur :: r))
      have hrw : (k + 1) + 2 = (k + 2) + 1 := by clear * -; omega
      rw [hrw]
      have hl : (List.replicate (k + 1) (some true) ++ [none]) =
          some true :: (List.replicate k (some true) ++ [none]) := rfl
      have hr : List.replicate (k + 1) (some true) ++ some s_cur :: r =
          List.replicate k (some true) ++ some true :: some s_cur :: r := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hl, hr]
      exact htot

private theorem padTaut_scanR (prog : BinaryMachine.Program) (N₀ : Nat)
    (hpre2 : prog[2]? =
      some [(6, 4), (7 + 6 * (tautBits N₀).length, 3), (2, 2)])
    (hbaseSucc : 7 + 6 * (tautBits N₀).length < prog.length)
    (h6 : 6 < prog.length) :
    (∀ (k pre_len : Nat) (suf : Word),
      (∃ fin : BinaryMachine.Config, fin.1 = 6 ∧ fin.2.2.1 = some false ∧
        Executes (BinaryMachine.step prog)
          (2, List.replicate pre_len (some true) ++ [none],
            ((List.replicate k true).map some).head?.getD none,
            ((List.replicate k true).map some).tail) (k + 1) fin) ∧
      Executes (BinaryMachine.step prog)
        (2, List.replicate pre_len (some true) ++ [none],
          ((List.replicate k true ++ false :: suf).map some).head?.getD none,
          ((List.replicate k true ++ false :: suf).map some).tail)
        (k + 1)
        (7 + 6 * (tautBits N₀).length,
          List.replicate (pre_len + k) (some true) ++ [none], none, suf.map some)) := by
  intro k
  induction k with
  | zero =>
      intro pre_len suf
      constructor
      · refine ⟨(6, List.replicate pre_len (some true) ++ [none], some false, []), rfl, rfl, ?_⟩
        exact Executes.next (step_of_row hpre2 rfl rfl h6) (Executes.refl _)
      · exact Executes.next (step_of_row hpre2 rfl rfl hbaseSucc) (Executes.refl _)
  | succ k ih =>
      intro pre_len suf
      constructor
      · obtain ⟨fin, hq, hsym, hex⟩ := (ih (pre_len + 1) suf).1
        refine ⟨fin, hq, hsym, ?_⟩
        have hst : BinaryMachine.step prog
            (2, List.replicate pre_len (some true) ++ [none], some true,
              (List.replicate k true).map some) =
            some (2, List.replicate (pre_len + 1) (some true) ++ [none],
              ((List.replicate k true).map some).head?.getD none,
              ((List.replicate k true).map some).tail) := by
          apply step_of_row hpre2 rfl
          · simp only [BinaryMachine.action, BinaryMachine.right, List.replicate_succ, List.cons_append]; rfl
          · clear * - hbaseSucc; omega
        have hex' := Executes.next hst hex
        simp only [List.replicate_succ, List.map_cons, List.head?_cons, Option.getD_some,
          List.tail_cons] at hex' ⊢
        exact hex'
      · obtain ⟨_, hex⟩ := ih (pre_len + 1) suf
        have hst : BinaryMachine.step prog
            (2, List.replicate pre_len (some true) ++ [none], some true,
              (List.replicate k true ++ false :: suf).map some) =
            some (2, List.replicate (pre_len + 1) (some true) ++ [none],
              ((List.replicate k true ++ false :: suf).map some).head?.getD none,
              ((List.replicate k true ++ false :: suf).map some).tail) := by
          apply step_of_row hpre2 rfl
          · simp only [BinaryMachine.action, BinaryMachine.right, List.replicate_succ, List.cons_append]; rfl
          · clear * - hbaseSucc; omega
        have heq_len : pre_len + (k + 1) = (pre_len + 1) + k := by clear * -; omega
        rw [heq_len]
        have hex' := Executes.next hst hex
        simp only [List.replicate_succ, List.cons_append, List.map_cons, List.head?_cons,
          Option.getD_some, List.tail_cons] at hex' ⊢
        exact hex'

private theorem word_split_false :
    ∀ xs : Word, xs = List.replicate xs.length true ∨
      ∃ n : Nat, ∃ body : Word, xs = SATCertificate.unary n ++ body
  | [] => Or.inl rfl
  | false :: tl => Or.inr ⟨0, tl, rfl⟩
  | true :: tl => by
      rcases word_split_false tl with h | ⟨n, body, h⟩
      · refine Or.inl ?_
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (true :: ·) h
      · refine Or.inr ⟨n + 1, body, ?_⟩
        simp only [SATCertificate.unary, List.replicate_succ, List.cons_append]
        exact congrArg (true :: ·) h

/-- Same tautological `iterNeg (2 * N₀ + 1) .falsum` formula lifted cleanly to any arity `n`. -/
def tautFormulaAt (N₀ n : Nat) : Formula n :=
  iterNeg (2 * N₀ + 1) .falsum

private theorem encodeBody_tautFormulaAt (N₀ n : Nat) :
    SATCertificate.encodeBody (tautFormulaAt N₀ n) = tautBody N₀ := by
  dsimp only [tautBody, tautFormula, tautFormulaAt]
  induction (2 * N₀ + 1) with
  | zero => rfl
  | succ k ih => simp only [iterNeg, SATCertificate.encodeBody, ih]

private theorem tautFormulaAt_restrict (N₀ n : Nat) (b : Bool) :
    (tautFormulaAt N₀ (n + 1)).restrict b = tautFormulaAt N₀ n := by
  dsimp only [tautFormulaAt]
  induction (2 * N₀ + 1) with
  | zero => rfl
  | succ k ih => simp only [iterNeg, PNP.FiniteSearch.Formula.restrict, ih]

private theorem sat_tautFormulaAt (N₀ n : Nat) :
    PNP.FiniteSearch.sat (tautFormulaAt N₀ n) = true := by
  induction n with
  | zero => exact sat_tautFormula N₀
  | succ n ih =>
      simp only [PNP.FiniteSearch.sat, tautFormulaAt_restrict]
      rw [ih]; rfl

private theorem decodeFormula_tautPad_iff (N₀ n : Nat) (body : Word) :
    (SATCertificate.decodeFormula (SATCertificate.unary n ++ tautBits N₀ ++ body) = none ↔
      SATCertificate.decodeFormula (SATCertificate.unary n ++ body) = none) ∧
    (∀ f : Formula n, SATCertificate.decodeFormula (SATCertificate.unary n ++ body) = some ⟨n, f⟩ →
      SATCertificate.decodeFormula (SATCertificate.unary n ++ tautBits N₀ ++ body) =
        some ⟨n, .conj (tautFormulaAt N₀ n) f⟩) := by
  have h_some : ∀ f : Formula n,
      SATCertificate.decodeFormula (SATCertificate.unary n ++ body) = some ⟨n, f⟩ →
      SATCertificate.decodeFormula (SATCertificate.unary n ++ tautBits N₀ ++ body) =
        some ⟨n, .conj (tautFormulaAt N₀ n) f⟩ := by
    intro f hf
    have hs := SATCertificate.decodeFormula_sound hf
    simp only [SATCertificate.encodeFormula] at hs
    replace hs := List.append_cancel_left hs
    have hfull : SATCertificate.unary n ++ tautBits N₀ ++ body =
        SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ n) f) := by
      simp only [SATCertificate.encodeFormula, SATCertificate.encodeBody, tautBits,
        encodeBody_tautFormulaAt, hs, List.append_assoc, List.cons_append, List.nil_append]
    rw [hfull]
    exact SATCertificate.decodeFormula_encodeFormula _
  refine ⟨?_, h_some⟩
  constructor
  · intro hnone
    by_contra hne
    rcases hdec : SATCertificate.decodeFormula (SATCertificate.unary n ++ body) with _ | ⟨m, f⟩
    · exact hne hdec
    · have hs := SATCertificate.decodeFormula_sound hdec
      have hp := congrArg SATCertificate.parseUnary hs
      simp only [SATCertificate.encodeFormula, SATCertificate.parseUnary_append,
        Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨hm, _⟩
      subst hm
      have hs' := h_some f hdec
      rw [hs'] at hnone
      cases hnone
  · intro hnone
    by_contra hne
    rcases hdec : SATCertificate.decodeFormula (SATCertificate.unary n ++ tautBits N₀ ++ body) with _ | ⟨m, g⟩
    · exact hne hdec
    · have hs := SATCertificate.decodeFormula_sound hdec
      have hsrw : SATCertificate.unary n ++ (tautBits N₀ ++ body) =
          SATCertificate.unary m ++ SATCertificate.encodeBody g := by
        simp only [SATCertificate.encodeFormula, List.append_assoc] at hs ⊢
        exact hs
      have hp := congrArg SATCertificate.parseUnary hsrw
      simp only [SATCertificate.parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨hnm, htb⟩
      subst hnm
      cases g with
      | falsum | neg _ =>
          simp only [SATCertificate.encodeBody, tautBits, List.cons_append, List.nil_append,
            List.cons.injEq, Bool.true_eq_false, false_and] at htb
      | var _ =>
          simp only [SATCertificate.encodeBody, tautBits, List.cons_append, List.nil_append,
            List.cons.injEq, Bool.false_eq_true, false_and, and_false] at htb
      | conj g₁ g₂ =>
          have hconj : SATCertificate.encodeBody (tautFormulaAt N₀ n) ++ body =
              SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ := by
            rw [encodeBody_tautFormulaAt]
            simp only [SATCertificate.encodeBody, tautBits, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at htb
            exact htb
          have hdb1 := SATCertificate.decodeBody_encodeBody (tautFormulaAt N₀ n) body
            (fuel := (SATCertificate.encodeBody (tautFormulaAt N₀ n) ++ body).length)
            (by rw [List.length_append]; exact Nat.le_add_right _ _)
          have hdb2 := SATCertificate.decodeBody_encodeBody g₁ (SATCertificate.encodeBody g₂)
            (n := n) (fuel := (SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂).length)
            (by rw [List.length_append]; exact Nat.le_add_right _ _)
          rw [← hconj] at hdb2
          rw [hdb1] at hdb2
          have hbe : body = SATCertificate.encodeBody g₂ := by
            injection hdb2 with hpair
            exact congrArg Prod.snd hpair
          have heq_orig : SATCertificate.unary n ++ body = SATCertificate.encodeFormula g₂ := by
            dsimp only [SATCertificate.encodeFormula]; rw [hbe]
          rw [heq_orig, SATCertificate.decodeFormula_encodeFormula] at hnone
          cases hnone

private theorem no_false_decode_none (k : Nat) :
    SATCertificate.decodeFormula (List.replicate k true) = none := by
  cases he : SATCertificate.decodeFormula (List.replicate k true) with
  | none => rfl
  | some p =>
      exfalso
      rcases p with ⟨n, f⟩
      have hs := SATCertificate.decodeFormula_sound he
      have hlen : SATCertificate.unary n ++ SATCertificate.encodeBody f = List.replicate k true :=
        hs.symm
      have hmem : false ∈ SATCertificate.unary n ++ SATCertificate.encodeBody f := by
        simp only [SATCertificate.unary, List.mem_append, List.mem_cons, or_true, true_or]
      rw [hlen, List.mem_replicate] at hmem
      exact Bool.noConfusion hmem.2

private theorem localTest_conj_taut_true {w N₀ n : Nat} (f : Formula n)
    (hw : ∀ xs : Word, N₀ ≤ xs.length → PNP.UniformSATRefuter.hasLocalDefect w xs = false)
    (hlen : N₀ ≤ (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ n) f)).length) :
    PNP.LocalCorrectness.localTest (SATCertificate.candidateRun w) (.conj (tautFormulaAt N₀ n) f) = true := by
  by_contra hlt
  have htrue := (PNP.UniformSATRefuter.hasLocalDefect_iff _ _).mpr
    (Or.inr ⟨n, .conj (tautFormulaAt N₀ n) f, SATCertificate.decodeFormula_encodeFormula _,
      Bool.eq_false_iff.mpr hlt⟩)
  rw [hw _ hlen] at htrue; cases htrue

private theorem localDefectFree_taut_correct {w N₀ : Nat}
    (hw : ∀ xs : Word, N₀ ≤ xs.length → PNP.UniformSATRefuter.hasLocalDefect w xs = false) :
    (∀ (n : Nat) (f : Formula n),
      PNP.CodedClockedFamily.run w (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ n) f)) =
        some (PNP.FiniteSearch.sat f)) ∧
    (∀ (n : Nat) (body : Word),
      SATCertificate.decodeFormula (SATCertificate.unary n ++ body) = none →
      PNP.CodedClockedFamily.run w (SATCertificate.unary n ++ tautBits N₀ ++ body) = some false) := by
  have hvalid : ∀ (n : Nat) (f : Formula n),
      PNP.CodedClockedFamily.run w (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ n) f)) =
        some (PNP.FiniteSearch.sat f) := by
    intro n
    induction n with
    | zero =>
        intro f
        have hlen : N₀ ≤ (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ 0) f)).length := by
          have := tautBits_length_ge N₀
          simp only [SATCertificate.encodeFormula, SATCertificate.encodeBody, tautBits, tautBody,
            tautFormula, tautFormulaAt, List.length_append] at this ⊢
          clear * - this; omega
        have hloc := localTest_conj_taut_true f hw hlen
        have h0 := (PNP.LocalCorrectness.localTest_zero_iff (SATCertificate.candidateRun w)
          (.conj (tautFormulaAt N₀ 0) f)).mp hloc
        have ht0 : (tautFormulaAt N₀ 0).eval Fin.elim0 = true := sat_tautFormulaAt N₀ 0
        simp only [SATCertificate.candidateRun, PNP.FiniteSearch.sat, PNP.FiniteSearch.Formula.eval,
          ht0, Bool.true_and] at h0 ⊢
        exact h0
    | succ n ih =>
        intro f
        have hlen : N₀ ≤ (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ (n + 1)) f)).length := by
          have htb := tautBits_length_ge N₀
          simp only [tautBits, List.length_append] at htb
          simp only [SATCertificate.encodeFormula, SATCertificate.encodeBody, encodeBody_tautFormulaAt,
            List.length_append]
          clear * - htb; omega
        have hloc := localTest_conj_taut_true f hw hlen
        obtain ⟨r₀, r₁, hr₀, hr₁, hres⟩ :=
          (PNP.LocalCorrectness.localTest_succ_iff (SATCertificate.candidateRun w) n
            (.conj (tautFormulaAt N₀ (n + 1)) f)).mp hloc
        have hrst0 : ((Formula.conj (tautFormulaAt N₀ (n + 1)) f).restrict false) =
            .conj (tautFormulaAt N₀ n) (f.restrict false) := by
          simp only [PNP.FiniteSearch.Formula.restrict, tautFormulaAt_restrict]
        have hrst1 : ((Formula.conj (tautFormulaAt N₀ (n + 1)) f).restrict true) =
            .conj (tautFormulaAt N₀ n) (f.restrict true) := by
          simp only [PNP.FiniteSearch.Formula.restrict, tautFormulaAt_restrict]
        rw [hrst0] at hr₀; rw [hrst1] at hr₁
        have e₀ := hr₀.symm.trans (ih (f.restrict false))
        have e₁ := hr₁.symm.trans (ih (f.restrict true))
        cases Option.some.inj e₀; cases Option.some.inj e₁
        exact hres
  refine ⟨hvalid, fun n body hnone => ?_⟩
  have hnone' := (decodeFormula_tautPad_iff N₀ n body).1.mpr hnone
  have hlen : N₀ ≤ (SATCertificate.unary n ++ tautBits N₀ ++ body).length :=
    le_trans (tautBits_length_ge N₀) (by simp only [List.length_append]; clear * -; omega)
  have hnd := hw _ hlen
  by_contra hne
  have htrue : PNP.UniformSATRefuter.hasLocalDefect w (SATCertificate.unary n ++ tautBits N₀ ++ body) = true :=
    (PNP.UniformSATRefuter.hasLocalDefect_iff _ _).mpr (Or.inl ⟨hnone', hne⟩)
  rw [hnd] at htrue; cases htrue

private theorem padTautProg_correct (w N₀ : Nat)
    (hw : ∀ xs : Word, N₀ ≤ xs.length → PNP.UniformSATRefuter.hasLocalDefect w xs = false) :
    SATCertificate.InP SATCertificate.satWord := by
  rcases he : PNP.CodedClockedFamily.enumerate w with ⟨e, c, k⟩
  let pMain := BinaryMachine.decodeProgram e
  have ⟨hvalid, hmal⟩ := localDefectFree_taut_correct hw
  have hne_false : BinaryMachine.evaluate pMain (SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ 0) .falsum))
      (c * ((SATCertificate.encodeFormula (.conj (tautFormulaAt N₀ 0) .falsum)).length + 1) ^ k) =
      some false := by
    have hv := hvalid 0 .falsum
    have hsf : PNP.FiniteSearch.sat (Formula.falsum : Formula 0) = false := rfl
    rw [hsf] at hv
    simp only [PNP.CodedClockedFamily.run, PNP.ClockedDiagonal.withClocks,
      PNP.ClockedDiagonal.suppliedClock, he, BinaryMachine.evalCode] at hv
    exact hv
  have hp_pos : 0 < pMain.length := by
    obtain ⟨_, _, fin, _, hhalt⟩ := (BinaryMachine.evaluate_spec pMain _ _ false).mp hne_false
    unfold BinaryMachine.haltOutput at hhalt
    cases hl : BinaryMachine.lookup pMain fin.1 fin.2.2.1 with
    | none => simp only [hl] at hhalt; cases hhalt
    | some _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (PNP.BinarySubroutineComposition.lookup_label_lt hl)
  let L := (tautBits N₀).length
  let prog := PNP.BinarySubroutineComposition.linked (padTautPreClean N₀) pMain []
  have hprog_len : prog.length = 7 + 12 * L + pMain.length := by
    dsimp only [prog, L]
    rw [PNP.BinarySubroutineComposition.linked_length, padTautPreClean_length, List.length_nil, Nat.add_zero]
  have hpre_lt : ∀ q, q < 7 → prog[q]? = progAt (padTautPreClean N₀) q := by
    intro q hq
    simp only [prog, progAt, PNP.BinarySubroutineComposition.linked]
    rw [List.getElem?_append_left (by rw [padTautPreClean_length]; clear * - hq; omega)]
  let hq7 (q : Nat) (hq : q < 7) := (hpre_lt q hq).trans (getElem?_padTautPreClean_lt N₀ q hq)
  have hpre0 : prog[0]? = some [(6, 4), (7, 3), (1, 3)] := hq7 0 (by clear * -; omega)
  have hpre1 : prog[1]? = some [(2, 2), (2, 2), (2, 2)] := hq7 1 (by clear * -; omega)
  have hpre2 : prog[2]? = some [(6, 4), (7 + 6 * L, 3), (2, 2)] := hq7 2 (by clear * -; omega)
  have hpre3 : prog[3]? =
      some [(7 + 12 * L, 4), (7 + 12 * L, 4), (7 + 12 * L, 4)] := hq7 3 (by clear * -; omega)
  have hpre4 : prog[4]? = some [(5, 4), (5, 4), (5, 4)] := hq7 4 (by clear * -; omega)
  have hpre5 : prog[5]? = some [(7 + 12 * L, 5), (5, 1), (5, 1)] := hq7 5 (by clear * -; omega)
  have hhalt6 : prog[6]? = some [(0, 0), (0, 0), (0, 0)] := hq7 6 (by clear * -; omega)
  have hsubZero : ∀ kk j, (hk : kk < L) → (hj : j < 6) →
      prog[7 + 6 * kk + j]? =
        (let next := if kk + 1 = L then 3 else 7 + 6 * (kk + 1)
         progAt (shiftBitBlock ((tautBits N₀).reverse[kk]'(by rw [List.length_reverse]; exact hk)) next (7 + 6 * kk)) j) := by
    intro kk j hk hj
    simp only [prog, PNP.BinarySubroutineComposition.linked]
    rw [List.getElem?_append_left (by rw [padTautPreClean_length]; clear * - hk hj; omega)]
    unfold padTautPreClean
    rw [List.append_assoc,
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; clear * -; omega),
      List.getElem?_append_left (by
        simp only [List.length_cons, List.length_nil, shiftInsertProg_length, List.length_reverse]
        clear * - hk hj; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [show 7 + 6 * kk + j - 7 = 6 * kk + j by clear * -; omega]
    have hg := getElem?_shiftInsertProg (tautBits N₀).reverse 7 3 kk j
      (by rw [List.length_reverse]; exact hk) hj
    simp only [progAt, List.length_reverse] at hg ⊢; exact hg
  have hsubSucc : ∀ kk j, (hk : kk < L) → (hj : j < 6) →
      prog[(7 + 6 * L) + 6 * kk + j]? =
        (let next := if kk + 1 = L then 4 else (7 + 6 * L) + 6 * (kk + 1)
         progAt (shiftBitBlock ((tautBits N₀).reverse[kk]'(by rw [List.length_reverse]; exact hk)) next ((7 + 6 * L) + 6 * kk)) j) := by
    intro kk j hk hj
    simp only [prog, PNP.BinarySubroutineComposition.linked]
    rw [List.getElem?_append_left (by rw [padTautPreClean_length]; clear * - hk hj; omega)]
    unfold padTautPreClean
    rw [List.getElem?_append_right (by
      simp only [List.length_append, List.length_cons, List.length_nil, shiftInsertProg_length,
        List.length_reverse]
      clear * -; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, shiftInsertProg_length,
      List.length_reverse]
    rw [show (7 + 6 * L) + 6 * kk + j - (7 + 6 * (tautBits N₀).length) = 6 * kk + j by
      dsimp only [L]; clear * -; omega]
    have hg := getElem?_shiftInsertProg (tautBits N₀).reverse (7 + 6 * L) 4 kk j
      (by rw [List.length_reverse]; exact hk) hj
    simp only [progAt, List.length_reverse] at hg ⊢; exact hg
  have hL_pos : 0 < L := Nat.succ_pos _
  have hrev_ne : (tautBits N₀).reverse ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_reverse] at this
    exact absurd this (Nat.ne_of_gt hL_pos)
  refine ⟨prog, (3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4, max k 1, fun xs => ?_⟩
  have hpow_max_1 : xs.length + 1 ≤ (xs.length + 1) ^ max k 1 :=
    Nat.le_self_pow (by clear * -; omega) (xs.length + 1)
  have hpow_max_k : (xs.length + 1) ^ k ≤ (xs.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left k 1)
  rcases word_split_false xs with hrep | ⟨n, body, rfl⟩
  · -- Case 1: `xs = replicate m true` (no `false` -> halts `false`)
    rw [hrep]
    have hsat_f : SATCertificate.satWord (List.replicate xs.length true) = false :=
      SATCertificate.satWord_malformed (no_false_decode_none xs.length)
    rw [hsat_f]
    refine (BinaryMachine.evaluate_spec prog (List.replicate xs.length true) _ false).mpr ?_
    cases hlen : xs.length with
    | zero =>
        have h0 : BinaryMachine.step prog (BinaryMachine.initial ([] : Word)) = some (6, [], some false, []) :=
          step_of_row hpre0 rfl rfl (by clear * - hprog_len hp_pos; omega)
        have hle1 : 1 ≤ ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) *
            ((List.replicate 0 true).length + 1) ^ max k 1 :=
          Nat.mul_pos (by clear * -; omega) (Nat.pow_pos (Nat.succ_pos _))
        refine ⟨1, hle1, (6, [], some false, []), Executes.next h0 (Executes.refl _), ?_⟩
        simp only [BinaryMachine.haltOutput, BinaryMachine.lookup, hhalt6]
        rfl
    | succ m =>
        have h0 : BinaryMachine.step prog
            (0, [], some true, (List.replicate m true).map some) =
            some (1, [], none, (List.replicate m true).map some) :=
          step_of_row hpre0 rfl rfl (by clear * - hprog_len hp_pos; omega)
        have h1 : BinaryMachine.step prog
            (1, [], none, (List.replicate m true).map some) =
            some (2, [none], ((List.replicate m true).map some).head?.getD none,
              ((List.replicate m true).map some).tail) :=
          step_of_row hpre1 rfl rfl (by clear * - hprog_len hp_pos; omega)
        obtain ⟨fin, hq, hsym, hex⟩ := (padTaut_scanR prog N₀ hpre2 (by clear * - hprog_len hp_pos; omega) (by clear * - hprog_len hp_pos; omega) m 0 []).1
        have hle_m : (m + 1) + 2 ≤ ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) *
            ((List.replicate (m + 1) true).length + 1) ^ max k 1 := by
          have hm1 : (List.replicate (m + 1) true).length + 1 ≤
              ((List.replicate (m + 1) true).length + 1) ^ max k 1 :=
            Nat.le_self_pow (by clear * -; omega) _
          have hm2 := Nat.mul_le_mul_left ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) hm1
          simp only [List.length_replicate] at hm2 ⊢
          have hm3 : m + 3 ≤ 4 * (m + 2) := by clear * -; omega
          have hm4 : 4 * (m + 2) ≤ ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) * (m + 1 + 1) :=
            Nat.mul_le_mul (by clear * -; omega) (by clear * -; omega)
          exact Nat.le_trans hm3 (Nat.le_trans hm4 hm2)
        refine ⟨(m + 1) + 2, hle_m, fin, ?_, ?_⟩
        · have hrw : (m + 1) + 2 = (m + 1) + 1 + 1 := by clear * -; omega
          rw [hrw]
          have hex' := Executes.next h0 (Executes.next h1 hex)
          simp only [BinaryMachine.initial, List.replicate_succ, List.map_cons, List.head?_cons,
            Option.getD_some, List.tail_cons] at hex' ⊢
          exact hex'
        · unfold BinaryMachine.haltOutput BinaryMachine.lookup
          rw [hq, hsym, hhalt6]
          rfl
  · -- Case 2: `xs = unary n ++ body` (`padTaut` splices `tautBits N₀` and invokes `pMain`)
    let xsPad := SATCertificate.unary n ++ tautBits N₀ ++ body
    have hsat_eq : BinaryMachine.evaluate pMain xsPad (c * (xsPad.length + 1) ^ k) =
        some (SATCertificate.satWord (SATCertificate.unary n ++ body)) := by
      have hrun_eq : PNP.CodedClockedFamily.run w xsPad =
          some (SATCertificate.satWord (SATCertificate.unary n ++ body)) := by
        rcases hdec : SATCertificate.decodeFormula (SATCertificate.unary n ++ body) with _ | ⟨n', f⟩
        · rw [SATCertificate.satWord_malformed hdec]
          exact hmal n body hdec
        · obtain ⟨_, h_some⟩ := decodeFormula_tautPad_iff N₀ n body
          have hsnd := SATCertificate.decodeFormula_sound hdec
          have hn' : n' = n := by
            have := congrArg SATCertificate.parseUnary hsnd
            simp only [SATCertificate.encodeFormula, SATCertificate.parseUnary_append,
              Option.some.injEq, Prod.mk.injEq] at this
            exact this.1.symm
          rcases hn' with rfl
          have hsat_orig : SATCertificate.satWord (SATCertificate.unary n' ++ body) =
              PNP.FiniteSearch.sat f := by
            rw [hsnd]; exact SATCertificate.satWord_encodeFormula f
          rw [hsat_orig]
          have hdec_pad := h_some f hdec
          have hsnd_pad := SATCertificate.decodeFormula_sound hdec_pad
          dsimp only [xsPad]
          rw [hsnd_pad]
          exact hvalid n' f
      simp only [PNP.CodedClockedFamily.run, PNP.ClockedDiagonal.withClocks,
        PNP.ClockedDiagonal.suppliedClock, he, BinaryMachine.evalCode] at hrun_eq
      exact hrun_eq
    obtain ⟨t_main, ht_main, fin, hex_main, hhalt_main⟩ :=
      (BinaryMachine.evaluate_spec pMain xsPad _ _).mp hsat_eq
    have hex_link := PNP.BinarySubroutineComposition.executes_linked (padTautPreClean N₀) [] hex_main
    have hhalt_link := PNP.WindowCollapseAndMetaComplexity.haltOutput_linked (padTautPreClean N₀) [] hhalt_main
    have hxsPad_len : xsPad.length + 1 ≤ (L + 1) * ((SATCertificate.unary n ++ body).length + 1) := by
      simp only [xsPad, L, List.length_append, Nat.add_mul, Nat.one_mul]
      have : (tautBits N₀).length ≤
          (tautBits N₀).length * ((SATCertificate.unary n).length + body.length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      clear * - this; omega
    have ht_main_le : t_main ≤ c * (L + 1) ^ k * ((SATCertificate.unary n ++ body).length + 1) ^ max k 1 := by
      have hp := Nat.pow_le_pow_left hxsPad_len k
      rw [Nat.mul_pow] at hp
      have hm := Nat.mul_le_mul_left c hp
      rw [← Nat.mul_assoc] at hm
      have hk := Nat.mul_le_mul_left (c * (L + 1) ^ k) hpow_max_k
      exact Nat.le_trans ht_main (Nat.le_trans hm hk)
    let M := (SATCertificate.unary n ++ body).length + 1
    have htime_helper : ∀ t_pre t_ins, t_pre ≤ 4 * M → body.length + 2 ≤ M →
        t_ins ≤ L * (3 * (body.length + L) + 4) →
        t_pre + t_ins + t_main ≤ ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) * M ^ max k 1 := by
      intro t_pre t_ins hpre hbody ht_ins
      have hm_ins : L * (3 * (body.length + L) + 4) ≤ (3 * L + 6) * (L + 1) * M := by
        have h1 : L * (3 * (body.length + L) + 4) = 3 * L * body.length + (3 * (L * L) + 4 * L) := by
          simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 3]; clear * -; omega
        have h2 := Nat.mul_le_mul_right M (show 3 * (L * L) + 4 * L + 3 * L ≤ (3 * L + 6) * (L + 1) by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 3 L L]; clear * -; omega)
        rw [Nat.add_mul] at h2
        have h3 := Nat.mul_le_mul_left (3 * L) (show body.length ≤ M by clear * - hbody; omega)
        have h4 := Nat.le_mul_of_pos_right (3 * (L * L) + 4 * L) (show 0 < M by clear * - hbody; omega)
        clear * - h1 h2 h3 h4; omega
      have hlin : t_pre + t_ins ≤ ((3 * L + 6) * (L + 1) + 4) * M := by
        rw [Nat.add_mul]; clear * - hpre ht_ins hm_ins; omega
      have hadd := Nat.add_le_add (Nat.le_trans hlin (Nat.mul_le_mul_left _ hpow_max_1)) ht_main_le
      have hfac : ((3 * L + 6) * (L + 1) + 4) * M ^ max k 1 + c * (L + 1) ^ k * M ^ max k 1 =
          ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) * M ^ max k 1 := by
        rw [← Nat.add_mul, Nat.add_right_comm ((3 * L + 6) * (L + 1)) 4]
      dsimp only [M] at hadd hfac ⊢
      clear * - hadd hfac; omega
    cases n with
    | zero =>
        have h0 : BinaryMachine.step prog (0, [], some false, body.map some) =
            some (7, [], none, body.map some) :=
          step_of_row hpre0 rfl rfl (by clear * - hprog_len hp_pos; omega)
        obtain ⟨t_ins, ht_ins, hex_ins⟩ := shiftInsertProg_exec prog 7 3 (by clear * - hprog_len hp_pos; omega)
          (tautBits N₀).reverse 7 (by simp only [List.length_reverse]; clear * - hprog_len hp_pos; omega)
          (fun kk j hk hj => by
            have := hsubZero kk j (by rw [List.length_reverse] at hk; exact hk) hj
            simp only [L, List.length_reverse] at this ⊢; exact this) [] body
        have hex_ins' : Executes (BinaryMachine.step prog) (7, [], none, body.map some) t_ins
            (3, [], none, (tautBits N₀ ++ body).map some) := by
          simp only [hrev_ne, ↓reduceIte, List.reverse_reverse, List.map_append] at hex_ins ⊢; exact hex_ins
        have h3 : BinaryMachine.step prog (3, [], none, (tautBits N₀ ++ body).map some) =
            some (7 + 12 * L, [], some false, (tautBits N₀ ++ body).map some) :=
          step_of_row hpre3 rfl rfl (by clear * - hprog_len hp_pos; omega)
        have h_init : PNP.BinarySubroutineComposition.shiftConfig (padTautPreClean N₀).length
            (BinaryMachine.initial xsPad) = (7 + 12 * L, [], some false, (tautBits N₀ ++ body).map some) := by
          simp only [PNP.BinarySubroutineComposition.shiftConfig, BinaryMachine.initial,
            padTautPreClean_length, xsPad, SATCertificate.unary, List.replicate_zero,
            List.nil_append, List.cons_append, List.map_cons, List.map_append, List.head?_cons,
            Option.getD_some, List.tail_cons, Nat.add_zero]; rfl
        have hex_tot' : Executes (BinaryMachine.step prog) (BinaryMachine.initial (SATCertificate.unary 0 ++ body))
            (1 + (t_ins + 1) + t_main)
            (PNP.BinarySubroutineComposition.shiftConfig (padTautPreClean N₀).length fin) := by
          have hinit0 : BinaryMachine.initial (SATCertificate.unary 0 ++ body) = (0, [], some false, body.map some) := rfl
          have htime0 : 1 + (t_ins + 1) + t_main = ((t_ins + 1) + 1) + t_main := by clear * -; omega
          rw [hinit0, htime0]
          exact executes_trans (Executes.next h0 (executes_trans hex_ins' (Executes.next h3 (Executes.refl _))))
            (h_init ▸ hex_link)
        have ht_ins_le : t_ins ≤ L * (3 * (body.length + L) + 4) := by rw [List.length_reverse] at ht_ins; exact ht_ins
        have hlen_u0 : (SATCertificate.unary 0 ++ body).length = body.length + 1 := by
          simp only [SATCertificate.unary, List.replicate_zero, List.nil_append, List.cons_append, List.length_cons]
        have hsum_le : 1 + (t_ins + 1) + t_main ≤ ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) * M ^ max k 1 := by
          have := htime_helper 2 t_ins (by clear * - hlen_u0; omega) (by clear * - hlen_u0; omega) ht_ins_le
          clear * - this; omega
        exact (BinaryMachine.evaluate_spec prog (SATCertificate.unary 0 ++ body) _ _).mpr
          ⟨1 + (t_ins + 1) + t_main, hsum_le, _, hex_tot', hhalt_link⟩
    | succ n' =>
        have h0 : BinaryMachine.step prog (0, [], some true, (List.replicate n' true ++ [false] ++ body).map some) =
            some (1, [], none, (List.replicate n' true ++ [false] ++ body).map some) :=
          step_of_row hpre0 rfl rfl (by clear * - hprog_len hp_pos; omega)
        have h1 : BinaryMachine.step prog (1, [], none, (List.replicate n' true ++ [false] ++ body).map some) =
            some (2, [none], ((List.replicate n' true ++ false :: body).map some).head?.getD none,
              ((List.replicate n' true ++ false :: body).map some).tail) := by
          apply step_of_row hpre1 rfl
          · simp only [BinaryMachine.action, BinaryMachine.right, List.append_assoc, List.cons_append, List.nil_append]; rfl
          · clear * - hprog_len hp_pos; omega
        have h2 := (padTaut_scanR prog N₀ hpre2 (by clear * - hprog_len hp_pos; omega) (by clear * - hprog_len hp_pos; omega) n' 0 body).2
        obtain ⟨t_ins, ht_ins, hex_ins⟩ := shiftInsertProg_exec prog (7 + 6 * L) 4 (by clear * - hprog_len hp_pos; omega)
          (tautBits N₀).reverse (7 + 6 * L) (by simp only [List.length_reverse]; clear * - hprog_len hp_pos; omega)
          (fun kk j hk hj => by
            have := hsubSucc kk j (by rw [List.length_reverse] at hk; exact hk) hj
            simp only [L, List.length_reverse] at this ⊢; exact this)
          (List.replicate n' (some true) ++ [none]) body
        have hex_ins' : Executes (BinaryMachine.step prog)
            (7 + 6 * L, List.replicate n' (some true) ++ [none], none, body.map some) t_ins
            (4, List.replicate n' (some true) ++ [none], none, (tautBits N₀ ++ body).map some) := by
          simp only [hrev_ne, ↓reduceIte, List.reverse_reverse, List.map_append] at hex_ins ⊢; exact hex_ins
        have h4 : BinaryMachine.step prog
            (4, List.replicate n' (some true) ++ [none], none, (tautBits N₀ ++ body).map some) =
            some (5, List.replicate n' (some true) ++ [none], some false, (tautBits N₀ ++ body).map some) :=
          step_of_row hpre4 rfl rfl (by clear * - hprog_len hp_pos; omega)
        have h5 := padTaut_rewindToZero prog N₀ hpre5 (by clear * - hprog_len hp_pos; omega) n' false
          ((tautBits N₀ ++ body).map some)
        have h_init : PNP.BinarySubroutineComposition.shiftConfig (padTautPreClean N₀).length
            (BinaryMachine.initial xsPad) =
            (7 + 12 * L, [], some true, List.replicate n' (some true) ++ some false :: (tautBits N₀ ++ body).map some) := by
          simp only [PNP.BinarySubroutineComposition.shiftConfig, BinaryMachine.initial,
            padTautPreClean_length, xsPad, SATCertificate.unary, List.replicate_succ,
            List.cons_append, List.append_assoc, List.map_cons, List.map_append,
            List.nil_append, List.map_replicate, List.head?_cons, Option.getD_some,
            List.tail_cons, Nat.add_zero]; rfl
        have hex_pre := executes_trans (Executes.next h0 (Executes.next h1
          (by simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h2; exact h2)))
          (executes_trans hex_ins' (Executes.next h4 h5))
        have hex_tot' : Executes (BinaryMachine.step prog) (BinaryMachine.initial (SATCertificate.unary (n' + 1) ++ body))
            (n' + 1 + 2 + (t_ins + (1 + (n' + 2))) + t_main)
            (PNP.BinarySubroutineComposition.shiftConfig (padTautPreClean N₀).length fin) := by
          have hinit0 : BinaryMachine.initial (SATCertificate.unary (n' + 1) ++ body) =
              (0, [], some true, (List.replicate n' true ++ [false] ++ body).map some) := by
            simp only [BinaryMachine.initial, SATCertificate.unary, List.replicate_succ, List.cons_append,
              List.append_assoc, List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, List.map_append, List.nil_append]
          have htime0 : n' + 1 + 2 + (t_ins + (1 + (n' + 2))) + t_main =
              n' + 1 + 1 + 1 + (t_ins + (n' + 2 + 1)) + t_main := by clear * -; omega
          rw [hinit0, htime0]; exact executes_trans hex_pre (h_init ▸ hex_link)
        have ht_ins_le : t_ins ≤ L * (3 * (body.length + L) + 4) := by rw [List.length_reverse] at ht_ins; exact ht_ins
        have hlen_u : (SATCertificate.unary (n' + 1) ++ body).length = n' + body.length + 2 := by
          simp only [SATCertificate.unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; clear * -; omega
        have hsum_le : ((n' + 1) + 2) + (t_ins + (1 + (n' + 2))) + t_main ≤
            ((3 * L + 6) * (L + 1) + c * (L + 1) ^ k + 4) * M ^ max k 1 := by
          have := htime_helper (2 * n' + 6) t_ins (by clear * - hlen_u; omega) (by clear * - hlen_u; omega) ht_ins_le
          clear * - this; omega
        exact (BinaryMachine.evaluate_spec prog (SATCertificate.unary (n' + 1) ++ body) _ _).mpr
          ⟨(n' + 1 + 2) + (t_ins + (1 + (n' + 2))) + t_main, hsum_le, _, hex_tot', hhalt_link⟩

/-- **Capstone 2 (`seven_way_not_inP_satWord_equivalence`):**
Packages all 7 equivalent formulations of `¬ SATCertificate.InP SATCertificate.satWord`, keeping
`SATCertificate.InP satWord` itself completely neutral and unresolved. -/
theorem seven_way_not_inP_satWord_equivalence :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
    ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) :=
  ⟨not_congr SATCertificate.inP_satWord_iff_satExists,
   PNP.SATPerturbation.satCheck_has_bound_iff_not_satExists.symm,
   PNP.SATPerturbation.satCheck_has_bound_iff_correctness_computable,
   PNP.SATPerturbation.satCheck_correctness_computable_iff_not_inP.trans
     PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter,
   by
     rw [← PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter]
     exact ⟨fun hnot w N₀ => PNP.WindowCollapseAndMetaComplexity.not_inP_satWord_imp_unbounded_errors hnot w N₀,
       fun hall hP => by
         obtain ⟨w, hw⟩ := (PNP.UniformSATRefuter.inP_iff_exists_correctWithinClock SATCertificate.satWord).mp hP
         obtain ⟨xs, _, hne⟩ := hall w 0
         exact hne (hw xs)⟩,
   by
     constructor
     · intro hnot_err w N₀
       by_contra hnone; push Not at hnone
       have hP := padTautProg_correct w N₀ (fun xs hxs => Bool.eq_false_iff.mpr (hnone xs hxs))
       obtain ⟨w0, hw0⟩ := (PNP.UniformSATRefuter.inP_iff_exists_correctWithinClock _).mp hP
       obtain ⟨xs, _, hne⟩ := hnot_err w0 0
       exact hne (hw0 xs)
     · intro hdef w N₀
       by_contra hnone; push Not at hnone
       have hP := PNP.WindowCollapseAndMetaComplexity.eventually_correct_implies_inP_satWord ⟨w, N₀, hnone⟩
       obtain ⟨w0, hw0⟩ := (PNP.UniformSATRefuter.inP_iff_exists_correctWithinClock _).mp hP
       obtain ⟨xs, _, hdef0⟩ := hdef w0 0
       exact absurd hw0 ((PNP.UniformSATRefuter.not_correctWithinClock_iff_exists_defect w0).mpr ⟨xs, hdef0⟩)⟩

/-! ## Capstone 3: Four-Barrier & Escape-Route Synthesis -/

/-- **Capstone 3 (`four_barrier_and_escape_route_synthesis`):**
Synthesizes the four formal complexity barriers proved across the repository together with their
precise evasion mechanisms and quantitative thresholds:
1. Relativization (`OracleCounterexample` `O05`–`O08`) vs. white-box non-extensionality
   (`compileTableauWord_non_extensional`);
2. Razborov–Rudich Natural-Proofs (`D4`) vs. anti-largeness (`firstHardTable_useful_yet_anti_large`);
3. Indirect-Diagonalization $\Theta(T^4)$ unary tableau ceiling & $c^* < 2$ (`C4`–`C6`);
4. Williams `CAPP`/Circuit-SAT $n + G$ frontier (`B5`–`B6`) & Meta-Complexity `NP`/`coNP`
   polarity asymmetry (`A5`–`A6`). -/
theorem four_barrier_and_escape_route_synthesis [Entailment.Consistent Peano] :
    -- (1) Relativization (`O05`, `O07`, `O08`) vs. white-box non-extensionality (`D5`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (2) Razborov–Rudich Natural Proofs (`D4`) vs. `firstHardTable` anti-largeness (`D5`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (3) Indirect-Diagonalization Quartic Tableau & Exponent Ceiling (`C4`–`C6`):
    ((∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    -- (4) Williams `n + G` Tseitin Frontier (`B5`–`B6`) & `Kt` `NP`/`coNP` Polarity (`A6`):
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ {M : Nat} (f : Formula M) (n : Nat),
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
          (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have ho5 := PNP.OracleCounterexample.o05_same_oracle_counterexample
  have ho7 := PNP.OracleCounterexample.o07_simultaneous_q1_q4_failure
  have ho8 := PNP.OracleCounterexample.o08_extensional_equality_separation
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  have hmeta := PNP.WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier
  refine ⟨⟨⟨ho5.1, ho7.1, ho7.2.2.2.1, ho7.2.2.2.2.2.2.2.1, ho7.2.2.2.2.2.2.2.2.2,
      ho8.1, ho8.2.2.2.2.2.2.1⟩, ⟨p₁, p₂, hp_eq, hp_ne⟩⟩,
    ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
        ⟨h.1, h.2.1⟩⟩,
    ⟨PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
      fun D c ε a₀ hD hc hε ha =>
        let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
        ⟨h.2.2.1, h.2.2.2.1⟩,
      PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩,
    ⟨PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
      fun f n => (PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier f n).1,
      hmeta.2.2.1, hmeta.2.2.2.1⟩⟩

end PNP.GrandBarrierSynthesis
