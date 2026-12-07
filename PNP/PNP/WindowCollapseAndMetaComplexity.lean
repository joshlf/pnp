import PNP.SATCertificate
import PNP.SATPerturbation
import PNP.LocalCorrectness
import PNP.ComputableTableCompiler
import PNP.ConstructiveKarpLipton
import PNP.NaturalProofsBarrier
import PNP.CoNPQuestionsAndKPT
import PNP.BinarySubroutineComposition

/-!
# Window Collapse, Finite-Patch Defect, Levin `Kt` Complexity, and Meta-Complexity Polarity (`PNP.WindowCollapseAndMetaComplexity`)

This module develops four connected results on SAT refuters, local-consistency
window collapse, finite-prefix patching, and time-bounded Kolmogorov complexity:

1. **Obstruction to Everywhere-Large Single-Length Refuters (`everywhere_large_refuter_obstruction`)**:
   - Defines `SliceCorrectFor`, `IoSliceCorrectFor`, `EverywhereLargeLengthRefuterFor`,
     and their `satWord` specializations.
   - Proves `ioSliceCorrectFor_defeats_singleLengthRefuter`: any candidate
     solving infinitely many whole input lengths defeats every everywhere-large
     single-length refuter.
   - Constructs the 2-state `alwaysFalseProg` (defeating any refuter that emits
     UNSAT or malformed instances infinitely often) and proves
     `lacunary_easy_slice_obstruction` unconditionally on lacunary masks.
2. **Prefix/Window Bellman Collapse & Finite-Prefix `BinaryMachine` Patching**:
   - Proves choice-free `passesLocalTests_up_to_length_imp_correct_up_to`,
     `window_patched_self_reduction_collapse` (base advice on `[0, m₀]` plus
     `localTest` on `(m₀, M]` forces correctness on `[0, M]`), and
     `window_unpatched_boundary_obstruction` (without patching `[0, m₀]`,
     boundary defects propagate into arbitrarily long errors).
   - Builds the explicit finite-prefix trie patcher `patchProgram m₀ pMain`,
     proving `eventually_correct_implies_inP_satWord`,
     `eventually_correct_implies_inPPoly_satWord`,
     `not_inP_satWord_imp_unbounded_errors`, and
     `not_inP_satWord_imp_unbounded_local_defects`.
3. **Levin `Kt` Complexity & Logarithmic Counterexample Compression**:
   - Defines `BitGeneratesAux`, `BitGenerates`, `levinKtCost`, and `KtBound`.
   - Proves the linear upper bound `trivial_table_Kt_linear` (via an explicit
     13-state `tableLookupProg`) and the logarithmic compression bound
     `poly_time_generator_has_logarithmic_Kt` for polynomial-time counterexample
     generators.
4. **Circuit/Tableau `K^{poly}` Compression & `NP` vs. `coNP` Polarity Barrier**:
   - Compiles time-bounded truth-table generators into small pure circuits
     (`bounded_time_generator_induces_small_circuit`) via `SATCertificate.tableauDAG`.
   - Proves `firstHardTable_time_bounded_incompressible` and contrasts `InNP`
     compressibility against `coNP` incompressibility (`coSatExists`).
-/

namespace PNP.WindowCollapseAndMetaComplexity

open PNP.FiniteSearch (Formula)
open PNP.ClockedSearch (Executes)

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-! ## Section 1: Refuting Naive Everywhere-Large Single-Length Refuters -/

/-- Clocked candidate `w` decides `L` on all inputs of exact length `m`. -/
def SliceCorrectFor (L : Word → Bool) (w m : Nat) : Prop :=
  ∀ x : Word, x.length = m → PNP.CodedClockedFamily.run w x = some (L x)

/-- Clocked candidate `w` decides `L` across infinitely many whole input lengths. -/
def IoSliceCorrectFor (L : Word → Bool) (w : Nat) : Prop :=
  ∀ m₀ : Nat, ∃ m ≥ m₀, SliceCorrectFor L w m

/-- Specialization of `SliceCorrectFor` to `SATCertificate.satWord`. -/
def SliceCorrect (w m : Nat) : Prop :=
  SliceCorrectFor SATCertificate.satWord w m

/-- Specialization of `IoSliceCorrectFor` to `SATCertificate.satWord`. -/
def IoSliceCorrect (w : Nat) : Prop :=
  IoSliceCorrectFor SATCertificate.satWord w

/-- An everywhere-large single-length refuter maps each `(w, m)` to a word of length `m`
that refutes `w` against `L` for all sufficiently large lengths `m ≥ m₀`. -/
def EverywhereLargeLengthRefuterFor (L : Word → Bool) (g : Nat → Nat → Word) : Prop :=
  ∀ w : Nat, ∃ m₀ : Nat, ∀ m ≥ m₀,
    (g w m).length = m ∧ PNP.CodedClockedFamily.run w (g w m) ≠ some (L (g w m))

/-- Specialization of `EverywhereLargeLengthRefuterFor` to `SATCertificate.satWord`. -/
def EverywhereLargeLengthRefuter (g : Nat → Nat → Word) : Prop :=
  EverywhereLargeLengthRefuterFor SATCertificate.satWord g

/-- `IoSliceCorrectFor` is equivalent to beating every everywhere-large single-length refuter. -/
theorem ioSliceCorrectFor_defeats_singleLengthRefuter (L : Word → Bool) (w : Nat) :
    IoSliceCorrectFor L w ↔
      ¬∃ m₀ : Nat, ∀ m ≥ m₀, ∃ x : Word,
        x.length = m ∧ PNP.CodedClockedFamily.run w x ≠ some (L x) := by
  constructor
  · rintro hio ⟨m₀, hm₀⟩
    obtain ⟨m, hm, hslice⟩ := hio m₀
    obtain ⟨x, hx_len, hx_neq⟩ := hm₀ m hm
    exact hx_neq (hslice x hx_len)
  · intro hnot m₀
    by_contra hnone
    push Not at hnone
    apply hnot
    refine ⟨m₀, fun m hm => ?_⟩
    by_contra hx
    push Not at hx
    exact hnone m hm hx

/-- Specialization of `ioSliceCorrectFor_defeats_singleLengthRefuter` to `satWord`. -/
theorem ioSliceCorrect_defeats_singleLengthRefuter (w : Nat) :
    IoSliceCorrect w ↔
      ¬∃ m₀ : Nat, ∀ m ≥ m₀, ∃ x : Word,
        x.length = m ∧ PNP.CodedClockedFamily.run w x ≠ some (SATCertificate.satWord x) :=
  ioSliceCorrectFor_defeats_singleLengthRefuter SATCertificate.satWord w

/-- If any candidate is `IoSliceCorrectFor L`, no everywhere-large single-length refuter for `L` can exist. -/
theorem ioSliceCorrectFor_not_everywhereLargeRefuter (L : Word → Bool) {w : Nat}
    (hio : IoSliceCorrectFor L w) : ¬∃ g : Nat → Nat → Word, EverywhereLargeLengthRefuterFor L g := by
  rintro ⟨g, hg⟩
  obtain ⟨m₀, hm₀⟩ := hg w
  exact (ioSliceCorrectFor_defeats_singleLengthRefuter L w).mp hio
    ⟨m₀, fun m hm => ⟨g w m, hm₀ m hm⟩⟩

/-- Explicit 2-state program writing `false` in `1` step on any input word. -/
def alwaysFalseProg : BinaryMachine.Program :=
  [[(1, 4), (1, 4), (1, 4)], [(0, 0), (0, 0), (0, 0)]]

/-- Enumeration index of `(alwaysFalseProg, c = 1, k = 0)` in `CodedClockedFamily`. -/
def alwaysFalseIdx : Nat :=
  PNP.CodedClockedFamily.index (Encodable.encode alwaysFalseProg) 1 0

/-- `alwaysFalseProg` halts with `some false` on every input word `x` for any `fuel ≥ 1`. -/
theorem evaluate_alwaysFalseProg (x : Word) (fuel : Nat) (hf : 1 ≤ fuel) :
    BinaryMachine.evaluate alwaysFalseProg x fuel = some false := by
  refine (BinaryMachine.evaluate_spec alwaysFalseProg x fuel false).mpr ?_
  let c₁ : BinaryMachine.Config :=
    (1, (BinaryMachine.initial x).2.1, some false, (BinaryMachine.initial x).2.2.2)
  refine ⟨1, hf, c₁, Executes.next ?_ (Executes.refl c₁), rfl⟩
  · cases x with
    | nil => rfl
    | cons b tl => cases b <;> rfl

/-- `CodedClockedFamily.run alwaysFalseIdx x` always returns `some false`. -/
@[simp] theorem run_alwaysFalseIdx (x : Word) :
    PNP.CodedClockedFamily.run alwaysFalseIdx x = some false := by
  simp only [alwaysFalseIdx, PNP.CodedClockedFamily.run_index, BinaryMachine.evalCode_encode,
    Nat.pow_zero, Nat.mul_one]
  exact evaluate_alwaysFalseProg x 1 (Nat.le_refl 1)

/-- `alwaysFalseIdx` agrees with `satWord` on `List.replicate m false` for every length `m`. -/
theorem alwaysFalse_agrees_replicate_false (m : Nat) :
    PNP.CodedClockedFamily.run alwaysFalseIdx (List.replicate m false) =
      some (SATCertificate.satWord (List.replicate m false)) := by
  rw [run_alwaysFalseIdx, SATCertificate.satWord_replicate_false]

/-- Any refuter emitting UNSAT or malformed words infinitely often fails against `alwaysFalseIdx`. -/
theorem alwaysFalse_defeats_unsat_or_malformed_refuter (g : Nat → Word)
    (hinf : ∀ m₀ : Nat, ∃ m ≥ m₀, SATCertificate.satWord (g m) = false) :
    ¬∃ m₀ : Nat, ∀ m ≥ m₀,
      PNP.CodedClockedFamily.run alwaysFalseIdx (g m) ≠ some (SATCertificate.satWord (g m)) := by
  rintro ⟨m₀, hm₀⟩
  obtain ⟨m, hm, hfalse⟩ := hinf m₀
  exact hm₀ m hm (by rw [run_alwaysFalseIdx, hfalse])

/-- Lacunary easy-slice mask: identically `false` on even lengths, tracking `L` on odd lengths. -/
def lacunaryMask (L : Word → Bool) (x : Word) : Bool :=
  if x.length % 2 = 0 then false else L x

/-- `alwaysFalseIdx` decides `lacunaryMask L` on every even input length, witnessing `IoSliceCorrectFor (lacunaryMask L)`. -/
theorem alwaysFalse_ioSliceCorrect_lacunary (L : Word → Bool) :
    IoSliceCorrectFor (lacunaryMask L) alwaysFalseIdx := by
  intro m₀
  refine ⟨2 * m₀, by omega, fun x hx => ?_⟩
  have heven : x.length % 2 = 0 := by clear * - hx; omega
  rw [run_alwaysFalseIdx]; simp only [lacunaryMask, heven, ↓reduceIte]

/-- Unconditional obstruction to naive everywhere-large single-length refuters on lacunary masks. -/
theorem lacunary_easy_slice_obstruction (L : Word → Bool) :
    ¬∃ g : Nat → Nat → Word, EverywhereLargeLengthRefuterFor (lacunaryMask L) g :=
  ioSliceCorrectFor_not_everywhereLargeRefuter (lacunaryMask L) (alwaysFalse_ioSliceCorrect_lacunary L)

/-- Combined bundle of single-length refuter obstructions (`everywhere_large_refuter_obstruction`). -/
theorem everywhere_large_refuter_obstruction (L : Word → Bool) :
    (∀ w, IoSliceCorrect w ↔
      ¬∃ m₀, ∀ m ≥ m₀, ∃ x : Word,
        x.length = m ∧ PNP.CodedClockedFamily.run w x ≠ some (SATCertificate.satWord x)) ∧
    (∀ m : Nat, PNP.CodedClockedFamily.run alwaysFalseIdx (List.replicate m false) =
      some (SATCertificate.satWord (List.replicate m false))) ∧
    ¬∃ g : Nat → Nat → Word, EverywhereLargeLengthRefuterFor (lacunaryMask L) g :=
  ⟨ioSliceCorrect_defeats_singleLengthRefuter, alwaysFalse_agrees_replicate_false,
    lacunary_easy_slice_obstruction L⟩

/-! ## Section 2: Window Bellman Collapse & Finite-Patch Defect -/

/-- `Classical.choice`-free prefix Bellman collapse: passing `localTest` on all formulas of
encoded length `≤ M` forces exact correctness on all formulas of encoded length `≤ M`. -/
theorem passesLocalTests_up_to_length_imp_correct_up_to (run : PNP.LocalCorrectness.BoundedCandidate)
    (M : Nat)
    (hlocal : ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ M →
      PNP.LocalCorrectness.localTest run f = true) :
    ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ M →
      run n f = some (PNP.FiniteSearch.sat f) := by
  have hstrong : ∀ k : Nat, ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ k →
      (SATCertificate.encodeFormula f).length ≤ M → run n f = some (PNP.FiniteSearch.sat f) := by
    intro k
    induction k with
    | zero =>
        intro n f hle _
        have h2 := SATCertificate.encodeBody_length_ge_two f
        simp only [SATCertificate.encodeFormula, List.length_append,
          SATCertificate.unary_length] at hle
        omega
    | succ k ih =>
        intro n f hle hM
        have hloc := hlocal n f hM
        cases n with
        | zero => exact (PNP.LocalCorrectness.localTest_zero_iff run f).mp hloc
        | succ m =>
            obtain ⟨r₀, r₁, hr₀, hr₁, hres⟩ := (PNP.LocalCorrectness.localTest_succ_iff run m f).mp hloc
            have hsub : ∀ b, (SATCertificate.encodeFormula (f.restrict b)).length ≤ k ∧
                (SATCertificate.encodeFormula (f.restrict b)).length ≤ M := fun b =>
              ⟨Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (SATCertificate.encodeFormula_restrict_length_lt f b) hle),
               Nat.le_trans (Nat.le_of_lt (SATCertificate.encodeFormula_restrict_length_lt f b)) hM⟩
            cases Option.some.inj (hr₀.symm.trans (ih m _ (hsub false).1 (hsub false).2))
            cases Option.some.inj (hr₁.symm.trans (ih m _ (hsub true).1 (hsub true).2))
            exact hres
  exact fun n f hM => hstrong M n f hM hM

/-- Patched candidate replacing entries of encoded length `≤ m₀` with base advice `base`. -/
def patchedWindowEval (m₀ : Nat) (base run : PNP.LocalCorrectness.BoundedCandidate) :
    PNP.LocalCorrectness.BoundedCandidate :=
  fun n f => if (SATCertificate.encodeFormula f).length ≤ m₀ then base n f else run n f

private theorem localTest_eq_true_of_exact_up_to (base run : PNP.LocalCorrectness.BoundedCandidate)
    (m₀ : Nat)
    (hbase : ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ m₀ →
      base n f = some (PNP.FiniteSearch.sat f)) :
    ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ m₀ →
      PNP.LocalCorrectness.localTest (patchedWindowEval m₀ base run) f = true := by
  intro n f hle
  have hcur : patchedWindowEval m₀ base run n f = some (PNP.FiniteSearch.sat f) := by
    simp only [patchedWindowEval, hle, ↓reduceIte, hbase n f hle]
  cases n with
  | zero => exact (PNP.LocalCorrectness.localTest_zero_iff _ f).mpr hcur
  | succ m =>
      have hle₀ : (SATCertificate.encodeFormula (f.restrict false)).length ≤ m₀ :=
        Nat.le_trans (Nat.le_of_lt (SATCertificate.encodeFormula_restrict_length_lt f false)) hle
      have hle₁ : (SATCertificate.encodeFormula (f.restrict true)).length ≤ m₀ :=
        Nat.le_trans (Nat.le_of_lt (SATCertificate.encodeFormula_restrict_length_lt f true)) hle
      exact (PNP.LocalCorrectness.localTest_succ_iff _ m f).mpr
        ⟨PNP.FiniteSearch.sat (f.restrict false), PNP.FiniteSearch.sat (f.restrict true),
          by simp only [patchedWindowEval, hle₀, ↓reduceIte, hbase m (f.restrict false) hle₀],
          by simp only [patchedWindowEval, hle₁, ↓reduceIte, hbase m (f.restrict true) hle₁], hcur⟩

/-- **Window Patched Self-Reduction Collapse (`Classical.choice`-free):**
Exact base advice on `[0, m₀]` together with passing `localTest` on `(m₀, M]`
forces exact correctness on `[0, M]` for `patchedWindowEval` (and on `(m₀, M]`
for `run`). -/
theorem window_patched_self_reduction_collapse (m₀ M : Nat)
    (base run : PNP.LocalCorrectness.BoundedCandidate)
    (hbase : ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ m₀ →
      base n f = some (PNP.FiniteSearch.sat f))
    (hwin : ∀ n (f : Formula n), m₀ < (SATCertificate.encodeFormula f).length →
      (SATCertificate.encodeFormula f).length ≤ M →
      PNP.LocalCorrectness.localTest (patchedWindowEval m₀ base run) f = true) :
    (∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ M →
      patchedWindowEval m₀ base run n f = some (PNP.FiniteSearch.sat f)) ∧
    (∀ n (f : Formula n), m₀ < (SATCertificate.encodeFormula f).length →
      (SATCertificate.encodeFormula f).length ≤ M →
      run n f = some (PNP.FiniteSearch.sat f)) := by
  have hall : ∀ n (f : Formula n), (SATCertificate.encodeFormula f).length ≤ M →
      patchedWindowEval m₀ base run n f = some (PNP.FiniteSearch.sat f) := by
    refine passesLocalTests_up_to_length_imp_correct_up_to (patchedWindowEval m₀ base run) M
      fun n f hle => ?_
    by_cases hbase_case : (SATCertificate.encodeFormula f).length ≤ m₀
    · exact localTest_eq_true_of_exact_up_to (run := run) base m₀ hbase n f hbase_case
    · exact hwin n f (Nat.lt_of_not_ge hbase_case) hle
  refine ⟨hall, fun n f hgt hle => ?_⟩
  have hpatched := hall n f hle
  have hnotle : ¬ (SATCertificate.encodeFormula f).length ≤ m₀ := Nat.not_le_of_gt hgt
  simp only [patchedWindowEval, hnotle, ↓reduceIte] at hpatched
  exact hpatched

/-- Recursive boundary-corrupted evaluator: flips `sat` when `|encodeFormula f| ≤ m₀`, and
honors downward self-reduction above `m₀`. -/
def adversarialEval (m₀ : Nat) : {n : Nat} → Formula n → Bool
  | 0, f =>
      if (SATCertificate.encodeFormula f).length ≤ m₀ then !PNP.FiniteSearch.sat f
      else PNP.FiniteSearch.sat f
  | _ + 1, f =>
      if (SATCertificate.encodeFormula f).length ≤ m₀ then !PNP.FiniteSearch.sat f
      else adversarialEval m₀ (f.restrict false) || adversarialEval m₀ (f.restrict true)

/-- `BoundedCandidate` wrapper around `adversarialEval m₀`. -/
def adversarialRun (m₀ : Nat) : PNP.LocalCorrectness.BoundedCandidate :=
  fun _ f => some (adversarialEval m₀ f)

/-- `SATCertificate.encodeFormula (.falsum : Formula n)` has exact bit-length `n + 3`. -/
theorem encodeFormula_falsum_length (n : Nat) :
    (SATCertificate.encodeFormula (.falsum : Formula n)).length = n + 3 := by
  simp only [SATCertificate.encodeFormula, SATCertificate.encodeBody, List.length_append,
    SATCertificate.unary_length, List.length_cons, List.length_nil]

private theorem sat_falsum : ∀ k : Nat, PNP.FiniteSearch.sat (.falsum : Formula k) = false
  | 0 => rfl
  | k + 1 => by simp only [PNP.FiniteSearch.sat, PNP.FiniteSearch.Formula.restrict, sat_falsum k]; rfl

/-- For `m₀ ≥ 3`, `adversarialEval m₀` evaluates `.falsum : Formula k` to `true` for every arity `k`. -/
theorem adversarialEval_falsum_eq_true {m₀ : Nat} (hm₀ : 3 ≤ m₀) :
    ∀ k : Nat, adversarialEval m₀ (.falsum : Formula k) = true := by
  intro k
  induction k with
  | zero =>
      have hle : (SATCertificate.encodeFormula (.falsum : Formula 0)).length ≤ m₀ := by
        rw [encodeFormula_falsum_length]; omega
      simp only [adversarialEval, hle, ↓reduceIte, sat_falsum]; rfl
  | succ k ih =>
      by_cases hle : (SATCertificate.encodeFormula (.falsum : Formula (k + 1))).length ≤ m₀
      · simp only [adversarialEval, hle, ↓reduceIte, sat_falsum]; rfl
      · simp only [adversarialEval, hle, ↓reduceIte, PNP.FiniteSearch.Formula.restrict, ih]; rfl

/-- **Unpatched Boundary Obstruction (`Classical.choice`-free):**
Without patching the base `[0, m₀]` (`m₀ ≥ 3`), `adversarialRun m₀` passes
`localTest` on every formula of length `> m₀`, yet errs on arbitrarily long
formulas `> M` for every `M`. -/
theorem window_unpatched_boundary_obstruction (m₀ : Nat) :
    (∀ n (f : Formula n), m₀ < (SATCertificate.encodeFormula f).length →
      PNP.LocalCorrectness.localTest (adversarialRun m₀) f = true) ∧
    (3 ≤ m₀ → ∀ M : Nat, ∃ (n : Nat) (f : Formula n),
      M < (SATCertificate.encodeFormula f).length ∧
      adversarialRun m₀ n f ≠ some (PNP.FiniteSearch.sat f)) := by
  constructor
  · intro n f hgt
    have hnot : ¬ (SATCertificate.encodeFormula f).length ≤ m₀ := Nat.not_le_of_gt hgt
    cases n with
    | zero =>
        apply (PNP.LocalCorrectness.localTest_zero_iff _ f).mpr
        simp only [adversarialRun, adversarialEval, hnot, ↓reduceIte, PNP.FiniteSearch.sat]
    | succ m =>
        apply (PNP.LocalCorrectness.localTest_succ_iff _ m f).mpr
        exact ⟨adversarialEval m₀ (f.restrict false), adversarialEval m₀ (f.restrict true),
          rfl, rfl, by simp only [adversarialRun, adversarialEval, hnot, ↓reduceIte]⟩
  · intro hm₀ M
    refine ⟨max m₀ M, .falsum, ?_, ?_⟩
    · rw [encodeFormula_falsum_length]; omega
    · simp only [adversarialRun, adversarialEval_falsum_eq_true hm₀, sat_falsum]; nofun

/-! ### Uniform `BinaryMachine` Finite-Prefix Patcher -/

/-- Reversed word encoded at binary-heap vertex `q`. -/
def heapRevWord : Nat → Word
  | 0 => []
  | q + 1 => decide (q % 2 = 1) :: heapRevWord (q / 2)

private theorem heapRevWord_left (q : Nat) : heapRevWord (2 * q + 1) = false :: heapRevWord q := by
  have hm : (2 * q) % 2 = 0 := by omega
  have hd : (2 * q) / 2 = q := by omega
  rw [heapRevWord, hm, hd]
  rfl

private theorem heapRevWord_right (q : Nat) : heapRevWord (2 * q + 2) = true :: heapRevWord q := by
  have h1 : 2 * q + 2 = (2 * q + 1) + 1 := by omega
  have hm : (2 * q + 1) % 2 = 1 := by omega
  have hd : (2 * q + 1) / 2 = q := by omega
  rw [h1, heapRevWord, hm, hd]
  rfl

private theorem heapRevWord_idx_lt (q : Nat) :
    q + 1 < 2 ^ ((heapRevWord q).length + 1) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
      cases q with
      | zero => rw [heapRevWord]; exact Nat.one_lt_two
      | succ p =>
          have ihp := ih (p / 2) (by omega)
          have hpow : 2 ^ ((heapRevWord (p + 1)).length + 1) =
              2 * 2 ^ ((heapRevWord (p / 2)).length + 1) := by
            simp only [heapRevWord, List.length_cons, Nat.pow_succ]; omega
          omega

/-- Every binary-heap index `q` representing a word of length `≤ m₁` satisfies `q < 2 ^ (m₁ + 1) - 1`. -/
theorem heapRevWord_lt_treeSize {q m₁ : Nat} (hlen : (heapRevWord q).length ≤ m₁) :
    q < 2 ^ (m₁ + 1) - 1 := by
  have hlt := heapRevWord_idx_lt q
  have hpow : 2 ^ ((heapRevWord q).length + 1) ≤ 2 ^ (m₁ + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)
  omega

/-- Target state index in the rewind chain (`0` jumps to `preLen`, `1..m₁` to `treeSize + k`). -/
def rewindTarget (m₁ k : Nat) : Nat :=
  if k = 0 then (2 ^ (m₁ + 1) - 1) + 1 + m₁ else (2 ^ (m₁ + 1) - 1) + k

private def prefixTreeRows (m₁ : Nat) : BinaryMachine.Program :=
  let treeSize := 2 ^ (m₁ + 1) - 1
  (List.range treeSize).map fun q =>
    let pref := (heapRevWord q).reverse
    let ansOp := if SATCertificate.satWord pref then 5 else 4
    if pref.length < m₁ then [(treeSize, ansOp), (2 * q + 1, 2), (2 * q + 2, 2)]
    else [(treeSize, ansOp), (rewindTarget m₁ m₁, 4), (rewindTarget m₁ m₁, 5)]

/-- Prefix table for `patchProgram (m₁ + 1) pMain`, checking length `< m₁ + 1` via a depth-`m₁`
binary trie, halting directly on short words, and rewinding cleanly back to `initial x` on long words. -/
def prefixPre (m₁ : Nat) : BinaryMachine.Program :=
  prefixTreeRows m₁ ++ [[(0, 0), (0, 0), (0, 0)]] ++
    (List.range m₁).map fun j => let t := rewindTarget m₁ j; [(t, 1), (t, 1), (t, 1)]

/-- Exact state count of the prefix trie and rewind table `prefixPre m₁`. -/
@[simp] theorem prefixPre_length (m₁ : Nat) :
    (prefixPre m₁).length = (2 ^ (m₁ + 1) - 1) + 1 + m₁ := by
  simp only [prefixPre, prefixTreeRows, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]

/-- Patched `BinaryMachine.Program` answering `|x| < m₀` exactly and delegating `|x| ≥ m₀`
to `pMain` from the exact restored initial configuration `(shiftConfig preLen (initial x))`. -/
def patchProgram (m₀ : Nat) (pMain : BinaryMachine.Program) : BinaryMachine.Program :=
  match m₀ with
  | 0 => pMain
  | m₁ + 1 => PNP.BinarySubroutineComposition.linked (prefixPre m₁) pMain []

/-- Halting output of `p` at configuration `c` is preserved when `p` is linked between `pre` and `post`. -/
theorem haltOutput_linked (pre post : BinaryMachine.Program) {p : BinaryMachine.Program}
    {c : BinaryMachine.Config} {b : Bool} (h : BinaryMachine.haltOutput p c = some b) :
    BinaryMachine.haltOutput (PNP.BinarySubroutineComposition.linked pre p post)
      (PNP.BinarySubroutineComposition.shiftConfig pre.length c) = some b := by
  unfold BinaryMachine.haltOutput at h ⊢
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rw [hl] at h; cases h
  | some ins =>
      have hlt := PNP.BinarySubroutineComposition.lookup_label_lt hl
      have hlink := PNP.BinarySubroutineComposition.lookup_linked pre p post c.1 c.2.2.1 hlt
      simp only [PNP.BinarySubroutineComposition.shiftConfig, hlink, hl, Option.map_some,
        Option.bind_some, PNP.BinarySubroutineComposition.relocateInstruction]
      rw [hl] at h; exact h

private theorem step_right_map {p : BinaryMachine.Program} {q next : Nat}
    {hd : BinaryMachine.Symbol} {l : List BinaryMachine.Symbol} {u : Word}
    (hl : BinaryMachine.lookup p q hd = some (next, 2)) (hlt : next < p.length) :
    BinaryMachine.step p (q, l, hd, u.map some) =
      some (next, hd :: l, (u.map some).head?.getD none, (u.map some).tail) := by
  simp only [BinaryMachine.step, hl, Option.bind_some, hlt, ↓reduceIte]
  cases u <;> rfl

private theorem step_write_of_lookup {p : BinaryMachine.Program} {q next : Nat}
    {b : Bool} {hd : BinaryMachine.Symbol} {l r : List BinaryMachine.Symbol}
    (hl : BinaryMachine.lookup p q hd = some (next, if b then 5 else 4)) (hlt : next < p.length) :
    BinaryMachine.step p (q, l, hd, r) = some (next, l, some b, r) := by
  simp only [BinaryMachine.step, hl, Option.bind_some, hlt, ↓reduceIte]
  cases b <;> rfl

private theorem lookup_of_row {p : BinaryMachine.Program} {q : Nat}
    {row : List BinaryMachine.Instruction} {a : BinaryMachine.Symbol}
    (hrow : p[q]? = some row) :
    BinaryMachine.lookup p q a = row[Encodable.encode a]? := by
  simp only [BinaryMachine.lookup, hrow, Option.bind_some]

private theorem haltOutput_of_row {p : BinaryMachine.Program} {q : Nat}
    {b : Bool} {l r : List BinaryMachine.Symbol}
    (hrow : p[q]? = some [(0, 0), (0, 0), (0, 0)]) :
    BinaryMachine.haltOutput p (q, l, some b, r) = some b := by
  cases b <;> simp only [BinaryMachine.haltOutput, BinaryMachine.lookup, hrow, Option.bind_some,
    Encodable.encode_some, Encodable.encode_false, Encodable.encode_true,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte]

private theorem prefixPre_tree_length (m₁ : Nat) :
    (prefixTreeRows m₁).length = 2 ^ (m₁ + 1) - 1 := by
  simp only [prefixTreeRows, List.length_map, List.length_range]

private theorem getElem?_prefixPre_tree {m₁ q : Nat} (hq : q < 2 ^ (m₁ + 1) - 1) :
    (let pre := prefixPre m₁; pre[q]?) =
      some (let pref := (heapRevWord q).reverse
        let ansOp := if SATCertificate.satWord pref then 5 else 4
        if pref.length < m₁ then [(2 ^ (m₁ + 1) - 1, ansOp), (2 * q + 1, 2), (2 * q + 2, 2)]
        else [(2 ^ (m₁ + 1) - 1, ansOp), (rewindTarget m₁ m₁, 4), (rewindTarget m₁ m₁, 5)]) := by
  dsimp only; unfold prefixPre
  rw [List.append_assoc, List.getElem?_append_left (by rw [prefixPre_tree_length]; exact hq)]
  simp only [prefixTreeRows, List.getElem?_map, List.getElem?_range hq, Option.map_some]

private theorem getElem?_prefixPre_halt (m₁ : Nat) :
    (let pre := prefixPre m₁; pre[2 ^ (m₁ + 1) - 1]?) = some [(0, 0), (0, 0), (0, 0)] := by
  dsimp only; unfold prefixPre
  have htree := prefixPre_tree_length m₁
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, htree]; omega),
    List.getElem?_append_right (by rw [htree]), htree, Nat.sub_self]; rfl

private theorem getElem?_prefixPre_rewind {m₁ j : Nat} (hj : j < m₁) :
    (let pre := prefixPre m₁; pre[(2 ^ (m₁ + 1) - 1) + 1 + j]?) =
      some [(rewindTarget m₁ j, 1), (rewindTarget m₁ j, 1), (rewindTarget m₁ j, 1)] := by
  dsimp only; unfold prefixPre
  have hp : (prefixTreeRows m₁ ++ ([[(0, 0), (0, 0), (0, 0)]] : BinaryMachine.Program)).length =
      (2 ^ (m₁ + 1) - 1) + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, prefixPre_tree_length]
  rw [List.getElem?_append_right (by rw [hp]; omega), hp, Nat.add_sub_cancel_left]
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some]

private theorem linked_eq_prefix_append (pre pMain : BinaryMachine.Program) :
    PNP.BinarySubroutineComposition.linked pre pMain [] =
      pre ++ PNP.BinarySubroutineComposition.relocate pre.length pMain := by
  simp only [PNP.BinarySubroutineComposition.linked, List.append_nil]

private theorem patch_short_finish (m₁ : Nat) (pMain : BinaryMachine.Program)
    (q : Nat) (pref : Word) (hq : q < 2 ^ (m₁ + 1) - 1)
    (hrev : heapRevWord q = pref.reverse) :
    let prog := patchProgram (m₁ + 1) pMain
    let fin : BinaryMachine.Config :=
      (2 ^ (m₁ + 1) - 1, pref.reverse.map some, some (SATCertificate.satWord pref), [])
    BinaryMachine.step prog (q, pref.reverse.map some, none, []) = some fin ∧
      BinaryMachine.haltOutput prog fin = some (SATCertificate.satWord pref) := by
  intro prog fin
  let pre := prefixPre m₁
  have hrow : prog[q]? = pre[q]? := by
    simp only [prog, pre, patchProgram, linked_eq_prefix_append]
    exact List.getElem?_append_left (by rw [prefixPre_length]; omega)
  have hhalt : prog[2 ^ (m₁ + 1) - 1]? = some [(0, 0), (0, 0), (0, 0)] := by
    simp only [prog, patchProgram, linked_eq_prefix_append]
    rw [List.getElem?_append_left (by rw [prefixPre_length]; omega)]
    exact getElem?_prefixPre_halt m₁
  have hlt_halt : 2 ^ (m₁ + 1) - 1 < prog.length := by
    simp only [prog, patchProgram, PNP.BinarySubroutineComposition.linked_length, prefixPre_length]
    omega
  have hpfx_pref : (heapRevWord q).reverse = pref := by rw [hrev, List.reverse_reverse]
  constructor
  · have hrow' := hrow.trans (getElem?_prefixPre_tree hq)
    have hl : BinaryMachine.lookup prog q none =
        some (2 ^ (m₁ + 1) - 1, if SATCertificate.satWord pref then 5 else 4) := by
      rw [lookup_of_row hrow', hpfx_pref]
      by_cases hsl : pref.length < m₁
      · simp only [hsl, ↓reduceIte, Encodable.encode_none, List.getElem?_cons_zero]
      · simp only [hsl, ↓reduceIte, Encodable.encode_none, List.getElem?_cons_zero]
    exact step_write_of_lookup hl hlt_halt
  · exact haltOutput_of_row hhalt

private theorem patch_rewind_exec (m₁ : Nat) (pMain : BinaryMachine.Program)
    (hp_pos : 0 < pMain.length) (x : Word) :
    ∀ (rev_pre : Word) (hd : Bool) (suf : Word),
      rev_pre.length ≤ m₁ →
      rev_pre.reverse ++ hd :: suf = x →
      Executes (BinaryMachine.step (patchProgram (m₁ + 1) pMain))
        (rewindTarget m₁ rev_pre.length, rev_pre.map some, some hd, suf.map some)
        rev_pre.length
        (PNP.BinarySubroutineComposition.shiftConfig (prefixPre m₁).length
          (BinaryMachine.initial x)) := by
  intro rev_pre
  induction rev_pre with
  | nil =>
      intro hd suf _ hx
      simp only [List.reverse_nil, List.nil_append] at hx
      subst hx
      simp only [List.length_nil, rewindTarget, ↓reduceIte, List.map_nil,
        PNP.BinarySubroutineComposition.shiftConfig, BinaryMachine.initial, prefixPre_length,
        List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons]
      exact Executes.refl _
  | cons a tl ih =>
      intro hd suf hlen hx
      have hlen_tl : tl.length < m₁ := by simp only [List.length_cons] at hlen; omega
      have hrt : rewindTarget m₁ (a :: tl).length = (2 ^ (m₁ + 1) - 1) + 1 + tl.length := by
        simp only [rewindTarget, List.length_cons]
        split <;> omega
      let prog := patchProgram (m₁ + 1) pMain
      have hrow : prog[(2 ^ (m₁ + 1) - 1) + 1 + tl.length]? =
          some [(rewindTarget m₁ tl.length, 1), (rewindTarget m₁ tl.length, 1),
            (rewindTarget m₁ tl.length, 1)] := by
        simp only [prog, patchProgram, linked_eq_prefix_append]
        rw [List.getElem?_append_left (by rw [prefixPre_length]; omega)]
        exact getElem?_prefixPre_rewind hlen_tl
      have htgt_lt : rewindTarget m₁ tl.length < prog.length := by
        simp only [prog, patchProgram, PNP.BinarySubroutineComposition.linked_length, prefixPre_length,
          rewindTarget]
        split <;> omega
      have hstep : BinaryMachine.step prog
          (rewindTarget m₁ (a :: tl).length, (a :: tl).map some, some hd, suf.map some) =
          some (rewindTarget m₁ tl.length, tl.map some, some a, (hd :: suf).map some) := by
        have hl : BinaryMachine.lookup prog ((2 ^ (m₁ + 1) - 1) + 1 + tl.length) (some hd) =
            some (rewindTarget m₁ tl.length, 1) := by
          rw [lookup_of_row hrow]; cases hd <;> rfl
        rw [hrt]
        simp only [BinaryMachine.step, hl, Option.bind_some, htgt_lt, ↓reduceIte,
          List.map_cons, BinaryMachine.action, BinaryMachine.left,
          List.tail_cons, List.head?_cons, Option.getD_some, Option.map_some]
      have hx' : tl.reverse ++ a :: hd :: suf = x := by
        rw [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hx; exact hx
      exact Executes.next hstep (ih a (hd :: suf) (Nat.le_of_lt hlen_tl) hx')

private theorem patch_scan_exec (m₁ : Nat) (pMain : BinaryMachine.Program)
    (hp_pos : 0 < pMain.length) (x : Word) :
    ∀ (rem pref : Word) (q : Nat),
      pref.length ≤ m₁ →
      pref ++ rem = x →
      heapRevWord q = pref.reverse →
      (rem.length + pref.length ≤ m₁ →
        ∃ (t : Nat) (fin : BinaryMachine.Config),
          t = rem.length + 1 ∧
          Executes (BinaryMachine.step (patchProgram (m₁ + 1) pMain))
            (q, pref.reverse.map some, (rem.map some).head?.getD none, (rem.map some).tail) t fin ∧
          BinaryMachine.haltOutput (patchProgram (m₁ + 1) pMain) fin = some (SATCertificate.satWord x)) ∧
      (m₁ + 1 ≤ rem.length + pref.length →
        ∃ t : Nat, t = (m₁ - pref.length) + 1 + m₁ ∧
          Executes (BinaryMachine.step (patchProgram (m₁ + 1) pMain))
            (q, pref.reverse.map some, (rem.map some).head?.getD none, (rem.map some).tail) t
            (PNP.BinarySubroutineComposition.shiftConfig (prefixPre m₁).length
              (BinaryMachine.initial x))) := by
  intro rem
  induction rem with
  | nil =>
      intro pref q hlen hx hrev
      have hq : q < 2 ^ (m₁ + 1) - 1 := heapRevWord_lt_treeSize (by rw [hrev, List.length_reverse]; exact hlen)
      have hpx : pref = x := by rw [List.append_nil] at hx; exact hx
      constructor
      · intro _
        obtain ⟨hstep, hhalt⟩ := patch_short_finish m₁ pMain q pref hq hrev
        refine ⟨1, _, rfl, Executes.next hstep (Executes.refl _), ?_⟩
        rw [← hpx]; exact hhalt
      · intro hge
        simp only [List.length_nil, Nat.zero_add] at hge
        clear * - hlen hge; omega
  | cons b rest ih =>
      intro pref q hlen hx hrev
      have hq : q < 2 ^ (m₁ + 1) - 1 := heapRevWord_lt_treeSize (by rw [hrev, List.length_reverse]; exact hlen)
      let prog := patchProgram (m₁ + 1) pMain
      let pre := prefixPre m₁
      have hrow : prog[q]? = pre[q]? := by
        simp only [prog, pre, patchProgram, linked_eq_prefix_append]
        exact List.getElem?_append_left (by rw [prefixPre_length]; clear * - hq; omega)
      have hrow' := hrow.trans (getElem?_prefixPre_tree hq)
      have hpfx_pref : (heapRevWord q).reverse = pref := by rw [hrev, List.reverse_reverse]
      by_cases hlt : pref.length < m₁
      · let q' := if b then 2 * q + 2 else 2 * q + 1
        have hlen' : (pref ++ [b]).length ≤ m₁ := by
          simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hlt; omega
        have hx' : (pref ++ [b]) ++ rest = x := by
          rw [List.append_assoc, List.cons_append, List.nil_append]; exact hx
        have hrev' : heapRevWord q' = (pref ++ [b]).reverse := by
          rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, ← hrev]
          cases b
          · exact heapRevWord_left q
          · exact heapRevWord_right q
        have hq' : q' < 2 ^ (m₁ + 1) - 1 := heapRevWord_lt_treeSize (by rw [hrev', List.length_reverse]; exact hlen')
        have hq'_lt : q' < prog.length := by
          simp only [prog, patchProgram, PNP.BinarySubroutineComposition.linked_length, prefixPre_length]
          clear * - hp_pos hq'; omega
        have hstep : BinaryMachine.step prog
            (q, pref.reverse.map some, some b, rest.map some) =
            some (q', (pref ++ [b]).reverse.map some,
              (rest.map some).head?.getD none, (rest.map some).tail) := by
          have hl : BinaryMachine.lookup prog q (some b) = some (q', 2) := by
            rw [lookup_of_row hrow', hpfx_pref]
            simp only [hlt, ↓reduceIte]
            cases b <;> rfl
          rw [step_right_map hl hq'_lt]
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons]
        obtain ⟨ih_short, ih_long⟩ := ih (pref ++ [b]) q' hlen' hx' hrev'
        constructor
        · intro hsum
          obtain ⟨t, fin, ht, hex, hhalt⟩ := ih_short (by simp only [List.length_append, List.length_cons, List.length_nil] at hsum ⊢; omega)
          refine ⟨t + 1, fin, by simp only [List.length_cons] at ht ⊢; omega, ?_, hhalt⟩
          simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons]
          exact Executes.next hstep hex
        · intro hge
          obtain ⟨t, ht, hex⟩ := ih_long (by simp only [List.length_append, List.length_cons, List.length_nil] at hge ⊢; omega)
          refine ⟨t + 1, by simp only [List.length_append, List.length_cons, List.length_nil] at ht ⊢; omega, ?_⟩
          simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons]
          exact Executes.next hstep hex
      · have heq : pref.length = m₁ := by clear * - hlen hlt; omega
        constructor
        · intro hsum
          simp only [List.length_cons] at hsum
          clear * - heq hsum; omega
        · intro _
          have hrt_lt : rewindTarget m₁ m₁ < prog.length := by
            simp only [prog, patchProgram, PNP.BinarySubroutineComposition.linked_length,
              prefixPre_length, rewindTarget]
            split <;> clear * - hp_pos <;> omega
          have hstep : BinaryMachine.step prog
              (q, pref.reverse.map some, some b, rest.map some) =
              some (rewindTarget m₁ pref.reverse.length, pref.reverse.map some,
                some b, rest.map some) := by
            have hl : BinaryMachine.lookup prog q (some b) =
                some (rewindTarget m₁ m₁, if b then 5 else 4) := by
              rw [lookup_of_row hrow', hpfx_pref]
              simp only [hlt, ↓reduceIte]
              cases b <;> rfl
            rw [show pref.reverse.length = m₁ by simp only [List.length_reverse, heq]]
            exact step_write_of_lookup hl hrt_lt
          have hrew := patch_rewind_exec m₁ pMain hp_pos x pref.reverse b rest
            (by rw [List.length_reverse, heq]) (by rw [List.reverse_reverse]; exact hx)
          refine ⟨1 + m₁, by clear * - heq; omega, ?_⟩
          have hexc := Executes.next hstep hrew
          rw [List.length_reverse, heq, Nat.add_comm] at hexc; exact hexc

private theorem executes_trans {α : Type} {step : α → Option α} {a b c : α} {t₁ t₂ : Nat}
    (h₁ : Executes step a t₁ b) (h₂ : Executes step b t₂ c) :
    Executes step a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => rw [Nat.zero_add]; exact h₂
  | next hs _ ih =>
      rw [Nat.add_right_comm]
      exact Executes.next hs (ih h₂)

/-- **Constructive Finite-Patch Collapse (`eventually_correct_implies_inP_satWord`):**
Any clocked `CodedClockedFamily` candidate agreeing with `satWord` from some
length `m₀` onward yields a polynomial-time `BinaryMachine` decider
`patchProgram m₀ pMain` for `satWord` on all inputs (`Classical.choice`-free). -/
theorem eventually_correct_implies_inP_satWord :
    (∃ w m₀ : Nat, ∀ xs : Word, m₀ ≤ xs.length →
      PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs)) →
      SATCertificate.InP SATCertificate.satWord := by
  rintro ⟨w, m₀, hw⟩
  rcases he : PNP.CodedClockedFamily.enumerate w with ⟨e, c, k⟩
  let pMain := BinaryMachine.decodeProgram e
  have hmain : ∀ xs : Word, m₀ ≤ xs.length →
      BinaryMachine.evaluate pMain xs (c * (xs.length + 1) ^ k) =
        some (SATCertificate.satWord xs) := by
    intro xs hxs
    have hrun := hw xs hxs
    simp only [PNP.CodedClockedFamily.run, PNP.ClockedDiagonal.withClocks,
      PNP.ClockedDiagonal.suppliedClock, he, BinaryMachine.evalCode] at hrun
    exact hrun
  refine ⟨patchProgram m₀ pMain, c + 2 * m₀, k, fun x => ?_⟩
  cases hm : m₀ with
  | zero =>
      simp only [patchProgram]; rw [hm] at hmain; exact hmain x (Nat.zero_le _)
  | succ m₁ =>
      have hpow_pos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
      have h2m₀ : 2 * (m₁ + 1) ≤ (2 * (m₁ + 1)) * (x.length + 1) ^ k :=
        Nat.le_mul_of_pos_right _ hpow_pos
      have hbud_add : (c + 2 * (m₁ + 1)) * (x.length + 1) ^ k =
          c * (x.length + 1) ^ k + 2 * (m₁ + 1) * (x.length + 1) ^ k :=
        Nat.add_mul _ _ _
      have hpos_pMain : 0 < pMain.length := by
        obtain ⟨_, _, fin, _, hhalt⟩ :=
          (BinaryMachine.evaluate_spec pMain (List.replicate (m₁ + 1) false)
            (c * ((List.replicate (m₁ + 1) false).length + 1) ^ k)
            (SATCertificate.satWord (List.replicate (m₁ + 1) false))).mp
            (hmain (List.replicate (m₁ + 1) false) (by simp only [List.length_replicate, hm]; exact Nat.le_refl _))
        unfold BinaryMachine.haltOutput at hhalt
        cases hl : BinaryMachine.lookup pMain fin.1 fin.2.2.1 with
        | none => rw [hl] at hhalt; cases hhalt
        | some _ =>
            have hlt_len := PNP.BinarySubroutineComposition.lookup_label_lt hl
            clear * - hlt_len; omega
      by_cases hlt : x.length ≤ m₁
      · obtain ⟨t, fin, ht, hex, hhalt⟩ :=
          (patch_scan_exec m₁ pMain hpos_pMain x x [] 0 (Nat.zero_le m₁) rfl
            (by rw [heapRevWord, List.reverse_nil])).1 hlt
        refine (BinaryMachine.evaluate_spec (patchProgram (m₁ + 1) pMain) x _ _).mpr
          ⟨t, ?_, fin, hex, hhalt⟩
        clear * - ht hlt h2m₀ hbud_add; omega
      · have hge : m₁ + 1 ≤ x.length := by omega
        obtain ⟨t₁, ht₁, hex₁⟩ :=
          (patch_scan_exec m₁ pMain hpos_pMain x x [] 0 (Nat.zero_le m₁) rfl
            (by rw [heapRevWord, List.reverse_nil])).2 hge
        obtain ⟨t₂, ht₂, fin, hex₂, hhalt⟩ :=
          (BinaryMachine.evaluate_spec pMain x (c * (x.length + 1) ^ k)
            (SATCertificate.satWord x)).mp (hmain x (by rw [hm]; exact hge))
        have hex_main := PNP.BinarySubroutineComposition.executes_linked (prefixPre m₁) [] hex₂
        have hhalt_main := haltOutput_linked (prefixPre m₁) [] hhalt
        have hex_total := executes_trans hex₁ hex_main
        refine (BinaryMachine.evaluate_spec (patchProgram (m₁ + 1) pMain) x _ _).mpr
          ⟨t₁ + t₂, ?_, _, hex_total, hhalt_main⟩
        have hlen_prefix : t₁ ≤ 2 * (m₁ + 1) := by rw [ht₁]; clear * -; omega
        clear * - hlen_prefix ht₂ h2m₀ hbud_add; omega

/-- Non-uniform `InPPoly` corollary of eventual correctness on `satWord`. -/
theorem eventually_correct_implies_inPPoly_satWord :
    (∃ w m₀ : Nat, ∀ xs : Word, m₀ ≤ xs.length →
      PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs)) →
      PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
  fun h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly (eventually_correct_implies_inP_satWord h)

/-- Under `¬InP satWord`, every candidate has errors at arbitrarily large lengths `m₀`. -/
theorem not_inP_satWord_imp_unbounded_errors (hnot : ¬SATCertificate.InP SATCertificate.satWord)
    (w m₀ : Nat) :
    ∃ xs : Word, m₀ ≤ xs.length ∧
      PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs) := by
  by_contra hnone
  push Not at hnone
  exact hnot (eventually_correct_implies_inP_satWord ⟨w, m₀, hnone⟩)

/-- Under `¬InP satWord`, any candidate exact up to `M` and rejecting malformed inputs beyond `M`
must violate `localTest` at some formula strictly longer than `M`. -/
theorem window_unbounded_defects_of_base_exact (hnot : ¬SATCertificate.InP SATCertificate.satWord)
    (w M : Nat)
    (hbase : ∀ xs : Word, xs.length ≤ M →
      PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs))
    (hmal : ∀ xs : Word, M < xs.length → SATCertificate.decodeFormula xs = none →
      PNP.CodedClockedFamily.run w xs = some false) :
    ∃ (n : Nat) (f : Formula n), M < (SATCertificate.encodeFormula f).length ∧
      PNP.LocalCorrectness.localTest (SATCertificate.candidateRun w) f = false := by
  by_contra hnone
  push Not at hnone
  have hlocal : ∀ n (f : Formula n),
      PNP.LocalCorrectness.localTest (SATCertificate.candidateRun w) f = true := by
    intro n f
    by_cases hle : (SATCertificate.encodeFormula f).length ≤ M
    · have hex := hbase (SATCertificate.encodeFormula f) hle
      simp only [SATCertificate.satWord, SATCertificate.decodeFormula_encodeFormula] at hex
      cases n with
      | zero => exact (PNP.LocalCorrectness.localTest_zero_iff _ f).mpr hex
      | succ m =>
          have hle₀ := Nat.le_trans
            (Nat.le_of_lt (SATCertificate.encodeFormula_restrict_length_lt f false)) hle
          have hle₁ := Nat.le_trans
            (Nat.le_of_lt (SATCertificate.encodeFormula_restrict_length_lt f true)) hle
          have he₀ := hbase (SATCertificate.encodeFormula (f.restrict false)) hle₀
          have he₁ := hbase (SATCertificate.encodeFormula (f.restrict true)) hle₁
          simp only [SATCertificate.satWord, SATCertificate.decodeFormula_encodeFormula] at he₀ he₁
          exact (PNP.LocalCorrectness.localTest_succ_iff _ m f).mpr
            ⟨PNP.FiniteSearch.sat (f.restrict false),
              PNP.FiniteSearch.sat (f.restrict true), he₀, he₁, hex⟩
    · have hgt : M < (SATCertificate.encodeFormula f).length := Nat.lt_of_not_ge hle
      have hn := hnone n f hgt
      cases ht : PNP.LocalCorrectness.localTest (SATCertificate.candidateRun w) f with
      | true => rfl
      | false => exact absurd ht hn
  have hmal_all : ∀ xs : Word, SATCertificate.decodeFormula xs = none →
      PNP.CodedClockedFamily.run w xs = some false := by
    intro xs hxs
    by_cases hle : xs.length ≤ M
    · have hb := hbase xs hle
      simp only [SATCertificate.satWord, hxs] at hb; exact hb
    · exact hmal xs (Nat.lt_of_not_ge hle) hxs
  have hcorr : PNP.ClockedDiagonal.CorrectWithinClock PNP.CodedClockedFamily.run
      SATCertificate.satWord w :=
    (SATCertificate.correctWithinClock_satWord_iff_localTests w).mpr
      ⟨fun n f => hlocal n f, hmal_all⟩
  exact hnot (eventually_correct_implies_inP_satWord ⟨w, 0, fun xs _ => hcorr xs⟩)

/-- Alias packaging the unbounded local-defect theorem under `¬InP satWord`. -/
theorem not_inP_satWord_imp_unbounded_local_defects
    (hnot : ¬SATCertificate.InP SATCertificate.satWord) (w M : Nat)
    (hbase : ∀ xs : Word, xs.length ≤ M →
      PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs))
    (hmal : ∀ xs : Word, M < xs.length → SATCertificate.decodeFormula xs = none →
      PNP.CodedClockedFamily.run w xs = some false) :
    ∃ (n : Nat) (f : Formula n), M < (SATCertificate.encodeFormula f).length ∧
      PNP.LocalCorrectness.localTest (SATCertificate.candidateRun w) f = false :=
  window_unbounded_defects_of_base_exact hnot w M hbase hmal

/-! ## Section 3: Levin `Kt` Complexity & Logarithmic Counterexample Dichotomy -/

/-- Program `p` with auxiliary tape `d` computes bit `i` of `y` on `d ++ unary i` in `T` steps. -/
def BitGeneratesAux (p : BinaryMachine.Program) (d y : Word) (T : Nat) : Prop :=
  ∀ i : Nat, i < y.length →
    BinaryMachine.evaluate p (d ++ SATCertificate.unary i) T =
      some (PNP.OracleCircuit.lookup y i)

/-- Auxiliary-free specialization (`d = []`) of `BitGeneratesAux`. -/
def BitGenerates (p : BinaryMachine.Program) (y : Word) (T : Nat) : Prop :=
  BitGeneratesAux p [] y T

/-- Levin time-bounded description cost using `ComputableTableCompiler.encodeProgramNat`. -/
def levinCost (p : BinaryMachine.Program) (d : Word) (yLen T : Nat) : Nat :=
  (PNP.ComputableTableCompiler.encodeProgramNat p).size +
    d.length + Nat.log2 (yLen + 1) + Nat.log2 (T + 1)

/-- `y` has Levin `Kt` complexity at most `B`. -/
def KtBound (y : Word) (B : Nat) : Prop :=
  ∃ (p : BinaryMachine.Program) (d : Word) (T : Nat),
    BitGeneratesAux p d y T ∧ levinCost p d y.length T ≤ B

private def unaryChainRows (y : Word) : BinaryMachine.Program :=
  (List.range y.length).map fun j =>
    [(y.length + 1, 4), (y.length + 1, if PNP.OracleCircuit.lookup y j then 5 else 4), (j + 1, 2)]

/-- Explicit `(|y| + 2)`-state auxiliary-free lookup program answering `unary i` in `i + 1` steps. -/
def unaryChainProg (y : Word) : BinaryMachine.Program :=
  unaryChainRows y ++
  [[(y.length + 1, 4), (y.length + 1, 4), (y.length + 1, 4)], [(0, 0), (0, 0), (0, 0)]]

private theorem getElem?_unaryChain_lt (y : Word) {j : Nat} (hj : j < y.length) :
    (let p := unaryChainProg y; p[j]?) =
      some [(y.length + 1, 4), (y.length + 1, if PNP.OracleCircuit.lookup y j then 5 else 4), (j + 1, 2)] := by
  dsimp only; unfold unaryChainProg
  rw [List.getElem?_append_left (by simp only [unaryChainRows, List.length_map, List.length_range]; exact hj)]
  simp only [unaryChainRows, List.getElem?_map, List.getElem?_range hj, Option.map_some]

private theorem getElem?_unaryChain_halt (y : Word) :
    (let p := unaryChainProg y; p[y.length + 1]?) = some [(0, 0), (0, 0), (0, 0)] := by
  dsimp only; unfold unaryChainProg
  have hr : (unaryChainRows y).length = y.length := by
    simp only [unaryChainRows, List.length_map, List.length_range]
  rw [List.getElem?_append_right (by rw [hr]; omega), hr, Nat.add_sub_cancel_left]; rfl

private theorem unaryChain_exec (y : Word) :
    ∀ (k j : Nat) (l : List BinaryMachine.Symbol),
      j + k < y.length →
      ∃ (t : Nat) (fin : BinaryMachine.Config),
        t ≤ k + 1 ∧
        Executes (BinaryMachine.step (unaryChainProg y))
          (j, l, ((SATCertificate.unary k).map some).head?.getD none,
            ((SATCertificate.unary k).map some).tail) t fin ∧
        BinaryMachine.haltOutput (unaryChainProg y) fin =
          some (PNP.OracleCircuit.lookup y (j + k)) := by
  intro k
  induction k with
  | zero =>
      intro j l hjk
      have hj : j < y.length := by clear * - hjk; omega
      have hrow := getElem?_unaryChain_lt y hj
      have hhalt := getElem?_unaryChain_halt y
      have hlt : y.length + 1 < (unaryChainProg y).length := by
        simp only [unaryChainProg, unaryChainRows, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil]
        clear * -; omega
      let fin : BinaryMachine.Config :=
        (y.length + 1, l, some (PNP.OracleCircuit.lookup y j), [])
      refine ⟨1, fin, Nat.le_refl 1, Executes.next ?_ (Executes.refl fin), haltOutput_of_row hhalt⟩
      · have hl : BinaryMachine.lookup (unaryChainProg y) j (some false) =
            some (y.length + 1, if PNP.OracleCircuit.lookup y j then 5 else 4) := by
          rw [lookup_of_row hrow]; rfl
        rw [SATCertificate.unary, List.replicate_zero, List.nil_append, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons]
        exact step_write_of_lookup hl hlt
  | succ k ih =>
      intro j l hjk
      have hj : j < y.length := by clear * - hjk; omega
      have hrow := getElem?_unaryChain_lt y hj
      have hlt : j + 1 < (unaryChainProg y).length := by
        simp only [unaryChainProg, unaryChainRows, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil]
        clear * - hj; omega
      have hstep : BinaryMachine.step (unaryChainProg y)
          (j, l, ((SATCertificate.unary (k + 1)).map some).head?.getD none,
            ((SATCertificate.unary (k + 1)).map some).tail) =
          some (j + 1, some true :: l,
            ((SATCertificate.unary k).map some).head?.getD none,
            ((SATCertificate.unary k).map some).tail) := by
        have hl : BinaryMachine.lookup (unaryChainProg y) j (some true) = some (j + 1, 2) := by
          rw [lookup_of_row hrow]; rfl
        rw [SATCertificate.unary, List.replicate_succ, List.cons_append, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons]
        exact step_right_map hl hlt
      obtain ⟨t, fin, ht, hex, hhalt⟩ := ih (j + 1) (some true :: l) (by omega)
      refine ⟨t + 1, fin, by omega, Executes.next hstep hex, ?_⟩
      rw [Nat.add_assoc, Nat.add_comm 1 k] at hhalt; exact hhalt

/-- `unaryChainProg y` generates every bit of `y` without auxiliary input in `y.length + 2` steps. -/
theorem unaryChainProg_bitGenerates (y : Word) :
    BitGenerates (unaryChainProg y) y (y.length + 2) := by
  intro i hi
  obtain ⟨t, fin, ht, hex, hhalt⟩ := unaryChain_exec y i 0 [] (by rw [Nat.zero_add]; exact hi)
  refine (BinaryMachine.evaluate_spec (unaryChainProg y) ([] ++ SATCertificate.unary i)
    (y.length + 2) (PNP.OracleCircuit.lookup y i)).mpr ⟨t, by clear * - ht hi; omega, fin, ?_, ?_⟩
  · rw [BinaryMachine.initial, List.nil_append]; exact hex
  · rw [Nat.zero_add] at hhalt; exact hhalt

/-- Unary-pair tape representation of `y` terminated by `false` (`length = 2 * |y| + 1`). -/
def tableData (y : Word) : Word :=
  y.flatMap (fun b => [true, b]) ++ [false]

/-- `tableData y` has exact bit-length `2 * y.length + 1`. -/
@[simp] theorem tableData_length (y : Word) : (tableData y).length = 2 * y.length + 1 := by
  induction y with
  | nil => rfl
  | cons b tl ih =>
      simp only [tableData, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons, List.length_append] at ih ⊢
      omega

/-- Fixed 13-state table-lookup program computing bit `i` of `y` on `tableData y ++ unary i`. -/
def tableLookupProg : BinaryMachine.Program :=
  [ [(12, 4), (12, 4), (1, 3)],
    [(2, 2), (2, 2), (2, 2)],
    [(12, 4), (3, 3), (7, 3)],
    [(4, 2), (4, 2), (4, 2)],
    [(12, 4), (6, 2), (5, 2)],
    [(12, 4), (4, 2), (4, 2)],
    [(12, 4), (6, 2), (11, 4)],
    [(8, 2), (8, 2), (8, 2)],
    [(12, 4), (10, 2), (9, 2)],
    [(12, 4), (8, 2), (8, 2)],
    [(12, 5), (10, 2), (11, 4)],
    [(0, 2), (11, 1), (11, 1)],
    [(0, 0), (0, 0), (0, 0)] ]

private theorem tableLookupProg_len : tableLookupProg.length = 13 := rfl
private theorem tl_lt10 (c : Bool) : (if c then 10 else 6) < tableLookupProg.length := by
  rw [tableLookupProg_len]; split_ifs <;> clear * - <;> omega
private theorem tl_lt8 (c : Bool) : (if c then 8 else 4) < tableLookupProg.length := by
  rw [tableLookupProg_len]; split_ifs <;> clear * - <;> omega

private theorem executes_step_eq {α : Type} {step : α → Option α} {a b c : α} {t t' : Nat}
    (hs : step a = some b) (h : Executes step b t c) (ht : t' = t + 1) :
    Executes step a t' c :=
  ht ▸ Executes.next hs h

private theorem executes_trans_eq {α : Type} {step : α → Option α} {a b c : α}
    {t₁ t₂ t : Nat} (h₁ : Executes step a t₁ b) (h₂ : Executes step b t₂ c)
    (ht : t = t₁ + t₂) : Executes step a t c :=
  ht ▸ executes_trans h₁ h₂

private theorem tableLookup_scanD (c : Bool) :
    ∀ (ys : Word) (l : List BinaryMachine.Symbol) (u : Word),
      Executes (BinaryMachine.step tableLookupProg)
        (if c then 8 else 4, l,
          ((ys.flatMap (fun b => [true, b]) ++ [false] ++ u).map some).head?.getD none,
          ((ys.flatMap (fun b => [true, b]) ++ [false] ++ u).map some).tail)
        (2 * ys.length + 1)
        (if c then 10 else 6,
          ((ys.flatMap (fun b => [true, b]) ++ [false]).reverse.map some) ++ l,
          (u.map some).head?.getD none, (u.map some).tail) := by
  intro ys
  induction ys with
  | nil =>
      intro l u
      refine Executes.next ?_ (Executes.refl _)
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.map_cons,
        List.head?_cons, Option.getD_some, List.tail_cons]
      cases c <;> exact step_right_map rfl (tl_lt10 _)
  | cons b rest ih =>
      intro l u
      have h1 : BinaryMachine.step tableLookupProg
          (if c then 8 else 4, l, some true,
            some b :: (rest.flatMap (fun x => [true, x]) ++ [false] ++ u).map some) =
          some (if c then 9 else 5, some true :: l, some b,
            (rest.flatMap (fun x => [true, x]) ++ [false] ++ u).map some) := by
        cases c <;> rfl
      have h2 : BinaryMachine.step tableLookupProg
          (if c then 9 else 5, some true :: l, some b,
            (rest.flatMap (fun x => [true, x]) ++ [false] ++ u).map some) =
          some (if c then 8 else 4, some b :: some true :: l,
            ((rest.flatMap (fun x => [true, x]) ++ [false] ++ u).map some).head?.getD none,
            ((rest.flatMap (fun x => [true, x]) ++ [false] ++ u).map some).tail) := by
        cases c <;> cases b <;> exact step_right_map rfl (tl_lt8 _)
      have hrw : (((b :: rest).flatMap (fun x => [true, x]) ++ [false]).reverse.map some) ++ l =
          ((rest.flatMap (fun x => [true, x]) ++ [false]).reverse.map some) ++
            (some b :: some true :: l) := by
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [hrw]
      have hex2 := executes_step_eq h2 (ih (some b :: some true :: l) u) rfl
      have hex1 := executes_step_eq h1 hex2 rfl
      rw [show 2 * (b :: rest).length + 1 = (2 * rest.length + 1) + 1 + 1 by
        simp only [List.length_cons]; omega]
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.head?_cons, Option.getD_some, List.tail_cons, List.append_assoc] using hex1

private theorem tableLookup_scanUnary_zero (c : Bool) :
    ∀ (k : Nat) (l : List BinaryMachine.Symbol),
      ∃ fin : BinaryMachine.Config,
        fin.1 = 12 ∧ fin.2.2.1 = some c ∧
        Executes (BinaryMachine.step tableLookupProg)
          (if c then 10 else 6, l, some false, (List.replicate k false).map some)
          (k + 2) fin := by
  intro k
  induction k with
  | zero =>
      intro l
      refine ⟨(12, some false :: l, some c, []), rfl, rfl, ?_⟩
      have h1 : BinaryMachine.step tableLookupProg (if c then 10 else 6, l, some false, []) =
          some (if c then 10 else 6, some false :: l, none, []) := by
        cases c <;> rfl
      have h2 : BinaryMachine.step tableLookupProg
          (if c then 10 else 6, some false :: l, none, []) =
          some (12, some false :: l, some c, []) := by
        cases c <;> rfl
      exact Executes.next h1 (Executes.next h2 (Executes.refl _))
  | succ k ih =>
      intro l
      have h1 : BinaryMachine.step tableLookupProg
          (if c then 10 else 6, l, some false, (List.replicate (k + 1) false).map some) =
          some (if c then 10 else 6, some false :: l, some false,
            (List.replicate k false).map some) := by
        rw [List.replicate_succ, List.map_cons]
        cases c <;> rfl
      obtain ⟨fin, hq, hsym, hex⟩ := ih (some false :: l)
      exact ⟨fin, hq, hsym, executes_step_eq h1 hex (by omega)⟩

private theorem tableLookup_scanUnary_succ (c : Bool) :
    ∀ (k : Nat) (l : List BinaryMachine.Symbol) (r : Word),
      Executes (BinaryMachine.step tableLookupProg)
        (if c then 10 else 6, l,
          ((List.replicate k false ++ true :: r).map some).head?.getD none,
          ((List.replicate k false ++ true :: r).map some).tail)
        (k + 1)
        (11, (List.replicate k false).map some ++ l, some false, r.map some) := by
  intro k
  induction k with
  | zero =>
      intro l r
      refine Executes.next ?_ (Executes.refl _)
      cases c <;> rfl
  | succ k ih =>
      intro l r
      have h1 : BinaryMachine.step tableLookupProg
          (if c then 10 else 6, l, some false,
            ((List.replicate k false ++ true :: r).map some)) =
          some (if c then 10 else 6, some false :: l,
            ((List.replicate k false ++ true :: r).map some).head?.getD none,
            ((List.replicate k false ++ true :: r).map some).tail) := by
        cases c <;> exact step_right_map rfl (tl_lt10 _)
      have hrw : (List.replicate (k + 1) false).map some ++ l =
          (List.replicate k false).map some ++ (some false :: l) := by
        rw [List.replicate_succ', List.map_append, List.append_assoc]
        rfl
      rw [hrw]
      have hex0 := ih (some false :: l) r
      have hex1 := executes_step_eq h1 hex0 rfl
      simpa only [List.replicate_succ, List.cons_append, List.map_cons, List.head?_cons,
        Option.getD_some, List.tail_cons] using hex1

private theorem tableLookup_returnLeft :
    ∀ (revMid : Word) (l0 : List BinaryMachine.Symbol) (hd : Bool) (suf : Word),
      Executes (BinaryMachine.step tableLookupProg)
        (11, revMid.map some ++ none :: l0, some hd, suf.map some)
        (revMid.length + 2)
        (0, none :: l0,
          (((revMid.reverse ++ [hd]) ++ suf).map some).head?.getD none,
          (((revMid.reverse ++ [hd]) ++ suf).map some).tail) := by
  intro revMid
  induction revMid with
  | nil =>
      intro l0 hd suf
      have h1 : BinaryMachine.step tableLookupProg (11, none :: l0, some hd, suf.map some) =
          some (11, l0, none, some hd :: suf.map some) := by
        cases hd <;> rfl
      have h2 : BinaryMachine.step tableLookupProg (11, l0, none, some hd :: suf.map some) =
          some (0, none :: l0, some hd, suf.map some) := rfl
      exact Executes.next h1 (Executes.next h2 (Executes.refl _))
  | cons x xs ih =>
      intro l0 hd suf
      have h1 : BinaryMachine.step tableLookupProg
          (11, some x :: (xs.map some ++ none :: l0), some hd, suf.map some) =
          some (11, xs.map some ++ none :: l0, some x, (hd :: suf).map some) := by
        cases hd <;> rfl
      have hrw : (xs.reverse ++ [x]) ++ hd :: suf = ((x :: xs).reverse ++ [hd]) ++ suf := by
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [← hrw, show (x :: xs).length + 2 = (xs.length + 2) + 1 by simp only [List.length_cons]]
      exact executes_step_eq h1 (ih l0 x (hd :: suf)) rfl

private theorem tableLookup_round_prefix (c : Bool) (y_tail u : Word)
    (l0 : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step tableLookupProg)
      (0, l0, some true, some c :: (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some)
      (2 * y_tail.length + 5)
      (if c then 10 else 6,
        ((y_tail.flatMap (fun b => [true, b]) ++ [false]).reverse.map some) ++ none :: none :: l0,
        (u.map some).head?.getD none, (u.map some).tail) := by
  have h0 : BinaryMachine.step tableLookupProg
      (0, l0, some true, some c :: (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) =
      some (1, l0, none, some c :: (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) := rfl
  have h1 : BinaryMachine.step tableLookupProg
      (1, l0, none, some c :: (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) =
      some (2, none :: l0, some c, (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) := rfl
  have h2 : BinaryMachine.step tableLookupProg
      (2, none :: l0, some c, (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) =
      some (if c then 7 else 3, none :: l0, none,
        (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) := by
    cases c <;> rfl
  have h3 : BinaryMachine.step tableLookupProg
      (if c then 7 else 3, none :: l0, none,
        (y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some) =
      some (if c then 8 else 4, none :: none :: l0,
        ((y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some).head?.getD none,
        ((y_tail.flatMap (fun b => [true, b]) ++ [false] ++ u).map some).tail) := by
    cases c <;> exact step_right_map rfl (tl_lt8 _)
  exact executes_step_eq h0 (executes_step_eq h1 (executes_step_eq h2 (executes_step_eq h3
    (tableLookup_scanD c y_tail (none :: none :: l0) u) rfl) rfl) rfl) (by omega)

private theorem tableLookup_exec :
    ∀ (i : Nat) (y_rem : Word) (j_zeros : Nat) (l0 : List BinaryMachine.Symbol),
      i < y_rem.length →
      ∃ (t : Nat) (fin : BinaryMachine.Config),
        t ≤ (i + 1) * (4 * (y_rem.length + j_zeros + i + 2) + 10) ∧
        fin.1 = 12 ∧ fin.2.2.1 = some (PNP.OracleCircuit.lookup y_rem i) ∧
        Executes (BinaryMachine.step tableLookupProg)
          (0, l0,
            ((y_rem.flatMap (fun b => [true, b]) ++ [false] ++
              List.replicate j_zeros false ++ SATCertificate.unary i).map some).head?.getD none,
            ((y_rem.flatMap (fun b => [true, b]) ++ [false] ++
              List.replicate j_zeros false ++ SATCertificate.unary i).map some).tail)
          t fin := by
  intro i
  induction i with
  | zero =>
      intro y_rem j_zeros l0 hi
      rcases y_rem with _ | ⟨c, y_tail⟩
      · cases hi
      · let u := List.replicate j_zeros false ++ [false]
        have hpre := tableLookup_round_prefix c y_tail u l0
        obtain ⟨fin, hq, hsym, hU⟩ := tableLookup_scanUnary_zero c j_zeros
          (((y_tail.flatMap (fun b => [true, b]) ++ [false]).reverse.map some) ++ none :: none :: l0)
        have hU' : Executes (BinaryMachine.step tableLookupProg)
            (if c then 10 else 6,
              ((y_tail.flatMap (fun b => [true, b]) ++ [false]).reverse.map some) ++ none :: none :: l0,
              (u.map some).head?.getD none, (u.map some).tail)
            (j_zeros + 2) fin := by
          have hu : u = false :: List.replicate j_zeros false := by
            simp only [u]; rw [← List.replicate_succ', List.replicate_succ]
          simpa only [hu, List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons] using hU
        have hex := executes_trans_eq hpre hU' rfl
        refine ⟨(2 * y_tail.length + 5) + (j_zeros + 2), fin, ?_, hq, hsym, ?_⟩
        · simp only [List.length_cons]; omega
        · simpa only [u, SATCertificate.unary, List.replicate_zero, List.flatMap_cons,
            List.cons_append, List.nil_append, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons, List.append_assoc] using hex
  | succ i' ih =>
      intro y_rem j_zeros l0 hi
      rcases y_rem with _ | ⟨c, y_tail⟩
      · cases hi
      · have hi' : i' < y_tail.length := by simp only [List.length_cons] at hi; omega
        let tbl := tableData y_tail
        let u := List.replicate j_zeros false ++ (true :: SATCertificate.unary i')
        have hpre := tableLookup_round_prefix c y_tail u l0
        have hU := tableLookup_scanUnary_succ c j_zeros (tbl.reverse.map some ++ none :: none :: l0)
          (SATCertificate.unary i')
        let mid := List.replicate j_zeros false ++ tbl.reverse
        have hR := tableLookup_returnLeft mid (none :: l0) false (SATCertificate.unary i')
        have hmid_eq : (List.replicate j_zeros false).map some ++ (tbl.reverse.map some ++ none :: none :: l0) =
            mid.map some ++ none :: (none :: l0) := by
          simp only [mid, List.map_append, List.append_assoc]
        have hmid_rev : (mid.reverse ++ [false]) ++ SATCertificate.unary i' =
            tbl ++ List.replicate (j_zeros + 1) false ++ SATCertificate.unary i' := by
          have hrep : (List.replicate j_zeros false).reverse ++ [false] =
              List.replicate (j_zeros + 1) false := by rw [List.reverse_replicate, ← List.replicate_succ']
          simp only [mid, List.reverse_append, List.reverse_reverse, List.append_assoc, hrep]
        rw [hmid_rev] at hR
        obtain ⟨t_rec, fin, ht_rec, hq, hsym, hrec⟩ := ih y_tail (j_zeros + 1) (none :: none :: l0) hi'
        have hU' : Executes (BinaryMachine.step tableLookupProg)
            (if c then 10 else 6, tbl.reverse.map some ++ none :: none :: l0,
              (u.map some).head?.getD none, (u.map some).tail)
            (j_zeros + 1) (11, mid.map some ++ none :: (none :: l0), some false, (SATCertificate.unary i').map some) := by
          rw [← hmid_eq]; exact hU
        have hex_all := executes_trans_eq (executes_trans_eq hpre (executes_trans hU' hR) rfl) hrec rfl
        refine ⟨((2 * y_tail.length + 5) + ((j_zeros + 1) + (mid.length + 2))) + t_rec,
          fin, ?_, hq, hsym, ?_⟩
        · have hmid_len : mid.length = j_zeros + (2 * y_tail.length + 1) := by
            simp only [mid, tbl, List.length_append, List.length_replicate, List.length_reverse, tableData_length]
          have hround_le : (2 * y_tail.length + 5) + ((j_zeros + 1) + (mid.length + 2)) ≤
              4 * ((c :: y_tail).length + j_zeros + (i' + 1) + 2) + 10 := by
            simp only [List.length_cons] at *; omega
          have hrec_le : t_rec ≤ (i' + 1) * (4 * ((c :: y_tail).length + j_zeros + (i' + 1) + 2) + 10) := by
            refine Nat.le_trans ht_rec (Nat.mul_le_mul_left (i' + 1) ?_)
            simp only [List.length_cons]; omega
          refine Nat.le_trans (Nat.add_le_add hround_le hrec_le) ?_
          rw [Nat.add_comm (4 * _ + 10) _, ← Nat.succ_mul]
        · simpa only [u, SATCertificate.unary, List.replicate_succ, List.flatMap_cons,
            List.cons_append, List.nil_append, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons, List.append_assoc] using hex_all

/-- Fixed 13-state `tableLookupProg` with auxiliary tape `tableData y` computes every bit of `y` in `O(|y|^2)` steps. -/
theorem tableLookupProg_bitGeneratesAux (y : Word) :
    BitGeneratesAux tableLookupProg (tableData y) y ((y.length + 1) * (4 * (2 * y.length + 2) + 10)) := by
  intro i hi
  obtain ⟨t, fin, ht, hq, hsym, hex⟩ := tableLookup_exec i y 0 [] hi
  refine (BinaryMachine.evaluate_spec tableLookupProg (tableData y ++ SATCertificate.unary i)
    ((y.length + 1) * (4 * (2 * y.length + 2) + 10)) (PNP.OracleCircuit.lookup y i)).mpr ?_
  have hhalt : BinaryMachine.haltOutput tableLookupProg fin = some (PNP.OracleCircuit.lookup y i) := by
    rw [show fin = (12, fin.2.1, some (PNP.OracleCircuit.lookup y i), fin.2.2.2) from by
      rcases fin with ⟨q, l, sym, r⟩; simp only at hq hsym; rw [hq, hsym]]
    exact haltOutput_of_row rfl
  refine ⟨t, ?_, fin, ?_, hhalt⟩
  · have hmul1 : i + 1 ≤ y.length + 1 := by omega
    have hmul2 : 4 * (y.length + 0 + i + 2) + 10 ≤ 4 * (2 * y.length + 2) + 10 := by omega
    exact Nat.le_trans ht (Nat.mul_le_mul hmul1 hmul2)
  · simpa only [tableData, BinaryMachine.initial, List.replicate_zero, List.append_nil,
      List.append_assoc] using hex

private theorem lt_two_pow_log2_succ : ∀ n : Nat, n < 2 ^ (Nat.log2 n + 1)
  | 0 => Nat.zero_lt_succ 1
  | 1 => Nat.lt_succ_self 1
  | n + 2 => by
      rw [Nat.log2_def]
      have hge : 2 ≤ n + 2 := by omega
      simp only [hge, ↓reduceIte, Nat.pow_succ]
      have ih := lt_two_pow_log2_succ ((n + 2) / 2)
      omega

private theorem log2_le_of_lt_two_pow : ∀ (n k : Nat), n < 2 ^ (k + 1) → Nat.log2 n ≤ k
  | 0, _, _ => Nat.zero_le _
  | 1, _, _ => by rw [show Nat.log2 1 = 0 from rfl]; exact Nat.zero_le _
  | n + 2, 0, hlt => by omega
  | n + 2, k + 1, hlt => by
      rw [Nat.log2_def]
      have hge : 2 ≤ n + 2 := by omega
      simp only [hge, ↓reduceIte]
      have hhalf : (n + 2) / 2 < 2 ^ (k + 1) := by rw [Nat.pow_succ] at hlt; omega
      have ih := log2_le_of_lt_two_pow ((n + 2) / 2) k hhalf
      omega

private theorem log2_mul_add_one_le (a b : Nat) :
    Nat.log2 (a * b + 1) ≤ Nat.log2 (a + 1) + Nat.log2 (b + 1) + 1 := by
  have ha := lt_two_pow_log2_succ (a + 1)
  have hb := lt_two_pow_log2_succ (b + 1)
  have h1 : a * b + 1 ≤ (a + 1) * (b + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hmul : (a + 1) * (b + 1) < 2 ^ (Nat.log2 (a + 1) + 1) * 2 ^ (Nat.log2 (b + 1) + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by positivity))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
  have hpow : (a + 1) * (b + 1) < 2 ^ ((Nat.log2 (a + 1) + Nat.log2 (b + 1) + 1) + 1) := by
    rw [← Nat.pow_add] at hmul
    convert hmul using 2
    omega
  exact log2_le_of_lt_two_pow _ _ (Nat.lt_of_le_of_lt h1 hpow)

private theorem log2_pow_add_one_le (x k : Nat) :
    Nat.log2 (x ^ k + 1) ≤ k * (Nat.log2 (x + 1) + 1) + 1 := by
  have hx := lt_two_pow_log2_succ (x + 1)
  have hxp : x ^ k ≤ (2 ^ (Nat.log2 (x + 1) + 1)) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  rw [← Nat.pow_mul, Nat.mul_comm] at hxp
  have hxp' : x ^ k + 1 ≤ 2 ^ (k * (Nat.log2 (x + 1) + 1)) + 1 := Nat.add_le_add_right hxp 1
  have hlt : x ^ k + 1 < 2 ^ ((k * (Nat.log2 (x + 1) + 1) + 1) + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    have : 1 ≤ 2 ^ (k * (Nat.log2 (x + 1) + 1)) := Nat.one_le_two_pow
    omega
  exact log2_le_of_lt_two_pow _ _ hlt

/-- **Linear Levin `Kt` Upper Bound (`trivial_table_Kt_linear`, `Classical.choice`-free):**
Every word `y` has (1) an auxiliary-free `(|y| + 2)`-state `unaryChainProg y`
generating `y` in `|y| + 2` steps, and (2) fixed 13-state `tableLookupProg`
with `tableData y` witnessing `KtBound y (C₀ + 2 * |y| + 3 * Nat.log2 (|y| + 1) + 12)`. -/
theorem trivial_table_Kt_linear (y : Word) :
    BitGenerates (unaryChainProg y) y (y.length + 2) ∧
    KtBound y ((PNP.ComputableTableCompiler.encodeProgramNat tableLookupProg).size +
      2 * y.length + 1 + Nat.log2 (y.length + 1) +
      (2 * Nat.log2 (y.length + 1) + 11)) := by
  refine ⟨unaryChainProg_bitGenerates y, tableLookupProg, tableData y,
    (y.length + 1) * (4 * (2 * y.length + 2) + 10),
    tableLookupProg_bitGeneratesAux y, ?_⟩
  unfold levinCost
  rw [tableData_length]
  let n := y.length + 1
  have hT_le : (y.length + 1) * (4 * (2 * y.length + 2) + 10) + 1 ≤ 18 * (n ^ 2) + 1 := by
    have : 4 * (2 * y.length + 2) + 10 ≤ 18 * n := by dsimp only [n]; clear * -; omega
    have hm := Nat.mul_le_mul_left n this
    have hnn : n * (18 * n) = 18 * (n ^ 2) := by rw [Nat.pow_two, Nat.mul_left_comm]
    simp only [n] at hm hnn ⊢
    clear * - hm hnn; omega
  have hlogT : Nat.log2 ((y.length + 1) * (4 * (2 * y.length + 2) + 10) + 1) ≤
      2 * Nat.log2 (y.length + 1) + 11 := by
    have hl1 := log2_le_of_lt_two_pow _ (Nat.log2 (18 * (n ^ 2) + 1))
      (Nat.lt_of_le_of_lt hT_le (lt_two_pow_log2_succ (18 * (n ^ 2) + 1)))
    have hl2 := log2_mul_add_one_le 18 (n ^ 2)
    have hl3 := log2_pow_add_one_le n 2
    have h19 : Nat.log2 (18 + 1) = 4 := rfl
    have hn_le : Nat.log2 (n + 1) ≤ Nat.log2 (y.length + 1) + 1 := by
      have hle2 : n + 1 ≤ 2 * (y.length + 1) := by dsimp only [n]; clear * -; omega
      have hp : n + 1 < 2 ^ ((Nat.log2 (y.length + 1) + 1) + 1) := by
        have := lt_two_pow_log2_succ (y.length + 1)
        rw [Nat.pow_succ]
        clear * - hle2 this; omega
      exact log2_le_of_lt_two_pow _ _ hp
    rw [h19] at hl2
    clear * - hl1 hl2 hl3 hn_le; omega
  clear * - hlogT; omega

/-- Binary bit-list encoding of `m : Nat` (`length ≤ Nat.log2 m + 1`). -/
def natToBits : Nat → Word
  | 0 => []
  | m + 1 => decide ((m + 1) % 2 = 1) :: natToBits ((m + 1) / 2)

/-- `natToBits m` has bit-length at most `Nat.log2 m + 1`. -/
theorem natToBits_length_le : ∀ m : Nat, (natToBits m).length ≤ Nat.log2 m + 1
  | 0 => by rw [natToBits]; exact Nat.zero_le _
  | m + 1 => by
      by_cases h2 : m + 1 < 2
      · have : m = 0 := by omega
        have hdiv : (0 + 1) / 2 = 0 := rfl
        subst this; rw [natToBits, hdiv, natToBits]; exact Nat.le_add_left 1 _
      · have hge : 2 ≤ m + 1 := by omega
        rw [natToBits, List.length_cons, Nat.log2_def]; simp only [hge, ↓reduceIte]
        have ih := natToBits_length_le ((m + 1) / 2); omega

/-- **Logarithmic `Kt` Compression Theorem (`poly_time_generator_has_logarithmic_Kt`):**
Any polynomial-time program `p_ref` generating counterexamples `y_m` (`m ≤ |y_m|`)
bit-by-bit from `(natToBits m ++ unary i)` in time `c * (|y_m| + 1)^k` forces
`Kt(y_m) = O(k * log |y_m|)`. -/
theorem poly_time_generator_has_logarithmic_Kt (p_ref : BinaryMachine.Program) (c k m : Nat)
    (y : Word) (hm : m ≤ y.length)
    (hgen : BitGeneratesAux p_ref (natToBits m) y (c * (y.length + 1) ^ k)) :
    KtBound y ((PNP.ComputableTableCompiler.encodeProgramNat p_ref).size +
      (k + 2) * Nat.log2 (y.length + 1) + Nat.log2 (c + 1) + k + 4) := by
  refine ⟨p_ref, natToBits m, c * (y.length + 1) ^ k, hgen, ?_⟩
  unfold levinCost
  have hbits : (natToBits m).length ≤ Nat.log2 (y.length + 1) + 1 := by
    have hl1 := natToBits_length_le m
    have hl2 := log2_le_of_lt_two_pow m (Nat.log2 (y.length + 1))
      (Nat.lt_of_le_of_lt (by omega) (lt_two_pow_log2_succ (y.length + 1)))
    omega
  have hlogT : Nat.log2 (c * (y.length + 1) ^ k + 1) ≤
      Nat.log2 (c + 1) + k * Nat.log2 (y.length + 1) + k + 2 := by
    have hm1 := log2_mul_add_one_le c ((y.length + 1) ^ k)
    have hpow_le := Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_log2_succ (y.length + 1))) k
    rw [← Nat.pow_mul, Nat.mul_comm] at hpow_le
    have hp_le := Nat.add_le_add_right hpow_le 1
    have hlt2 : (y.length + 1) ^ k + 1 < 2 ^ ((k * (Nat.log2 (y.length + 1) + 1) + 1) + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ]
      have : 1 ≤ 2 ^ (k * (Nat.log2 (y.length + 1) + 1)) := Nat.one_le_two_pow
      omega
    have hp1 := log2_le_of_lt_two_pow ((y.length + 1) ^ k + 1) _ hlt2
    have hring := Nat.mul_add_one k (Nat.log2 (y.length + 1))
    omega
  have hk_ring := Nat.add_mul k 2 (Nat.log2 (y.length + 1))
  omega

/-! ## Section 4: Circuit/Tableau `K^{poly}` Compression & `NP` vs. `coNP` Polarity Barrier -/

/-- `p` with auxiliary tape `d` computes the `z`-th entry of truth table `T` (`|T| = 2^n`)
on `d ++ z` (`|z| = n`) in `t_step` transitions. -/
def TableBitGenerates (p : BinaryMachine.Program) (d T : Word) (n t_step : Nat) : Prop :=
  T.length = 2 ^ n ∧
  ∀ z : Word, z.length = n →
    BinaryMachine.evaluate p (d ++ z) t_step =
      some (PNP.ConstructiveKarpLipton.evalTable n T z)

private theorem encodeGate_length_le_of_pure {n M : Nat} (hn : n ≤ M)
    {g : PNP.OracleCircuit.Gate} (hval : g.valid n M = true)
    (hpure : ∀ is, g ≠ .oracle is) :
    (PNP.OracleCircuit.encodeGate g).length ≤ 2 * M + 3 := by
  cases g with
  | falsum | verum =>
      simp only [PNP.OracleCircuit.encodeGate, List.length_cons, List.length_nil]
      clear * -; omega
  | input i | neg i =>
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, PNP.OracleCircuit.unary_length]
      clear * - hn hval; omega
  | conj u v =>
      simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, PNP.OracleCircuit.unary_length]
      clear * - hval; omega
  | oracle is => exact absurd rfl (hpure is)

private theorem encodeGates_length_le_of_pure (n M : Nat) (hn : n ≤ M) :
    ∀ gs : List PNP.OracleCircuit.Gate,
      (∀ g ∈ gs, g.valid n M = true ∧ ∀ is, g ≠ .oracle is) →
      (PNP.OracleCircuit.encodeGates gs).length ≤ gs.length * (2 * M + 3)
  | [], _ => Nat.zero_le _
  | g :: gs, h => by
      have hg := encodeGate_length_le_of_pure hn (h g List.mem_cons_self).1 (h g List.mem_cons_self).2
      have htl := encodeGates_length_le_of_pure n M hn gs
        (fun x hx => h x (List.mem_cons_of_mem g hx))
      dsimp only [PNP.OracleCircuit.encodeGates] at htl ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      omega

private theorem gate_valid_mono {n a b : Nat} (hab : a ≤ b) {g : PNP.OracleCircuit.Gate}
    (hval : g.valid n a = true) (hpure : ∀ is, g ≠ .oracle is) : g.valid n b = true := by
  cases g with
  | falsum | verum | input _ => exact hval
  | neg u => simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hval ⊢; omega
  | conj u v => simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at hval ⊢; omega
  | oracle is => exact absurd rfl (hpure is)

private theorem dagToCircuit_gates_pure (n : Nat) (gs : List SATCertificate.BGate)
    (out : Nat) :
    ∀ g ∈ (PNP.ConstructiveKarpLipton.dagToCircuit n gs out).gates,
      ∀ is, g ≠ .oracle is := by
  intro g hg is
  simp only [PNP.ConstructiveKarpLipton.dagToCircuit, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨i, _, rfl⟩ | ⟨bg, _, rfl⟩
  · intro h; cases h
  · rcases bg with ⟨op, _, _⟩
    match op with
    | 0 | 1 | 2 | _ + 3 => intro h; cases h

/-- **Tableau-to-Circuit Compression (`bounded_time_generator_induces_small_circuit`):**
Any `(p, d, t_step)` computing all `2^n` bits of `T` in `t_step` steps induces a
well-formed pure `OracleCircuit.Circuit` of encoded bit-length
`≤ 8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2`. -/
theorem bounded_time_generator_induces_small_circuit (p : BinaryMachine.Program) (d T : Word)
    (n t_step : Nat) (hgen : TableBitGenerates p d T n t_step) :
    PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
      (PNP.ConstructiveKarpLipton.evalTable n T) n
      (8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2) := by
  let dag := SATCertificate.tableauDAG p d n t_step
  let C := PNP.ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
  have hspec := SATCertificate.tableauDAG_spec p d n t_step
  rcases hspec with ⟨hwf_dag, hout_dag, hlen_dag, heval_dag⟩
  have hwf_C : C.WellFormed :=
    PNP.ConstructiveKarpLipton.dagToCircuit_wellFormed hwf_dag hout_dag
  have hcomp : PNP.ConstructiveKarpLipton.ComputesSlice C (PNP.ConstructiveKarpLipton.evalTable n T) n := by
    refine ⟨hwf_C, rfl, fun z hz => ?_⟩
    rw [PNP.ConstructiveKarpLipton.evalPure_dagToCircuit n dag.1 dag.2 z hz]
    have heq := heval_dag z hz
    have hrun := hgen.2 z hz
    cases htab : PNP.ConstructiveKarpLipton.evalTable n T z
    · rw [htab] at hrun
      cases hwv : SATCertificate.wireVal (SATCertificate.evalDAG z dag.1) dag.2 with
      | false => rfl
      | true =>
          have ht := heq.mp hwv
          rw [hrun] at ht
          cases ht
    · rw [htab] at hrun
      exact heq.mpr hrun
  let B := p.length + d.length + n + t_step + 2
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have hB3 : 8 ≤ B ^ 3 := by
    have := Nat.pow_le_pow_left hB2 3
    omega
  have hC_len : (PNP.OracleCircuit.encode C).length ≤ 8 * (1323 * B ^ 3) ^ 2 := by
    have hgate_bound : C.gates.length ≤ 1323 * B ^ 3 := by
      have hnB : n ≤ B ^ 3 := Nat.le_trans (by dsimp only [B]; clear * -; omega) (Nat.le_self_pow (Nat.succ_ne_zero 2) B)
      have hdagB : dag.1.length ≤ 1320 * B ^ 3 :=
        Nat.le_trans hlen_dag (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left (by dsimp only [B]; clear * -; omega) 3))
      have hcl : C.gates.length = n + dag.1.length := by
        dsimp only [C, PNP.ConstructiveKarpLipton.dagToCircuit]
        simp only [List.length_append, List.length_map, List.length_range, List.length_reverse]
      clear * - hnB hdagB hcl; omega
    have hpure := dagToCircuit_gates_pure n dag.1 dag.2
    have hval_all : ∀ g ∈ C.gates, g.valid n C.gates.length = true ∧
        ∀ is, g ≠ .oracle is := by
      intro g hg
      refine ⟨?_, hpure g hg⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      have hwk := hwf_C.2 ⟨k, hk⟩
      exact gate_valid_mono (Nat.le_of_lt hk) hwk (hpure _ hg)
    have hn_le : C.varCount ≤ C.gates.length := by
      dsimp only [C, PNP.ConstructiveKarpLipton.dagToCircuit]
      simp only [List.length_append, List.length_map, List.length_range]; exact Nat.le_add_right _ _
    have hgates := encodeGates_length_le_of_pure n C.gates.length hn_le C.gates hval_all
    have hout : C.output < C.gates.length := hwf_C.1
    have hposG : 1 ≤ C.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hout
    have henc_len : (PNP.OracleCircuit.encode C).length =
        (C.varCount + 1) + (C.gates.length + 1) + (C.output + 1) +
          (PNP.OracleCircuit.encodeGates C.gates).length := by
      simp only [PNP.OracleCircuit.encode, PNP.OracleCircuit.unary_length, List.length_append,
        Nat.add_assoc]
    let M := 1323 * B ^ 3
    have hGM : C.gates.length ≤ M := hgate_bound
    have hM10 : 10 ≤ M := by dsimp only [M]; omega
    have hstep1 : (PNP.OracleCircuit.encode C).length ≤ M * (2 * M + 3) + 3 * M + 3 := by
      have hmul : C.gates.length * (2 * C.gates.length + 3) ≤ M * (2 * M + 3) :=
        Nat.mul_le_mul hGM (by omega)
      omega
    have hstep2 : M * (2 * M + 3) + 3 * M + 3 ≤ 8 * M ^ 2 := by
      have hsq : M ^ 2 = M * M := Nat.pow_two M
      have h6M : 6 * M + 3 ≤ 6 * (M * M) := by
        have : 10 * M ≤ M * M := Nat.mul_le_mul_right M hM10
        omega
      have hexp : M * (2 * M + 3) + 3 * M + 3 = 2 * (M * M) + (6 * M + 3) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]; omega
      omega
    exact Nat.le_trans hstep1 hstep2
  exact ⟨C, hC_len, hcomp⟩

/-- Auxiliary-free specialization (`d = []`) of `bounded_time_generator_induces_small_circuit`. -/
theorem bounded_time_generator_induces_small_circuit_nil (p : BinaryMachine.Program) (T : Word)
    (n t_step : Nat) (hgen : TableBitGenerates p [] T n t_step) :
    PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
      (PNP.ConstructiveKarpLipton.evalTable n T) n
      (8 * (1323 * (p.length + n + t_step + 2) ^ 3) ^ 2) := by
  simpa only [List.length_nil, Nat.add_zero] using bounded_time_generator_induces_small_circuit p [] T n t_step hgen

/-- Time-bounded truth-table compressibility within tableau/circuit budget `S`. -/
def TimeBoundedCompressible (S n : Nat) (T : Word) : Prop :=
  T.length = 2 ^ n ∧
  ∃ (p : BinaryMachine.Program) (d : Word) (t_step : Nat),
    8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2 ≤ S ∧
    TableBitGenerates p d T n t_step

/-- Complement (`coNP` polarity) time-bounded truth-table incompressibility. -/
def TimeBoundedIncompressible (S n : Nat) (T : Word) : Prop :=
  T.length = 2 ^ n ∧ ¬TimeBoundedCompressible S n T

/-- **Time-Bounded Incompressibility Witness (`firstHardTable_time_bounded_incompressible`):**
For every `S + 1 ≤ 2 ^ n`, `ConstructiveKarpLipton.firstHardTable n S` cannot be
bit-generated by any `(p, d, t_step)` within the `tableauDAG` bound `S`. -/
theorem firstHardTable_time_bounded_incompressible {n S : Nat} (hS : S + 1 ≤ 2 ^ n) :
    TimeBoundedIncompressible S n (PNP.ConstructiveKarpLipton.firstHardTable n S) := by
  have hlen : (PNP.ConstructiveKarpLipton.firstHardTable n S).length = 2 ^ n :=
    (PNP.ConstructiveKarpLipton.firstHardTable_spec hS).1
  refine ⟨hlen, ?_⟩
  rintro ⟨_, p, d, t_step, hbud, hgen⟩
  obtain ⟨C, hC_len, hC_comp⟩ := bounded_time_generator_induces_small_circuit p d
    (PNP.ConstructiveKarpLipton.firstHardTable n S) n t_step hgen
  have hC_slice : PNP.ConstructiveKarpLipton.ComputesSlice C
      (PNP.ConstructiveKarpLipton.hardSliceLang S) n :=
    ⟨hC_comp.1, hC_comp.2.1, fun z hz =>
      (hC_comp.2.2 z hz).trans (by simp only [PNP.ConstructiveKarpLipton.hardSliceLang, hz])⟩
  exact PNP.ConstructiveKarpLipton.shannon_hard_slice hS C (Nat.le_trans hC_len hbud) hC_slice

/-- Any language `Comp` with a polynomial-time `BinaryMachine` witness verifier (`InNP`)
reduces to `satWord`, while its complement `!Comp` has universal `coNP` polarity; meanwhile
`!satWord ∈ InNP` is equivalent to `CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]`. -/
theorem meta_complexity_np_conp_polarity_barrier :
    -- (1) Witnessed compressibility (`Comp ∈ InNP`) has `NP` polarity & reduces to `satWord`:
    (∀ Comp : Word → Bool, SATCertificate.InNP Comp →
      SATCertificate.PolyPrimrecReduces Comp SATCertificate.satWord) ∧
    -- (2) The complement `!Comp` of any `InNP` predicate has universal `∀ w` (`coNP`) polarity:
    (∀ Comp : Word → Bool, SATCertificate.InNP Comp →
      ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
        ∀ x : Word, (!Comp x) = true ↔
          ∀ w : Word, w.length = cw * (x.length + 1) ^ kw →
            BinaryMachine.evaluate p (x ++ w) (ct * (x.length + 1) ^ kt) ≠ some true) ∧
    -- (3) Explicit Shannon hard truth tables `firstHardTable n S` are `TimeBoundedIncompressible`:
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      TimeBoundedIncompressible S n (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    -- (4) `coSAT` (`!satWord`) membership in `InNP` collapses `CoNPQuestionsAndKPT.coSatExists`:
    ((SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) ∧
      (SATCertificate.InP SATCertificate.satWord →
        SATCertificate.InNP (fun x => !SATCertificate.satWord x) ∧
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) ∧
      (¬PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![] →
        ¬SATCertificate.InNP (fun x => !SATCertificate.satWord x) ∧
        ¬SATCertificate.InP SATCertificate.satWord)) := by
  refine ⟨fun _ h => SATCertificate.inNP_polyPrimrecReduces_satWord h, ?_,
    fun _ _ hS => firstHardTable_time_bounded_incompressible hS, ?_⟩
  · intro Comp ⟨p, cw, kw, ct, kt, hp⟩
    refine ⟨p, cw, kw, ct, kt, fun x => ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact (not_congr (hp x)).trans (by push Not; rfl)
  · refine ⟨PNP.CoNPQuestionsAndKPT.coSatExists_nat_iff.symm, ?_, ?_⟩
    · intro hP
      have hnp := PNP.CoNPQuestionsAndKPT.inP_satWord_implies_inNP_coSatWord hP
      exact ⟨hnp, PNP.CoNPQuestionsAndKPT.coSatExists_nat_iff.mpr hnp⟩
    · intro hnco
      have h1 : ¬SATCertificate.InNP (fun x => !SATCertificate.satWord x) :=
        fun h => hnco (PNP.CoNPQuestionsAndKPT.coSatExists_nat_iff.mpr h)
      have h2 : ¬SATCertificate.InP SATCertificate.satWord :=
        fun hP => h1 (PNP.CoNPQuestionsAndKPT.inP_satWord_implies_inNP_coSatWord hP)
      exact ⟨h1, h2⟩

end PNP.WindowCollapseAndMetaComplexity
