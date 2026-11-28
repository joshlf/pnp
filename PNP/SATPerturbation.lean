import PNP.ComputableTableCompiler
import PNP.CounterexampleSearch
import PNP.MinskyPartrec
import PNP.SATCertificate

/-!
# Polynomial-Clocked SAT Perturbation Compiler (`PNP.SATPerturbation`)

This module instantiates the abstract counterexample-search framework of
`PNP.CounterexampleSearch` for the concrete binary SAT language
`SATCertificate.satWord`:

1. **Decidable SAT candidate checkers (`satCheck`, `satCandidateCheck`)**:
   Defines primitive-recursive Boolean checkers testing whether a packed
   polynomial-clocked candidate `w = ⟪e, ⟪c, k⟫⟫` (or unpacked triple
   `(e, c, k)`) agrees with `satWord` on the `n`-th ranked binary word
   `wordUnrank n`, and equates `∃ w, Correct satCheck w` with both
   `satExists.Evalb (M := Nat) ![]` and `InP satWord`.
2. **Halting-perturbation compiler (`perturbProgram`, `perturbCode`,
   `perturbCandidate`, `perturbIndex`)**: Given any correct polynomial-time SAT
   decider `(e_good, c_good, k_good)` and a `Nat.Partrec.Code` program `c`,
   compiles `c` to a Minsky register machine and builds a perturbed
   `BinaryMachine` program that runs `c` on input `0` for `|x|` register steps:
   if `c` halts within `|x|` steps it outputs `true`; otherwise it delegates to
   `e_good`. Because `List.replicate (F₀ + 4) false` is always a `false`
   instance of `satWord`, the perturbed candidate agrees with `satWord` on all
   inputs iff `¬(c.eval 0).Dom`. This discharges
   `CounterexampleSearch.HasPerturbationCompilers` for both `satCheck` and
   `satCandidateCheck`.
3. **Finite-testing and undecidability equivalences**: Instantiates the
   abstract equivalence theorems to show that `¬InP satWord` (equivalently
   `¬satExists.Evalb (M := Nat) ![]`) is equivalent both to
   `HasComputableBound satCheck` (computably bounded counterexample search) and
   to `ComputablePred (Correct satCheck)` (computability of candidate
   correctness), together with a conditional `P ≠ NP` bridge given an
   NP-completeness equivalence for `satWord`.

## Scope Note

This module proves equivalences and conditional implications only; it neither
assumes nor proves `InP satWord` or `¬InP satWord`.
-/

namespace PNP.SATPerturbation

open PNP.HFSWordTable PNP.RegisterMachineBlock PNP.MinskyPartrec
open PNP.ComputableTableCompiler PNP.SATCertificate PNP.CounterexampleSearch PNP.CodedClockedFamily
open Nat.Partrec (Code)

/-! ## Concrete Polynomial-Clocked SAT Candidate Checkers -/

/-- Decidable test of packed polynomial-clocked candidate `w = ⟪e, ⟪c, k⟫⟫` on `wordUnrank n`. -/
def satCheck (w n : Nat) : Bool :=
  run w (wordUnrank n) == some (satWord (wordUnrank n))

/-- Decidable test of unpacked candidate `cand = (e, c, k)` on `wordUnrank n`. -/
def satCandidateCheck (cand : PNP.ClockedDiagonal.Candidate) (n : Nat) : Bool :=
  let x := wordUnrank n
  PNP.BinaryMachine.evalCode cand.1 x (cand.2.1 * (x.length + 1) ^ cand.2.2) == some (satWord x)

/-- `satCheck w n = true` iff packed candidate `w` returns `some (satWord (wordUnrank n))`. -/
@[simp] theorem satCheck_eq_true_iff (w n : Nat) :
    satCheck w n = true ↔
      run w (wordUnrank n) = some (satWord (wordUnrank n)) := beq_iff_eq

/-- `satCandidateCheck` on an unpacked candidate agrees with `satCheck` on its packed index. -/
@[simp] theorem satCandidateCheck_eq (cand : PNP.ClockedDiagonal.Candidate) (n : Nat) :
    satCandidateCheck cand n = satCheck (index cand.1 cand.2.1 cand.2.2) n := by
  rw [satCandidateCheck, satCheck, run_index]

/-- `satCheck` is primitive recursive in `(w, n)`. -/
theorem satCheck_primrec : Primrec₂ satCheck :=
  ((Primrec.eq.comp (run_primrec.comp Primrec.fst (wordUnrank_primrec.comp Primrec.snd))
      (Primrec.option_some.comp (satWord_primrec.comp (wordUnrank_primrec.comp Primrec.snd)))).decide).of_eq
    fun _ => Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (satCheck_eq_true_iff _ _).symm)

/-- `satCheck` is computable in `(w, n)`. -/
theorem satCheck_computable : Computable₂ satCheck := satCheck_primrec.to_comp

private theorem natPair_primrec₂ : Primrec₂ Nat.pair :=
  (Primrec.encode (α := Nat × Nat)).of_eq fun _ => rfl

private theorem pair3_primrec :
    Primrec (fun c : Nat × Nat × Nat => Nat.pair c.1 (Nat.pair c.2.1 c.2.2)) :=
  natPair_primrec₂.comp Primrec.fst
    (natPair_primrec₂.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- `satCandidateCheck` is primitive recursive in `(cand, n)`. -/
theorem satCandidateCheck_primrec : Primrec₂ satCandidateCheck :=
  (satCheck_primrec.comp (pair3_primrec.comp Primrec.fst) Primrec.snd).of_eq fun _ =>
    (satCandidateCheck_eq _ _).symm

/-- `satCandidateCheck` is computable in `(cand, n)`. -/
theorem satCandidateCheck_computable : Computable₂ satCandidateCheck :=
  satCandidateCheck_primrec.to_comp

/-- Global correctness of packed candidate `w` under `satCheck` is equivalent
to `ClockedDiagonal.CorrectWithinClock run satWord w` (via the `wordRank`/`wordUnrank` bijection). -/
theorem satCheck_correct_iff_run (w : Nat) :
    Correct satCheck w ↔
      PNP.ClockedDiagonal.CorrectWithinClock run satWord w := by
  simp only [Correct, satCheck_eq_true_iff, PNP.ClockedDiagonal.CorrectWithinClock]
  exact ⟨fun h x => wordUnrank_wordRank x ▸ h (wordRank x), fun h n => h (wordUnrank n)⟩

/-- Correctness of packed index `index e c k` under `satCheck` is equivalent to
`BinaryMachine.evalCode e` deciding `satWord` within `c * (x.length + 1) ^ k` steps on every word `x`. -/
theorem satCheck_correct_iff_evalCode (e c k : Nat) :
    Correct satCheck (index e c k) ↔
      ∀ x : Word, PNP.BinaryMachine.evalCode e x (c * (x.length + 1) ^ k) = some (satWord x) := by
  simp only [satCheck_correct_iff_run, PNP.ClockedDiagonal.CorrectWithinClock, run_index]

/-- Correctness of an unpacked candidate `cand` under `satCandidateCheck` is
equivalent to `BinaryMachine.evalCode cand.1` deciding `satWord` within
`cand.2.1 * (x.length + 1) ^ cand.2.2` steps on every word `x`. -/
theorem satCandidateCheck_correct_iff (cand : PNP.ClockedDiagonal.Candidate) :
    Correct satCandidateCheck cand ↔
      ∀ x : Word, PNP.BinaryMachine.evalCode cand.1 x
        (cand.2.1 * (x.length + 1) ^ cand.2.2) = some (satWord x) := by
  simp only [Correct, satCandidateCheck_eq]; exact satCheck_correct_iff_evalCode _ _ _

/-- `Correct satCheck w` matches standard-model satisfaction of the first-order
certificate formula `satCert` at `w`. -/
theorem satCheck_correct_iff_satCert (w : Nat) :
    Correct satCheck w ↔ satCert.Evalb (M := Nat) ![w] :=
  (satCheck_correct_iff_run w).trans (satCert_nat_iff w).symm

private theorem index_unpair (w : Nat) :
    index w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2 = w := by
  simp only [index, Nat.pair_unpair]

/-- Existence of a globally correct packed candidate `w` is equivalent to
standard-model truth of `satExists`. -/
theorem exists_satCheck_correct_iff_satExists :
    (∃ w : Nat, Correct satCheck w) ↔ satExists.Evalb (M := Nat) ![] := by
  rw [satExists_nat_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨_, _, _, (satCheck_correct_iff_evalCode _ _ _).mp (index_unpair w ▸ hw)⟩,
    fun ⟨e, c, k, h⟩ => ⟨index e c k, (satCheck_correct_iff_evalCode e c k).mpr h⟩⟩

/-- Existence of a globally correct packed candidate `w` is equivalent to `InP satWord`. -/
theorem exists_satCheck_correct_iff_inP :
    (∃ w : Nat, Correct satCheck w) ↔ InP satWord :=
  exists_satCheck_correct_iff_satExists.trans inP_satWord_iff_satExists.symm

/-- Every packed candidate fails `satCheck` on some input iff `¬InP satWord`. -/
theorem all_satCheck_fail_iff_not_inP :
    (∀ w : Nat, ¬ Correct satCheck w) ↔ ¬ InP satWord := by
  rw [← exists_satCheck_correct_iff_inP, not_exists]

/-- Every packed candidate fails `satCheck` on some input iff `satExists` is
false in `Nat`. -/
theorem all_satCheck_fail_iff_not_satExists :
    (∀ w : Nat, ¬ Correct satCheck w) ↔ ¬ satExists.Evalb (M := Nat) ![] := by
  rw [← exists_satCheck_correct_iff_satExists, not_exists]

/-- Every unpacked candidate fails `satCandidateCheck` on some input iff `¬InP satWord`. -/
theorem all_satCandidateCheck_fail_iff_not_inP :
    (∀ cand, ¬ Correct satCandidateCheck cand) ↔ ¬ InP satWord := by
  rw [← all_satCheck_fail_iff_not_inP]
  exact ⟨fun h w hw => h (w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2)
      (by simp only [Correct, satCandidateCheck_eq, index_unpair]; exact hw),
    fun h cand hc => h (index cand.1 cand.2.1 cand.2.2)
      (by simp only [Correct, satCandidateCheck_eq] at hc; exact hc)⟩

/-! ## Polynomial-Clocked Halting Perturbation Compiler -/

/-- Perturbed `BinaryMachine` running `compilePartrecToReg c` for `|x|` register steps:
outputs `true` on halting (`Exit 1`) and delegates to `decodeProgram e_good` on timeout (`Exit 0`). -/
def perturbProgram (e_good : Nat) (c : Code) : PNP.BinaryMachine.Program :=
  let rp := compilePartrecToReg c
  perturbationProgram rp.1 rp.2 (PNP.BinaryMachine.decodeProgram e_good)

/-- Gödel code of `perturbProgram e_good c`. -/
def perturbCode (e_good : Nat) (c : Code) : Nat :=
  encodeProgramNat (perturbProgram e_good c)

/-- Polynomial-clock leading coefficient for `perturbProgram e_good c`, absorbing
both the quadratic register-simulation overhead and the fallback clock `c_good`. -/
def perturbCoeff (c_good : Nat) (c : Code) : Nat :=
  let rp := compilePartrecToReg c
  40 * (rp.2.length + rp.1 + 2) + c_good + 1

/-- Polynomial-clock exponent `max k_good 2`, ensuring at least quadratic fuel
for the register-machine simulation prefix. -/
def perturbExp (k_good : Nat) : Nat := max k_good 2

/-- Perturbed unpacked candidate `(e, c, k)` constructed from a baseline candidate
`good` and a `Nat.Partrec.Code` program `c`. -/
def perturbCandidate (good : PNP.ClockedDiagonal.Candidate) (c : Code) :
    PNP.ClockedDiagonal.Candidate :=
  (perturbCode good.1 c, perturbCoeff good.2.1 c, perturbExp good.2.2)

/-- Perturbed packed candidate index constructed from baseline index `w_good`
and a `Nat.Partrec.Code` program `c`. -/
def perturbIndex (w_good : Nat) (c : Code) : Nat :=
  let g := enumerate w_good
  index (perturbCode g.1 c) (perturbCoeff g.2.1 c) (perturbExp g.2.2)

/-- `perturbProgram` is primitive recursive in `(e_good, c)`. -/
theorem perturbProgram_primrec : Primrec₂ perturbProgram :=
  perturbationProgram_primrec.comp (compilePartrecToReg_primrec.comp Primrec.snd)
    (PNP.BinaryMachine.decodeProgram_primrec.comp Primrec.fst)

/-- `perturbCode` is primitive recursive in `(e_good, c)`. -/
theorem perturbCode_primrec : Primrec₂ perturbCode :=
  (Primrec.encode.comp perturbProgram_primrec).of_eq fun _ => (encodeProgramNat_eq _).symm

/-- `perturbCoeff` is primitive recursive in `(c_good, c)`. -/
theorem perturbCoeff_primrec : Primrec₂ perturbCoeff := by
  have hrp := compilePartrecToReg_primrec.comp (Primrec.snd (α := Nat) (β := Code))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 40)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.snd.comp hrp))
      (Primrec.fst.comp hrp)) (Primrec.const 2))) Primrec.fst) (Primrec.const 1)

/-- `perturbExp` is primitive recursive. -/
theorem perturbExp_primrec : Primrec perturbExp :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const 2)) (Primrec.const 2) Primrec.id).of_eq
    fun k => (Nat.max_def (n := k) (m := 2)).symm

/-- `perturbCandidate` is primitive recursive in `(good, c)`. -/
theorem perturbCandidate_primrec : Primrec₂ perturbCandidate :=
  (perturbCode_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
    ((perturbCoeff_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).pair
      (perturbExp_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

/-- `perturbIndex` is primitive recursive in `(w_good, c)`. -/
theorem perturbIndex_primrec : Primrec₂ perturbIndex :=
  (pair3_primrec.comp (Primrec₂.comp perturbCandidate_primrec
    (enumerate_primrec.comp Primrec.fst) Primrec.snd)).of_eq fun _ => rfl

/-- The assigned polynomial clock `perturbCoeff c_good c * (|x| + 1)^(perturbExp k_good)`
upper-bounds the sum of the register-simulation overhead, the fallback decider's
clock, and the branch-stitching step. -/
theorem perturb_clock_bound (c_good k_good : Nat) (c : Code) (x : Word) :
    10 * ((compilePartrecToReg c).2.length + (compilePartrecToReg c).1 + 2) * (x.length + 2) ^ 2 +
      c_good * (x.length + 1) ^ k_good + 1 ≤
      perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good := by
  set N := x.length + 1; set K := perturbExp k_good
  set A := (compilePartrecToReg c).2.length + (compilePartrecToReg c).1 + 2
  have hN : 1 ≤ N := Nat.succ_pos _
  -- Since `|x| + 2 ≤ 2 * (|x| + 1)`, squaring gives `(|x| + 2)^2 ≤ 4 * N^2`, explaining the factor `40 = 10 * 4`.
  have hsq : (x.length + 2) ^ 2 ≤ 4 * N ^ 2 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.two_mul N ▸ Nat.add_le_add_left (Nat.le_add_left 1 x.length) (x.length + 1)) 2
  have h1 : 10 * A * (x.length + 2) ^ 2 ≤ 40 * A * N ^ K :=
    calc 10 * A * (x.length + 2) ^ 2
        ≤ 10 * A * (4 * N ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 40 * A * N ^ 2 := by rw [← Nat.mul_assoc, Nat.mul_right_comm 10 A 4]
      _ ≤ 40 * A * N ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.le_max_right _ _))
  have h2 : c_good * N ^ k_good ≤ c_good * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.le_max_left _ _))
  have h3 : 1 ≤ 1 * N ^ K := (Nat.one_mul _).symm ▸ Nat.one_le_pow K N hN
  rw [perturbCoeff, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- Exact evaluation semantics of `perturbCode e_good c` within its assigned
polynomial clock: returns `some true` if `compilePartrecToReg c` halts within
`|x|` steps, and `some (satWord x)` otherwise (assuming `hgood`). -/
theorem perturbCode_eval_eq {e_good c_good k_good : Nat}
    (hgood : ∀ x : Word,
      PNP.BinaryMachine.evalCode e_good x (c_good * (x.length + 1) ^ k_good) = some (satWord x))
    (c : Code) (x : Word) :
    PNP.BinaryMachine.evalCode (perturbCode e_good c) x
      (perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good) =
      some (if PNP.ClockedSearch.haltingTest
          (regStepCfg (compilePartrecToReg c).1 (compilePartrecToReg c).2)
          (0, List.replicate (compilePartrecToReg c).1 0) x.length
        then true else satWord x) := by
  have hclk := perturb_clock_bound c_good k_good c x
  rw [perturbCode, encodeProgramNat_eq, PNP.BinaryMachine.evalCode_encode, perturbProgram]
  cases hht : PNP.ClockedSearch.haltingTest
      (regStepCfg (compilePartrecToReg c).1 (compilePartrecToReg c).2)
      (0, List.replicate (compilePartrecToReg c).1 0) x.length with
  | false => exact perturbationProgram_timeout_eval hht (hgood x) (Nat.le_trans (Nat.le_succ _) hclk)
  | true => exact perturbationProgram_halted_eval hht (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) hclk)

/-- If `c` diverges on input `0`, then `perturbCode e_good c` never takes the
halting branch and agrees with `satWord` on every input word `x`. -/
theorem perturbCode_agrees_of_not_dom {e_good c_good k_good : Nat}
    (hgood : ∀ x : Word,
      PNP.BinaryMachine.evalCode e_good x (c_good * (x.length + 1) ^ k_good) = some (satWord x))
    {c : Code} (hndom : ¬ (c.eval 0).Dom) (x : Word) :
    PNP.BinaryMachine.evalCode (perturbCode e_good c) x
      (perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good) = some (satWord x) := by
  have h := perturbCode_eval_eq hgood c x
  rwa [(compilePartrecToReg_not_dom_iff c).mp hndom x.length] at h

/-- If `c` halts on input `0`, then on a sufficiently long all-`false` word
`x₀ = List.replicate (F₀ + 4) false` (which has `satWord x₀ = false`),
`perturbCode e_good c` halts early and outputs `some true`, refuting agreement
with `satWord`. -/
theorem perturbCode_refuted_of_dom (e_good c_good k_good : Nat) {c : Code}
    (hdom : (c.eval 0).Dom) :
    ∃ F₀ : Nat,
      let x₀ : Word := List.replicate (F₀ + 4) false
      PNP.BinaryMachine.evalCode (perturbCode e_good c) x₀
        (perturbCoeff c_good c * (x₀.length + 1) ^ perturbExp k_good) = some true ∧
      satWord x₀ = false := by
  obtain ⟨F₀, hF₀⟩ := (compilePartrecToReg_dom_iff c).mp hdom
  let x₀ : Word := List.replicate (F₀ + 4) false
  -- `List.replicate (F₀ + 4) false` is long enough to trigger halting (`F₀ ≤ F₀ + 4`) and is always unsatisfiable (`satWord x₀ = false`).
  refine ⟨F₀, ?_, satWord_replicate_false (F₀ + 4)⟩
  have hhalt := haltingTest_regStepCfg_mono (compilePartrecToReg c).1 (compilePartrecToReg c).2
    ((List.length_replicate : x₀.length = F₀ + 4) ▸ Nat.le_add_right F₀ 4) hF₀
  rw [perturbCode, encodeProgramNat_eq, PNP.BinaryMachine.evalCode_encode, perturbProgram]
  exact perturbationProgram_halted_eval hhalt
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) (perturb_clock_bound c_good k_good c x₀))

/-- Many-one reduction of the complement of the halting problem (`¬(c.eval 0).Dom`)
to global correctness of `perturbCode e_good c` against `satWord`, given any
correct polynomial-time baseline `(e_good, c_good, k_good)`. -/
theorem perturbCode_correct_iff {e_good c_good k_good : Nat}
    (hgood : ∀ x : Word,
      PNP.BinaryMachine.evalCode e_good x (c_good * (x.length + 1) ^ k_good) = some (satWord x))
    (c : Code) :
    (∀ x : Word, PNP.BinaryMachine.evalCode (perturbCode e_good c) x
        (perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good) = some (satWord x)) ↔
      ¬ (c.eval 0).Dom :=
  ⟨fun hcorr hdom => by
    obtain ⟨F₀, hev, hsat⟩ := perturbCode_refuted_of_dom e_good c_good k_good hdom
    have h := (hcorr (List.replicate (F₀ + 4) false)).symm.trans hev
    rw [hsat] at h
    exact absurd (Option.some.inj h) Bool.false_ne_true,
  fun hndom => perturbCode_agrees_of_not_dom hgood hndom⟩

/-- Unpacked candidate version of `perturbCode_correct_iff`: given a correct
baseline candidate `good`, `perturbCandidate good c` is correct iff `¬(c.eval 0).Dom`. -/
theorem perturbCandidate_correct_iff {good : PNP.ClockedDiagonal.Candidate}
    (hgood : Correct satCandidateCheck good) (c : Code) :
    Correct satCandidateCheck (perturbCandidate good c) ↔
      ¬ (c.eval 0).Dom := by
  rw [satCandidateCheck_correct_iff, perturbCandidate]
  exact perturbCode_correct_iff ((satCandidateCheck_correct_iff good).mp hgood) c

/-- Packed index version of `perturbCode_correct_iff`: given a correct baseline
index `w_good`, `perturbIndex w_good c` is correct iff `¬(c.eval 0).Dom`. -/
theorem perturbIndex_correct_iff {w_good : Nat}
    (hgood : Correct satCheck w_good) (c : Code) :
    Correct satCheck (perturbIndex w_good c) ↔ ¬ (c.eval 0).Dom := by
  have hg := (satCheck_correct_iff_evalCode _ _ _).mp ((index_unpair w_good).symm ▸ hgood)
  rw [perturbIndex, enumerate, satCheck_correct_iff_evalCode]
  exact perturbCode_correct_iff hg c

private theorem perturbIndex_comp (w_good : Nat) : Computable (perturbIndex w_good) :=
  ((Primrec₂.comp perturbIndex_primrec (Primrec.const w_good) Primrec.id).of_eq fun _ => rfl).to_comp

/-- `satCheck` admits computable halting-perturbation compilers whenever a
correct candidate exists. -/
theorem satCheck_hasPerturbationCompilers :
    HasPerturbationCompilers satCheck := fun w_good hgood =>
  ⟨perturbIndex w_good, perturbIndex_comp w_good, perturbIndex_correct_iff hgood⟩

/-- `satCandidateCheck` admits computable halting-perturbation compilers
whenever a correct candidate exists. -/
theorem satCandidateCheck_hasPerturbationCompilers :
    HasPerturbationCompilers satCandidateCheck := fun good hgood =>
  ⟨perturbCandidate good,
    (Primrec₂.comp perturbCandidate_primrec (Primrec.const good) Primrec.id).to_comp,
    perturbCandidate_correct_iff hgood⟩

/-! ## Instantiated Finite-Testing Equivalences & Conditional `P ≠ NP` Corollaries -/

/-- Existence of a computable counterexample-search bound for `satCheck` is
equivalent to computability of the predicate `Correct satCheck`. -/
theorem satCheck_has_bound_iff_correctness_computable :
    HasComputableBound satCheck ↔
      ComputablePred (Correct satCheck) :=
  has_bound_iff_correctness_computable satCheck satCheck_computable

/-- If every packed candidate fails `satCheck` on some input, then `satCheck`
admits a computable counterexample-search bound (via unbounded search for the
least failure). -/
theorem satCheck_has_bound_of_all_fail
    (fails : ∀ w : Nat, ¬ Correct satCheck w) :
    HasComputableBound satCheck :=
  has_bound_of_all_fail satCheck satCheck_computable fails

/-- If any packed candidate `w_good` is correct for `satCheck`, then no
computable counterexample-search bound exists (by reduction from non-halting). -/
theorem satCheck_no_bound_of_correct {w_good : Nat}
    (hgood : Correct satCheck w_good) :
    ¬ HasComputableBound satCheck :=
  no_bound_of_nonhalting_compiler satCheck satCheck_computable
    (perturbIndex w_good) (perturbIndex_comp w_good) (perturbIndex_correct_iff hgood)

/-- `satCheck` admits a computable counterexample-search bound iff every packed
candidate fails on some input. -/
theorem satCheck_has_bound_iff_all_fail :
    HasComputableBound satCheck ↔
      ∀ w : Nat, ¬ Correct satCheck w :=
  has_bound_iff_all_fail_of_compilers
    satCheck satCheck_computable satCheck_hasPerturbationCompilers

/-- `satCandidateCheck` admits a computable counterexample-search bound iff
every unpacked candidate fails on some input. -/
theorem satCandidateCheck_has_bound_iff_all_fail :
    HasComputableBound satCandidateCheck ↔
      ∀ cand, ¬ Correct satCandidateCheck cand :=
  has_bound_iff_all_fail_of_compilers
    satCandidateCheck satCandidateCheck_computable satCandidateCheck_hasPerturbationCompilers

/-- `Correct satCheck` is computable iff every packed candidate fails on some input. -/
theorem satCheck_correctness_computable_iff_all_fail :
    ComputablePred (Correct satCheck) ↔
      ∀ w : Nat, ¬ Correct satCheck w :=
  satCheck_has_bound_iff_correctness_computable.symm.trans satCheck_has_bound_iff_all_fail

/-- `satCheck` admits a computable counterexample-search bound iff `¬InP satWord`. -/
theorem satCheck_has_bound_iff_not_inP :
    HasComputableBound satCheck ↔ ¬ InP satWord :=
  satCheck_has_bound_iff_all_fail.trans all_satCheck_fail_iff_not_inP

/-- `satCandidateCheck` admits a computable counterexample-search bound iff `¬InP satWord`. -/
theorem satCandidateCheck_has_bound_iff_not_inP :
    HasComputableBound satCandidateCheck ↔ ¬ InP satWord :=
  satCandidateCheck_has_bound_iff_all_fail.trans all_satCandidateCheck_fail_iff_not_inP

/-- `Correct satCheck` is computable iff `¬InP satWord`. -/
theorem satCheck_correctness_computable_iff_not_inP :
    ComputablePred (Correct satCheck) ↔ ¬ InP satWord :=
  satCheck_correctness_computable_iff_all_fail.trans all_satCheck_fail_iff_not_inP

/-- `satCheck` admits a computable counterexample-search bound iff `satExists`
is false in `Nat`. -/
theorem satCheck_has_bound_iff_not_satExists :
    HasComputableBound satCheck ↔ ¬ satExists.Evalb (M := Nat) ![] :=
  satCheck_has_bound_iff_all_fail.trans all_satCheck_fail_iff_not_satExists

/-- `Correct satCheck` is computable iff `satExists` is false in `Nat`. -/
theorem satCheck_correctness_computable_iff_not_satExists :
    ComputablePred (Correct satCheck) ↔ ¬ satExists.Evalb (M := Nat) ![] :=
  satCheck_correctness_computable_iff_all_fail.trans all_satCheck_fail_iff_not_satExists

/-- If `InP satWord`, then `satCheck` has neither a computable counterexample
bound nor a computable correctness predicate. -/
theorem inP_satWord_imp_no_bound_and_undecidable (h : InP satWord) :
    ¬ HasComputableBound satCheck ∧
      ¬ ComputablePred (Correct satCheck) :=
  ⟨fun hb => satCheck_has_bound_iff_not_inP.mp hb h,
    fun hc => satCheck_correctness_computable_iff_not_inP.mp hc h⟩

/-- If `satExists` holds in `Nat`, then `satCheck` has neither a computable
counterexample bound nor a computable correctness predicate. -/
theorem satExists_imp_no_bound_and_undecidable (h : satExists.Evalb (M := Nat) ![]) :
    ¬ HasComputableBound satCheck ∧
      ¬ ComputablePred (Correct satCheck) :=
  inP_satWord_imp_no_bound_and_undecidable (inP_satWord_iff_satExists.mpr h)

/-- If `¬InP satWord`, then `satCheck` has a computable bound, `Correct satCheck`
is computable (vacuously `false`), and there is a total `Nat.Partrec.Code`
program computing the least failing input rank `n` for every candidate `w`. -/
theorem not_inP_satWord_imp_bound_and_leastFailure_program (h : ¬ InP satWord) :
    HasComputableBound satCheck ∧
      ComputablePred (Correct satCheck) ∧
      ∃ program : Code, ∀ w : Nat, ∃ n : Nat,
        Code.eval program w = Part.some n ∧
        satCheck w n = false ∧
        ∀ m < n, satCheck w m = true := by
  let witnesses := fun w => (not_correct_iff satCheck w).mp (all_satCheck_fail_iff_not_inP.mpr h w)
  obtain ⟨program, hp⟩ := leastFailure_program satCheck satCheck_computable witnesses
  exact ⟨satCheck_has_bound_iff_not_inP.mpr h, satCheck_correctness_computable_iff_not_inP.mpr h,
    program, fun w => ⟨leastFailure satCheck witnesses w, hp w,
      leastFailure_spec satCheck witnesses w, fun _ hm => leastFailure_min satCheck witnesses w hm⟩⟩

/-- Arithmetic-truth variant of `not_inP_satWord_imp_bound_and_leastFailure_program`:
if `satExists` is false in `Nat`, then `satCheck` has a computable bound,
computable correctness predicate, and total least-failure `Code` program. -/
theorem not_satExists_imp_bound_and_leastFailure_program (h : ¬ satExists.Evalb (M := Nat) ![]) :
    HasComputableBound satCheck ∧
      ComputablePred (Correct satCheck) ∧
      ∃ program : Code, ∀ w : Nat, ∃ n : Nat,
        Code.eval program w = Part.some n ∧
        satCheck w n = false ∧
        ∀ m < n, satCheck w m = true :=
  not_inP_satWord_imp_bound_and_leastFailure_program (mt inP_satWord_iff_satExists.mp h)

/-- Given an equivalence `P = NP ↔ InP satWord` (`hcorr`), `P ≠ NP` is
equivalent both to `HasComputableBound satCheck` and to
`ComputablePred (Correct satCheck)`. -/
theorem p_ne_np_iff_satCheck_of_correspondence
    (hcorr : (∀ L : Word → Bool, InNP L → InP L) ↔ InP satWord) :
    ((¬ ∀ L : Word → Bool, InNP L → InP L) ↔
        HasComputableBound satCheck) ∧
      ((¬ ∀ L : Word → Bool, InNP L → InP L) ↔
        ComputablePred (Correct satCheck)) :=
  ⟨(not_congr hcorr).trans satCheck_has_bound_iff_not_inP.symm,
    (not_congr hcorr).trans satCheck_correctness_computable_iff_not_inP.symm⟩

end PNP.SATPerturbation
