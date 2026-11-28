import PNP.ComputableTableCompiler
import PNP.CounterexampleSearch
import PNP.MinskyPartrec
import PNP.SATCertificate

/-! Real polynomial-clocked `BinaryMachine` SAT perturbation compiler discharging
`CounterexampleSearch.HasPerturbationCompilers` for `SATCertificate.satWord`,
with finite-testing equivalences and conditional `P ≠ NP` corollaries. -/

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

@[simp] theorem satCheck_eq_true_iff (w n : Nat) :
    satCheck w n = true ↔
      run w (wordUnrank n) = some (satWord (wordUnrank n)) := beq_iff_eq

@[simp] theorem satCandidateCheck_eq (cand : PNP.ClockedDiagonal.Candidate) (n : Nat) :
    satCandidateCheck cand n = satCheck (index cand.1 cand.2.1 cand.2.2) n := by
  rw [satCandidateCheck, satCheck, run_index]

theorem satCheck_primrec : Primrec₂ satCheck :=
  ((Primrec.eq.comp (run_primrec.comp Primrec.fst (wordUnrank_primrec.comp Primrec.snd))
      (Primrec.option_some.comp (satWord_primrec.comp (wordUnrank_primrec.comp Primrec.snd)))).decide).of_eq
    fun _ => Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (satCheck_eq_true_iff _ _).symm)

theorem satCheck_computable : Computable₂ satCheck := satCheck_primrec.to_comp

private theorem natPair_primrec₂ : Primrec₂ Nat.pair :=
  (Primrec.encode (α := Nat × Nat)).of_eq fun _ => rfl

private theorem pair3_primrec :
    Primrec (fun c : Nat × Nat × Nat => Nat.pair c.1 (Nat.pair c.2.1 c.2.2)) :=
  natPair_primrec₂.comp Primrec.fst
    (natPair_primrec₂.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem satCandidateCheck_primrec : Primrec₂ satCandidateCheck :=
  (satCheck_primrec.comp (pair3_primrec.comp Primrec.fst) Primrec.snd).of_eq fun _ =>
    (satCandidateCheck_eq _ _).symm

theorem satCandidateCheck_computable : Computable₂ satCandidateCheck :=
  satCandidateCheck_primrec.to_comp

theorem satCheck_correct_iff_run (w : Nat) :
    Correct satCheck w ↔
      PNP.ClockedDiagonal.CorrectWithinClock run satWord w := by
  simp only [Correct, satCheck_eq_true_iff, PNP.ClockedDiagonal.CorrectWithinClock]
  exact ⟨fun h x => wordUnrank_wordRank x ▸ h (wordRank x), fun h n => h (wordUnrank n)⟩

theorem satCheck_correct_iff_evalCode (e c k : Nat) :
    Correct satCheck (index e c k) ↔
      ∀ x : Word, PNP.BinaryMachine.evalCode e x (c * (x.length + 1) ^ k) = some (satWord x) := by
  simp only [satCheck_correct_iff_run, PNP.ClockedDiagonal.CorrectWithinClock, run_index]

theorem satCandidateCheck_correct_iff (cand : PNP.ClockedDiagonal.Candidate) :
    Correct satCandidateCheck cand ↔
      ∀ x : Word, PNP.BinaryMachine.evalCode cand.1 x
        (cand.2.1 * (x.length + 1) ^ cand.2.2) = some (satWord x) := by
  simp only [Correct, satCandidateCheck_eq]; exact satCheck_correct_iff_evalCode _ _ _

theorem satCheck_correct_iff_satCert (w : Nat) :
    Correct satCheck w ↔ satCert.Evalb (M := Nat) ![w] :=
  (satCheck_correct_iff_run w).trans (satCert_nat_iff w).symm

private theorem index_unpair (w : Nat) :
    index w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2 = w := by
  simp only [index, Nat.pair_unpair]

theorem exists_satCheck_correct_iff_satExists :
    (∃ w : Nat, Correct satCheck w) ↔ satExists.Evalb (M := Nat) ![] := by
  rw [satExists_nat_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨_, _, _, (satCheck_correct_iff_evalCode _ _ _).mp (index_unpair w ▸ hw)⟩,
    fun ⟨e, c, k, h⟩ => ⟨index e c k, (satCheck_correct_iff_evalCode e c k).mpr h⟩⟩

theorem exists_satCheck_correct_iff_inP :
    (∃ w : Nat, Correct satCheck w) ↔ InP satWord :=
  exists_satCheck_correct_iff_satExists.trans inP_satWord_iff_satExists.symm

theorem all_satCheck_fail_iff_not_inP :
    (∀ w : Nat, ¬ Correct satCheck w) ↔ ¬ InP satWord := by
  rw [← exists_satCheck_correct_iff_inP, not_exists]

theorem all_satCheck_fail_iff_not_satExists :
    (∀ w : Nat, ¬ Correct satCheck w) ↔ ¬ satExists.Evalb (M := Nat) ![] := by
  rw [← exists_satCheck_correct_iff_satExists, not_exists]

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

def perturbCode (e_good : Nat) (c : Code) : Nat :=
  encodeProgramNat (perturbProgram e_good c)

def perturbCoeff (c_good : Nat) (c : Code) : Nat :=
  let rp := compilePartrecToReg c
  40 * (rp.2.length + rp.1 + 2) + c_good + 1

def perturbExp (k_good : Nat) : Nat := max k_good 2

def perturbCandidate (good : PNP.ClockedDiagonal.Candidate) (c : Code) :
    PNP.ClockedDiagonal.Candidate :=
  (perturbCode good.1 c, perturbCoeff good.2.1 c, perturbExp good.2.2)

def perturbIndex (w_good : Nat) (c : Code) : Nat :=
  let g := enumerate w_good
  index (perturbCode g.1 c) (perturbCoeff g.2.1 c) (perturbExp g.2.2)

theorem perturbProgram_primrec : Primrec₂ perturbProgram :=
  perturbationProgram_primrec.comp (compilePartrecToReg_primrec.comp Primrec.snd)
    (PNP.BinaryMachine.decodeProgram_primrec.comp Primrec.fst)

theorem perturbCode_primrec : Primrec₂ perturbCode :=
  (Primrec.encode.comp perturbProgram_primrec).of_eq fun _ => (encodeProgramNat_eq _).symm

theorem perturbCoeff_primrec : Primrec₂ perturbCoeff := by
  have hrp := compilePartrecToReg_primrec.comp (Primrec.snd (α := Nat) (β := Code))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 40)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.snd.comp hrp))
      (Primrec.fst.comp hrp)) (Primrec.const 2))) Primrec.fst) (Primrec.const 1)

theorem perturbExp_primrec : Primrec perturbExp :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const 2)) (Primrec.const 2) Primrec.id).of_eq
    fun k => (Nat.max_def (n := k) (m := 2)).symm

theorem perturbCandidate_primrec : Primrec₂ perturbCandidate :=
  (perturbCode_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
    ((perturbCoeff_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).pair
      (perturbExp_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

theorem perturbIndex_primrec : Primrec₂ perturbIndex :=
  (pair3_primrec.comp (Primrec₂.comp perturbCandidate_primrec
    (enumerate_primrec.comp Primrec.fst) Primrec.snd)).of_eq fun _ => rfl

theorem perturb_clock_bound (c_good k_good : Nat) (c : Code) (x : Word) :
    10 * ((compilePartrecToReg c).2.length + (compilePartrecToReg c).1 + 2) * (x.length + 2) ^ 2 +
      c_good * (x.length + 1) ^ k_good + 1 ≤
      perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good := by
  set N := x.length + 1; set K := perturbExp k_good
  set A := (compilePartrecToReg c).2.length + (compilePartrecToReg c).1 + 2
  have hN : 1 ≤ N := Nat.succ_pos _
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

theorem perturbCode_agrees_of_not_dom {e_good c_good k_good : Nat}
    (hgood : ∀ x : Word,
      PNP.BinaryMachine.evalCode e_good x (c_good * (x.length + 1) ^ k_good) = some (satWord x))
    {c : Code} (hndom : ¬ (c.eval 0).Dom) (x : Word) :
    PNP.BinaryMachine.evalCode (perturbCode e_good c) x
      (perturbCoeff c_good c * (x.length + 1) ^ perturbExp k_good) = some (satWord x) := by
  have h := perturbCode_eval_eq hgood c x
  rwa [(compilePartrecToReg_not_dom_iff c).mp hndom x.length] at h

theorem perturbCode_refuted_of_dom (e_good c_good k_good : Nat) {c : Code}
    (hdom : (c.eval 0).Dom) :
    ∃ F₀ : Nat,
      let x₀ : Word := List.replicate (F₀ + 4) false
      PNP.BinaryMachine.evalCode (perturbCode e_good c) x₀
        (perturbCoeff c_good c * (x₀.length + 1) ^ perturbExp k_good) = some true ∧
      satWord x₀ = false := by
  obtain ⟨F₀, hF₀⟩ := (compilePartrecToReg_dom_iff c).mp hdom
  let x₀ : Word := List.replicate (F₀ + 4) false
  refine ⟨F₀, ?_, satWord_replicate_false (F₀ + 4)⟩
  have hhalt := haltingTest_regStepCfg_mono (compilePartrecToReg c).1 (compilePartrecToReg c).2
    ((List.length_replicate : x₀.length = F₀ + 4) ▸ Nat.le_add_right F₀ 4) hF₀
  rw [perturbCode, encodeProgramNat_eq, PNP.BinaryMachine.evalCode_encode, perturbProgram]
  exact perturbationProgram_halted_eval hhalt
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) (perturb_clock_bound c_good k_good c x₀))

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

theorem perturbCandidate_correct_iff {good : PNP.ClockedDiagonal.Candidate}
    (hgood : Correct satCandidateCheck good) (c : Code) :
    Correct satCandidateCheck (perturbCandidate good c) ↔
      ¬ (c.eval 0).Dom := by
  rw [satCandidateCheck_correct_iff, perturbCandidate]
  exact perturbCode_correct_iff ((satCandidateCheck_correct_iff good).mp hgood) c

theorem perturbIndex_correct_iff {w_good : Nat}
    (hgood : Correct satCheck w_good) (c : Code) :
    Correct satCheck (perturbIndex w_good c) ↔ ¬ (c.eval 0).Dom := by
  have hg := (satCheck_correct_iff_evalCode _ _ _).mp ((index_unpair w_good).symm ▸ hgood)
  rw [perturbIndex, enumerate, satCheck_correct_iff_evalCode]
  exact perturbCode_correct_iff hg c

private theorem perturbIndex_comp (w_good : Nat) : Computable (perturbIndex w_good) :=
  ((Primrec₂.comp perturbIndex_primrec (Primrec.const w_good) Primrec.id).of_eq fun _ => rfl).to_comp

theorem satCheck_hasPerturbationCompilers :
    HasPerturbationCompilers satCheck := fun w_good hgood =>
  ⟨perturbIndex w_good, perturbIndex_comp w_good, perturbIndex_correct_iff hgood⟩

theorem satCandidateCheck_hasPerturbationCompilers :
    HasPerturbationCompilers satCandidateCheck := fun good hgood =>
  ⟨perturbCandidate good,
    (Primrec₂.comp perturbCandidate_primrec (Primrec.const good) Primrec.id).to_comp,
    perturbCandidate_correct_iff hgood⟩

/-! ## Instantiated Finite-Testing Equivalences & Conditional `P ≠ NP` Corollaries -/

theorem satCheck_has_bound_iff_correctness_computable :
    HasComputableBound satCheck ↔
      ComputablePred (Correct satCheck) :=
  has_bound_iff_correctness_computable satCheck satCheck_computable

theorem satCheck_has_bound_of_all_fail
    (fails : ∀ w : Nat, ¬ Correct satCheck w) :
    HasComputableBound satCheck :=
  has_bound_of_all_fail satCheck satCheck_computable fails

theorem satCheck_no_bound_of_correct {w_good : Nat}
    (hgood : Correct satCheck w_good) :
    ¬ HasComputableBound satCheck :=
  no_bound_of_nonhalting_compiler satCheck satCheck_computable
    (perturbIndex w_good) (perturbIndex_comp w_good) (perturbIndex_correct_iff hgood)

theorem satCheck_has_bound_iff_all_fail :
    HasComputableBound satCheck ↔
      ∀ w : Nat, ¬ Correct satCheck w :=
  has_bound_iff_all_fail_of_compilers
    satCheck satCheck_computable satCheck_hasPerturbationCompilers

theorem satCandidateCheck_has_bound_iff_all_fail :
    HasComputableBound satCandidateCheck ↔
      ∀ cand, ¬ Correct satCandidateCheck cand :=
  has_bound_iff_all_fail_of_compilers
    satCandidateCheck satCandidateCheck_computable satCandidateCheck_hasPerturbationCompilers

theorem satCheck_correctness_computable_iff_all_fail :
    ComputablePred (Correct satCheck) ↔
      ∀ w : Nat, ¬ Correct satCheck w :=
  satCheck_has_bound_iff_correctness_computable.symm.trans satCheck_has_bound_iff_all_fail

theorem satCheck_has_bound_iff_not_inP :
    HasComputableBound satCheck ↔ ¬ InP satWord :=
  satCheck_has_bound_iff_all_fail.trans all_satCheck_fail_iff_not_inP

theorem satCandidateCheck_has_bound_iff_not_inP :
    HasComputableBound satCandidateCheck ↔ ¬ InP satWord :=
  satCandidateCheck_has_bound_iff_all_fail.trans all_satCandidateCheck_fail_iff_not_inP

theorem satCheck_correctness_computable_iff_not_inP :
    ComputablePred (Correct satCheck) ↔ ¬ InP satWord :=
  satCheck_correctness_computable_iff_all_fail.trans all_satCheck_fail_iff_not_inP

theorem satCheck_has_bound_iff_not_satExists :
    HasComputableBound satCheck ↔ ¬ satExists.Evalb (M := Nat) ![] :=
  satCheck_has_bound_iff_all_fail.trans all_satCheck_fail_iff_not_satExists

theorem satCheck_correctness_computable_iff_not_satExists :
    ComputablePred (Correct satCheck) ↔ ¬ satExists.Evalb (M := Nat) ![] :=
  satCheck_correctness_computable_iff_all_fail.trans all_satCheck_fail_iff_not_satExists

theorem inP_satWord_imp_no_bound_and_undecidable (h : InP satWord) :
    ¬ HasComputableBound satCheck ∧
      ¬ ComputablePred (Correct satCheck) :=
  ⟨fun hb => satCheck_has_bound_iff_not_inP.mp hb h,
    fun hc => satCheck_correctness_computable_iff_not_inP.mp hc h⟩

theorem satExists_imp_no_bound_and_undecidable (h : satExists.Evalb (M := Nat) ![]) :
    ¬ HasComputableBound satCheck ∧
      ¬ ComputablePred (Correct satCheck) :=
  inP_satWord_imp_no_bound_and_undecidable (inP_satWord_iff_satExists.mpr h)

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

theorem not_satExists_imp_bound_and_leastFailure_program (h : ¬ satExists.Evalb (M := Nat) ![]) :
    HasComputableBound satCheck ∧
      ComputablePred (Correct satCheck) ∧
      ∃ program : Code, ∀ w : Nat, ∃ n : Nat,
        Code.eval program w = Part.some n ∧
        satCheck w n = false ∧
        ∀ m < n, satCheck w m = true :=
  not_inP_satWord_imp_bound_and_leastFailure_program (mt inP_satWord_iff_satExists.mp h)

theorem p_ne_np_iff_satCheck_of_correspondence
    (hcorr : (∀ L : Word → Bool, InNP L → InP L) ↔ InP satWord) :
    ((¬ ∀ L : Word → Bool, InNP L → InP L) ↔
        HasComputableBound satCheck) ∧
      ((¬ ∀ L : Word → Bool, InNP L → InP L) ↔
        ComputablePred (Correct satCheck)) :=
  ⟨(not_congr hcorr).trans satCheck_has_bound_iff_not_inP.symm,
    (not_congr hcorr).trans satCheck_correctness_computable_iff_not_inP.symm⟩

end PNP.SATPerturbation
