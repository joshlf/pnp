/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.FK96ExpHardnessAndPigeonholeICCore
import PNP.FK96InstanceAndKolmogorovModelCore

/-!
# Sharp `O(1)` vs `O(log n)` Phase Transition, `p`-Selective Linear Cuts, and Sharpness Witnesses

This module completes the structural portrait of resource-bounded instance complexity from Lance
Fortnow & Martin Kummer, *"On resource-bounded instance complexity"*, *Theoretical Computer
Science* **161**(1–2):123–140 (1996, `doi:10.1016/0304-3975(95)00097-6`; *12th STACS '95*,
LNCS 900, pp. 597–608, `doi:10.1007/3-540-59042-0_108`), establishing the sharp boundary between
constant and logarithmic instance complexity, connecting `p`-selectivity to logarithmic linear-cut
collective advice, and supplying finite sharpness and `decide` witnesses.

## Main Contents

1. **Sharp `O(1)` vs `O(log n)` Phase Transition (`fk96_every_tally_has_log_ic`,
   `fk96_undecidable_tally_has_log_ic`):**
   - Exhibits the 1-state `BinaryMachine.Program` `nonTallyRejectBM` that outputs `some false` on
     every word containing a `false` bit and halts on blank (`none`, "don't know") on every unary
     word `1^n`, proving it is globally `T`-consistent for every tally language `T ⊆ {1}^*`.
   - Combines `nonTallyRejectBM` with the logarithmic unary-tally point program `true :: false ::
     T(1^n) :: natToBinMin n` to prove `∀ T, IsTally T → ∀ tb x, icBounded (tb.eval |x|) T x ≤
     Nat.log2 (|x| + 1) + c_tally`.
   - Constructs the diagonal halting tally language `haltTally`, proves `IsTally haltTally`,
     `¬ BMDecidable haltTally` (undecidable by any `BinaryMachine.Program` with any time bound),
     `¬ SATCertificate.InP haltTally`, `ConstructiveKarpLipton.InPPoly haltTally`, and
     `icBounded (tb.eval |x|) haltTally x ≤ Nat.log2 (|x| + 1) + c_tally`. Together with
     `fk96_const_ic_iff_inP`, this demonstrates the abrupt transition from `O(1)` (uniform `P`) to
     `log₂(n + 1) + O(1)` (already containing undecidable sets).
2. **`p`-Selective Sets and `⌈log₂(m + 1)⌉` Linear-Cut Collective Instance Complexity
   (`IsPSelective`, `tourSort`, `fk96_p_selective_linear_cut_ic`):**
   - Formalizes polynomial-time `p`-selectivity (`IsPSelective`) and tournament quicksort
     `tourSort sel S` using only the polynomial-time selector `sel` (with zero knowledge of `A`).
   - Proves that `A` is monotone (`false`-then-`true`) along `tourSort sel S` (`tourSort_cut`),
     yielding a binary cut index `cutBits` of length `≤ Nat.clog 2 (m + 1)` (`≤ Nat.log2 (m + 1) + 1`)
     that simultaneously decides all `m = S.length` elements of `S` with global `A`-consistency
     (`fk96_p_selective_linear_cut_ic`).
3. **Sharpness Theorems and Executable `decide` Witnesses:**
   - **Pigeonhole Diagonalization Witness (`fk96_pigeonhole_4_strings_vs_3_progs_decide`):**
     Verifies by `decide` that `2^2 = 4` strings defeat `2^2 - 1 = 3` programs of length `< 2`
     under greedy elimination, leaving an unanswered target string.
   - **Inconsistent Program False-Shortcut Trap (`fk96_inconsistent_collapse_all_languages`,
     `fk96_inconsistent_shortcut_trap_decide`):** Proves that dropping off-target global
     `IsConsistentWith` collapses every language (including undecidable `haltTally`) to `O(1)`
     program length via the 1-state constant machines `constTrueBM` / `constFalseBM`, with a
     `decide` counterexample witnessing off-target inconsistency.
   - **Concrete Hardwired `P_good` Aggregation Witness
     (`fk96_hardwired_pgood_aggregation_decide`):** Verifies by `decide` that aggregating a fixed
     finite list of globally `A`-consistent partial (`Option Bool`) programs reproduces `A` across
     all `wordsUpTo 2` without disagreement.

**Scope boundary.** The undecidable tally language `haltTally` uses classical quantification over
halting steps (`Classical.propDecidable`), whereas `nonTallyRejectBM`, `tourSort`, and all three
sharpness witnesses are fully constructive and executable.
-/

set_option autoImplicit false

namespace PNP.FK96TallyUndecidableAndSharpnessTheorem

open PNP.BinaryMachine
open PNP.ConstructiveKarpLipton
open PNP.FK96ExpHardnessAndPigeonholeICCore
open PNP.FK96InstanceAndKolmogorovModelCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.OgiwaraWatanabeLeftSetCore
open PNP.PolyTimeTransducerBridge
open PNP.SATCertificate hiding Word

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Sharp `O(1)` vs `O(log n)` Phase Transition (`haltTally`) -/

/-- A 1-state `BinaryMachine.Program` scanning right over `true` bits, halting on `false` (output
`some false`) upon seeing any `false` bit, and halting on blank (output `none`) if all bits are
`true`. -/
def nonTallyRejectBM : BinaryMachine.Program :=
  [[(0, 0), (0, 0), (0, 2)]]

private theorem boundedRun_shift (p : BinaryMachine.Program) :
    ∀ (k : Nat) (c : BinaryMachine.Config),
      (BinaryMachine.boundedRun p (k + 1) c).1 =
        (BinaryMachine.boundedRun p k (BinaryMachine.tick p (c, 0)).1).1
  | 0, _ => rfl
  | k + 1, c => by
      rw [BinaryMachine.boundedRun_succ, tick_fst_indep p _ (BinaryMachine.boundedRun p (k + 1) c).2,
        boundedRun_shift p k c, BinaryMachine.boundedRun_succ,
        tick_fst_indep p _ (BinaryMachine.boundedRun p k _).2]

/-- Exact transition trace of `nonTallyRejectBM` from any left-tape prefix `l` scanning `xs`. -/
private theorem nonTallyRejectBM_exec_allTrue :
    ∀ (l : List BinaryMachine.Symbol) (xs : Word),
      xs.all id = true →
      ∀ (t : Nat),
        BinaryMachine.haltOutput nonTallyRejectBM
          (BinaryMachine.boundedRun nonTallyRejectBM t
            (0, l, xs.head?.map some |>.getD none, xs.tail.map some)).1 = none
  | l, [], _, t => by
      have hfix : ∀ k : Nat,
          (BinaryMachine.boundedRun nonTallyRejectBM k (0, l, none, [])).1 = (0, l, none, []) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            rw [BinaryMachine.boundedRun_succ,
              tick_fst_indep nonTallyRejectBM _ (BinaryMachine.boundedRun nonTallyRejectBM k _).2, ih]
            rfl
      change BinaryMachine.haltOutput nonTallyRejectBM
        (BinaryMachine.boundedRun nonTallyRejectBM t (0, l, none, [])).1 = none
      rw [hfix t]; rfl
  | l, true :: xs, hall, 0 => by
      simp [BinaryMachine.boundedRun, BinaryMachine.haltOutput, BinaryMachine.lookup, nonTallyRejectBM]
  | l, true :: xs, hall, t + 1 => by
      have hxs : xs.all id = true := by simpa using hall
      have hstep : (BinaryMachine.tick nonTallyRejectBM
          ((0, l, some true, xs.map some), 0)).1 =
          (0, some true :: l, (xs.head?.map some).getD none, xs.tail.map some) := by
        cases xs with
        | nil => rfl
        | cons b bs => rfl
      have hinit_eq : ((true :: xs).head?.map some).getD none = some true := rfl
      have htail_eq : (true :: xs).tail.map some = xs.map some := rfl
      rw [hinit_eq, htail_eq, boundedRun_shift nonTallyRejectBM t, hstep]
      exact nonTallyRejectBM_exec_allTrue (some true :: l) xs hxs t
  | l, false :: _, hall, _ => by simp at hall

private theorem nonTallyRejectBM_exec_hasFalse :
    ∀ (l : List BinaryMachine.Symbol) (xs : Word),
      xs.all id = false →
      ∃ t ≤ xs.length,
        BinaryMachine.haltOutput nonTallyRejectBM
          (BinaryMachine.boundedRun nonTallyRejectBM t
            (0, l, (xs.head?.map some).getD none, xs.tail.map some)).1 = some false
  | _, [], hfalse => by simp at hfalse
  | l, false :: xs, _ =>
      ⟨0, Nat.zero_le _, rfl⟩
  | l, true :: xs, hfalse => by
      have hxs : xs.all id = false := by simpa using hfalse
      obtain ⟨t, ht, hout⟩ := nonTallyRejectBM_exec_hasFalse (some true :: l) xs hxs
      refine ⟨t + 1, by simp; omega, ?_⟩
      have hstep : (BinaryMachine.tick nonTallyRejectBM
          ((0, l, some true, xs.map some), 0)).1 =
          (0, some true :: l, (xs.head?.map some).getD none, xs.tail.map some) := by
        cases xs with
        | nil => rfl
        | cons b bs => rfl
      have hinit_eq : ((true :: xs).head?.map some).getD none = some true := rfl
      have htail_eq : (true :: xs).tail.map some = xs.map some := rfl
      rw [hinit_eq, htail_eq, boundedRun_shift nonTallyRejectBM t, hstep]
      exact hout

/-- On any all-`true` word, `nonTallyRejectBM` never outputs a Boolean decision at any step budget. -/
theorem nonTallyRejectBM_none_of_allTrue {x : Word} (hx : x.all id = true) (t : Nat) :
    BinaryMachine.evaluate nonTallyRejectBM x t = none := by
  unfold BinaryMachine.evaluate
  have hinit : BinaryMachine.initial x = (0, [], (x.head?.map some).getD none, x.tail.map some) := by
    cases x <;> rfl
  rw [hinit]
  exact nonTallyRejectBM_exec_allTrue [] x hx t

/-- On any word containing at least one `false` bit, `nonTallyRejectBM` outputs `some false`
within `x.length + 1` steps. -/
theorem nonTallyRejectBM_false_of_not_allTrue {x : Word} (hx : x.all id = false)
    {t : Nat} (ht : x.length + 1 ≤ t) :
    BinaryMachine.evaluate nonTallyRejectBM x t = some false := by
  have hinit : BinaryMachine.initial x = (0, [], (x.head?.map some).getD none, x.tail.map some) := by
    cases x <;> rfl
  obtain ⟨t₀, ht₀, hout⟩ := nonTallyRejectBM_exec_hasFalse [] x hx
  have h1 : BinaryMachine.evaluate nonTallyRejectBM x t₀ = some false := by
    unfold BinaryMachine.evaluate; rw [hinit]; exact hout
  rw [← evalBMCodeDecision_encBMProg] at h1 ⊢
  exact evalBMCodeDecision_mono h1 (by omega)

/-- The fixed constant overhead `c_tally` for the universal tally `O(log n)` instance-complexity
upper bound (independent of the tally language `T`). -/
def tallyICConst : Nat :=
  max ((encBMProg nonTallyRejectBM).length + 2) 4

/-- The special-case program `false :: false :: encBMProg nonTallyRejectBM` is globally
`T`-consistent for every tally language `T`. -/
theorem nonTallyRejectProg_consistent {T : Word → Bool} (hT : IsTally T) :
    IsConsistentWith (false :: false :: encBMProg nonTallyRejectBM) T := by
  intro y t b hout
  rw [univSpec_bm] at hout
  cases hall : y.all id with
  | true =>
      rw [nonTallyRejectBM_none_of_allTrue hall t] at hout
      cases hout
  | false =>
      have hfalse : BinaryMachine.evaluate nonTallyRejectBM y (y.length + 1) = some false :=
        nonTallyRejectBM_false_of_not_allTrue hall (Nat.le_refl _)
      have hb : b = false := by
        rw [← evalBMCodeDecision_encBMProg] at hout hfalse
        exact evalBMCodeDecision_det hout hfalse
      subst hb
      cases hTy : T y with
      | false => rfl
      | true =>
          have hall_t : y.all id = true := List.all_eq_true.mpr (hT y hTy)
          rw [hall_t] at hall
          cases hall

/-- **Universal Tally `O(log n)` Upper Bound (`fk96_every_tally_has_log_ic`):**
Every tally language `T ⊆ {1}^*` (decidable or undecidable) satisfies
`icBounded (tb.eval x.length) T x ≤ Nat.log2 (x.length + 1) + tallyICConst` for every polynomial
clock `tb : PolyBound` and every input `x : Word`. -/
theorem fk96_every_tally_has_log_ic {T : Word → Bool} (hT : IsTally T)
    (tb : PolyBound) (x : Word) :
    icBounded (tb.eval x.length) T x ≤ Nat.log2 (x.length + 1) + tallyICConst := by
  rw [icBounded_poly_le_iff]
  cases hall : x.all id with
  | false =>
      refine ⟨false :: false :: encBMProg nonTallyRejectBM, ?_, nonTallyRejectProg_consistent hT,
        false, ?_⟩
      · simp only [List.length_cons, tallyICConst]; omega
      · rw [univSpec_bm]
        exact nonTallyRejectBM_false_of_not_allTrue hall (tb.le_eval x.length)
  | true =>
      let nBits := natToBinMin x.length
      have hx_rep : x = List.replicate x.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => (List.all_eq_true.mp hall) b hb⟩
      refine ⟨true :: false :: T (List.replicate x.length true) :: nBits, ?_,
        isConsistentWith_tally_point T (wordToNat_natToBinMin x.length), T x, ?_⟩
      · have hlen := natToBinMin_length_le_log2 x.length
        simp only [List.length_cons, tallyICConst, nBits]
        omega
      · simp only [univSpec]
        have hc : x.length + 1 ≤ tb.eval x.length ∧ x.all id = true ∧ x.length = wordToNat nBits :=
          ⟨tb.le_eval x.length, hall, (wordToNat_natToBinMin x.length).symm⟩
        rw [← hx_rep]
        split_ifs
        rfl

/-- Total decidability by a `BinaryMachine.Program` (with no time bound whatsoever). -/
def BMDecidable (L : Word → Bool) : Prop :=
  ∃ M : BinaryMachine.Program, ∀ x : Word, ∃ t : Nat, BinaryMachine.evaluate M x t = some (L x)

/-- Every `SATCertificate.InP` language is in particular `BMDecidable`. -/
theorem inP_implies_bmDecidable {L : Word → Bool} (hL : SATCertificate.InP L) : BMDecidable L := by
  rcases hL with ⟨M, c, k, hM⟩
  exact ⟨M, fun x => ⟨c * (x.length + 1) ^ k, hM x⟩⟩

/-- Concrete diagonal halting tally language `haltTally ⊆ {1}^*`: accepts `1^n` iff the `n`-th
`BinaryMachine.Program` (`BinaryMachine.decodeProgram n`) halts with output `false` on `1^n`. -/
noncomputable def haltTally (x : Word) : Bool :=
  letI := Classical.propDecidable
  x.all id && decide (∃ t : Nat,
    BinaryMachine.evaluate (BinaryMachine.decodeProgram x.length)
      (List.replicate x.length true) t = some false)

/-- `haltTally` is a tally language (`haltTally ⊆ {1}^*`). -/
theorem haltTally_isTally : IsTally haltTally := by
  intro w hw
  unfold haltTally at hw
  have hall : w.all id = true := (Bool.and_eq_true _ _ |>.mp hw).1
  exact List.all_eq_true.mp hall

/-- Diagonal undecidability: `haltTally` is not decided by any `BinaryMachine.Program` with any
step budget (`¬ BMDecidable haltTally`). -/
theorem haltTally_not_bmDecidable : ¬ BMDecidable haltTally := by
  classical
  rintro ⟨M, hM⟩
  let n : Nat := Encodable.encode M
  let x : Word := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  have hx_all : x.all id = true := by simp [x, List.all_replicate]
  obtain ⟨t, ht⟩ := hM x
  have hdec : BinaryMachine.decodeProgram x.length = M := by
    rw [hx_len]; exact BinaryMachine.decodeProgram_encode M
  cases hval : haltTally x with
  | true =>
      rw [hval] at ht
      have hhalt_spec : ∃ t' : Nat, BinaryMachine.evaluate M x t' = some false := by
        unfold haltTally at hval
        rw [hx_all, Bool.true_and, decide_eq_true_eq, hdec, hx_len] at hval
        exact hval
      obtain ⟨t', ht'⟩ := hhalt_spec
      rw [← evalBMCodeDecision_encBMProg] at ht ht'
      have hcontra := evalBMCodeDecision_det ht ht'
      cases hcontra
  | false =>
      rw [hval] at ht
      have htrue : haltTally x = true := by
        unfold haltTally
        rw [hx_all, Bool.true_and, decide_eq_true_eq, hdec, hx_len]
        exact ⟨t, ht⟩
      rw [hval] at htrue
      cases htrue

/-- Consequently, `haltTally` does not lie in uniform `SATCertificate.InP`. -/
theorem haltTally_not_inP : ¬ SATCertificate.InP haltTally :=
  fun hP => haltTally_not_bmDecidable (inP_implies_bmDecidable hP)

/-- **Theorem 1 — Sharp `O(1)` vs `O(log n)` Phase Transition (`fk96_undecidable_tally_has_log_ic`):**
Exhibits the undecidable tally language `haltTally` satisfying:
1. `IsTally haltTally`,
2. `¬ BMDecidable haltTally` and `¬ SATCertificate.InP haltTally` (and hence NO constant
   polynomial-time instance complexity bound by `fk96_const_ic_iff_inP`),
3. `∀ tb x, icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst`,
4. `ConstructiveKarpLipton.InPPoly haltTally`. -/
theorem fk96_undecidable_tally_has_log_ic :
    IsTally haltTally ∧
    ¬ BMDecidable haltTally ∧
    ¬ SATCertificate.InP haltTally ∧
    (¬ ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) haltTally x ≤ c) ∧
    (∀ (tb : PolyBound) (x : Word),
      icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst) ∧
    ConstructiveKarpLipton.InPPoly haltTally := by
  have hlog : ∀ (tb : PolyBound) (x : Word),
      icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst :=
    fk96_every_tally_has_log_ic haltTally_isTally
  have hno_const : ¬ ∃ (tb : PolyBound) (c : Nat),
      ∀ x : Word, icBounded (tb.eval x.length) haltTally x ≤ c :=
    fun hc => haltTally_not_inP ((fk96_const_ic_iff_inP haltTally).mpr hc)
  have hppoly : ConstructiveKarpLipton.InPPoly haltTally :=
    fk96_log_ic_implies_inPPoly ⟨⟨0, 0⟩, 1, tallyICConst, fun x => by
      simpa only [Nat.one_mul] using hlog ⟨0, 0⟩ x⟩
  exact ⟨haltTally_isTally, haltTally_not_bmDecidable, haltTally_not_inP, hno_const, hlog, hppoly⟩

/-! ## Section 2: `p`-Selective Sets and `⌈log₂(m + 1)⌉` Linear-Cut Collective Instance Complexity -/

/-- A binary language `A : Word → Bool` is `p`-selective (`IsPSelective A`) iff there exists a
polynomial-time selector `sel : Word → Word → Word` choosing between its two inputs and returning
an element of `A` whenever at least one of its two inputs belongs to `A`. -/
def IsPSelective (A : Word → Bool) : Prop :=
  ∃ sel : Word → Word → Word,
    CorePolyTimeFn (fun z : Word => sel (fstWord z) (sndWord z)) ∧
    (∀ x y : Word, sel x y = x ∨ sel x y = y) ∧
    (∀ x y : Word, (A x = true ∨ A y = true) → A (sel x y) = true)

/-- Tournament quicksort ordering a finite list `S : List Word` using only a selector
`sel : Word → Word → Word` (with zero access to the target language `A`): puts elements `u` with
`sel p u = p` to the left of pivot `p` and elements with `sel p u ≠ p` to the right. -/
def tourSort (sel : Word → Word → Word) : List Word → List Word
  | [] => []
  | p :: xs =>
      tourSort sel (xs.filter (fun u => sel p u == p)) ++ [p] ++
        tourSort sel (xs.filter (fun u => sel p u != p))
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))

/-- `tourSort sel S` preserves list length. -/
theorem tourSort_length (sel : Word → Word → Word) (S : List Word) :
    (tourSort sel S).length = S.length := by
  match S with
  | [] => simp [tourSort]
  | p :: xs =>
      have ih1 := tourSort_length sel (xs.filter (fun u => sel p u == p))
      have ih2 := tourSort_length sel (xs.filter (fun u => sel p u != p))
      have hpart : ∀ ys : List Word,
          (ys.filter (fun u => sel p u == p)).length +
          (ys.filter (fun u => sel p u != p)).length = ys.length := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
            by_cases h : (sel p y == p) = true
            · have hb : (sel p y != p) = false := by simp [bne, h]
              simp only [List.filter_cons, h, hb, ↓reduceIte, List.length_cons, Bool.false_eq_true]
              omega
            · have h' : (sel p y == p) = false := Bool.eq_false_iff.mpr h
              have hb : (sel p y != p) = true := by simp [bne, h]
              simp only [List.filter_cons, h', hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
      rw [tourSort]
      simp only [List.length_append, ih1, ih2, List.length_cons, List.length_nil]
      have hp := hpart xs
      omega
termination_by S.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Membership in `tourSort sel S` is identical to membership in `S`. -/
theorem mem_tourSort_iff (sel : Word → Word → Word) (S : List Word) (x : Word) :
    x ∈ tourSort sel S ↔ x ∈ S := by
  match S with
  | [] => simp [tourSort]
  | p :: xs =>
      have ih1 := mem_tourSort_iff sel (xs.filter (fun u => sel p u == p)) x
      have ih2 := mem_tourSort_iff sel (xs.filter (fun u => sel p u != p)) x
      rw [tourSort]
      simp only [List.mem_append, List.mem_singleton, ih1, ih2, List.mem_filter]
      rw [List.mem_cons]
      constructor
      · rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _⟩)
        · exact Or.inr hx
        · exact Or.inl rfl
        · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl (Or.inr rfl)
        · by_cases h : (sel p x == p) = true
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inr ⟨hx, by simp [bne, h]⟩
termination_by S.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A Boolean predicate `A` is monotone (`false`-then-`true`) on a list `L` iff there is a cut
index `cut ≤ L.length` such that `A L[j] = decide (cut ≤ j)` for all `j < L.length`. -/
def HasLinearCut (A : Word → Bool) (L : List Word) (cut : Nat) : Prop :=
  cut ≤ L.length ∧ ∀ (j : Nat) (hj : j < L.length), A L[j] = decide (cut ≤ j)

/-- **Tournament Linearization Cut Theorem (`tourSort_hasLinearCut`):**
For any `p`-selective comparator `sel` for `A` and any finite list `S : List Word`, `A` is a
single suffix cut along `tourSort sel S` (requiring only the cut index `cut ≤ S.length`). -/
theorem tourSort_hasLinearCut {A : Word → Bool} {sel : Word → Word → Word}
    (hch : ∀ x y : Word, sel x y = x ∨ sel x y = y)
    (hsel : ∀ x y : Word, (A x = true ∨ A y = true) → A (sel x y) = true)
    (S : List Word) :
    ∃ cut ≤ S.length, HasLinearCut A (tourSort sel S) cut := by
  match S with
  | [] =>
      refine ⟨0, Nat.le_refl 0, ?_⟩
      rw [tourSort]
      exact ⟨Nat.le_refl 0, fun j hj => by cases hj⟩
  | p :: xs =>
      let left := xs.filter (fun u => sel p u == p)
      let right := xs.filter (fun u => sel p u != p)
      let sL := tourSort sel left
      let sR := tourSort sel right
      obtain ⟨cL, _, hcL_le, hcL⟩ := tourSort_hasLinearCut hch hsel left
      obtain ⟨cR, _, hcR_le, hcR⟩ := tourSort_hasLinearCut hch hsel right
      have hlen_all : (sL ++ [p] ++ sR).length = (p :: xs).length := by
        simpa only [tourSort, sL, sR, left, right] using tourSort_length sel (p :: xs)
      cases hp : A p with
      | false =>
          -- Every element `u ∈ left` has `sel p u = p`, so `A u = false` (else `A p = true`).
          have hleft_false : ∀ u ∈ sL, A u = false := by
            intro u hu
            have huL : u ∈ left := (mem_tourSort_iff sel left u).mp hu
            have hsel_eq : sel p u = p := beq_iff_eq.mp (List.mem_filter.mp huL).2
            cases hAu : A u with
            | false => rfl
            | true =>
                have ht := hsel p u (Or.inr hAu)
                rw [hsel_eq, hp] at ht
                cases ht
          let cut := sL.length + 1 + cR
          have hcR_sR : cR ≤ sR.length := hcR_le
          have hcut_le : cut ≤ (sL ++ [p] ++ sR).length := by
            simp only [List.length_append, List.length_singleton]; omega
          refine ⟨cut, by rw [← hlen_all]; exact hcut_le, ?_⟩
          rw [tourSort]
          change HasLinearCut A (sL ++ [p] ++ sR) cut
          refine ⟨hcut_le, fun j hj => ?_⟩
          have hlen_l : (sL ++ [p]).length = sL.length + 1 := by simp
          by_cases hj1 : j < sL.length
          · have hj_lp : j < (sL ++ [p]).length := by omega
            rw [List.getElem_append_left hj_lp, List.getElem_append_left hj1]
            have hf := hleft_false sL[j] (List.getElem_mem hj1)
            have hlt : ¬(cut ≤ j) := by dsimp only [cut]; omega
            simp [hf, hlt]
          · by_cases hj2 : j = sL.length
            · subst hj2
              have hj_lp : sL.length < (sL ++ [p]).length := by omega
              rw [List.getElem_append_left hj_lp, List.getElem_append_right (Nat.le_refl _)]
              have hlt : ¬(cut ≤ sL.length) := by dsimp only [cut]; omega
              simp [hp, hlt]
            · have hge : (sL ++ [p]).length ≤ j := by omega
              rw [List.getElem_append_right hge]
              have hr_lt : j - (sL ++ [p]).length < sR.length := by
                simp only [List.length_append, List.length_singleton] at hj ⊢; omega
              rw [hcR (j - (sL ++ [p]).length) hr_lt]
              have hiff : cR ≤ j - (sL ++ [p]).length ↔ cut ≤ j := by
                dsimp only [cut]; rw [hlen_l]; omega
              exact decide_eq_decide.mpr hiff
      | true =>
          -- Every element `u ∈ right` has `sel p u ≠ p`, hence `sel p u = u`, so `A u = true`!
          have hright_true : ∀ u ∈ sR, A u = true := by
            intro u hu
            have huR : u ∈ right := (mem_tourSort_iff sel right u).mp hu
            have hne : sel p u ≠ p := bne_iff_ne.mp (List.mem_filter.mp huR).2
            have hsel_u : sel p u = u := by
              rcases hch p u with h1 | h2
              · exact absurd h1 hne
              · exact h2
            rw [← hsel_u]
            exact hsel p u (Or.inl hp)
          have hcL_sL : cL ≤ sL.length := hcL_le
          have hcut_le : cL ≤ (sL ++ [p] ++ sR).length := by
            simp only [List.length_append, List.length_singleton]; omega
          refine ⟨cL, by rw [← hlen_all]; exact hcut_le, ?_⟩
          rw [tourSort]
          change HasLinearCut A (sL ++ [p] ++ sR) cL
          refine ⟨hcut_le, fun j hj => ?_⟩
          have hlen_l : (sL ++ [p]).length = sL.length + 1 := by simp
          by_cases hj1 : j < sL.length
          · have hj_lp : j < (sL ++ [p]).length := by omega
            rw [List.getElem_append_left hj_lp, List.getElem_append_left hj1]
            exact hcL j hj1
          · by_cases hj2 : j = sL.length
            · subst hj2
              have hj_lp : sL.length < (sL ++ [p]).length := by omega
              rw [List.getElem_append_left hj_lp, List.getElem_append_right (Nat.le_refl _)]
              have hge : cL ≤ sL.length := hcL_le
              simp [hp, hge]
            · have hge_lp : (sL ++ [p]).length ≤ j := by omega
              rw [List.getElem_append_right hge_lp]
              have hr_lt : j - (sL ++ [p]).length < sR.length := by
                simp only [List.length_append, List.length_singleton] at hj ⊢; omega
              have ht := hright_true sR[j - (sL ++ [p]).length] (List.getElem_mem hr_lt)
              have hge : cL ≤ j := by omega
              rw [ht]
              simp [hge]
termination_by S.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Collective three-valued cut evaluator for a `p`-selective selector `sel`, finite query set `S`,
and binary cut advice `cutBits`: returns `some (decide (wordToNat cutBits ≤ j))` when `y` appears
at position `j` of `tourSort sel S`, and `none` (`⊥`) outside `S`. -/
def evalPSelectiveCut (sel : Word → Word → Word) (S : List Word) (cutBits : Word) (y : Word) :
    Option Bool :=
  let sorted := tourSort sel S
  if y ∈ sorted then some (decide (wordToNat cutBits ≤ sorted.idxOf y)) else none

/-- Tight ceiling-logarithm length bound for `natToBinMin cut` whenever `cut ≤ m`:
`(natToBinMin cut).length ≤ Nat.clog 2 (m + 1)`. -/
theorem natToBinMin_length_le_clog {cut m : Nat} (h : cut ≤ m) :
    (natToBinMin cut).length ≤ Nat.clog 2 (m + 1) := by
  by_cases hc : cut = 0
  · subst hc; simp [natToBinMin]
  · have hlt : cut < 2 ^ Nat.clog 2 (m + 1) := by
      have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
      omega
    have hrec : ∀ w : Word, NoTrailingFalse w → w ≠ [] → 2 ^ (w.length - 1) ≤ wordToNat w := by
      intro w
      induction w with
      | nil => intro _ hne; exact absurd rfl hne
      | cons b tl ih =>
          intro hnt _
          cases tl with
          | nil =>
              cases b with
              | false => simp [NoTrailingFalse] at hnt
              | true => simp [wordToNat]
          | cons c cs =>
              have hnt' : NoTrailingFalse (c :: cs) := by
                simpa [NoTrailingFalse, List.getLast?_cons_cons] using hnt
              have hsub := ih hnt' (List.cons_ne_nil _ _)
              simp only [List.length_cons, Nat.add_sub_cancel, wordToNat] at hsub ⊢
              rw [Nat.pow_succ]
              cases b <;> omega
    by_cases hnil : natToBinMin cut = []
    · rw [hnil]; exact Nat.zero_le _
    · have hge := hrec (natToBinMin cut) (natToBinMin_noTrailingFalse cut) hnil
      rw [wordToNat_natToBinMin] at hge
      have hlt2 : 2 ^ ((natToBinMin cut).length - 1) < 2 ^ Nat.clog 2 (m + 1) :=
        Nat.lt_of_le_of_lt hge hlt
      have hexp := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
      omega

/-- **Theorem 2 — `p`-Selective Sets Have `⌈log₂(m + 1)⌉` Linear-Cut Collective Instance Complexity
(`fk96_p_selective_linear_cut_ic`):**
For every `p`-selective language `A` (with polynomial-time selector `sel`) and every finite tuple
`S : List Word` of `m = S.length` strings, there exists a binary cut-index advice string `cutBits`
of length `≤ Nat.clog 2 (S.length + 1)` (and `≤ Nat.log2 (S.length + 1) + 1`) such that
`evalPSelectiveCut sel S cutBits`:
1. is globally `A`-consistent (`0` errors on all `y : Word`), and
2. decides every `x ∈ S` simultaneously (`evalPSelectiveCut sel S cutBits x = some (A x)`). -/
theorem fk96_p_selective_linear_cut_ic {A : Word → Bool} (hA : IsPSelective A) :
    ∃ sel : Word → Word → Word,
      CorePolyTimeFn (fun z : Word => sel (fstWord z) (sndWord z)) ∧
      ∀ S : List Word,
        ∃ cutBits : Word,
          cutBits.length ≤ Nat.clog 2 (S.length + 1) ∧
          cutBits.length ≤ Nat.log2 (S.length + 1) + 1 ∧
          (∀ (y : Word) (b : Bool), evalPSelectiveCut sel S cutBits y = some b → A y = b) ∧
          (∀ x ∈ S, evalPSelectiveCut sel S cutBits x = some (A x)) := by
  rcases hA with ⟨sel, hsel_poly, hch, hsel⟩
  refine ⟨sel, hsel_poly, fun S => ?_⟩
  obtain ⟨cut, hcut_le, hcut_spec⟩ := tourSort_hasLinearCut hch hsel S
  let cutBits := natToBinMin cut
  refine ⟨cutBits, natToBinMin_length_le_clog hcut_le,
    le_trans (natToBinMin_length_le_log2 cut) (Nat.add_le_add_right (log2_mono (Nat.add_le_add_right hcut_le 1)) 1),
    ?_, ?_⟩
  · intro y b hout
    let sorted := tourSort sel S
    unfold evalPSelectiveCut at hout
    dsimp only at hout
    change (if y ∈ sorted then some (decide (wordToNat cutBits ≤ sorted.idxOf y)) else none) = some b at hout
    split_ifs at hout with hmem
    have hb : decide (wordToNat cutBits ≤ sorted.idxOf y) = b := Option.some.inj hout
    have hidx_lt : sorted.idxOf y < sorted.length := List.idxOf_lt_length_of_mem hmem
    have hget : sorted[sorted.idxOf y] = y := List.getElem_idxOf hidx_lt
    have hA_eq := hcut_spec.2 (sorted.idxOf y) hidx_lt
    change A sorted[sorted.idxOf y] = decide (cut ≤ sorted.idxOf y) at hA_eq
    rw [hget] at hA_eq
    rw [← hb, wordToNat_natToBinMin]
    exact hA_eq
  · intro x hx
    let sorted := tourSort sel S
    have hmem : x ∈ sorted := (mem_tourSort_iff sel S x).mpr hx
    unfold evalPSelectiveCut
    dsimp only
    change (if x ∈ sorted then some (decide (wordToNat cutBits ≤ sorted.idxOf x)) else none) = some (A x)
    simp only [hmem, ↓reduceIte]
    have hidx_lt : sorted.idxOf x < sorted.length := List.idxOf_lt_length_of_mem hmem
    have hget : sorted[sorted.idxOf x] = x := List.getElem_idxOf hidx_lt
    have hA_eq := hcut_spec.2 (sorted.idxOf x) hidx_lt
    change A sorted[sorted.idxOf x] = decide (cut ≤ sorted.idxOf x) at hA_eq
    rw [hget] at hA_eq
    rw [wordToNat_natToBinMin, hA_eq]

/-! ## Section 3: Sharpness Theorems and Executable `decide` Witnesses -/

/-! ### Witness 1: `2^k` Strings Defeat `2^k - 1` Consistent Programs (`k = 2`: `4` vs `3`) -/

/-- Finite greedy elimination step on `n` candidate programs (`alive : Vector Bool n` represented as
`List Bool`) against a single target string's partial outputs `outs : List (Option Bool)`. -/
def finKillStep : List Bool → List (Option Bool) → List Bool × Option Bool
  | [], _ => ([], none)
  | _, [] => ([], none)
  | true :: as, _ :: os =>
      let r := finKillStep as os
      (true :: r.1, r.2)
  | false :: as, some b :: _ =>
      (true :: as, some (!b))
  | false :: as, none :: os =>
      let r := finKillStep as os
      (false :: r.1, r.2)

/-- Run finite greedy elimination over a list of `m` string columns, recording the truth assignment
chosen on each string and the final killed mask. -/
def finGreedyDiag : List Bool → List (List (Option Bool)) → List Bool × List Bool
  | killed, [] => (killed, [])
  | killed, col :: cols =>
      let step := finKillStep killed col
      let rest := finGreedyDiag step.1 cols
      (rest.1, step.2.getD false :: rest.2)

/-- Concrete `k = 2` (`4` strings vs `3` programs of length `< 2`) evaluation table:
program `0` outputs `some true` on all `4` strings, program `1` outputs `some false` on strings
`1, 2, 3`, and program `2` outputs `some true` on strings `2, 3`. -/
def witness4x3Table : List (List (Option Bool)) :=
  [ [some true,  none,       none      ],
    [some true,  some false, none      ],
    [some true,  some false, some true ],
    [some true,  some false, some true ] ]

/-- **Sharpness Witness 1 (`fk96_pigeonhole_4_strings_vs_3_progs_decide`):**
Exhaustive `decide` verification of the `k = 2` pigeonhole diagonalization step:
1. All `3 = 2^2 - 1` candidate programs of length `< 2` are killed on strings `0, 1, 2`
   (final killed mask `[true, true, true]`),
2. Each killed program disagrees with the assigned language truth values `[false, true, false, false]`
   at some string (violating global `A`-consistency!),
3. String `3` (the `4`-th string) faces zero surviving `< 2`-bit consistent programs! -/
theorem fk96_pigeonhole_4_strings_vs_3_progs_decide :
    let res := finGreedyDiag [false, false, false] witness4x3Table
    res.1 = [true, true, true] ∧
    res.2 = [false, true, false, false] ∧
    -- Program 0 disagrees at string 0 (`some true ≠ false`):
    (witness4x3Table[0]? >>= fun col => col[0]?) = some (some true) ∧
    -- Program 1 disagrees at string 1 (`some false ≠ true`):
    (witness4x3Table[1]? >>= fun col => col[1]?) = some (some false) ∧
    -- Program 2 disagrees at string 2 (`some true ≠ false`):
    (witness4x3Table[2]? >>= fun col => col[2]?) = some (some true) ∧
    -- On string 3, after killing programs 0, 1, 2, zero alive programs remain:
    (finKillStep [true, true, true] (witness4x3Table[3]?.getD [])).2 = none := by
  decide

/-! ### Witness 2: Inconsistent Program False-Shortcut Trap -/

/-- A 1-state `BinaryMachine.Program` that unconditionally writes `b` on the head cell and halts
in `2` steps, outputting `some b` on every input `x : Word`. -/
def constBoolBM (b : Bool) : BinaryMachine.Program :=
  [ [(1, if b then 5 else 4), (1, if b then 5 else 4), (1, if b then 5 else 4)],
    [(1, 0), (1, 0), (1, 0)] ]

/-- `constBoolBM b` halts in `1` transition and outputs `some b` on every input word `x`. -/
theorem constBoolBM_eval (b : Bool) (x : Word) {t : Nat} (ht : 1 ≤ t) :
    BinaryMachine.evaluate (constBoolBM b) x t = some b := by
  have h1 : BinaryMachine.evaluate (constBoolBM b) x 1 = some b := by
    cases x with
    | nil => cases b <;> rfl
    | cons c _ => cases c <;> cases b <;> rfl
  rw [← evalBMCodeDecision_encBMProg] at h1 ⊢
  exact evalBMCodeDecision_mono h1 ht

/-- Constant upper bound for target-only (non-consistent) special-case complexity. -/
def inconsistentCollapseConst : Nat :=
  max ((encBMProg (constBoolBM true)).length + 2) ((encBMProg (constBoolBM false)).length + 2)

/-- **Sharpness Theorem 2 (`fk96_inconsistent_collapse_all_languages`):**
If global `IsConsistentWith` on off-target inputs `y ≠ x` is dropped, EVERY language
`A : Word → Bool` (including undecidable `haltTally`) collapses to `O(1)` program length
`≤ inconsistentCollapseConst` in `1` step! -/
theorem fk96_inconsistent_collapse_all_languages (A : Word → Bool) (x : Word) (tb : PolyBound) :
    ∃ p : SpecProg,
      p.length ≤ inconsistentCollapseConst ∧
      univSpec p x (tb.eval x.length) = some (A x) := by
  refine ⟨false :: false :: encBMProg (constBoolBM (A x)), ?_, ?_⟩
  · cases A x <;> simp only [List.length_cons, inconsistentCollapseConst] <;> omega
  · rw [univSpec_bm]
    exact constBoolBM_eval (A x) x (tb.eval_pos x.length)

/-- **Sharpness Witness 2 (`fk96_inconsistent_shortcut_trap_decide`):**
Executable `decide` witness showing that `constBoolBM true` agrees with `A(w) := (w == [true])`
on target `x = [true]` in `1` step while violating consistency on off-target `y = []`
(`some true ≠ some false`). -/
theorem fk96_inconsistent_shortcut_trap_decide :
    BinaryMachine.evaluate (constBoolBM true) [true] 1 = some true ∧
    ([true] == [true]) = true ∧
    BinaryMachine.evaluate (constBoolBM true) [] 1 = some true ∧
    (([] : Word) == [true]) = false := by
  decide

/-! ### Witness 3: Concrete Hardwired `P_good` Aggregation Witness -/

/-- Toy target language on `Word`: accepts words whose head bit is `true` or length is `0`. -/
def toyTargetLang (w : Word) : Bool :=
  match w with
  | [] => true
  | true :: _ => true
  | false :: _ => false

/-- Three globally `toyTargetLang`-consistent partial (`Option Bool`) special-case programs
covering `[]`, `true :: _`, and `false :: _` respectively. -/
def toyPGood : List (Word → Option Bool) :=
  [ fun w => match w with | [] => some true | _ => none,
    fun w => match w with | true :: _ => some true | _ => none,
    fun w => match w with | false :: _ => some false | _ => none ]

/-- Aggregate a finite list of partial special-case programs by returning the first non-`none`
output (defaulting to `false`). -/
def evalToyPGood (ps : List (Word → Option Bool)) (w : Word) : Bool :=
  (ps.findSome? (fun p => p w)).getD false

/-- **Sharpness Witness 3 (`fk96_hardwired_pgood_aggregation_decide`):**
Exhaustive `decide` verification over all `7` words in `wordsUpTo 2` that:
1. Every program in `toyPGood` is `toyTargetLang`-consistent on `wordsUpTo 2` (never disagrees
   with `toyTargetLang` whenever it outputs `some b`),
2. No two programs in `toyPGood` ever disagree on any word in `wordsUpTo 2`,
3. Hardwired aggregation `evalToyPGood toyPGood w` equals `toyTargetLang w` on every word in
   `wordsUpTo 2`. -/
theorem fk96_hardwired_pgood_aggregation_decide :
    (wordsUpTo 2).all (fun w =>
      toyPGood.all (fun p => match p w with | none => true | some b => b == toyTargetLang w)) = true ∧
    (wordsUpTo 2).all (fun w =>
      evalToyPGood toyPGood w == toyTargetLang w) = true := by
  decide

end PNP.FK96TallyUndecidableAndSharpnessTheorem
