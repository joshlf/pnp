/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Selman79PSelectiveCore
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Selman (1979) Standard Left Cuts of Tally Languages, `P-Sel ⊆ P/poly`, and Self-Reduction Collapse

This module proves the two central structural pillars of Alan L. Selman (1979,
*Math. Systems Theory* **13**(1):55–65, `doi:10.1007/bf01744288`) and Ker-I Ko (1983,
*Theor. Comput. Sci.* **24**:113–129):

1. **Standard Left Cuts of Tally Languages & Turing Equivalence (`standardLeftCut`):**
   - Defines polynomial-time adaptive Turing reducibility (`PolyTuringReduces`) over
     `ProofSystemsWithAdvice.InBM_OracleP` (`runAdaptiveOracle`), proving downward closure of
     `InP` (`inBM_OracleP_inP_implies_inP`, `polyTuringReduces_inP`) and embeddings from
     `ManyOneReduces` and `BTTReduces k`.
   - Defines `standardLeftCut T := leftCut (fun i => T (List.replicate i true))` and proves:
     * `isPSelective_standardLeftCut`: `standardLeftCut T` is unconditionally P-selective;
     * `tally_oracleP_standardLeftCut` & `manyOne_self_turing_leftCut`: for every tally `T`,
       `T ≤_T^p standardLeftCut T` in `n + 1` adaptive prefix-recovery queries;
     * `leftCut_oracleP_tally` & `leftCut_polyTuringReduces_tally`: `standardLeftCut T ≤_T^p T`
       in `|w|` queries;
     * `tally_inP_iff_standardLeftCut_inP`: `InP T ↔ InP (standardLeftCut T)` for every tally `T`;
     * `leftCut_in_np_of_tally_in_np`: `InNP T → InNP (standardLeftCut T)` via guessing a
       dominating `m`-bit word `v ≥_lex w` with verified `NP` witnesses for every `true` bit;
     * `compl_leftCut_in_np_of_tally_in_conp`: `InNP (!T) → InNP (!standardLeftCut T)`.
2. **Ko–Selman `P-Sel ⊆ P/poly` Advice & Pure-Circuit Theorems:**
   - Proves the general advice-to-circuit compiler `inPWithAdvice_poly_implies_inPPoly`: any
     language in `InPWithAdvice a` with polynomial advice length admits pure `OracleCircuit.Circuit`
     families (`ConstructiveKarpLipton.InPPoly`) by hardcoding `unary n` and `adv n` as constant
     gates.
   - Proves `pSelective_inPWithAdvice_quad` (`InPWithAdvice (fun n => (n + 1) * (2 * n + 1)) A`,
     `O(n^2)` bits via the tournament dominating set of `Selman79PSelectiveCore`) and pure-circuit
     `pSelective_inPPoly : IsPSelective A → InPPoly A`.
   - Proves sharp linear `O(n)` single-boundary advice for symmetric transitive selectors
     (`transitivePSelective_inPWithAdvice_linear`, `n + 1` bits) and for every left cut
     (`leftCut_inPWithAdvice_linear`, exact `n` bits).
3. **Disjunctive Self-Reducibility & P-Selective Collapse to `P`:**
   - Defines concrete `CorePolyTimeFn` disjunctive self-reducibility (`DisjSelfRedWitness L`) and
     proves `selfReducible_pSelective_in_P : DisjSelfRedWitness L → IsPSelective L → InP L` by
     pruning the two self-reduction branches down a single linear-depth path.
   - Compiles single-variable formula restriction `restrictFormulaWord b` into `CorePolyTimeFn`
     via a 3-mode streaming transducer (`core_restrictFormulaWord`), instantiates
     `satWord_disjSelfRedWitness : DisjSelfRedWitness SATCertificate.satWord`, and concludes
     `satWord_pSelective_implies_inP : IsPSelective SATCertificate.satWord → InP SATCertificate.satWord`.
-/

set_option autoImplicit false

namespace PNP.Selman79TallyAndAdviceCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (emptyOracle InPPoly ComputesSlice evalPure inP_implies_inPPoly)
open PNP.SecondOrderBoundedArith (core_rev)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP core_toUnary core_andBool core_orBool core_lenLe core_lenEq)
open PNP.ProofSystemsWithAdvice (InPWithAdvice InBM_OracleP runAdaptiveOracle
  runAdaptiveOracle_length inBM_P_decodeFormula_isSome inBM_SigmaP1_iff_inNP)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_satInP
  inBM_P_iff_corePolyTimeFn_singleton)
open PNP.YapThirdLevelCollapseCore (evalFormulaWord core_evalFormulaWord
  evalFormulaWord_encodeFormula core_headD_false)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP satInP_iff_inP)
open PNP.OgiwaraWatanabeLeftSetCore (IsTally ManyOneReduces KTTWitness BTTReduces
  leadingTrues leadingTrues_encodeFormula core_leadingTrues)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  core_loopN_bounded anyWordListW anyWordListW_encodeWordList core_anyWordListW)
open PNP.Selman79PSelectiveCore

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

private theorem repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x))
      rw [repeat_succ_inner f n x]

/-! ## Section 1: Polynomial-Time Turing Reducibility and Standard Left Cuts of Tally Languages -/

/-- Polynomial-time adaptive Turing reducibility `A ≤_T^p B`: `A` is decided by an `InBM_OracleP`
machine with polynomially many adaptive queries to oracle `B`. -/
def PolyTuringReduces (A B : Word → Bool) : Prop :=
  ∃ c k : Nat, InBM_OracleP B (fun n => c * (n + 1) ^ k) A

/-- Downward closure of `InP` under `InBM_OracleP`: if oracle `O ∈ InP` and `L ∈ P^{O[q]}`,
then `L ∈ InP`. -/
theorem inBM_OracleP_inP_implies_inP {O L : Word → Bool} {q : Nat → Nat}
    (hO : InP O) (hred : InBM_OracleP O q L) : InP L := by
  rcases hred with ⟨budget, nextQuery, decideOut, hB_bm, hQ_bm, hD, _, hspec⟩
  have hB : CorePolyTimeFn budget := (corePolyTimeFn_iff_bmPolyTimeFn budget).mpr hB_bm
  have hQ : CorePolyTimeFn nextQuery := (corePolyTimeFn_iff_bmPolyTimeFn nextQuery).mpr hQ_bm
  have hO_core : CorePolyTimeFn (fun x => [O x]) :=
    (inBM_P_iff_corePolyTimeFn_singleton O).mp ((inBM_P_iff_clockedInBM_P O).mpr hO)
  have hD_core : CorePolyTimeFn (fun p => [decideOut p]) :=
    (inBM_P_iff_corePolyTimeFn_singleton decideOut).mp hD
  rcases hB with ⟨wB⟩
  let stStep : Word → Word → Word := fun acc x =>
    let rem := fstWord acc
    let hist := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (hist ++ [O (nextQuery (pairWord x hist))])
  have hstStep : CorePolyTimeFn (fun p => stStep (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hhist := core_snd_of hacc
    have hx := core_snd_of core_snd
    have hbit := core_comp hO_core (core_comp hQ (core_pair hx hhist))
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_append hhist hbit))).of_eq fun _ => rfl
  have hloop2 := core_loopN_bounded ⟨wB⟩ (core_pair ⟨wB⟩ (core_const [])) hstStep
    (fun u acc => ∃ rem hist, acc = pairWord rem hist ∧ rem.length + hist.length = (budget u).length)
    (2 * wB.coeff + 1) wB.deg
    (fun u => ⟨budget u, [], rfl, by simp⟩)
    (fun u acc ⟨rem, hist, hacc_eq, hsum⟩ => by
      subst hacc_eq
      have hbd := wB.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wB.deg := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], hist, by simp [stStep], hsum⟩
      | cons _ rs =>
          refine ⟨rs, hist ++ [O (nextQuery (pairWord u hist))], by simp [stStep], ?_⟩
          simp only [List.length_cons] at hsum
          simp only [List.length_append, List.length_singleton]
          omega)
  have hrep : ∀ (u rem hist : Word) (t : Nat), t = rem.length →
      hist = runAdaptiveOracle nextQuery O u hist.length →
      sndWord (Nat.repeat (fun acc => stStep acc u) t (pairWord rem hist)) =
        runAdaptiveOracle nextQuery O u (hist.length + t) := by
    intro u rem hist t ht
    induction t generalizing rem hist with
    | zero =>
        intro hhist
        simpa only [Nat.repeat, sndWord_pairWord, Nat.add_zero] using hhist
    | succ t ih =>
        intro hhist
        cases rem with
        | nil => simp at ht
        | cons hd rs =>
            have hstep_eq : stStep (pairWord (hd :: rs) hist) u =
                pairWord rs (hist ++ [O (nextQuery (pairWord u hist))]) := by
              simp [stStep]
            have hnext_hist : hist ++ [O (nextQuery (pairWord u hist))] =
                runAdaptiveOracle nextQuery O u (hist.length + 1) := by
              conv_lhs => rw [hhist]
              rfl
            rw [repeat_succ_inner, hstep_eq]
            have hlen_next : (hist ++ [O (nextQuery (pairWord u hist))]).length = hist.length + 1 := by
              simp
            have := ih rs (hist ++ [O (nextQuery (pairWord u hist))]) (by simp at ht; omega)
              (by rw [hlen_next]; exact hnext_hist)
            simpa only [hlen_next, Nat.add_assoc, Nat.add_comm 1 t] using this
  have hrun : CorePolyTimeFn (fun u => runAdaptiveOracle nextQuery O u (budget u).length) :=
    (core_snd_of hloop2).of_eq fun u => by
      have h := hrep u (budget u) [] (budget u).length rfl rfl
      simpa only [List.length_nil, Nat.zero_add] using h
  have hdec : CorePolyTimeFn (fun x => [L x]) :=
    (core_comp hD_core (core_pair core_id hrun)).of_eq fun x => by
      simp [hspec x]
  exact (inBM_P_iff_clockedInBM_P L).mp ((inBM_P_iff_corePolyTimeFn_singleton L).mpr hdec)

/-- `InP` is closed downward under `PolyTuringReduces`. -/
theorem polyTuringReduces_inP {A B : Word → Bool}
    (hred : PolyTuringReduces A B) (hB : InP B) : InP A := by
  rcases hred with ⟨_, _, hO⟩
  exact inBM_OracleP_inP_implies_inP hB hO

/-- Reflexivity of `PolyTuringReduces`. -/
theorem polyTuringReduces_refl (A : Word → Bool) : PolyTuringReduces A A := by
  refine ⟨1, 0, fun _ => [true], fun p => fstWord p, fun p => (sndWord p).headD false,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true]),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_fst,
    (inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_headD_false core_snd),
    fun _ => by simp, fun x => ?_⟩
  simp [runAdaptiveOracle]

/-- `PolyTuringReduces` is closed under complementing the left-hand language. -/
theorem polyTuringReduces_compl {A B : Word → Bool}
    (h : PolyTuringReduces A B) : PolyTuringReduces (fun x => !A x) B := by
  rcases h with ⟨c, k, hO⟩
  exact ⟨c, k, PNP.ProofSystemsWithAdvice.inBM_OracleP_compl hO⟩

/-- Every `BTTReduces k` reduction embeds into `InBM_OracleP` with constant `k` queries and hence
into `PolyTuringReduces`. -/
theorem bttReduces_implies_inBM_OracleP {k : Nat} {L S : Word → Bool}
    (h : BTTReduces k L S) : InBM_OracleP S (fun _ => k) L := by
  rcases h with ⟨W⟩
  -- Non-adaptive query selector dispatching on `|hist| < k`
  have hq_step : ∀ (m : Nat) (q : Fin m → Word → Word),
      (∀ i : Fin m, CorePolyTimeFn (q i)) →
      CorePolyTimeFn (fun p : Word =>
        if hlt : (sndWord p).length < m then q ⟨(sndWord p).length, hlt⟩ (fstWord p) else []) := by
    intro m q hq
    induction m with
    | zero =>
        exact (core_const []).of_eq fun p => by simp
    | succ m ih =>
        have hhead := core_comp (hq 0) core_fst
        have htail_fn := ih (fun i => q i.succ) (fun i => hq i.succ)
        have htail := core_comp htail_fn (core_pair core_fst (core_tailW_of core_snd))
        exact (core_iteBool (core_isNil_of core_snd) hhead htail).of_eq fun p => by
          cases sndWord p with
          | nil => simp
          | cons b bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.length_cons]
              by_cases hlt : bs.length < m
              · have hlt1 : bs.length + 1 < m + 1 := by omega
                simp [hlt, hlt1, Fin.succ]
              · have hlt1 : ¬ (bs.length + 1 < m + 1) := by omega
                simp [hlt, hlt1]
  let nextQ : Word → Word := fun p =>
    if hlt : (sndWord p).length < k then W.query ⟨(sndWord p).length, hlt⟩ (fstWord p) else []
  have hnextQ : CorePolyTimeFn nextQ := hq_step k W.query W.query_poly
  -- Evaluator dispatching on `sndWord p : Word` (as a `Fin k → Bool` vector)
  have heval_step : ∀ (m : Nat) (e : Word → (Fin m → Bool) → Bool),
      (∀ b : Fin m → Bool, CorePolyTimeFn (fun x => [e x b])) →
      CorePolyTimeFn (fun p : Word => [e (fstWord p) (fun i => (sndWord p).getD i.val false)]) := by
    intro m e he
    induction m with
    | zero =>
        exact (core_comp (he Fin.elim0) core_fst).of_eq fun p => by
          congr 1; congr 1; funext i; exact Fin.elim0 i
    | succ m ih =>
        have h0 := ih (fun x g => e x (Fin.cases false g)) (fun g => he (Fin.cases false g))
        have h1 := ih (fun x g => e x (Fin.cases true g)) (fun g => he (Fin.cases true g))
        have h0' := core_comp h0 (core_pair core_fst (core_tailW_of core_snd))
        have h1' := core_comp h1 (core_pair core_fst (core_tailW_of core_snd))
        exact (core_iteBool (core_headD_false core_snd) h1' h0').of_eq fun p => by
          cases sndWord p with
          | nil =>
              simp only [List.headD_nil, Bool.false_eq_true, ↓reduceIte,
                fstWord_pairWord, sndWord_pairWord, List.tail_nil]
              congr 1; congr 1
              funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
          | cons b bs =>
              cases b <;>
                simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte,
                  fstWord_pairWord, sndWord_pairWord, List.tail_cons] <;>
                (congr 1; congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp)
  let decOut : Word → Bool := fun p => W.eval (fstWord p) (fun i => (sndWord p).getD i.val false)
  have hdecOut : CorePolyTimeFn (fun p => [decOut p]) := heval_step k W.eval W.eval_poly
  refine ⟨fun _ => List.replicate k true, nextQ, decOut,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const _),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hnextQ,
    (inBM_P_iff_corePolyTimeFn_singleton decOut).mpr hdecOut,
    fun _ => by simp, fun x => ?_⟩
  simp only [List.length_replicate, decOut, fstWord_pairWord, sndWord_pairWord, W.correct x]
  congr 1; funext i
  have hEq := (PNP.ProofSystemsWithAdvice.eq_runAdaptiveOracle_iff nextQ S x
    (runAdaptiveOracle nextQ S x k) k).mp rfl
  rw [hEq.2 i.val i.isLt]
  simp only [nextQ, fstWord_pairWord, sndWord_pairWord, List.length_take,
    runAdaptiveOracle_length, Nat.min_eq_left (Nat.le_of_lt i.isLt), i.isLt, ↓reduceDIte]

/-- Every `BTTReduces k` reduction implies `PolyTuringReduces`. -/
theorem bttReduces_implies_polyTuringReduces {k : Nat} {L S : Word → Bool}
    (h : BTTReduces k L S) : PolyTuringReduces L S :=
  ⟨k, 0, by simpa using bttReduces_implies_inBM_OracleP h⟩

/-- Every `ManyOneReduces` reduction implies `PolyTuringReduces`. -/
theorem manyOneReduces_implies_polyTuringReduces {L S : Word → Bool}
    (h : ManyOneReduces L S) : PolyTuringReduces L S :=
  bttReduces_implies_polyTuringReduces (PNP.OgiwaraWatanabeLeftSetCore.manyOne_implies_oneTT h)

/-- Boolean test checking whether every bit of `w` is `true` (tally string recognition). -/
def isAllTrue (w : Word) : Bool :=
  leadingTrues w == w

/-- `isAllTrue w = true` iff every bit of `w` equals `true`. -/
theorem isAllTrue_iff : ∀ w : Word, isAllTrue w = true ↔ ∀ b ∈ w, b = true
  | [] => by simp [isAllTrue, leadingTrues]
  | false :: xs => by simp [isAllTrue, leadingTrues]
  | true :: xs => by
      simp only [isAllTrue, leadingTrues, beq_iff_eq, List.cons.injEq, true_and, List.mem_cons]
      have ih := isAllTrue_iff xs
      simp only [isAllTrue, beq_iff_eq] at ih
      rw [ih]
      constructor
      · rintro h b (rfl | hb)
        · rfl
        · exact h b hb
      · intro h b hb
        exact h b (Or.inr hb)

/-- `isAllTrue w = true` iff `w = List.replicate w.length true`. -/
theorem isAllTrue_iff_replicate (w : Word) :
    isAllTrue w = true ↔ w = List.replicate w.length true := by
  rw [isAllTrue_iff, List.eq_replicate_iff]
  simp

/-- `isAllTrue` is computable in `CorePolyTimeFn`. -/
theorem core_isAllTrue {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isAllTrue (f u)]) :=
  (core_eq (core_leadingTrues hf) hf).of_eq fun _ => rfl

/-- **Standard Left Cut `L(T)` (`standardLeftCut`):** the left cut of the unary characteristic
sequence `i ↦ T (1^i)`. -/
def standardLeftCut (T : Word → Bool) (w : Word) : Bool :=
  leftCut (fun i => T (List.replicate i true)) w

/-- **(Selman 1979) Unconditional P-Selectivity of `standardLeftCut`:** for every language `T`,
`standardLeftCut T` is P-selective via `minLex`. -/
theorem isPSelective_standardLeftCut (T : Word → Bool) :
    IsPSelective (standardLeftCut T) :=
  isPSelective_leftCut (fun i => T (List.replicate i true))

/-- **Adaptive Prefix Recovery (`T ≤_T^p L(T)`):** for every tally language `T`, `T` reduces to
`standardLeftCut T` in `n + 1` adaptive prefix queries (`InBM_OracleP`). -/
theorem tally_oracleP_standardLeftCut {T : Word → Bool} (hT : IsTally T) :
    InBM_OracleP (standardLeftCut T) (fun n => n + 1) T := by
  let budget : Word → Word := fun x => if isAllTrue x then true :: x else []
  let nextQ : Word → Word := fun p => sndWord p ++ [true]
  let decOut : Word → Bool := fun p => isAllTrue (fstWord p) && (sndWord p).reverse.headD false
  have hB : CorePolyTimeFn budget :=
    (core_iteBool (core_isAllTrue core_id) (core_consBit_of core_id true) (core_const [])).of_eq
      fun _ => rfl
  have hQ : CorePolyTimeFn nextQ :=
    (core_append core_snd (core_const [true])).of_eq fun _ => rfl
  have hD : CorePolyTimeFn (fun p => [decOut p]) :=
    core_andBool (core_isAllTrue core_fst) (core_headD_false (core_comp core_rev core_snd))
  have hrun : ∀ (x : Word) (k : Nat),
      runAdaptiveOracle nextQ (standardLeftCut T) x k =
        prefixOf (fun i => T (List.replicate i true)) k := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [runAdaptiveOracle, ih, nextQ, sndWord_pairWord, standardLeftCut,
          leftCut_prefix_true_eq, prefixOf_succ]
  refine ⟨budget, nextQ, decOut,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hB,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hQ,
    (inBM_P_iff_corePolyTimeFn_singleton decOut).mpr hD,
    fun x => by dsimp only [budget]; cases isAllTrue x <;> simp,
    fun x => ?_⟩
  simp only [decOut, fstWord_pairWord, sndWord_pairWord]
  cases hall : isAllTrue x with
  | false =>
      simp only [Bool.false_and]
      cases hTx : T x with
      | false => rfl
      | true =>
          have hall' := (isAllTrue_iff x).mpr (hT x hTx)
          rw [hall] at hall'; cases hall'
  | true =>
      have hrep : x = List.replicate x.length true := (isAllTrue_iff_replicate x).mp hall
      have hblen : (budget x).length = x.length + 1 := by simp [budget, hall]
      rw [hblen, hrun x (x.length + 1), prefixOf_succ]
      simp only [Bool.true_and, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.headD_cons]
      conv_lhs => rw [hrep]

/-- **Flagship Theorem 1(b) (`manyOne_self_turing_leftCut`):** for every tally set `T`,
`T ≤_T^p standardLeftCut T` via exact adaptive prefix queries. -/
theorem manyOne_self_turing_leftCut {T : Word → Bool} (hT : IsTally T) :
    PolyTuringReduces T (standardLeftCut T) :=
  ⟨1, 1, by simpa using tally_oracleP_standardLeftCut hT⟩

/-- **Flagship Theorem 1(c) (`leftCut_oracleP_tally`):** for every `T`, `standardLeftCut T`
reduces to `T` in `|w|` non-adaptive queries (`InBM_OracleP`). -/
theorem leftCut_oracleP_tally (T : Word → Bool) :
    InBM_OracleP T (fun n => n) (standardLeftCut T) := by
  let budget : Word → Word := fun w => w
  let nextQ : Word → Word := fun p => List.replicate (sndWord p).length true
  let decOut : Word → Bool := fun p => lexLe (fstWord p) (sndWord p)
  have hrun : ∀ (w : Word) (k : Nat),
      runAdaptiveOracle nextQ T w k = prefixOf (fun i => T (List.replicate i true)) k := by
    intro w k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [runAdaptiveOracle, ih, nextQ, sndWord_pairWord, prefixOf_length, prefixOf_succ]
  refine ⟨budget, nextQ, decOut,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_id,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_toUnary core_snd),
    (inBM_P_iff_corePolyTimeFn_singleton decOut).mpr (core_lexLe core_fst core_snd),
    fun _ => Nat.le_refl _, fun w => ?_⟩
  simp only [budget, decOut, fstWord_pairWord, sndWord_pairWord, hrun,
    standardLeftCut, leftCut_eq_lexLe_prefix]

/-- `standardLeftCut T ≤_T^p T` as `PolyTuringReduces`. -/
theorem leftCut_polyTuringReduces_tally (T : Word → Bool) :
    PolyTuringReduces (standardLeftCut T) T :=
  ⟨1, 1, PNP.ProofSystemsWithAdvice.inBM_OracleP_mono
    (fun n => by simp only [Nat.one_mul, Nat.pow_one]; omega) (leftCut_oracleP_tally T)⟩

/-- **Flagship Theorem 1(d1) (`tally_inP_iff_standardLeftCut_inP`):** for every tally set `T`,
`T ∈ P ↔ standardLeftCut T ∈ P`. -/
theorem tally_inP_iff_standardLeftCut_inP {T : Word → Bool} (hT : IsTally T) :
    InP T ↔ InP (standardLeftCut T) :=
  ⟨fun h => inBM_OracleP_inP_implies_inP h (leftCut_oracleP_tally T),
   fun h => inBM_OracleP_inP_implies_inP h (tally_oracleP_standardLeftCut hT)⟩

private def verifyBitsStep (R : Word → Bool) (checkTrue : Bool) (acc _u : Word) : Word :=
  let idx := fstWord acc
  let remV := fstWord (sndWord acc)
  let remWs := fstWord (sndWord (sndWord acc))
  let ok := (sndWord (sndWord (sndWord acc))).headD false
  if remV.isEmpty then acc
  else
    let b := remV.headD false
    let u := fstWord remWs
    let ok' := ok && (if b == checkTrue then R (pairWord idx u) else true)
    pairWord (true :: idx) (pairWord remV.tail (pairWord (sndWord remWs) [ok']))

private theorem verifyBitsStep_core {R : Word → Bool}
    (hR : CorePolyTimeFn (fun p => [R p])) (checkTrue : Bool) :
    CorePolyTimeFn (fun p =>
      verifyBitsStep R checkTrue (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have hidx := core_fst_of hacc
  have hs1 := core_snd_of hacc
  have hremV := core_fst_of hs1
  have hs2 := core_snd_of hs1
  have hremWs := core_fst_of hs2
  have hok := core_headD_false (core_snd_of hs2)
  have hb := core_headD_false hremV
  have hu := core_fst_of hremWs
  have hRcall : CorePolyTimeFn (fun p => [R (pairWord (fstWord (fstWord (sndWord p)))
      (fstWord (fstWord (sndWord (sndWord (fstWord (sndWord p)))))))]) :=
    core_comp hR (core_pair hidx hu)
  have hcond := core_eq hb (core_const [checkTrue])
  have hchk : CorePolyTimeFn (fun p =>
      [if (fstWord (sndWord (fstWord (sndWord p)))).headD false == checkTrue then
        R (pairWord (fstWord (fstWord (sndWord p)))
          (fstWord (fstWord (sndWord (sndWord (fstWord (sndWord p)))))))
       else true]) :=
    (core_iteBool hcond hRcall (core_const [true])).of_eq fun p => by
      cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> cases checkTrue <;> rfl
  have hok' := core_andBool hok hchk
  exact (core_iteBool (core_isNil_of hremV) hacc
    (core_pair (core_consBit_of hidx true)
      (core_pair (core_tailW_of hremV) (core_pair (core_snd_of hremWs) hok')))).of_eq fun _ => rfl

private theorem repeat_verifyBitsStep_sound (R : Word → Bool) (checkTrue : Bool) (u : Word) :
    ∀ (t : Nat) (k : Nat) (remV remWs : Word) (ok : Bool) (hlen : remV.length = t),
      (sndWord (sndWord (sndWord (Nat.repeat (fun acc => verifyBitsStep R checkTrue acc u) t
        (pairWord (List.replicate k true) (pairWord remV (pairWord remWs [ok]))))))).headD false = true →
        ok = true ∧
        ∀ i (hi : i < t), remV[i]'(hlen ▸ hi) = checkTrue →
          ∃ w_i, R (pairWord (List.replicate (k + i) true) w_i) = true := by
  intro t
  induction t with
  | zero =>
      intro k remV remWs ok _ h
      simp only [Nat.repeat, sndWord_pairWord, List.headD_cons] at h
      exact ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
      intro k remV remWs ok hlen h
      cases remV with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : bs.length = t := by simp at hlen; omega
          have hstep : verifyBitsStep R checkTrue
              (pairWord (List.replicate k true) (pairWord (b :: bs) (pairWord remWs [ok]))) u =
              pairWord (List.replicate (k + 1) true)
                (pairWord bs (pairWord (sndWord remWs)
                  [ok && (if b == checkTrue then R (pairWord (List.replicate k true) (fstWord remWs))
                    else true)])) := by
            simp [verifyBitsStep, List.replicate_succ]
          rw [repeat_succ_inner, hstep] at h
          obtain ⟨hokb, hall⟩ := ih (k + 1) bs (sndWord remWs) _ hlen' h
          simp only [Bool.and_eq_true] at hokb
          refine ⟨hokb.1, fun i hi hbi => ?_⟩
          cases i with
          | zero =>
              have hbeq : (b == checkTrue) = true := beq_iff_eq.mpr hbi
              have hR0 := hokb.2
              simp only [hbeq, ↓reduceIte] at hR0
              exact ⟨fstWord remWs, by simpa using hR0⟩
          | succ j =>
              obtain ⟨wj, hRj⟩ := hall j (by omega) hbi
              exact ⟨wj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRj⟩

private theorem repeat_verifyBitsStep_complete (R : Word → Bool) (checkTrue : Bool) (u : Word) :
    ∀ (k : Nat) (remV : Word) (ws : List Word) (hlen : ws.length = remV.length),
      (∀ i (hi : i < remV.length), remV[i] = checkTrue →
        R (pairWord (List.replicate (k + i) true) (ws[i]'(hlen ▸ hi))) = true) →
      (sndWord (sndWord (sndWord
        (Nat.repeat (fun acc => verifyBitsStep R checkTrue acc u) remV.length
          (pairWord (List.replicate k true)
            (pairWord remV (pairWord (encodeWordList ws) [true]))))))).headD false = true := by
  intro k remV
  induction remV generalizing k with
  | nil =>
      intro ws _ _
      simp [Nat.repeat, sndWord_pairWord]
  | cons b bs ih =>
      intro ws hlen hall
      cases ws with
      | nil => simp at hlen
      | cons w0 ws' =>
          have hlen' : ws'.length = bs.length := by simp at hlen; omega
          have h0 : (if b == checkTrue then R (pairWord (List.replicate k true) w0) else true) = true := by
            by_cases hbc : b = checkTrue
            · have hR0 : R (pairWord (List.replicate k true) w0) = true := by
                simpa using hall 0 (Nat.succ_pos _) hbc
              simp [hbc, hR0]
            · simp [beq_eq_false_iff_ne.mpr hbc]
          have hstep : verifyBitsStep R checkTrue
              (pairWord (List.replicate k true)
                (pairWord (b :: bs) (pairWord (encodeWordList (w0 :: ws')) [true]))) u =
              pairWord (List.replicate (k + 1) true)
                (pairWord bs (pairWord (encodeWordList ws') [true])) := by
            simp only [verifyBitsStep, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
              Bool.true_and, h0, List.replicate_succ]
          rw [List.length_cons, repeat_succ_inner, hstep]
          exact ih (k + 1) ws' hlen' fun i hi hbi => by
            have := hall (i + 1) (Nat.succ_lt_succ hi) hbi
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

private theorem encodeWordList_length_le_uniform (B : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ B) →
      (encodeWordList ws).length ≤ ws.length * (2 * B + 1)
  | [], _ => Nat.zero_le _
  | w :: ws, h => by
      have hw := h w (List.mem_cons_self ..)
      have htl := encodeWordList_length_le_uniform B ws fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [encodeWordList, pairWord_length, List.length_cons]
      have hmul : (ws.length + 1) * (2 * B + 1) = ws.length * (2 * B + 1) + (2 * B + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Flagship Theorem 1(d2) (`leftCut_in_np_of_tally_in_np`):** whenever `T ∈ NP`, its standard
left cut `standardLeftCut T` also belongs to `NP` (verified in clocked `BinaryMachine` `InNP`). -/
theorem leftCut_in_np_of_tally_in_np {T : Word → Bool} (hT : InNP T) :
    InNP (standardLeftCut T) := by
  have hSig : InBM_SigmaP 1 T :=
    (inBM_SigmaP1_iff_inNP T).mpr ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP T).mp hT)
  rcases hSig with ⟨degs, R0, hR0_P, hR0_spec⟩
  let d := degs 0
  -- Incorporate the witness length bound `|u| ≤ (|x| + 2)^d` into `R` so `R (pairWord x u) = true`
  -- immediately implies `T x = true` with zero side-condition on `u.length`!
  let R : Word → Bool := fun p =>
    decide ((sndWord p).length ≤ ((fstWord p).length + 2) ^ d) && R0 p
  have hR_core : CorePolyTimeFn (fun p => [R p]) := by
    have hlen : CorePolyTimeFn (fun p => [decide ((sndWord p).length ≤ ((fstWord p).length + 2) ^ d)]) :=
      (core_lenLe core_snd
        (PNP.OgiwaraWatanabePeqNPTheorem.core_unaryPowNat d
          (core_consBit_of (core_consBit_of (core_toUnary core_fst) true) true))).of_eq fun p => by
        simp [PNP.OgiwaraWatanabePeqNPTheorem.unaryPowNat,
          PNP.OgiwaraWatanabePeqNPTheorem.unaryWord, Nat.add_assoc]
    exact core_andBool hlen ((inBM_P_iff_corePolyTimeFn_singleton R0).mp hR0_P)
  have hR_sound : ∀ x u : Word, R (pairWord x u) = true → T x = true := fun x u h => by
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (hR0_spec x).mpr ⟨u, h.1, h.2⟩
  have hR_comp : ∀ x : Word, T x = true → ∃ u : Word, u.length ≤ (x.length + 2) ^ d ∧ R (pairWord x u) = true := by
    intro x hTx
    obtain ⟨u, hu, hRu⟩ := (hR0_spec x).mp hTx
    have hRu' : R0 (pairWord x u) = true := hRu
    exact ⟨u, hu, by simp [R, d, hu, hRu']⟩
  let runVer : Word → Word := fun pkt =>
    let w := fstWord pkt
    let z := sndWord pkt
    Nat.repeat (fun acc => verifyBitsStep R true acc pkt) w.length
      (pairWord [] (pairWord (fstWord z) (pairWord (sndWord z) [true])))
  have hrunVer : CorePolyTimeFn runVer :=
    core_loopN_bounded core_fst
      (core_pair (core_const []) (core_pair (core_fst_of core_snd)
        (core_pair (core_snd_of core_snd) (core_const [true]))))
      (verifyBitsStep_core hR_core true)
      (fun pkt acc => ∃ idx remV remWs ok,
        acc = pairWord idx (pairWord remV (pairWord remWs [ok])) ∧
        idx.length + remV.length ≤ (fstWord (sndWord pkt)).length ∧
        remWs.length ≤ (sndWord (sndWord pkt)).length)
      10 1
      (fun pkt => ⟨[], fstWord (sndWord pkt), sndWord (sndWord pkt), true, rfl, by simp, Nat.le_refl _⟩)
      (fun pkt acc ⟨idx, remV, remWs, ok, hacc_eq, h1, h2⟩ => by
        subst hacc_eq
        have hlen1 : (fstWord (sndWord pkt)).length ≤ pkt.length :=
          Nat.le_trans (fstWord_length_le _) (sndWord_length_le pkt)
        have hlen2 : (sndWord (sndWord pkt)).length ≤ pkt.length :=
          Nat.le_trans (sndWord_length_le _) (sndWord_length_le pkt)
        refine ⟨by
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]
          omega, ?_⟩
        cases remV with
        | nil => exact ⟨idx, [], remWs, ok, by simp [verifyBitsStep], h1, h2⟩
        | cons b bs =>
            refine ⟨true :: idx, bs, sndWord remWs,
              ok && (if b == true then R (pairWord idx (fstWord remWs)) else true),
              by simp only [verifyBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons], ?_,
              Nat.le_trans (sndWord_length_le remWs) h2⟩
            simp only [List.length_cons] at h1 ⊢
            omega)
  let V : Word → Bool := fun pkt =>
    let w := fstWord pkt
    let v := fstWord (sndWord pkt)
    decide (v.length = w.length) && lexLe w v &&
      (sndWord (sndWord (sndWord (runVer pkt)))).headD false
  have hV_P : SecondOrderBoundedArith.InBM_P V :=
    (inBM_P_iff_corePolyTimeFn_singleton V).mpr
      (core_andBool (core_andBool (core_lenEq (core_fst_of core_snd) core_fst)
        (core_lexLe core_fst (core_fst_of core_snd)))
        (core_headD_false (core_snd_of (core_snd_of (core_snd_of hrunVer)))))
  have hSigOut : InBM_SigmaP 1 (standardLeftCut T) := by
    refine ⟨fun _ => d + 4, V, hV_P, fun w => ?_⟩
    let α : Nat → Bool := fun i => T (List.replicate i true)
    constructor
    · intro hLC
      have hlex : lexLe w (prefixOf α w.length) = true := by
        simpa [standardLeftCut, α, leftCut_eq_lexLe_prefix] using hLC
      have hex_each : ∀ i : Nat,
          ∃ u : Word, u.length ≤ (w.length + 2) ^ d ∧
            (i < w.length → α i = true → R (pairWord (List.replicate i true) u) = true) := by
        intro i
        by_cases hi : i < w.length
        · by_cases hαi : α i = true
          · obtain ⟨u, hulen, hRu⟩ := hR_comp (List.replicate i true) hαi
            simp only [List.length_replicate] at hulen
            exact ⟨u, Nat.le_trans hulen (Nat.pow_le_pow_left (by omega) d), fun _ _ => hRu⟩
          · exact ⟨[], Nat.zero_le _, fun _ h => absurd h hαi⟩
        · exact ⟨[], Nat.zero_le _, fun hlt _ => absurd hlt hi⟩
      let v := prefixOf α w.length
      let ws : List Word := (List.range w.length).map fun i => Classical.choose (hex_each i)
      let z := pairWord v (encodeWordList ws)
      have hws_len : ws.length = v.length := by simp [ws, v]
      have hws_bd : ∀ u ∈ ws, u.length ≤ (w.length + 2) ^ d := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
        exact (Classical.choose_spec (hex_each i)).1
      have hz_len : z.length ≤ (w.length + 2) ^ (d + 4) := by
        have he := encodeWordList_length_le_uniform ((w.length + 2) ^ d) ws hws_bd
        rw [hws_len] at he
        simp only [v, prefixOf_length] at he
        have h1 : 1 ≤ (w.length + 2) ^ d := Nat.pow_pos (by omega)
        have hm : 2 ≤ w.length + 2 := by omega
        have hpow : (w.length + 2) ^ (d + 4) = (w.length + 2) ^ d * (w.length + 2) ^ 4 := by
          rw [Nat.pow_add]
        have hquad : (w.length + 2) ^ 4 =
            (w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2) := by ring
        have hlin : 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1) ≤
            (w.length + 2) ^ d * ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) := by
          have hb : w.length * (2 * (w.length + 2) ^ d) ≤
              2 * (w.length + 2) * (w.length + 2) ^ d := by
            have : w.length * 2 ≤ 2 * (w.length + 2) := by omega
            calc w.length * (2 * (w.length + 2) ^ d) = (w.length * 2) * (w.length + 2) ^ d := by ring
              _ ≤ (2 * (w.length + 2)) * (w.length + 2) ^ d := Nat.mul_le_mul_right _ this
          have hc : (3 * (w.length + 2)) * 1 ≤ (3 * (w.length + 2)) * (w.length + 2) ^ d :=
            Nat.mul_le_mul_left _ h1
          have hd : 5 * (w.length + 2) ≤
              (w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2) := by
            have h2 : 4 ≤ (w.length + 2) * (w.length + 2) := Nat.mul_le_mul hm hm
            have h3 : 8 ≤ (w.length + 2) * (w.length + 2) * (w.length + 2) := Nat.mul_le_mul h2 hm
            have h4 : 5 * (w.length + 2) ≤ 8 * (w.length + 2) := by omega
            have h5 : 8 * (w.length + 2) ≤
                ((w.length + 2) * (w.length + 2) * (w.length + 2)) * (w.length + 2) :=
              Nat.mul_le_mul_right (w.length + 2) h3
            omega
          have hsum : 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1) ≤
              (5 * (w.length + 2)) * (w.length + 2) ^ d := by
            have hmul : w.length * (2 * (w.length + 2) ^ d + 1) =
                w.length * (2 * (w.length + 2) ^ d) + w.length := by ring
            have h5 : 5 * (w.length + 2) * (w.length + 2) ^ d =
                2 * (w.length + 2) * (w.length + 2) ^ d + 3 * (w.length + 2) * (w.length + 2) ^ d := by
              ring
            omega
          calc 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1)
              ≤ (5 * (w.length + 2)) * (w.length + 2) ^ d := hsum
            _ ≤ ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) *
                  (w.length + 2) ^ d := Nat.mul_le_mul_right _ hd
            _ = (w.length + 2) ^ d *
                  ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) := by ring
        have hz_eq : z.length = 2 * w.length + (encodeWordList ws).length + 1 := by
          simp [z, pairWord_length, v]
        rw [hpow, hquad]
        omega
      refine ⟨z, hz_len, ?_⟩
      change V (pairWord w z) = true
      have hcomp := repeat_verifyBitsStep_complete R true (pairWord w z) 0 v ws hws_len
        fun i hi hvi => by
          have hiw : i < w.length := by simpa [v] using hi
          have hαi : α i = true := by simpa [v, prefixOf, hiw] using hvi
          have hget : ws[i]'(by omega) = Classical.choose (hex_each i) := by simp [ws, hiw]
          rw [Nat.zero_add, hget]
          exact (Classical.choose_spec (hex_each i)).2 hiw hαi
      simp only [V, runVer, z, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨prefixOf_length α w.length, hlex⟩, by simpa [v] using hcomp⟩
    · rintro ⟨z, _, hVz⟩
      change V (pairWord w z) = true at hVz
      simp only [V, runVer, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hVz
      rcases hVz with ⟨⟨hvlen, hlex⟩, hrun_ok⟩
      have hsnd := repeat_verifyBitsStep_sound R true (pairWord w z) w.length 0
        (fstWord z) (sndWord z) true hvlen hrun_ok
      have hvp : lexLe (fstWord z) (prefixOf α w.length) = true := by
        refine lexLe_of_bitwise_le (hvlen.trans (prefixOf_length α w.length).symm) fun i hi hvi => ?_
        obtain ⟨wi, hRi⟩ := hsnd.2 i (by omega) hvi
        rw [Nat.zero_add] at hRi
        have hTi : α i = true := hR_sound (List.replicate i true) wi hRi
        simpa [prefixOf, show i < w.length by omega] using hTi
      rw [standardLeftCut, leftCut_eq_lexLe_prefix]
      exact lexLe_trans hlex hvp
  exact (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mpr
    ((inBM_SigmaP1_iff_inNP _).mp hSigOut)

/-- **Complement `NP` Closure of `standardLeftCut`:** whenever `fun x => !T x` lies in `NP`,
`fun w => !standardLeftCut T w` also lies in `NP`. Thus `T ∈ NP ∩ coNP → L(T) ∈ NP ∩ coNP`. -/
theorem compl_leftCut_in_np_of_tally_in_conp {T : Word → Bool}
    (hT : InNP (fun x => !T x)) :
    InNP (fun w => !standardLeftCut T w) := by
  have hSig : InBM_SigmaP 1 (fun x => !T x) :=
    (inBM_SigmaP1_iff_inNP _).mpr ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mp hT)
  rcases hSig with ⟨degs, R0, hR0_P, hR0_spec⟩
  let d := degs 0
  let R : Word → Bool := fun p =>
    decide ((sndWord p).length ≤ ((fstWord p).length + 2) ^ d) && R0 p
  have hR_core : CorePolyTimeFn (fun p => [R p]) := by
    have hlen : CorePolyTimeFn (fun p => [decide ((sndWord p).length ≤ ((fstWord p).length + 2) ^ d)]) :=
      (core_lenLe core_snd
        (PNP.OgiwaraWatanabePeqNPTheorem.core_unaryPowNat d
          (core_consBit_of (core_consBit_of (core_toUnary core_fst) true) true))).of_eq fun p => by
        simp [PNP.OgiwaraWatanabePeqNPTheorem.unaryPowNat,
          PNP.OgiwaraWatanabePeqNPTheorem.unaryWord, Nat.add_assoc]
    exact core_andBool hlen ((inBM_P_iff_corePolyTimeFn_singleton R0).mp hR0_P)
  have hR_sound : ∀ x u : Word, R (pairWord x u) = true → T x = false := fun x u h => by
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h
    have hnot : (!T x) = true := (hR0_spec x).mpr ⟨u, h.1, h.2⟩
    cases hTx : T x <;> simp_all
  have hR_comp : ∀ x : Word, T x = false →
      ∃ u : Word, u.length ≤ (x.length + 2) ^ d ∧ R (pairWord x u) = true := by
    intro x hTx
    obtain ⟨u, hu, hRu⟩ := (hR0_spec x).mp (by simp [hTx])
    have hRu' : R0 (pairWord x u) = true := hRu
    exact ⟨u, hu, by simp [R, d, hu, hRu']⟩
  let runVer : Word → Word := fun pkt =>
    let w := fstWord pkt
    let z := sndWord pkt
    Nat.repeat (fun acc => verifyBitsStep R false acc pkt) w.length
      (pairWord [] (pairWord (fstWord z) (pairWord (sndWord z) [true])))
  have hrunVer : CorePolyTimeFn runVer :=
    core_loopN_bounded core_fst
      (core_pair (core_const []) (core_pair (core_fst_of core_snd)
        (core_pair (core_snd_of core_snd) (core_const [true]))))
      (verifyBitsStep_core hR_core false)
      (fun pkt acc => ∃ idx remV remWs ok,
        acc = pairWord idx (pairWord remV (pairWord remWs [ok])) ∧
        idx.length + remV.length ≤ (fstWord (sndWord pkt)).length ∧
        remWs.length ≤ (sndWord (sndWord pkt)).length)
      10 1
      (fun pkt => ⟨[], fstWord (sndWord pkt), sndWord (sndWord pkt), true, rfl, by simp, Nat.le_refl _⟩)
      (fun pkt acc ⟨idx, remV, remWs, ok, hacc_eq, h1, h2⟩ => by
        subst hacc_eq
        have hlen1 : (fstWord (sndWord pkt)).length ≤ pkt.length :=
          Nat.le_trans (fstWord_length_le _) (sndWord_length_le pkt)
        have hlen2 : (sndWord (sndWord pkt)).length ≤ pkt.length :=
          Nat.le_trans (sndWord_length_le _) (sndWord_length_le pkt)
        refine ⟨by
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]
          omega, ?_⟩
        cases remV with
        | nil => exact ⟨idx, [], remWs, ok, by simp [verifyBitsStep], h1, h2⟩
        | cons b bs =>
            refine ⟨true :: idx, bs, sndWord remWs,
              ok && (if b == false then R (pairWord idx (fstWord remWs)) else true),
              by simp only [verifyBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons], ?_,
              Nat.le_trans (sndWord_length_le remWs) h2⟩
            simp only [List.length_cons] at h1 ⊢
            omega)
  let V : Word → Bool := fun pkt =>
    let w := fstWord pkt
    let v := fstWord (sndWord pkt)
    decide (v.length = w.length) && !(lexLe w v) &&
      (sndWord (sndWord (sndWord (runVer pkt)))).headD false
  have hV_P : SecondOrderBoundedArith.InBM_P V :=
    (inBM_P_iff_corePolyTimeFn_singleton V).mpr
      (core_andBool (core_andBool (core_lenEq (core_fst_of core_snd) core_fst)
        (core_notBool (core_lexLe core_fst (core_fst_of core_snd))))
        (core_headD_false (core_snd_of (core_snd_of (core_snd_of hrunVer)))))
  have hSigOut : InBM_SigmaP 1 (fun w => !standardLeftCut T w) := by
    refine ⟨fun _ => d + 4, V, hV_P, fun w => ?_⟩
    let α : Nat → Bool := fun i => T (List.replicate i true)
    constructor
    · intro hLC
      have hlex : lexLe w (prefixOf α w.length) = false := by
        have hf : standardLeftCut T w = false := by
          cases h1 : standardLeftCut T w <;> simp_all
        simpa [standardLeftCut, α, leftCut_eq_lexLe_prefix] using hf
      have hex_each : ∀ i : Nat,
          ∃ u : Word, u.length ≤ (w.length + 2) ^ d ∧
            (i < w.length → α i = false → R (pairWord (List.replicate i true) u) = true) := by
        intro i
        by_cases hi : i < w.length
        · by_cases hαi : α i = false
          · obtain ⟨u, hulen, hRu⟩ := hR_comp (List.replicate i true) hαi
            simp only [List.length_replicate] at hulen
            exact ⟨u, Nat.le_trans hulen (Nat.pow_le_pow_left (by omega) d), fun _ _ => hRu⟩
          · exact ⟨[], Nat.zero_le _, fun _ h => absurd h hαi⟩
        · exact ⟨[], Nat.zero_le _, fun hlt _ => absurd hlt hi⟩
      let v := prefixOf α w.length
      let ws : List Word := (List.range w.length).map fun i => Classical.choose (hex_each i)
      let z := pairWord v (encodeWordList ws)
      have hws_len : ws.length = v.length := by simp [ws, v]
      have hws_bd : ∀ u ∈ ws, u.length ≤ (w.length + 2) ^ d := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
        exact (Classical.choose_spec (hex_each i)).1
      have hz_len : z.length ≤ (w.length + 2) ^ (d + 4) := by
        have he := encodeWordList_length_le_uniform ((w.length + 2) ^ d) ws hws_bd
        rw [hws_len] at he
        simp only [v, prefixOf_length] at he
        have h1 : 1 ≤ (w.length + 2) ^ d := Nat.pow_pos (by omega)
        have hm : 2 ≤ w.length + 2 := by omega
        have hpow : (w.length + 2) ^ (d + 4) = (w.length + 2) ^ d * (w.length + 2) ^ 4 := by
          rw [Nat.pow_add]
        have hquad : (w.length + 2) ^ 4 =
            (w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2) := by ring
        have hlin : 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1) ≤
            (w.length + 2) ^ d * ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) := by
          have hb : w.length * (2 * (w.length + 2) ^ d) ≤
              2 * (w.length + 2) * (w.length + 2) ^ d := by
            have : w.length * 2 ≤ 2 * (w.length + 2) := by omega
            calc w.length * (2 * (w.length + 2) ^ d) = (w.length * 2) * (w.length + 2) ^ d := by ring
              _ ≤ (2 * (w.length + 2)) * (w.length + 2) ^ d := Nat.mul_le_mul_right _ this
          have hc : (3 * (w.length + 2)) * 1 ≤ (3 * (w.length + 2)) * (w.length + 2) ^ d :=
            Nat.mul_le_mul_left _ h1
          have hd : 5 * (w.length + 2) ≤
              (w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2) := by
            have h2 : 4 ≤ (w.length + 2) * (w.length + 2) := Nat.mul_le_mul hm hm
            have h3 : 8 ≤ (w.length + 2) * (w.length + 2) * (w.length + 2) := Nat.mul_le_mul h2 hm
            have h4 : 5 * (w.length + 2) ≤ 8 * (w.length + 2) := by omega
            have h5 : 8 * (w.length + 2) ≤
                ((w.length + 2) * (w.length + 2) * (w.length + 2)) * (w.length + 2) :=
              Nat.mul_le_mul_right (w.length + 2) h3
            omega
          have hsum : 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1) ≤
              (5 * (w.length + 2)) * (w.length + 2) ^ d := by
            have hmul : w.length * (2 * (w.length + 2) ^ d + 1) =
                w.length * (2 * (w.length + 2) ^ d) + w.length := by ring
            have h5 : 5 * (w.length + 2) * (w.length + 2) ^ d =
                2 * (w.length + 2) * (w.length + 2) ^ d + 3 * (w.length + 2) * (w.length + 2) ^ d := by
              ring
            omega
          calc 2 * w.length + 1 + w.length * (2 * (w.length + 2) ^ d + 1)
              ≤ (5 * (w.length + 2)) * (w.length + 2) ^ d := hsum
            _ ≤ ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) *
                  (w.length + 2) ^ d := Nat.mul_le_mul_right _ hd
            _ = (w.length + 2) ^ d *
                  ((w.length + 2) * (w.length + 2) * (w.length + 2) * (w.length + 2)) := by ring
        have hz_eq : z.length = 2 * w.length + (encodeWordList ws).length + 1 := by
          simp [z, pairWord_length, v]
        rw [hpow, hquad]
        omega
      refine ⟨z, hz_len, ?_⟩
      change V (pairWord w z) = true
      have hcomp := repeat_verifyBitsStep_complete R false (pairWord w z) 0 v ws hws_len
        fun i hi hvi => by
          have hiw : i < w.length := by simpa [v] using hi
          have hαi : α i = false := by simpa [v, prefixOf, hiw] using hvi
          have hget : ws[i]'(by omega) = Classical.choose (hex_each i) := by simp [ws, hiw]
          rw [Nat.zero_add, hget]
          exact (Classical.choose_spec (hex_each i)).2 hiw hαi
      simp only [V, runVer, z, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨prefixOf_length α w.length, by simp [v, hlex]⟩, by simpa [v] using hcomp⟩
    · rintro ⟨z, _, hVz⟩
      change V (pairWord w z) = true at hVz
      simp only [V, runVer, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true'] at hVz
      rcases hVz with ⟨⟨hvlen, hlex⟩, hrun_ok⟩
      have hsnd := repeat_verifyBitsStep_sound R false (pairWord w z) w.length 0
        (fstWord z) (sndWord z) true hvlen hrun_ok
      have hpv : lexLe (prefixOf α w.length) (fstWord z) = true := by
        refine lexLe_of_bitwise_le ((prefixOf_length α w.length).trans hvlen.symm) fun i hi hpi => ?_
        have hiw : i < w.length := by simpa using hi
        have hαi : α i = true := by simpa [prefixOf, hiw] using hpi
        have hifz : i < (fstWord z).length := by omega
        let fz : Word := fstWord z
        have hifz' : i < fz.length := hifz
        by_cases hvi : fz[i]'hifz' = true
        · exact hvi
        · have hvif : fz[i]'hifz' = false := Bool.eq_false_iff.mpr hvi
          obtain ⟨wi, hRi⟩ := hsnd.2 i hiw hvif
          rw [Nat.zero_add] at hRi
          have hf : α i = false := hR_sound (List.replicate i true) wi hRi
          rw [hαi] at hf; cases hf
      dsimp only
      rw [standardLeftCut, leftCut_eq_lexLe_prefix]
      cases hwp : lexLe w (prefixOf α w.length) with
      | false => rfl
      | true =>
          have hbad := lexLe_trans hwp hpv
          rw [hlex] at hbad; cases hbad
  exact (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mpr
    ((inBM_SigmaP1_iff_inNP _).mp hSigOut)

/-! ## Section 2: Ko–Selman `P-Sel ⊆ P/poly` Advice and Pure-Circuit Theorems -/

/-- Specialize a gate of an `(2 * n + a.length + 1)`-input circuit to `pairWord x a` by
hardcoding the `unary n` prefix and trailing advice `a` as `.verum`/`.falsum` constants. -/
def specializePairGate (n : Nat) (a : Word) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input j =>
      if j < n + 1 then
        if (SATCertificate.unary n).getD j false then .verum else .falsum
      else if j < 2 * n + 1 then
        .input (j - (n + 1))
      else
        if a.getD (j - (2 * n + 1)) false then .verum else .falsum
  | g => g

/-- Specialize a circuit `C` on `pairWord x a` to an `n`-input circuit on `x`. -/
def specializePairCircuit (n : Nat) (a : Word) (C : OracleCircuit.Circuit) :
    OracleCircuit.Circuit :=
  ⟨n, C.gates.map (specializePairGate n a), C.output⟩

private theorem specializePairGate_encode_len_le (n : Nat) (a : Word) (g : OracleCircuit.Gate) :
    (OracleCircuit.encodeGate (specializePairGate n a g)).length ≤
      (OracleCircuit.encodeGate g).length := by
  cases g with
  | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _
  | input j =>
      dsimp only [specializePairGate]
      split_ifs <;>
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length] <;>
        omega

private theorem specializePairCircuit_encode_len_le (n : Nat) (a : Word)
    (C : OracleCircuit.Circuit) (hvc : C.varCount = 2 * n + a.length + 1) :
    (OracleCircuit.encode (specializePairCircuit n a C)).length ≤
      (OracleCircuit.encode C).length := by
  have hgs : (OracleCircuit.encodeGates (C.gates.map (specializePairGate n a))).length ≤
      (OracleCircuit.encodeGates C.gates).length := by
    induction C.gates with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add (specializePairGate_encode_len_le n a g) ih
  simp only [OracleCircuit.encode, specializePairCircuit, List.length_append,
    OracleCircuit.unary_length, List.length_map, hvc]
  omega

private theorem specializePairGate_valid (n : Nat) (a : Word) (g : OracleCircuit.Gate)
    (m k : Nat) (hg : g.valid m k = true) :
    (specializePairGate n a g).valid n k = true := by
  cases g with
  | falsum | verum | neg _ | conj _ _ | oracle _ => exact hg
  | input j =>
      dsimp only [specializePairGate]
      split_ifs with h1 _ h2 _
      · rfl
      · rfl
      · simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
      · rfl
      · rfl

private theorem lookup_pairWord_spec (n : Nat) (x a : Word) (hx : x.length = n) (j : Nat) :
    OracleCircuit.lookup (pairWord x a) j =
      if j < n + 1 then (SATCertificate.unary n).getD j false
      else if j < 2 * n + 1 then OracleCircuit.lookup x (j - (n + 1))
      else a.getD (j - (2 * n + 1)) false := by
  have hp : pairWord x a = (SATCertificate.unary n ++ x) ++ a := by
    simp [pairWord, hx]
  have hlen1 : (SATCertificate.unary n).length = n + 1 := SATCertificate.unary_length n
  have hlen12 : (SATCertificate.unary n ++ x).length = 2 * n + 1 := by
    simp [hlen1, hx]; omega
  rw [hp]
  simp only [OracleCircuit.lookup, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · have hlt12 : j < (SATCertificate.unary n ++ x).length := by omega
    rw [List.getElem?_append_left hlt12, List.getElem?_append_left (by omega)]
  · have hlt12 : j < (SATCertificate.unary n ++ x).length := by omega
    rw [List.getElem?_append_left hlt12, List.getElem?_append_right (by omega), hlen1]
  · rw [List.getElem?_append_right (by omega), hlen12]

private theorem specializePairGate_eval (n : Nat) (x a : Word) (hx : x.length = n)
    (g : OracleCircuit.Gate) (vs : Word) :
    (specializePairGate n a g).eval emptyOracle x vs =
      g.eval emptyOracle (pairWord x a) vs := by
  cases g with
  | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  | input j =>
      dsimp only [specializePairGate]
      rw [OracleCircuit.Gate.eval, lookup_pairWord_spec n x a hx j]
      by_cases h1 : j < n + 1
      · simp only [h1, ↓reduceIte]
        cases (SATCertificate.unary n).getD j false <;> rfl
      · by_cases h2 : j < 2 * n + 1
        · simp [h1, h2, OracleCircuit.Gate.eval]
        · simp only [h1, h2, ↓reduceIte]
          cases a.getD (j - (2 * n + 1)) false <;> rfl

private theorem evalGates_specializePair (n : Nat) (x a : Word) (hx : x.length = n) :
    ∀ (gs : List OracleCircuit.Gate) (vs : Word),
      OracleCircuit.evalGates emptyOracle x (gs.map (specializePairGate n a)) vs =
        OracleCircuit.evalGates emptyOracle (pairWord x a) gs vs
  | [], _ => rfl
  | g :: gs, vs => by
      simp only [List.map_cons, OracleCircuit.evalGates, specializePairGate_eval n x a hx g vs]
      exact evalGates_specializePair n x a hx gs _

/-- **Polynomial-Advice to Pure-Circuit Compiler (`inPWithAdvice_poly_implies_inPPoly`):**
any language in `InPWithAdvice a` with polynomially bounded advice length `a n ≤ ca * (n + 1)^ka`
admits pure `OracleCircuit.Circuit` families (`ConstructiveKarpLipton.InPPoly`). -/
theorem inPWithAdvice_poly_implies_inPPoly {a : Nat → Nat} {L : Word → Bool}
    {ca ka : Nat} (ha : ∀ n, a n ≤ ca * (n + 1) ^ ka) (h : InPWithAdvice a L) :
    InPPoly L := by
  rcases h with ⟨V, adv, hV, hadv, hspec⟩
  have hVP : InPPoly V := inP_implies_inPPoly ((inBM_P_iff_satInP V).mp hV)
  rcases hVP with ⟨cV, kV, hCirc⟩
  let Ctot := cV * (ca + 4) ^ kV
  let Ktot := ka * kV + kV
  refine ⟨Ctot, Ktot, fun n => ?_⟩
  let m := 2 * n + (adv n).length + 1
  obtain ⟨C, hC_len, hC_wf, hC_vc, hC_eval⟩ := hCirc m
  let C' := specializePairCircuit n (adv n) C
  refine ⟨C', ?_, ?_, rfl, ?_⟩
  · have hle1 := specializePairCircuit_encode_len_le n (adv n) C hC_vc
    have hm_le : m + 1 ≤ (ca + 4) * (n + 1) ^ (ka + 1) := by
      have hadv_n : (adv n).length ≤ ca * (n + 1) ^ ka := Nat.le_trans (hadv n) (ha n)
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hpow_ka : (n + 1) ^ ka ≤ (n + 1) ^ (ka + 1) := Nat.pow_le_pow_right h1 (Nat.le_succ ka)
      have hpow_1 : n + 1 ≤ (n + 1) ^ (ka + 1) := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.succ_le_succ (Nat.zero_le ka))
      have h1_pow : 1 ≤ (n + 1) ^ (ka + 1) := Nat.pow_pos h1
      have hca : ca * (n + 1) ^ ka ≤ ca * (n + 1) ^ (ka + 1) := Nat.mul_le_mul_left ca hpow_ka
      have h2n : 2 * n + 2 ≤ 4 * (n + 1) ^ (ka + 1) := by omega
      have hsum : (ca + 4) * (n + 1) ^ (ka + 1) =
          ca * (n + 1) ^ (ka + 1) + 4 * (n + 1) ^ (ka + 1) := by rw [Nat.add_mul]
      dsimp only [m]
      omega
    have hpow_m : (m + 1) ^ kV ≤ (ca + 4) ^ kV * (n + 1) ^ Ktot := by
      calc (m + 1) ^ kV
          ≤ ((ca + 4) * (n + 1) ^ (ka + 1)) ^ kV := Nat.pow_le_pow_left hm_le kV
        _ = (ca + 4) ^ kV * ((n + 1) ^ (ka + 1)) ^ kV := Nat.mul_pow _ _ kV
        _ = (ca + 4) ^ kV * (n + 1) ^ ((ka + 1) * kV) := by rw [← Nat.pow_mul]
        _ = (ca + 4) ^ kV * (n + 1) ^ Ktot := by
            congr 2; dsimp only [Ktot]; ring
    calc (OracleCircuit.encode C').length
        ≤ (OracleCircuit.encode C).length := hle1
      _ ≤ cV * (m + 1) ^ kV := hC_len
      _ ≤ cV * ((ca + 4) ^ kV * (n + 1) ^ Ktot) := Nat.mul_le_mul_left cV hpow_m
      _ = Ctot * (n + 1) ^ Ktot := by dsimp only [Ctot]; ring
  · refine ⟨by simp [C', specializePairCircuit, hC_wf.1], fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < C.gates.length := by simpa [C', specializePairCircuit] using hi
    simpa [C', specializePairCircuit] using
      specializePairGate_valid n (adv n) C.gates[i] C.varCount i (hC_wf.2 ⟨i, hi'⟩)
  · intro z hz
    have hplen : (pairWord z (adv n)).length = m := by simp [pairWord_length, hz, m]
    have hev : evalPure C' z = evalPure C (pairWord z (adv n)) := by
      simp only [evalPure, OracleCircuit.evaluate, C', specializePairCircuit,
        evalGates_specializePair n z (adv n) hz]
    rw [hev, hC_eval (pairWord z (adv n)) hplen, ← hz, hspec z]

/-- **Flagship Theorem 2(a) — Ko (1983) Quadratic-Advice Inclusion (`P-Sel ⊆ P / O(n^2)`):**
every P-selective language `A` belongs to `InPWithAdvice (fun n => (n + 1) * (2 * n + 1)) A`,
using the tournament dominating set `D ⊆ A ∩ {0,1}^n` of cardinality `≤ n + 1`. -/
theorem pSelective_inPWithAdvice_quad {A : Word → Bool} (hA : IsPSelective A) :
    InPWithAdvice (fun n => (n + 1) * (2 * n + 1)) A := by
  rcases hA with ⟨W⟩
  let adv : Nat → Word := fun n =>
    encodeWordList (Classical.choose (pselective_dominating_set_slice W.is_selector n))
  let V : Word → Bool := fun p => anyWordListW (fun v x => selBeats W.sel x v) (sndWord p) (fstWord p)
  have hbeats_core : CorePolyTimeFn (fun q => [selBeats W.sel (sndWord q) (fstWord q)]) := by
    have h1 := core_eq (core_comp W.sel_poly (core_pair core_snd core_fst)) core_snd
    have h2 := core_eq (core_comp W.sel_poly (core_pair core_fst core_snd)) core_snd
    exact (core_orBool h1 h2).of_eq fun q => by
      simp [selBeats, fstWord_pairWord, sndWord_pairWord]
  have hV_P : SecondOrderBoundedArith.InBM_P V :=
    (inBM_P_iff_corePolyTimeFn_singleton V).mpr (core_anyWordListW core_snd core_fst hbeats_core)
  refine ⟨V, adv, hV_P, fun n => ?_, fun x => ?_⟩
  · have hspec := Classical.choose_spec (pselective_dominating_set_slice W.is_selector n)
    have hbd := encodeWordList_length_le_uniform n _ (fun v hv => Nat.le_of_eq (hspec.2.1 v hv).1)
    exact Nat.le_trans hbd (Nat.mul_le_mul_right _ hspec.1)
  · have hspec := Classical.choose_spec (pselective_dominating_set_slice W.is_selector x.length)
    simp only [V, adv, fstWord_pairWord, sndWord_pairWord, anyWordListW_encodeWordList]
    exact hspec.2.2 x rfl

/-- **Flagship Theorem 2(b) — Ko–Selman Pure-Circuit Inclusion (`P-Sel ⊆ P/poly`):**
every P-selective language belongs to `ConstructiveKarpLipton.InPPoly`. -/
theorem pSelective_inPPoly {A : Word → Bool} (hA : IsPSelective A) : InPPoly A :=
  inPWithAdvice_poly_implies_inPPoly (ca := 2) (ka := 2)
    (fun n => by
      have : 2 * (n + 1) ^ 2 = 2 * (n + 1) * (n + 1) := by ring
      nlinarith)
    (pSelective_inPWithAdvice_quad hA)

/-- **Flagship Theorem 2(c) — Linear `O(n)` Single-Boundary Advice for Symmetric Transitive
P-Selectors:** if `W` is a symmetric transitive P-selector for `A`, then `n + 1` bits of advice
(a single `n`-bit boundary word plus emptiness flag) suffice to decide `A`. -/
theorem transitivePSelective_inPWithAdvice_linear {A : Word → Bool}
    (W : PSelectorWitness A) (htr : IsTransitiveSelector W.sel A)
    (hsym : ∀ x y, W.sel x y = W.sel y x) :
    InPWithAdvice (fun n => n + 1) A := by
  classical
  let adv : Nat → Word := fun n =>
    if h : ∃ w : Word, w.length = n ∧ A w = true ∧
        ∀ x : Word, x.length = n → A x = (W.sel x w == x) then
      true :: Classical.choose h
    else []
  let V : Word → Bool := fun p =>
    !(sndWord p).isEmpty && (W.sel (fstWord p) (sndWord p).tail == fstWord p)
  have hV_P : SecondOrderBoundedArith.InBM_P V :=
    (inBM_P_iff_corePolyTimeFn_singleton V).mpr
      ((core_andBool (core_notBool (core_isNil_of core_snd))
        (core_eq (core_comp W.sel_poly (core_pair core_fst (core_tailW_of core_snd)))
          core_fst)).of_eq fun p => by
        simp [V, fstWord_pairWord, sndWord_pairWord])
  refine ⟨V, adv, hV_P, fun n => ?_, fun x => ?_⟩
  · dsimp only [adv]
    split_ifs with h
    · simp [(Classical.choose_spec h).1]
    · simp
  · simp only [V, fstWord_pairWord, sndWord_pairWord]
    dsimp only [adv]
    split_ifs with h
    · simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.tail_cons]
      exact (Classical.choose_spec h).2.2 x rfl
    · simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and]
      rcases transitive_pselective_single_boundary htr hsym x.length with hempty | hex
      · exact hempty x rfl
      · exact absurd hex h

/-- **Exact `n`-Bit Single-Boundary Advice for Every Left Cut (`leftCut_inPWithAdvice_linear`):**
every `leftCut α` belongs to `InPWithAdvice (fun n => n) (leftCut α)` via the single boundary word
`adv n := prefixOf α n` with `leftCut α x = (minLex x (adv |x|) == x)`. -/
theorem leftCut_inPWithAdvice_linear (α : Nat → Bool) :
    InPWithAdvice (fun n => n) (leftCut α) := by
  let V : Word → Bool := fun p => minLex (fstWord p) (sndWord p) == fstWord p
  have hV_P : SecondOrderBoundedArith.InBM_P V :=
    (inBM_P_iff_corePolyTimeFn_singleton V).mpr (core_eq core_minLex core_fst)
  refine ⟨V, prefixOf α, hV_P, fun n => Nat.le_of_eq (prefixOf_length α n), fun x => ?_⟩
  simp only [V, fstWord_pairWord, sndWord_pairWord]
  exact leftCut_single_boundary α x.length x rfl

/-! ## Section 3: Disjunctive Self-Reducibility & P-Selective Collapse to `P` -/

/-- Concrete `CorePolyTimeFn` disjunctive self-reducibility witness for a language `L`:
provides polynomial-time validity, unary depth bound, base evaluator, and two non-expanding
self-reduction branches `branch0`, `branch1` satisfying `L x = (L (branch0 x) || L (branch1 x))`. -/
structure DisjSelfRedWitness (L : Word → Bool) where
  -- Well-formedness predicate outside which `L x = false`.
  isValid : Word → Bool
  -- Polynomial-time computability of `isValid`.
  isValid_poly : CorePolyTimeFn (fun x => [isValid x])
  -- Malformed words are rejected by `L`.
  invalid_false : ∀ x, isValid x = false → L x = false
  -- Recursion depth (e.g., variable count).
  depth : Word → Nat
  -- Unary depth word of length `depth x`.
  depthWord : Word → Word
  -- Polynomial-time computability of `depthWord`.
  depthWord_poly : CorePolyTimeFn depthWord
  -- Exact length of `depthWord x`.
  depthWord_len : ∀ x, (depthWord x).length = depth x
  -- Polynomial-time base evaluator at depth `0`.
  baseEval : Word → Bool
  -- Polynomial-time computability of `baseEval`.
  baseEval_poly : CorePolyTimeFn (fun x => [baseEval x])
  -- Correctness of `baseEval` on valid depth-`0` instances.
  base_correct : ∀ x, isValid x = true → depth x = 0 → L x = baseEval x
  -- First disjunctive self-reduction branch (`false` branch).
  branch0 : Word → Word
  -- Second disjunctive self-reduction branch (`true` branch).
  branch1 : Word → Word
  -- Polynomial-time computability of `branch0`.
  branch0_poly : CorePolyTimeFn branch0
  -- Polynomial-time computability of `branch1`.
  branch1_poly : CorePolyTimeFn branch1
  -- Validity, depth decrement, and non-expansion of `branch0`.
  branch0_valid : ∀ x, isValid x = true → 0 < depth x →
    isValid (branch0 x) = true ∧ depth (branch0 x) + 1 = depth x ∧ (branch0 x).length ≤ x.length
  -- Validity, depth decrement, and non-expansion of `branch1`.
  branch1_valid : ∀ x, isValid x = true → 0 < depth x →
    isValid (branch1 x) = true ∧ depth (branch1 x) + 1 = depth x ∧ (branch1 x).length ≤ x.length
  -- Exact disjunctive self-reduction equation at positive depth.
  disj_spec : ∀ x, isValid x = true → 0 < depth x →
    L x = (L (branch0 x) || L (branch1 x))

/-- **Flagship Theorem 2(d) — Self-Reducible P-Selective Collapse (`selfReducible_pSelective_in_P`):**
if a disjunctively self-reducible language `L` is P-selective, then `L ∈ P` via selector-guided
single-path tree pruning in `CorePolyTimeFn`. -/
theorem selfReducible_pSelective_in_P {L : Word → Bool}
    (D : DisjSelfRedWitness L) (hSel : IsPSelective L) : InP L := by
  rcases hSel with ⟨W⟩
  let stepFn : Word → Word → Word := fun cur x =>
    let nxt := W.sel (D.branch0 cur) (D.branch1 cur)
    if decide (nxt.length ≤ x.length) then nxt else cur
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hcur := core_fst_of core_snd
    have hx := core_snd_of core_snd
    have hnxt := core_comp W.sel_poly (core_pair (core_comp D.branch0_poly hcur)
      (core_comp D.branch1_poly hcur))
    exact (core_iteBool (core_lenLe hnxt hx) hnxt hcur).of_eq fun p => by
      simp [stepFn, fstWord_pairWord, sndWord_pairWord]
  have hloop := core_loopN_bounded D.depthWord_poly core_id hstep
    (fun x cur => cur.length ≤ x.length) 1 1
    (fun _ => Nat.le_refl _)
    (fun x cur hle => by
      refine ⟨by simp only [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
      dsimp only [stepFn]
      split_ifs with h
      · exact decide_eq_true_eq.mp h
      · exact hle)
  let decideL : Word → Bool := fun x =>
    D.isValid x && D.baseEval (Nat.repeat (fun cur => stepFn cur x) (D.depthWord x).length x)
  have hdec_core : CorePolyTimeFn (fun x => [decideL x]) :=
    core_andBool D.isValid_poly (core_comp D.baseEval_poly hloop)
  have hinv : ∀ (x : Word) (t : Nat) (cur : Word),
      D.isValid cur = true → cur.length ≤ x.length → t ≤ D.depth cur →
      let fin := Nat.repeat (fun c => stepFn c x) t cur
      D.isValid fin = true ∧ D.depth fin + t = D.depth cur ∧ L fin = L cur := by
    intro x t
    induction t with
    | zero =>
        intro cur hv _ _
        exact ⟨hv, Nat.add_zero _, rfl⟩
    | succ t ih =>
        intro cur hv hlen htd
        have hpos : 0 < D.depth cur := by omega
        obtain ⟨hv0, hd0, hl0⟩ := D.branch0_valid cur hv hpos
        obtain ⟨hv1, hd1, hl1⟩ := D.branch1_valid cur hv hpos
        let nxt := W.sel (D.branch0 cur) (D.branch1 cur)
        have hnxt_or : nxt = D.branch0 cur ∨ nxt = D.branch1 cur :=
          (W.is_selector (D.branch0 cur) (D.branch1 cur)).1
        have hnxt_len : nxt.length ≤ x.length := by
          rcases hnxt_or with h | h <;> rw [h] <;> omega
        have hnxt_val : D.isValid nxt = true := by
          rcases hnxt_or with h | h <;> rw [h] <;> assumption
        have hnxt_dep : D.depth nxt + 1 = D.depth cur := by
          rcases hnxt_or with h | h <;> rw [h] <;> assumption
        have hnxt_L : L nxt = L cur := by
          rw [D.disj_spec cur hv hpos]
          exact selector_or_eq W.is_selector (D.branch0 cur) (D.branch1 cur)
        have hstep_eq : stepFn cur x = nxt := by
          simp [stepFn, nxt, hnxt_len]
        dsimp only
        rw [repeat_succ_inner, hstep_eq]
        obtain ⟨hfv, hfd, hfL⟩ := ih nxt hnxt_val hnxt_len (by omega)
        exact ⟨hfv, by omega, hfL.trans hnxt_L⟩
  have heq : ∀ x : Word, decideL x = L x := fun x => by
    dsimp only [decideL]
    cases hv : D.isValid x with
    | false =>
        simp only [Bool.false_and]
        exact (D.invalid_false x hv).symm
    | true =>
        simp only [Bool.true_and, D.depthWord_len x]
        obtain ⟨hfv, hfd, hfL⟩ := hinv x (D.depth x) x hv (Nat.le_refl _) (Nat.le_refl _)
        have hdep0 : D.depth (Nat.repeat (fun c => stepFn c x) (D.depth x) x) = 0 := by omega
        rw [← D.base_correct _ hfv hdep0, hfL]
  exact (inBM_P_iff_clockedInBM_P L).mp
    ((inBM_P_iff_corePolyTimeFn_singleton L).mpr (hdec_core.of_eq fun x => by rw [heq x]))

/-! ### Streaming `CorePolyTimeFn` Formula Restriction & `SATCertificate.satWord` Instantiation -/

/-- One streaming step of single-variable formula restriction on `(rem, mode, outRev)`.
Modes: `[true, true]` copies the decremented unary arity header, `[true]` copies a decremented
variable's unary index, and `[]` dispatches Polish-prefix body tokens. -/
def restrictStep (b : Bool) (acc : Word) : Word :=
  let rem := fstWord acc
  let mode := fstWord (sndWord acc)
  let outRev := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else if mode == [true, true] then
    if rem.headD false then pairWord rem.tail (pairWord [true, true] (true :: outRev))
    else pairWord rem.tail (pairWord [] (false :: outRev))
  else if mode == [true] then
    if rem.headD false then pairWord rem.tail (pairWord [true] (true :: outRev))
    else pairWord rem.tail (pairWord [] (false :: outRev))
  else
    let b0 := rem.headD false
    let r1 := rem.tail
    let b1 := r1.headD false
    let r2 := r1.tail
    let b2 := r2.headD false
    let r3 := r2.tail
    let b3 := r3.headD false
    let r4 := r3.tail
    if r1.isEmpty then acc
    else if !b0 && !b1 then pairWord r2 (pairWord [] (false :: false :: outRev))
    else if !b0 && b1 then pairWord r2 (pairWord [] (true :: false :: outRev))
    else if b0 && !b1 then pairWord r2 (pairWord [] (false :: true :: outRev))
    else if r3.isEmpty then acc
    else if b2 && !b3 then
      pairWord r4 (pairWord [] ((if b then [false, false, true, false] else [false, false]) ++ outRev))
    else if b2 && b3 then
      pairWord r4 (pairWord [true] (true :: true :: true :: outRev))
    else acc

/-- Executable single-variable formula restriction `restrictFormulaWord b x` on `encodeFormula f`
(substituting `b` for variable `0` and decrementing all higher variable indices by `1`). -/
def restrictFormulaWord (b : Bool) (x : Word) : Word :=
  (sndWord (sndWord (Nat.repeat (restrictStep b) x.tail.length
    (pairWord x.tail (pairWord [true, true] []))))).reverse

private theorem repeat_restrictStep_nil (b : Bool) (mode outRev : Word) :
    ∀ k : Nat, Nat.repeat (restrictStep b) k (pairWord [] (pairWord mode outRev)) =
      pairWord [] (pairWord mode outRev)
  | 0 => rfl
  | k + 1 => by
      change restrictStep b (Nat.repeat (restrictStep b) k _) = _
      rw [repeat_restrictStep_nil b mode outRev k]
      simp [restrictStep]

private theorem repeat_add_apply {α : Type} (f : α → α) (m n : Nat) (x : α) :
    Nat.repeat f (m + n) x = Nat.repeat f n (Nat.repeat f m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change f (Nat.repeat f (m + n) x) = f (Nat.repeat f n (Nat.repeat f m x))
      rw [ih]

private theorem repeat_restrictStep_copyUnary (b : Bool) (mode : Word)
    (hm : mode = [true, true] ∨ mode = [true]) :
    ∀ (n : Nat) (rest outRev : Word),
      Nat.repeat (restrictStep b) (n + 1)
        (pairWord (SATCertificate.unary n ++ rest) (pairWord mode outRev)) =
        pairWord rest (pairWord [] ((SATCertificate.unary n).reverse ++ outRev))
  | 0, rest, outRev => by
      rcases hm with rfl | rfl <;> simp [Nat.repeat, restrictStep, SATCertificate.unary]
  | n + 1, rest, outRev => by
      have hu : SATCertificate.unary (n + 1) ++ rest =
          true :: (SATCertificate.unary n ++ rest) := by
        simp [SATCertificate.unary, List.replicate_succ]
      have h1 : restrictStep b
          (pairWord (true :: (SATCertificate.unary n ++ rest)) (pairWord mode outRev)) =
          pairWord (SATCertificate.unary n ++ rest) (pairWord mode (true :: outRev)) := by
        rcases hm with rfl | rfl <;> simp [restrictStep]
      rw [repeat_succ_inner, hu, h1, repeat_restrictStep_copyUnary b mode hm n rest (true :: outRev)]
      simp [SATCertificate.unary, List.replicate_succ, List.reverse_cons, List.append_assoc]

private theorem repeat_restrictStep_body (b : Bool) :
    ∀ {n : Nat} (f : Formula (n + 1)) (rest outRev : Word),
      ∃ s : Nat, s ≤ (encodeBody f).length ∧
        Nat.repeat (restrictStep b) s (pairWord (encodeBody f ++ rest) (pairWord [] outRev)) =
          pairWord rest (pairWord [] ((encodeBody (f.restrict b)).reverse ++ outRev)) := by
  intro n f
  induction f with
  | falsum =>
      intro rest outRev
      refine ⟨1, by simp [encodeBody], ?_⟩
      simp [Nat.repeat, restrictStep, encodeBody, Formula.restrict]
  | neg g ih =>
      intro rest outRev
      obtain ⟨sg, hsg, hrep⟩ := ih rest (true :: false :: outRev)
      refine ⟨1 + sg, by simp [encodeBody]; omega, ?_⟩
      rw [repeat_add_apply]
      have h1 : restrictStep b (pairWord (false :: true :: (encodeBody g ++ rest))
          (pairWord [] outRev)) =
          pairWord (encodeBody g ++ rest) (pairWord [] (true :: false :: outRev)) := by
        simp [restrictStep]
      simp only [encodeBody, List.cons_append, List.nil_append, Nat.repeat] at h1 ⊢
      rw [h1, hrep]
      simp [Formula.restrict, encodeBody, List.append_assoc]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest outRev
      obtain ⟨s1, hs1, hrep1⟩ := ih₁ (encodeBody g₂ ++ rest) (false :: true :: outRev)
      obtain ⟨s2, hs2, hrep2⟩ := ih₂ rest
        ((encodeBody (g₁.restrict b)).reverse ++ false :: true :: outRev)
      refine ⟨1 + s1 + s2, by simp [encodeBody]; omega, ?_⟩
      rw [repeat_add_apply, repeat_add_apply]
      have h1 : restrictStep b
          (pairWord (true :: false :: (encodeBody g₁ ++ encodeBody g₂ ++ rest))
            (pairWord [] outRev)) =
          pairWord (encodeBody g₁ ++ (encodeBody g₂ ++ rest))
            (pairWord [] (false :: true :: outRev)) := by
        simp [restrictStep, List.append_assoc]
      simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc, Nat.repeat] at h1 ⊢
      rw [h1, hrep1, hrep2]
      simp [Formula.restrict, encodeBody, List.append_assoc]
  | var i =>
      intro rest outRev
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨1, by simp [encodeBody, SATCertificate.unary], ?_⟩
        cases b <;>
          simp [Nat.repeat, restrictStep, encodeBody, Formula.restrict, SATCertificate.unary]
      · refine ⟨1 + (j.val + 1), by simp [encodeBody, SATCertificate.unary]; omega, ?_⟩
        rw [repeat_add_apply]
        have h1 : restrictStep b
            (pairWord (true :: true :: true :: true :: (SATCertificate.unary j.val ++ rest))
              (pairWord [] outRev)) =
            pairWord (SATCertificate.unary j.val ++ rest)
              (pairWord [true] (true :: true :: true :: outRev)) := by
          simp [restrictStep]
        have hcopy := repeat_restrictStep_copyUnary b [true] (Or.inr rfl) j.val rest
          (true :: true :: true :: outRev)
        simp only [encodeBody, SATCertificate.unary, Fin.val_succ, List.replicate_succ,
          List.cons_append, List.nil_append, List.append_assoc, Nat.repeat] at h1 hcopy ⊢
        rw [h1, hcopy]
        simp [Formula.restrict, encodeBody, SATCertificate.unary, List.append_assoc]

/-- Exact correctness of `restrictFormulaWord b` on every encoded `(n + 1)`-variable formula. -/
theorem restrictFormulaWord_encodeFormula {n : Nat} (f : Formula (n + 1)) (b : Bool) :
    restrictFormulaWord b (encodeFormula f) = encodeFormula (f.restrict b) := by
  have htail : (encodeFormula f).tail = SATCertificate.unary n ++ encodeBody f := by
    simp [encodeFormula, SATCertificate.unary, List.replicate_succ]
  obtain ⟨s, hs_le, hbody⟩ := repeat_restrictStep_body b f [] (SATCertificate.unary n).reverse
  have hlen : (encodeFormula f).tail.length = (n + 1) + s + ((encodeBody f).length - s) := by
    rw [htail, List.length_append, SATCertificate.unary_length]
    omega
  unfold restrictFormulaWord
  rw [hlen, htail, repeat_add_apply, repeat_add_apply]
  have hhdr := repeat_restrictStep_copyUnary b [true, true] (Or.inl rfl) n (encodeBody f) []
  simp only [List.append_nil] at hhdr hbody
  rw [hhdr, hbody, repeat_restrictStep_nil]
  simp [sndWord_pairWord, encodeFormula, List.reverse_append]

/-- `restrictFormulaWord b` is computable in `CorePolyTimeFn`. -/
theorem core_restrictFormulaWord (b : Bool) : CorePolyTimeFn (restrictFormulaWord b) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hmode := core_fst_of (core_snd_of hacc)
  have hout := core_snd_of (core_snd_of hacc)
  have hb0 := core_headD_false hrem
  have hr1 := core_tailW_of hrem
  have hb1 := core_headD_false hr1
  have hr2 := core_tailW_of hr1
  have hb2 := core_headD_false hr2
  have hr3 := core_tailW_of hr2
  have hb3 := core_headD_false hr3
  have hr4 := core_tailW_of hr3
  have hvar0Out : CorePolyTimeFn (fun p =>
      (if b then [false, false, true, false] else [false, false]) ++
        sndWord (sndWord (fstWord (sndWord p)))) :=
    core_append (core_const (if b then [false, false, true, false] else [false, false])) hout
  have hstep : CorePolyTimeFn (fun p => restrictStep b (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool (core_eq hmode (core_const [true, true]))
        (core_iteBool hb0
          (core_pair hr1 (core_pair (core_const [true, true]) (core_consBit_of hout true)))
          (core_pair hr1 (core_pair (core_const []) (core_consBit_of hout false))))
        (core_iteBool (core_eq hmode (core_const [true]))
          (core_iteBool hb0
            (core_pair hr1 (core_pair (core_const [true]) (core_consBit_of hout true)))
            (core_pair hr1 (core_pair (core_const []) (core_consBit_of hout false))))
          (core_iteBool (core_isNil_of hr1) hacc
            (core_iteBool (core_andBool (core_notBool hb0) (core_notBool hb1))
              (core_pair hr2 (core_pair (core_const [])
                (core_consBit_of (core_consBit_of hout false) false)))
              (core_iteBool (core_andBool (core_notBool hb0) hb1)
                (core_pair hr2 (core_pair (core_const [])
                  (core_consBit_of (core_consBit_of hout false) true)))
                (core_iteBool (core_andBool hb0 (core_notBool hb1))
                  (core_pair hr2 (core_pair (core_const [])
                    (core_consBit_of (core_consBit_of hout true) false)))
                  (core_iteBool (core_isNil_of hr3) hacc
                    (core_iteBool (core_andBool hb2 (core_notBool hb3))
                      (core_pair hr4 (core_pair (core_const []) hvar0Out))
                      (core_iteBool (core_andBool hb2 hb3)
                        (core_pair hr4 (core_pair (core_const [true])
                          (core_consBit_of (core_consBit_of (core_consBit_of hout true) true) true)))
                        hacc)))))))))).of_eq fun _ => rfl
  have hloop := core_loopN_bounded (stepFn := fun acc _ => restrictStep b acc) core_tailW
    (core_pair core_tailW (core_pair (core_const [true, true]) (core_const [])))
    hstep
    (fun x acc => ∃ rem mode outRev, acc = pairWord rem (pairWord mode outRev) ∧
      rem.length + outRev.length ≤ x.tail.length ∧ mode.length ≤ 2)
    8 1
    (fun x => ⟨x.tail, [true, true], [], rfl, by simp, Nat.le_refl 2⟩)
    (fun x acc ⟨rem, mode, outRev, hacc_eq, hlen, hmlen⟩ => by
      subst hacc_eq
      have htx : x.tail.length ≤ x.length := by cases x <;> simp
      refine ⟨by
        rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], mode, outRev, by simp [restrictStep], hlen, hmlen⟩
      | cons c0 cs0 =>
          by_cases hm1 : mode = [true, true]
          · subst hm1
            cases c0
            · exact ⟨cs0, [], false :: outRev, by simp [restrictStep],
                by simp only [List.length_cons] at hlen ⊢; omega, Nat.zero_le 2⟩
            · exact ⟨cs0, [true, true], true :: outRev, by simp [restrictStep],
                by simp only [List.length_cons] at hlen ⊢; omega, Nat.le_refl 2⟩
          · have hm1' : (mode == [true, true]) = false := beq_eq_false_iff_ne.mpr hm1
            by_cases hm2 : mode = [true]
            · subst hm2
              cases c0
              · exact ⟨cs0, [], false :: outRev, by simp [restrictStep],
                  by simp only [List.length_cons] at hlen ⊢; omega, Nat.zero_le 2⟩
              · exact ⟨cs0, [true], true :: outRev, by simp [restrictStep],
                  by simp only [List.length_cons] at hlen ⊢; omega, by decide⟩
            · have hm2' : (mode == [true]) = false := beq_eq_false_iff_ne.mpr hm2
              cases cs0 with
              | nil =>
                  exact ⟨[c0], mode, outRev, by simp [restrictStep, hm1', hm2'], hlen, hmlen⟩
              | cons c1 cs1 =>
                  cases c0 <;> cases c1
                  · exact ⟨cs1, [], false :: false :: outRev,
                      by simp [restrictStep, hm1', hm2'],
                      by simp only [List.length_cons] at hlen ⊢; omega, Nat.zero_le 2⟩
                  · exact ⟨cs1, [], true :: false :: outRev,
                      by simp [restrictStep, hm1', hm2'],
                      by simp only [List.length_cons] at hlen ⊢; omega, Nat.zero_le 2⟩
                  · exact ⟨cs1, [], false :: true :: outRev,
                      by simp [restrictStep, hm1', hm2'],
                      by simp only [List.length_cons] at hlen ⊢; omega, Nat.zero_le 2⟩
                  · cases cs1 with
                    | nil =>
                        exact ⟨[true, true], mode, outRev,
                          by simp [restrictStep, hm1', hm2'], hlen, hmlen⟩
                    | cons c2 cs2 =>
                        cases cs2 with
                        | nil =>
                            exact ⟨[true, true, c2], mode, outRev,
                              by simp [restrictStep, hm1', hm2'], hlen, hmlen⟩
                        | cons c3 cs3 =>
                            cases c2 <;> cases c3
                            · exact ⟨true :: true :: false :: false :: cs3, mode, outRev,
                                by simp [restrictStep, hm1', hm2'], hlen, hmlen⟩
                            · exact ⟨true :: true :: false :: true :: cs3, mode, outRev,
                                by simp [restrictStep, hm1', hm2'], hlen, hmlen⟩
                            · refine ⟨cs3, [],
                                (if b then [false, false, true, false] else [false, false]) ++ outRev,
                                by simp [restrictStep, hm1', hm2'], ?_, Nat.zero_le 2⟩
                              cases b <;> simp only [List.length_cons, List.length_append,
                                List.length_nil, ↓reduceIte, Bool.false_eq_true] at hlen ⊢ <;> omega
                            · exact ⟨cs3, [true], true :: true :: true :: outRev,
                                by simp [restrictStep, hm1', hm2'],
                                by simp only [List.length_cons] at hlen ⊢; omega, by decide⟩)
  exact (core_comp core_rev (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

private theorem sat_eq_or_restrict {n : Nat} (f : Formula (n + 1)) :
    FiniteSearch.sat f = (FiniteSearch.sat (f.restrict false) || FiniteSearch.sat (f.restrict true)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, sat_iff_satisfiable, sat_iff_satisfiable, sat_iff_satisfiable]
  constructor
  · rintro ⟨α, hα⟩
    cases hb : α 0 with
    | false =>
        refine Or.inl ⟨fun i => α i.succ, ?_⟩
        rw [Formula.eval_restrict]
        have heq : extend false (fun i : Fin n => α i.succ) = α := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; exact hb.symm
        rwa [heq]
    | true =>
        refine Or.inr ⟨fun i => α i.succ, ?_⟩
        rw [Formula.eval_restrict]
        have heq : extend true (fun i : Fin n => α i.succ) = α := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; exact hb.symm
        rwa [heq]
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · rw [Formula.eval_restrict] at hα; exact ⟨extend false α, hα⟩
    · rw [Formula.eval_restrict] at hα; exact ⟨extend true α, hα⟩

/-- Concrete disjunctive self-reducibility witness for `SATCertificate.satWord`. -/
def satWord_disjSelfRedWitness : DisjSelfRedWitness SATCertificate.satWord where
  isValid := fun x => (decodeFormula x).isSome
  isValid_poly := (inBM_P_iff_corePolyTimeFn_singleton _).mp inBM_P_decodeFormula_isSome
  invalid_false := fun x h => by
    cases hd : decodeFormula x with
    | none => exact satWord_malformed hd
    | some _ => simp [hd] at h
  depth := fun x => (leadingTrues x).length
  depthWord := leadingTrues
  depthWord_poly := core_leadingTrues core_id
  depthWord_len := fun _ => rfl
  baseEval := fun x => evalFormulaWord x [] == [true]
  baseEval_poly := core_eq (core_evalFormulaWord core_id (core_const [])) (core_const [true])
  base_correct := fun x hv hd0 => by
    cases hdec : decodeFormula x with
    | none => simp [hdec] at hv
    | some pair =>
        rcases pair with ⟨m, f⟩
        have hx := decodeFormula_sound hdec
        subst hx
        have hm : m = 0 := by simpa [leadingTrues_encodeFormula] using hd0
        subst hm
        have hev := evalFormulaWord_encodeFormula f [] Fin.elim0 (fun i => Fin.elim0 i)
        rw [satWord_encodeFormula, hev]
        apply Bool.eq_iff_iff.mpr
        simp only [sat_iff_satisfiable, beq_iff_eq, List.cons.injEq, and_true]
        constructor
        · rintro ⟨α, hα⟩
          have hfun : α = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [hfun] at hα
        · intro hf; exact ⟨Fin.elim0, hf⟩
  branch0 := restrictFormulaWord false
  branch1 := restrictFormulaWord true
  branch0_poly := core_restrictFormulaWord false
  branch1_poly := core_restrictFormulaWord true
  branch0_valid := fun x hv hpos => by
    cases hdec : decodeFormula x with
    | none => simp [hdec] at hv
    | some pair =>
        rcases pair with ⟨m, f⟩
        have hx := decodeFormula_sound hdec
        subst hx
        cases m with
        | zero => simp [leadingTrues_encodeFormula] at hpos
        | succ k =>
            rw [restrictFormulaWord_encodeFormula]
            refine ⟨by simp, by simp [leadingTrues_encodeFormula],
              Nat.le_of_lt (encodeFormula_restrict_length_lt f false)⟩
  branch1_valid := fun x hv hpos => by
    cases hdec : decodeFormula x with
    | none => simp [hdec] at hv
    | some pair =>
        rcases pair with ⟨m, f⟩
        have hx := decodeFormula_sound hdec
        subst hx
        cases m with
        | zero => simp [leadingTrues_encodeFormula] at hpos
        | succ k =>
            rw [restrictFormulaWord_encodeFormula]
            refine ⟨by simp, by simp [leadingTrues_encodeFormula],
              Nat.le_of_lt (encodeFormula_restrict_length_lt f true)⟩
  disj_spec := fun x hv hpos => by
    cases hdec : decodeFormula x with
    | none => simp [hdec] at hv
    | some pair =>
        rcases pair with ⟨m, f⟩
        have hx := decodeFormula_sound hdec
        subst hx
        cases m with
        | zero => simp [leadingTrues_encodeFormula] at hpos
        | succ k =>
            rw [restrictFormulaWord_encodeFormula, restrictFormulaWord_encodeFormula,
              satWord_encodeFormula, satWord_encodeFormula, satWord_encodeFormula]
            exact sat_eq_or_restrict f

/-- **Flagship Corollary (`satWord_pSelective_implies_inP`):** if `SATCertificate.satWord` is
P-selective, then `SATCertificate.satWord ∈ InP`. -/
theorem satWord_pSelective_implies_inP (hSel : IsPSelective SATCertificate.satWord) :
    InP SATCertificate.satWord :=
  selfReducible_pSelective_in_P satWord_disjSelfRedWitness hSel

end PNP.Selman79TallyAndAdviceCore
