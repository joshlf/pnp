/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Selman79NPReducibilityAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-! # P-Selective Sets, Tally Languages, and Repository Complexity Atlas

Unifies the formalization of Selman (1979), *"P-selective sets, tally languages, and the behavior
of polynomial time reducibilities on NP"* (*Math. Systems Theory* 13(1):55–65,
`doi:10.1007/bf01744288`), together with Selman (1982) and Ko (1983) (`P-Sel ⊆ P/poly`), with five
core complexity modules across the repository:

1. **`PNP.FiniteAutomata`:** Every finite list of words compiled by `FiniteAutomata.compile`
   decides a language that is simultaneously regular (`Language.IsRegular`), polynomial-time
   (`InP`), and P-selective (`IsPSelective`); finite tally lists (`1^k`) and every fixed-length
   slice `{x ∈ {0,1}^n | leftCut α x}` compile directly to explicit DFAs.
2. **`PNP.ComputablePeanoProof`:** For any Gödel sentence code `φ`, the bounded Peano-proof tally
   language `peanoProofTally φ` (accepting `1^n` iff `∃ d ≤ n, Proof Peano d φ`) is primitive
   recursive on unary lengths, specializes at `φ = 13` to bounded inconsistency codes
   `FiniteObstruction.badCode`, and induces an unconditionally P-selective left cut
   `standardLeftCut (peanoProofTally φ)` that is `≤_T^p`-equivalent to `peanoProofTally φ`.
3. **`PNP.SelfReduciblePSPACE`:** Establishes a concrete `CorePolyTimeFn` many-one reduction
   `SATCertificate.satWord ≤^p_m SelfReduciblePSPACE.qbfWord` (mapping `encodeFormula f` to the
   all-existential prenex formula `encodeQBF (List.replicate m true) f`), proving that if `TQBF`
   (`qbfWord`) is P-selective then `P = NP`, contrasted with QBF's 3-call Bellman local test
   (`passesQBFLocalTests_iff_correct`) and monotone single-variable restriction shrinkage.
4. **`PNP.CKSAPTimeEqPSPACETheorem`:** Connects alternating linear-time `qbfATM` evaluation and
   path-replay `PSPACE` simulation (`qbfATM_eval`, `qbf_in_dspace`, `aptime_pspace_simulations`)
   on all-existential `SAT` instances with selector-guided single-path pruning in `P` and
   `P-Sel ⊆ P/poly`.
5. **`PNP.GrandBarrierSynthesis`:** Proves unconditionally that the constructive Shannon
   diagonalization language `ConstructiveKarpLipton.diagonalHardLang` is NOT P-selective
   (`diagonalHardLang_not_pSelective`), and assembles the grand atlas theorem
   (`selman79_pselective_grand_atlas`) integrating Selman (1979) / Ko (1983) with the seven-way
   `SAT ∉ P` equivalence and the four-barrier synthesis.
-/

set_option autoImplicit false

namespace PNP.PSelectiveSelman79Atlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (fstWord sndWord)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (InPPoly wordsOfLen mem_wordsOfLen_iff diagonalHardLang)
open PNP.SecondOrderPHHierarchy (core_orBool)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton)
open PNP.YapThirdLevelCollapseCore (core_headD_false)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP)
open PNP.OgiwaraWatanabeLeftSetCore (IsTally ManyOneWitness ManyOneReduces
  leadingTrues core_leadingTrues)
open PNP.OgiwaraWatanabePeqNPTheorem (core_loopN_bounded)
open PNP.Selman79PSelectiveCore
open PNP.Selman79TallyAndAdviceCore
open PNP.Selman79NPReducibilityAndSharpnessTheorem

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

private theorem tally_polyTuringReduces_standardLeftCut {T : Word → Bool} (hT : IsTally T) :
    PolyTuringReduces T (standardLeftCut T) := by
  refine ⟨1, 1, ?_⟩
  have hfun : (fun n : Nat => 1 * (n + 1) ^ 1) = (fun n : Nat => n + 1) := by
    funext n; simp
  rw [hfun]
  exact tally_oracleP_standardLeftCut hT

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Every finite word list recognized by `FiniteAutomata.decideWord` lies in `InP`. -/
theorem finiteList_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have hmem : CorePolyTimeFn (fun x => [words.any (fun w => x == w)]) := by
    induction words with
    | nil =>
        exact (core_const [false]).of_eq fun _ => rfl
    | cons w ws ih =>
        exact (core_orBool (core_eq core_id (core_const w)) ih).of_eq fun x => by
          change [((x == w) || ws.any (fun u => x == u))] = [(w :: ws).any (fun u => x == u)]
          rfl
  have hcore : CorePolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord words x]) :=
    hmem.of_eq fun x => by
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, PNP.FiniteAutomata.decideWord_iff]
      constructor
      · rintro ⟨w, hw, heq⟩
        exact (beq_iff_eq.mp heq) ▸ hw
      · intro hx
        exact ⟨x, hx, beq_self_eq_true x⟩
  exact (inBM_P_iff_clockedInBM_P _).mp ((inBM_P_iff_corePolyTimeFn_singleton _).mpr hcore)

/-- Every finite word list compiled by `FiniteAutomata.compile` decides a P-selective language. -/
theorem finiteList_isPSelective (words : List Word) :
    IsPSelective (PNP.FiniteAutomata.decideWord words) :=
  isPSelective_of_inP (finiteList_inP words)

/-- Finite tally word list encoding a list of unary lengths `ks` as `[1^{k₁}, …, 1^{k_r}]`. -/
def finiteTallyWords (ks : List Nat) : List Word :=
  ks.map (fun k => List.replicate k true)

/-- The language decided by `FiniteAutomata.decideWord (finiteTallyWords ks)` is a tally language. -/
theorem isTally_decideWord_finiteTallyWords (ks : List Nat) :
    IsTally (PNP.FiniteAutomata.decideWord (finiteTallyWords ks)) := by
  intro w hw b hb
  have hmem : w ∈ finiteTallyWords ks := (PNP.FiniteAutomata.decideWord_iff _ w).mp hw
  rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
  exact List.eq_of_mem_replicate hb

/-- Every finite unary support list `ks` produces a compiled DFA language that is simultaneously
regular, a tally language, in `InP`, P-selective, and induces a P-selective standard left cut. -/
theorem finiteTally_dfa_and_leftCut_bridge (ks : List Nat) :
    Language.IsRegular ({x | PNP.FiniteAutomata.decideWord (finiteTallyWords ks) x = true} :
        Language Bool) ∧
    IsTally (PNP.FiniteAutomata.decideWord (finiteTallyWords ks)) ∧
    InP (PNP.FiniteAutomata.decideWord (finiteTallyWords ks)) ∧
    IsPSelective (PNP.FiniteAutomata.decideWord (finiteTallyWords ks)) ∧
    IsPSelective (standardLeftCut (PNP.FiniteAutomata.decideWord (finiteTallyWords ks))) := by
  refine ⟨?_, isTally_decideWord_finiteTallyWords ks,
    finiteList_inP (finiteTallyWords ks),
    finiteList_isPSelective (finiteTallyWords ks),
    isPSelective_standardLeftCut _⟩
  have hset : ({x | PNP.FiniteAutomata.decideWord (finiteTallyWords ks) x = true} :
      Language Bool) = {x | x ∈ finiteTallyWords ks} := by
    ext x
    exact PNP.FiniteAutomata.decideWord_iff (finiteTallyWords ks) x
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (finiteTallyWords ks)

/-- Explicit finite list of all length-`n` words accepted by the real-number left cut `leftCut α`. -/
def leftCutSliceWords (α : Nat → Bool) (n : Nat) : List Word :=
  (wordsOfLen n).filter (leftCut α)

/-- Every fixed-length slice `{x ∈ {0,1}^n | leftCut α x = true}` of an arbitrary left cut compiles
directly to a concrete finite automaton via `FiniteAutomata.compile`, and agrees with `leftCut α`
on all inputs of length `n`. -/
theorem leftCut_slice_dfa_bridge (α : Nat → Bool) (n : Nat) :
    (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile (leftCutSliceWords α n)).accepts ↔
      x.length = n ∧ leftCut α x = true) ∧
    (∀ x : Word, x.length = n →
      PNP.FiniteAutomata.decideWord (leftCutSliceWords α n) x = leftCut α x) ∧
    Language.IsRegular ({x | x.length = n ∧ leftCut α x = true} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord (leftCutSliceWords α n)) ∧
    IsPSelective (PNP.FiniteAutomata.decideWord (leftCutSliceWords α n)) := by
  have hmem_iff : ∀ x : Word, x ∈ leftCutSliceWords α n ↔ x.length = n ∧ leftCut α x = true := by
    intro x
    simp only [leftCutSliceWords, List.mem_filter, mem_wordsOfLen_iff]
  refine ⟨fun x => (PNP.FiniteAutomata.compile_accepts _ x).trans (hmem_iff x),
    fun x hx => Bool.eq_iff_iff.mpr <|
      (PNP.FiniteAutomata.decideWord_iff _ x).trans <|
        (hmem_iff x).trans ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩,
    ?_, finiteList_inP (leftCutSliceWords α n), finiteList_isPSelective (leftCutSliceWords α n)⟩
  have hset : ({x | x.length = n ∧ leftCut α x = true} : Language Bool) =
      {x | x ∈ leftCutSliceWords α n} := by
    ext x
    exact (hmem_iff x).symm
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (leftCutSliceWords α n)

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Bounded Peano proof search predicate: returns `true` iff some proof code `d ≤ n` verifies
sentence code `φ` under `ComputablePeanoProof.checkProofPeanoNat`. -/
def hasPeanoProofLe (φ : Nat) : Nat → Bool
  | 0 => PNP.ComputablePeanoProof.checkProofPeanoNat 0 φ
  | n + 1 => hasPeanoProofLe φ n || PNP.ComputablePeanoProof.checkProofPeanoNat (n + 1) φ

/-- Exact semantic characterization of `hasPeanoProofLe φ n`: it holds iff there exists a Peano
proof code `d ≤ n` of sentence code `φ`. -/
theorem hasPeanoProofLe_iff (φ n : Nat) :
    hasPeanoProofLe φ n = true ↔
      ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ := by
  induction n with
  | zero =>
      simp only [hasPeanoProofLe, PNP.ComputablePeanoProof.checkProofPeanoNat_iff, Nat.le_zero,
        exists_eq_left]
  | succ n ih =>
      simp only [hasPeanoProofLe, Bool.or_eq_true, ih,
        PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
      constructor
      · rintro (⟨d, hd, hp⟩ | hp)
        · exact ⟨d, Nat.le_succ_of_le hd, hp⟩
        · exact ⟨n + 1, Nat.le_refl _, hp⟩
      · rintro ⟨d, hd, hp⟩
        rcases Nat.eq_or_lt_of_le hd with rfl | hlt
        · exact Or.inr hp
        · exact Or.inl ⟨d, Nat.lt_succ_iff.mp hlt, hp⟩

/-- `hasPeanoProofLe φ` is primitive recursive for every sentence code `φ`. -/
theorem hasPeanoProofLe_primrec (φ : Nat) : Primrec (hasPeanoProofLe φ) := by
  have hstep : Primrec (fun p : Nat × Nat × Bool =>
      p.2.2 || PNP.ComputablePeanoProof.checkProofPeanoNat (p.2.1 + 1) φ) := by
    refine Primrec.or.comp (Primrec.snd.comp Primrec.snd) ?_
    exact PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const φ)
  refine (Primrec.nat_rec' Primrec.id
    (Primrec.const (PNP.ComputablePeanoProof.checkProofPeanoNat 0 φ)) hstep.to₂).of_eq fun n => ?_
  have hgen : ∀ a k : Nat,
      Nat.rec (motive := fun _ => Bool) (PNP.ComputablePeanoProof.checkProofPeanoNat 0 φ)
        (fun k' ih => (a, k', ih).2.2 || PNP.ComputablePeanoProof.checkProofPeanoNat (k' + 1) φ) k =
      hasPeanoProofLe φ k := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih => simp only [hasPeanoProofLe, ← ih]
  exact hgen n n

/-- Bounded Peano-proof tally language `peanoProofTally φ`: accepts `1^n` iff `Peano` admits a
proof of sentence code `φ` with Gödel code `d ≤ n`. -/
def peanoProofTally (φ : Nat) (w : Word) : Bool :=
  isAllTrue w && hasPeanoProofLe φ w.length

/-- `peanoProofTally φ` is a tally language for every sentence code `φ`. -/
theorem isTally_peanoProofTally (φ : Nat) : IsTally (peanoProofTally φ) := by
  intro w hw b hb
  have hall : isAllTrue w = true := (Bool.and_eq_true _ _ |>.mp hw).1
  exact (isAllTrue_iff w).mp hall b hb

/-- On unary inputs `1^n`, `peanoProofTally φ` evaluates to `hasPeanoProofLe φ n`. -/
theorem peanoProofTally_unary_eq (φ n : Nat) :
    peanoProofTally φ (List.replicate n true) = hasPeanoProofLe φ n := by
  have hall : isAllTrue (List.replicate n true) = true :=
    (isAllTrue_iff _).mpr fun b hb => List.eq_of_mem_replicate hb
  simp [peanoProofTally, hall]

/-- **Peano-Proof Tally & Left-Cut Bridge (`peanoProofTally_leftCut_bridge`):**
For every sentence code `φ`:
1. `peanoProofTally φ` is a tally language whose unary slice `1^n` is primitive recursive and
   characterizes bounded Peano provability `∃ d ≤ n, Proof Peano d φ`.
2. At `φ = 13 = ⌜⊥⌝`, `peanoProofTally 13 (1^n)` characterizes bounded inconsistency witnesses
   `∃ d ≤ n, FiniteObstruction.badCode d`.
3. `standardLeftCut (peanoProofTally φ)` is unconditionally P-selective and polynomial-time Turing
   equivalent (`≡_T^p`) to `peanoProofTally φ`, and `peanoProofTally φ ∈ P` iff
   `standardLeftCut (peanoProofTally φ) ∈ P`. -/
theorem peanoProofTally_leftCut_bridge (φ : Nat) :
    IsTally (peanoProofTally φ) ∧
    Primrec (fun n : Nat => peanoProofTally φ (List.replicate n true)) ∧
    (∀ n : Nat, peanoProofTally φ (List.replicate n true) = true ↔
      ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ n : Nat, peanoProofTally 13 (List.replicate n true) = true ↔
      ∃ d ≤ n, PNP.FiniteObstruction.badCode d) ∧
    IsPSelective (standardLeftCut (peanoProofTally φ)) ∧
    PolyTuringReduces (peanoProofTally φ) (standardLeftCut (peanoProofTally φ)) ∧
    PolyTuringReduces (standardLeftCut (peanoProofTally φ)) (peanoProofTally φ) ∧
    (InP (peanoProofTally φ) ↔ InP (standardLeftCut (peanoProofTally φ))) := by
  have hT := isTally_peanoProofTally φ
  refine ⟨hT,
    (hasPeanoProofLe_primrec φ).of_eq fun n => (peanoProofTally_unary_eq φ n).symm,
    fun n => by rw [peanoProofTally_unary_eq]; exact hasPeanoProofLe_iff φ n,
    fun n => by
      rw [peanoProofTally_unary_eq, hasPeanoProofLe_iff]
      refine exists_congr fun d => and_congr_right fun _ => ?_
      rw [← PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
        PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff],
    isPSelective_standardLeftCut (peanoProofTally φ),
    tally_polyTuringReduces_standardLeftCut hT,
    leftCut_polyTuringReduces_tally (peanoProofTally φ),
    tally_inP_iff_standardLeftCut_inP hT⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` (`SAT ≤^p_m TQBF`) -/

/-- Any all-existential prenex QBF prefix `qs` (every quantifier bit equal to `true`) evaluates
identically to `FiniteSearch.sat f`. -/
theorem evalQBF_allExists : ∀ (qs : List Bool), (∀ b ∈ qs, b = true) →
    ∀ (f : Formula qs.length),
      PNP.SelfReduciblePSPACE.evalQBF qs f = FiniteSearch.sat f
  | [], _, f => rfl
  | q :: qs, hqs, f => by
      have hq : q = true := hqs q (List.mem_cons_self ..)
      subst hq
      have htl : ∀ b ∈ qs, b = true := fun b hb => hqs b (List.mem_cons_of_mem _ hb)
      simp only [PNP.SelfReduciblePSPACE.evalQBF, FiniteSearch.sat, evalQBF_allExists qs htl]

/-- Transport a `Formula n` along a propositional arity equality `n = m`. -/
def castFormula {n m : Nat} (h : n = m) (f : Formula n) : Formula m :=
  h ▸ f

private theorem encodeBody_castFormula {n m : Nat} (h : n = m) (f : Formula n) :
    encodeBody (castFormula h f) = encodeBody f := by
  subst h; rfl

private theorem sat_castFormula {n m : Nat} (h : n = m) (f : Formula n) :
    FiniteSearch.sat (castFormula h f) = FiniteSearch.sat f := by
  subst h; rfl

/-- Drop all leading `true` bits of `w` via bounded iteration of one-bit stripping. -/
def dropLeadingTrues (w : Word) : Word :=
  Nat.repeat (fun s => if s.headD false then s.tail else s) w.length w

private theorem repeat_dropStep_false (k : Nat) (body : Word) :
    Nat.repeat (fun s => if s.headD false then s.tail else s) k (false :: body) = false :: body := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (if (Nat.repeat (fun s => if s.headD false then s.tail else s) k
        (false :: body)).headD false then _ else _) = false :: body
      rw [ih]; rfl

private theorem repeat_dropStep_replicate (n k : Nat) (body : Word) (h : n ≤ k) :
    Nat.repeat (fun s => if s.headD false then s.tail else s) k
      (List.replicate n true ++ false :: body) = false :: body := by
  induction n generalizing k with
  | zero => exact repeat_dropStep_false k body
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          let step : Word → Word := fun s => if s.headD false then s.tail else s
          have hstep : ∀ (m : Nat) (s : Word),
              Nat.repeat step (m + 1) s = Nat.repeat step m (step s) := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm =>
                intro s
                change step (Nat.repeat step (m + 1) s) = step (Nat.repeat step m (step s))
                rw [ihm s]
          change Nat.repeat step (k + 1) (List.replicate (n + 1) true ++ false :: body) = false :: body
          rw [hstep k]
          simpa [step, List.replicate_succ] using ih k (Nat.le_of_succ_le_succ h)

private theorem dropLeadingTrues_unary_append (n : Nat) (body : Word) :
    dropLeadingTrues (unary n ++ body) = false :: body := by
  unfold dropLeadingTrues
  have hlen : n ≤ (unary n ++ body).length := by
    simp only [List.length_append, unary_length]; omega
  simpa [unary, List.append_assoc] using repeat_dropStep_replicate n (unary n ++ body).length body hlen

private theorem leadingTrues_unary_append (n : Nat) (body : Word) :
    leadingTrues (unary n ++ body) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa [unary, List.replicate_succ, leadingTrues] using ih

private theorem core_dropLeadingTrues : CorePolyTimeFn dropLeadingTrues := by
  have hacc := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      if (fstWord (sndWord p)).headD false then (fstWord (sndWord p)).tail
      else fstWord (sndWord p)) :=
    (core_iteBool (core_headD_false hacc) (core_tailW_of hacc) hacc).of_eq fun _ => rfl
  refine (core_loopN_bounded (stepFn := fun s _ => if s.headD false then s.tail else s)
    core_id core_id hstep (fun u acc => acc.length ≤ u.length) 1 1
    (fun _ => Nat.le_refl _)
    (fun u acc hacc => ⟨by simp only [Nat.pow_one, Nat.one_mul]; omega,
      by split_ifs <;> (try simp only [List.length_tail]) <;> omega⟩)).of_eq fun _ => rfl

/-- Concrete polynomial-time many-one reduction map from `SATCertificate.satWord` to
`SelfReduciblePSPACE.qbfWord`: duplicates the unary variable count as an all-existential quantifier
prefix `List.replicate n true` while mapping malformed all-`true` words to `[]`. -/
def satToQbfWord (w : Word) : Word :=
  if isAllTrue w then []
  else
    let u := leadingTrues w
    let body := (dropLeadingTrues w).tail
    u ++ (false :: (u ++ body))

private theorem core_satToQbfWord : CorePolyTimeFn satToQbfWord := by
  have hu := core_leadingTrues core_id
  have hbody := core_tailW_of core_dropLeadingTrues
  have hres := core_append hu (core_consBit_of (core_append hu hbody) false)
  exact (core_iteBool (core_isAllTrue core_id) (core_const []) hres).of_eq fun _ => rfl

private theorem parseUnary_none_iff_isAllTrue : ∀ w : Word,
    parseUnary w = none ↔ isAllTrue w = true
  | [] => by simp [parseUnary, isAllTrue, leadingTrues]
  | false :: _ => by simp [parseUnary, isAllTrue, leadingTrues]
  | true :: xs => by
      have ih := parseUnary_none_iff_isAllTrue xs
      simp only [parseUnary, isAllTrue, leadingTrues, beq_iff_eq, List.cons.injEq, true_and] at ih ⊢
      cases hp : parseUnary xs <;> simpa [hp] using ih

/-- **Concrete `SAT ≤^p_m TQBF` Reduction (`satWord_manyOne_qbfWord`):**
`SATCertificate.satWord` polynomial-time many-one reduces to `SelfReduciblePSPACE.qbfWord` via the
explicit `CorePolyTimeFn` map `satToQbfWord`. -/
theorem satWord_manyOne_qbfWord :
    ManyOneReduces SATCertificate.satWord PNP.SelfReduciblePSPACE.qbfWord := by
  refine ⟨⟨satToQbfWord, core_satToQbfWord, fun w => ?_⟩⟩
  cases hp : parseUnary w with
  | none =>
      have hall : isAllTrue w = true := (parseUnary_none_iff_isAllTrue w).mp hp
      have hsat : SATCertificate.satWord w = false := by
        simp [SATCertificate.satWord, decodeFormula, hp]
      have hqbf : PNP.SelfReduciblePSPACE.qbfWord (satToQbfWord w) = false := by
        simp [satToQbfWord, hall, PNP.SelfReduciblePSPACE.qbfWord,
          PNP.SelfReduciblePSPACE.decodeQBF, parseUnary]
      rw [hsat, hqbf]
  | some p =>
      rcases p with ⟨n, body⟩
      have hw : w = unary n ++ body := parseUnary_sound hp
      have hall : isAllTrue w = false := by
        cases h : isAllTrue w with
        | false => rfl
        | true =>
            have hnone := (parseUnary_none_iff_isAllTrue w).mpr h
            rw [hp] at hnone; cases hnone
      have hmap : satToQbfWord w = unary n ++ (List.replicate n true ++ body) := by
        unfold satToQbfWord
        rw [hall]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hw, leadingTrues_unary_append, dropLeadingTrues_unary_append]
        simp only [List.tail_cons, unary, List.append_assoc, List.singleton_append]
      cases hdec : decodeFormula w with
      | none =>
          have hsat : SATCertificate.satWord w = false := by
            simp [SATCertificate.satWord, hdec]
          have hqdec : PNP.SelfReduciblePSPACE.decodeQBF (satToQbfWord w) = none := by
            cases hq : PNP.SelfReduciblePSPACE.decodeQBF (satToQbfWord w) with
            | none => rfl
            | some qf =>
                rcases qf with ⟨qs, f⟩
                have hsound := PNP.SelfReduciblePSPACE.decodeQBF_sound hq
                rw [hmap] at hsound
                have hp1 := congrArg parseUnary hsound
                simp only [PNP.SelfReduciblePSPACE.encodeQBF, List.append_assoc,
                  parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp1
                rcases hp1 with ⟨hn, htail⟩
                have hdrop := congrArg (List.drop n) htail
                have hqlen : qs.length = n := hn.symm
                have hbody_eq : body = encodeBody f := by
                  simpa [List.drop_left', List.length_replicate, hqlen] using hdrop
                have hw_eq : w = encodeFormula f := by
                  rw [hw, hn, hbody_eq]; rfl
                rw [hw_eq, decodeFormula_encodeFormula] at hdec
                cases hdec
          rw [hsat, PNP.SelfReduciblePSPACE.qbfWord_malformed hqdec]
      | some df =>
          rcases df with ⟨m, f⟩
          have hwf : w = encodeFormula f := decodeFormula_sound hdec
          have hnm : n = m ∧ body = encodeBody f := by
            have h1 : parseUnary (encodeFormula f) = some (m, encodeBody f) := by
              simp [encodeFormula]
            rw [hwf, h1] at hp
            exact Prod.mk.inj (Option.some.inj hp).symm
          rcases hnm with ⟨rfl, rfl⟩
          let hlen : n = (List.replicate n true).length := (List.length_replicate).symm
          let f' : Formula (List.replicate n true).length := castFormula hlen f
          have hmap_eq : satToQbfWord w =
              PNP.SelfReduciblePSPACE.encodeQBF (List.replicate n true) f' := by
            rw [hmap]
            simp only [PNP.SelfReduciblePSPACE.encodeQBF, List.length_replicate,
              List.append_assoc, f', encodeBody_castFormula]
          rw [hmap_eq, hwf, satWord_encodeFormula,
            PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
            evalQBF_allExists (List.replicate n true) (fun _ hb => List.eq_of_mem_replicate hb) f',
            sat_castFormula]

/-- **P-Selective `TQBF` Collapses `NP` to `P` (`qbfWord_pSelective_implies_p_eq_np`):**
if `SelfReduciblePSPACE.qbfWord` is P-selective, then `SATCertificate.satWord ∈ P` and every
language in `InNP` lies in `InP`. -/
theorem qbfWord_pSelective_implies_p_eq_np
    (hQBF : IsPSelective PNP.SelfReduciblePSPACE.qbfWord) :
    InP SATCertificate.satWord ∧ (∀ L : Word → Bool, InNP L → InP L) := by
  have hSAT : IsPSelective SATCertificate.satWord :=
    isPSelective_of_manyOne satWord_manyOne_qbfWord hQBF
  exact ⟨satWord_pSelective_implies_inP hSAT, pSelective_satWord_implies_p_eq_np hSAT⟩

/-- Combined `SelfReduciblePSPACE` bridge: pairs `SAT ≤^p_m TQBF` and the `TQBF` P-selectivity
collapse with `SelfReduciblePSPACE`'s 3-call Bellman local test (`passesQBFLocalTests_iff_correct`),
strict single-variable encoding shrinkage (`encodeQBF_restrict_length_lt`), and `P-Sel ⊆ P/poly`. -/
theorem selfReduciblePSPACE_pSelective_bridge :
    ManyOneReduces SATCertificate.satWord PNP.SelfReduciblePSPACE.qbfWord ∧
    (IsPSelective PNP.SelfReduciblePSPACE.qbfWord →
      InP SATCertificate.satWord ∧ (∀ L : Word → Bool, InNP L → InP L) ∧
        InPPoly PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) :=
  ⟨satWord_manyOne_qbfWord,
   fun hQBF =>
     let h := qbfWord_pSelective_implies_p_eq_np hQBF
     ⟨h.1, h.2, pSelective_inPPoly hQBF⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- On any all-existential quantifier prefix `qs`, the alternating linear-time machine
`CKSAPTimeEqPSPACETheorem.qbfATM` evaluates directly to `FiniteSearch.sat f`. -/
theorem qbfATM_sat_eval (qs : List Bool) (hqs : ∀ b ∈ qs, b = true) (f : Formula qs.length) :
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ = FiniteSearch.sat f := by
  rw [PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f, evalQBF_allExists qs hqs f]

/-- **Alternating Linear-Time / `PSPACE` vs. P-Selective Pruning Bridge:**
pairs `CKSAPTimeEqPSPACETheorem`'s `APTIME = PSPACE` simulations and linear-stack `dfsEval`
replay on `qbfATM` (including its all-existential `SAT` restriction) with selector-guided
single-path polynomial-time collapse (`satWord_pSelective_implies_inP`,
`qbfWord_pSelective_implies_p_eq_np`) and `P-Sel ⊆ P/poly`. -/
theorem cks_aptime_pspace_pSelective_bridge :
    (∀ (qs : List Bool), (∀ b ∈ qs, b = true) → ∀ (f : Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ = FiniteSearch.sat f ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = FiniteSearch.sat f ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] t' q → q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (IsPSelective SATCertificate.satWord → InP SATCertificate.satWord) ∧
    (∀ A : Word → Bool, IsPSelective A → InPPoly A) := by
  refine ⟨fun qs hqs f => ?_,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    satWord_pSelective_implies_inP,
    fun _ hSel => pSelective_inPPoly hSel⟩
  have hd := PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f
  rw [evalQBF_allExists qs hqs f] at hd
  exact ⟨qbfATM_sat_eval qs hqs f, hd.1, hd.2⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Grand Selman-1979 Atlas -/

/-- **Unconditional Non-P-Selectivity of `diagonalHardLang` (`diagonalHardLang_not_pSelective`):**
since every P-selective language lies in `ConstructiveKarpLipton.InPPoly` (`pSelective_inPPoly`)
and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` establishes
`¬InPPoly diagonalHardLang`, the explicit constructive diagonal language `diagonalHardLang` is
unconditionally NOT P-selective. -/
theorem diagonalHardLang_not_pSelective :
    ¬IsPSelective diagonalHardLang :=
  fun hSel =>
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1
      (pSelective_inPPoly hSel)

/-- **Grand Selman (1979) / Ko (1983) P-Selective Complexity Atlas (`selman79_pselective_grand_atlas`):**
Unites the entire P-selective and tally-language theory with the repository's unconditional
separations, seven-way `SAT ∉ P` equivalence, and four-barrier synthesis:
1. Unconditional `P-Sel ⊆ P/poly` (`pSelective_inPPoly`) and unconditional non-P-selectivity
   `¬IsPSelective diagonalHardLang`.
2. Every tally language `T` induces an unconditionally P-selective left cut `standardLeftCut T`
   with `T ≡_T^p standardLeftCut T` and `InP T ↔ InP (standardLeftCut T)`.
3. Selman's `P = NP` collapse: if any `≤^p_{ptt}`-hard language for `NP` (in particular `SAT` or
   `TQBF`) is P-selective, then `P = NP` (and `InP SATCertificate.satWord`, matching the negation
   of every branch in `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`).
4. Selman's `NP` reducibility separation dichotomy (`selman79_np_reducibility_separation_dichotomy`)
   and non-closure of `P-Sel` under disjoint union `⊕` whenever any P-selective language lies
   outside `P`.
5. Direct pairing with `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem selman79_pselective_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Non-uniform containment & unconditional non-P-selectivity:
    ((∀ A : Word → Bool, IsPSelective A → InPPoly A) ∧
      ¬IsPSelective diagonalHardLang) ∧
    -- (2) Tally ↔ left-cut Turing equivalence and `P`-equivalence:
    (∀ T : Word → Bool, IsTally T →
      IsPSelective (standardLeftCut T) ∧
      PolyTuringReduces T (standardLeftCut T) ∧
      PolyTuringReduces (standardLeftCut T) T ∧
      (InP T ↔ InP (standardLeftCut T))) ∧
    -- (3) Selman `P = NP` collapse for `≤^p_{ptt}`-hard languages and `TQBF`:
    ((∀ A : Word → Bool, IsPSelective A →
        (∀ L : Word → Bool, InNP L → PositiveTTReduces L A) →
        ∀ L : Word → Bool, InNP L → InP L) ∧
      (IsPSelective PNP.SelfReduciblePSPACE.qbfWord →
        ∀ L : Word → Bool, InNP L → InP L)) ∧
    -- (4) Selman NP reducibility separation dichotomy & non-closure under `⊕`:
    ((∀ T : Word → Bool, IsTally T → InNP T → ¬InP T →
        (InNP (fun x => !T x) ∨ ¬IsPSelective T) →
        ∃ A B : Word → Bool,
          InNP A ∧ InNP B ∧
          PolyTuringReduces A B ∧ ¬PositiveTTReduces A B ∧ ¬ManyOneReduces A B) ∧
      (∀ A : Word → Bool, IsPSelective A → ¬InP A →
        ¬IsPSelective (joinLang A (fun x => !A x)))) ∧
    -- (5) GrandBarrierSynthesis seven-way `SAT ∉ P` equivalence & four-barrier synthesis:
    (((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  refine ⟨⟨fun _ hSel => pSelective_inPPoly hSel, diagonalHardLang_not_pSelective⟩,
    fun T hT => ⟨isPSelective_standardLeftCut T,
      tally_polyTuringReduces_standardLeftCut hT,
      leftCut_polyTuringReduces_tally T,
      tally_inP_iff_standardLeftCut_inP hT⟩,
    ⟨fun _ hSel hHard => pSelective_np_hard_positiveTT_implies_p_eq_np hHard hSel,
      fun hQBF => (qbfWord_pSelective_implies_p_eq_np hQBF).2⟩,
    ⟨fun _ hT hNP hNotP hCond =>
        selman79_np_reducibility_separation_dichotomy hT hNP hNotP
          (hCond.elim Or.inl (fun h => Or.inr (Or.inr h))),
      fun _ hSel hNotP => (pSelective_not_closed_under_join_of_not_inP hSel hNotP).2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.PSelectiveSelman79Atlas
