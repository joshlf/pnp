/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedClassRefutationAndKernelCore
import PNP.Fortune79CoSparseImpliesPEqNPTheorem
import PNP.GJS76SimplifiedNPCompleteTheorem
import PNP.OgiwaraWatanabePeqNPTheorem
import PNP.PolyTimeTransducerBridge

/-!
# Clocked Fortune (`1979`) Tree-Pruning `SAT` Compiler, Non-Collapsed World, and `GJS76` Bridge

This module repairs the unclocked `PolyManyOneRed`, `PolyCNFDeciderCert`, and
`Fortune79ComplexityWorld` carriers of Steven Fortune's theorem (*SIAM J. Comput.* **8**(3):431–433,
1979, `10.1137/0208034`) together with a clocked `InBM_NP` bridge for Garey–Johnson–Stockmeyer
(`1976`, `PNP.GJS76SimplifiedNPCompleteTheorem`) with zero tracked edits:

1. **Clocked `InBM_NP` Verifier Lift & Closure (`Section 1`):**
   - Establishes `inBM_NP_of_corePolyTimeVerifier` (lifting any `CorePolyTimeFn` `(x, u)`-packet
     verifier simultaneously to `ClockedAlternationCore.InBM_NP` and `UniversalMachineNKt.InBM_NP`)
     and downward closure under `ClockedPolyManyOneReduces`.
2. **`CorePolyTimeFn` Prefix-Free `CNF` Codec & `satWordCNF ∈ InBM_NP` (`Section 2`):**
   - Builds reusable bounded-loop parsers `decNatOptW` and `decListOptW` in `CorePolyTimeFn`,
     compiles `Fortune79.encCNF` / `decCNF` / `isWellFormedCNF` / `evalCNF`, and proves
     `satWordCNF_inBM_NP`.
3. **`CorePolyTimeFn` Tseitin `SAT` Compiler & Cook–Levin `NP`-Completeness (`Section 3`):**
   - Compiles Polish-prefix `SATCertificate.Formula` encodings into equisatisfiable `CNFFormula`
     encodings via a two-pass Reverse-Polish Tseitin transform `satWordToCNFWord` in
     `CorePolyTimeFn`, proving `satWordCNF_clocked_np_complete`.
4. **Compiled `fortuneDecideSAT`, Non-Collapsed `ClockedFortune79World`, & Re-Anchored Theorems
   (`Section 4`):**
   - Compiles `fortuneDecideSAT` via `CorePolyTimeFn` bounded-loop combinators, instantiates
     `bmClockedFortune79World` on `(InBM_P, InBM_NP, InBM_coNP)`, refutes singleton reduction
     collapse via a non-`InBM_P` diagonal witness, and re-anchors Fortune's sparse, co-sparse, and
     tally collapse theorems.
5. **Lightweight `GJS76` Clocked `InBM_NP` Bridge (`Section 5`):**
   - Pairs `GJS76.NPVerifier` with `CorePolyTimeFn` packet evaluation (`ClockedGJS76NPVerifier`),
     proves `clockedGJS76NPVerifier_implies_inBM_NP`, and places `threeSATLang`, `max2SATLang`,
     `simpleMaxCutLang`, `cubicVCLang`, and `cubicIndSetLang` into `InBM_NP`.
-/

set_option autoImplicit false

namespace PNP.ClockedFortune79RepairCore

open PNP.FiniteSearch (Formula Assignment Satisfiable)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.YapThirdLevelCollapseCore (core_headD_false core_isPairWord)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj decodeWordList
  decodeWordList_nil decodeWordList_pairWord decodeWordList_encodeWordList
  length_decodeWordList_le encodeWordList_decodeWordList_length_le
  core_foldWordList core_foldWordList_add core_loopN_bounded
  revWordListW revWordListW_eq revWordListW_encodeWordList revWordListW_length_le core_revWordListW
  appendWordListW appendWordListW_encodeWordList core_appendWordListW
  mapWordListW mapWordListW_encodeWordList core_mapWordListW
  filterWordListW filterWordListW_encodeWordList filterWordListW_length_le core_filterWordListW
  flatMapWordListW flatMapWordListW_encodeWordList core_flatMapWordListW
  anyWordListW anyWordListW_encodeWordList core_anyWordListW
  containsWordListW containsWordListW_encodeWordList core_containsWordListW
  countWordListW countWordListW_eq core_countWordListW
  findWordListW findWordListW_encodeWordList core_findWordListW
  tailWordListW tailWordListW_encodeWordList core_tailWordListW
  rangeUnaryW rangeUnaryW_eq core_rangeUnaryW
  getElemUnaryW getElemUnaryW_encodeWordList core_getElemUnaryW
  dropUnaryW dropUnaryW_eq dropUnaryW_length_le core_dropUnaryW
  takeUnaryW takeUnaryW_eq takeUnaryW_length_le core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW
  unaryMulNat core_unaryMulNat unaryPowNat core_unaryPowNat)
open PNP.Fortune79 (PolyBound Literal Clause CNFFormula WellFormedCNF isWellFormedCNF
  isWellFormedCNF_iff evalLiteral evalClause evalCNF IsSat IsUnsat isUnsat_iff_not_isSat
  clauseSatByVar0 shiftClause restrictVar0 encNat decNat decNat_encNat_append encNat_length
  encLiteral decLiteral decLiteral_encLiteral_append encList decListN decList
  decList_encList_append encCNF decCNF decCNF_encCNF cnfSize numVars_lt_cnfSize
  cnfSize_restrictVar0_le satWordCNF unsatWordCNF satWordCNF_encCNF_iff unsatWordCNF_encCNF_iff
  langCompl langCompl_involutive IsSparse IsPolySparse IsCoSparse IsPolyCoSparse IsTally
  isTally_isPolySparse expandFrontier dedupByLabel dedupByLabelCapped
  dedupByLabelCapped_eq_dedupByLabel dedupByLabelCapped_overflow_iff
  fortune79_frontier_card_le_sparse_plus_one fortuneLoopWithCost fortuneDecideSAT
  fortune79_sat_decider_correct)
open PNP.ClockedClassRefutationAndKernelCore

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Clocked `InBM_NP` Verifier Lift & Closure -/

section ClockedBMNPBridge
private theorem nat_repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (nat_repeat_succ_inner f n x)
private theorem core_not_bool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl
private theorem core_and_bool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl
private theorem core_or_bool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl
private theorem core_unaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryWord (f u).length) :=
  (core_unaryMulNat 1 hf).of_eq fun u => by simp [unaryMulNat]
private theorem core_polyUnary {nFn : Word → Word} (c k : Nat) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => unaryWord (c * ((nFn u).length + 1) ^ k)) :=
  (core_unaryMulNat c (core_unaryPowNat k (core_consBit_of hn true))).of_eq fun u => by
    simp [unaryMulNat, unaryPowNat, unaryWord]
private theorem core_lenEqBool {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [(f u).length == (g u).length]) :=
  (core_eq (core_unaryLen hf) (core_unaryLen hg)).of_eq fun u => by
    by_cases h : (f u).length = (g u).length
    · simp [unaryWord, h]
    · have hne : unaryWord (f u).length ≠ unaryWord (g u).length := fun he => h (unaryWord_inj he)
      simp [beq_false_of_ne h, beq_false_of_ne hne]
private def fixedWitLen (c k n : Nat) : Nat :=
  (2 * c + 2) * (n + 1) ^ k
private theorem two_mul_add_two_le_fixedWitLen (c k n : Nat) {uLen : Nat}
    (hu : uLen ≤ c * (n + 1) ^ k) : 2 * uLen + 2 ≤ fixedWitLen c k n := by
  unfold fixedWitLen
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have h2 : 2 * uLen ≤ 2 * c * (n + 1) ^ k := by
    calc 2 * uLen ≤ 2 * (c * (n + 1) ^ k) := Nat.mul_le_mul_left 2 hu
      _ = 2 * c * (n + 1) ^ k := by ring
  rw [Nat.add_mul]; have := Nat.mul_le_mul_left 2 h1; omega
private theorem fixedWitLen_strictMono (c k : Nat) {n₁ n₂ : Nat} (hlt : n₁ < n₂) :
    n₁ + fixedWitLen c k n₁ < n₂ + fixedWitLen c k n₂ := by
  unfold fixedWitLen
  have hp : (n₁ + 1) ^ k ≤ (n₂ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hm := Nat.mul_le_mul_left (2 * c + 2) hp
  omega
private theorem fixedWitLen_inj (c k : Nat) {n₁ n₂ : Nat}
    (h : n₁ + fixedWitLen c k n₁ = n₂ + fixedWitLen c k n₂) : n₁ = n₂ := by
  rcases Nat.lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (fixedWitLen_strictMono c k hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_gt (fixedWitLen_strictMono c k hgt))
private def findSplitW (c k : Nat) (z : Word) : Word :=
  findWordListW (fun nU ctx => nU.length + fixedWitLen c k nU.length == ctx.length)
    (rangeUnaryW (true :: unaryWord z.length)) z
private theorem core_findSplitW (c k : Nat) : CorePolyTimeFn (findSplitW c k) := by
  have hp : CorePolyTimeFn (fun q : Word =>
      [(fstWord q).length + fixedWitLen c k (fstWord q).length == (sndWord q).length]) :=
    (core_lenEqBool
      (core_append (core_unaryLen core_fst) (core_polyUnary (2 * c + 2) k core_fst))
      core_snd).of_eq fun q => by simp [fixedWitLen]
  exact core_findWordListW
    (core_rangeUnaryW (core_consBit_of (core_unaryLen core_id) true)) core_id hp
private theorem findSplitW_eq_of_sum (c k : Nat) (z : Word) {n : Nat}
    (hsum : n + fixedWitLen c k n = z.length) :
    findSplitW c k z = pairWord [true] (unaryWord n) := by
  unfold findSplitW
  rw [rangeUnaryW_eq, findWordListW_encodeWordList]
  have hlen : (true :: unaryWord z.length).length = z.length + 1 := by simp
  rw [hlen]
  have hn_lt : n < z.length + 1 := by omega
  have hfind : ((List.range (z.length + 1)).map unaryWord).find?
      (fun nU => nU.length + fixedWitLen c k nU.length == z.length) = some (unaryWord n) := by
    rw [List.find?_map]
    have hmem : n ∈ List.range (z.length + 1) := List.mem_range.mpr hn_lt
    let pred : Nat → Bool := fun m => (unaryWord m).length + fixedWitLen c k (unaryWord m).length == z.length
    change Option.map unaryWord ((List.range (z.length + 1)).find? pred) = some (unaryWord n)
    have hsat : pred n = true := by dsimp only [pred]; simp [hsum]
    cases hf : (List.range (z.length + 1)).find? pred with
    | none =>
        have hfalse := List.find?_eq_none.mp hf n hmem
        rw [hsat] at hfalse; simp at hfalse
    | some m =>
        have hm_sat := List.find?_some hf
        dsimp only [pred] at hm_sat
        simp only [unaryWord_length, beq_iff_eq] at hm_sat
        have hmn : m = n := fixedWitLen_inj c k (hm_sat.trans hsum.symm)
        simp [hmn]
  rw [hfind]
private theorem bm_evaluate_mono {p : PNP.BinaryMachine.Program} {w : Word}
    {f₁ f₂ : Nat} {b : Bool} (hle : f₁ ≤ f₂)
    (h : PNP.BinaryMachine.evaluate p w f₁ = some b) :
    PNP.BinaryMachine.evaluate p w f₂ = some b := by
  obtain ⟨t, ht, fin, he, ho⟩ := (PNP.BinaryMachine.evaluate_spec p w f₁ b).mp h
  exact (PNP.BinaryMachine.evaluate_spec p w f₂ b).mpr ⟨t, le_trans ht hle, fin, he, ho⟩

/-- **Universal `CorePolyTimeFn` Verifier Lift (`inBM_NP_of_corePolyTimeVerifier`):**
Any language `L` characterized by a witness predicate `check : Word → Word → Bool` with
`CorePolyTimeFn (fun pkt => [check (fstWord pkt) (sndWord pkt)])` and polynomial witness bound
`|u| ≤ c * (|x| + 1) ^ k` belongs simultaneously to `ClockedAlternationCore.InBM_NP L` and
`UniversalMachineNKt.InBM_NP L`. -/
theorem inBM_NP_of_corePolyTimeVerifier {L : Word → Bool} {check : Word → Word → Bool}
    (c k : Nat)
    (hcore : CorePolyTimeFn (fun pkt => [check (fstWord pkt) (sndWord pkt)]))
    (hspec : ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c * (x.length + 1) ^ k ∧ check x u = true) :
    PNP.ClockedAlternationCore.InBM_NP L ∧ PNP.UniversalMachineNKt.InBM_NP L := by
  have hAlt : PNP.ClockedAlternationCore.InBM_NP L := by
    obtain ⟨p, ct, kt, hp⟩ := (corePolyTimeBool_iff_inBM_P
      (fun pkt => check (fstWord pkt) (sndWord pkt))).mp hcore
    refine ⟨p, c, k, ct, kt, fun x => ?_⟩
    rw [hspec x]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have hpair : PNP.ClockedAlternationCore.bmTuple2 x u = pairWord x u := rfl
    have hev := hp (PNP.ClockedAlternationCore.bmTuple2 x u)
    dsimp only at hev ⊢
    rw [hpair, fstWord_pairWord, sndWord_pairWord] at hev
    rw [hpair, hev]; simp
  refine ⟨hAlt, ?_⟩
  let flatCheck : Word → Bool := fun z =>
    let sp := findSplitW c k z
    if (fstWord sp).headD false then
      let nU := sndWord sp
      let x := takeUnaryW nU z
      let w := dropUnaryW nU z
      isPairWord w && unaryLeW (unaryWord (fstWord w).length) (unaryWord (c * (nU.length + 1) ^ k)) &&
        check x (fstWord w)
    else false
  have hsp := core_findSplitW c k
  have hnU := core_snd_of hsp
  have hx := core_takeUnaryW hnU core_id
  have hw := core_dropUnaryW hnU core_id
  have hchk_core : CorePolyTimeFn (fun z =>
      [check (takeUnaryW (sndWord (findSplitW c k z)) z)
        (fstWord (dropUnaryW (sndWord (findSplitW c k z)) z))]) :=
    (core_comp hcore (core_pair hx (core_fst_of hw))).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hflat_core : CorePolyTimeFn (fun z => [flatCheck z]) :=
    (core_iteBool (core_headD_false (core_fst_of hsp))
      (core_and_bool
        (core_and_bool (core_isPairWord hw)
          (core_unaryLeW (core_unaryLen (core_fst_of hw)) (core_polyUnary c k hnU)))
        hchk_core)
      (core_const [false])).of_eq fun z => by
      dsimp only [flatCheck]; cases (fstWord (findSplitW c k z)).headD false <;> rfl
  obtain ⟨pU, ctU, ktU, hpU⟩ := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP flatCheck).mp
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton flatCheck).mpr hflat_core)
  refine (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr
    ⟨pU, 2 * c + 2, k, ctU * (2 * c + 3) ^ ktU, (k + 1) * ktU, fun x => ?_⟩
  have hclk : ∀ w : Word, w.length = fixedWitLen c k x.length →
      ctU * ((x ++ w).length + 1) ^ ktU ≤
        (ctU * (2 * c + 3) ^ ktU) * (x.length + 1) ^ ((k + 1) * ktU) := fun w hw => by
    have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1k : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ hn1
    have hlen : (x ++ w).length + 1 ≤ (2 * c + 3) * (x.length + 1) ^ (k + 1) := by
      rw [List.length_append, hw, Nat.pow_succ]; unfold fixedWitLen
      have hterm1 : x.length + 1 ≤ (x.length + 1) ^ k * (x.length + 1) := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (x.length + 1) h1k
      have hterm2 : (2 * c + 2) * (x.length + 1) ^ k ≤
          (2 * c + 2) * ((x.length + 1) ^ k * (x.length + 1)) :=
        Nat.mul_le_mul_left (2 * c + 2) (Nat.le_mul_of_pos_right _ hn1)
      calc x.length + (2 * c + 2) * (x.length + 1) ^ k + 1
          = (x.length + 1) + (2 * c + 2) * (x.length + 1) ^ k := by omega
        _ ≤ (x.length + 1) ^ k * (x.length + 1) +
              (2 * c + 2) * ((x.length + 1) ^ k * (x.length + 1)) :=
            Nat.add_le_add hterm1 hterm2
        _ = (2 * c + 3) * ((x.length + 1) ^ k * (x.length + 1)) := by ring
    calc ctU * ((x ++ w).length + 1) ^ ktU
        ≤ ctU * ((2 * c + 3) * (x.length + 1) ^ (k + 1)) ^ ktU :=
          Nat.mul_le_mul_left ctU (Nat.pow_le_pow_left hlen ktU)
      _ = (ctU * (2 * c + 3) ^ ktU) * (x.length + 1) ^ ((k + 1) * ktU) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  rw [hspec x]
  constructor
  · rintro ⟨u, hu, hchk⟩
    have hfw := two_mul_add_two_le_fixedWitLen c k x.length hu
    let pad := List.replicate (fixedWitLen c k x.length - 2 * u.length - 1) false
    let w := pairWord u pad
    have hw_len : w.length = fixedWitLen c k x.length := by
      dsimp only [w, pad]; rw [pairWord_length, List.length_replicate]; omega
    refine ⟨w, hw_len, ?_⟩
    have hev := bm_evaluate_mono (hclk w hw_len) (hpU (x ++ w))
    have hsp_eq : findSplitW c k (x ++ w) = pairWord [true] (unaryWord x.length) :=
      findSplitW_eq_of_sum c k (x ++ w) (by rw [List.length_append, hw_len])
    have hfc : flatCheck (x ++ w) = true := by
      dsimp only [flatCheck]; rw [hsp_eq]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
        takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, List.take_left, List.drop_left]
      dsimp only [w]
      simp [isPairWord_pairWord, fstWord_pairWord, hu, hchk]
    rwa [hfc] at hev
  · rintro ⟨w, hw_len, hev⟩
    have hev0 := hpU (x ++ w)
    have hsame := bm_evaluate_mono (hclk w hw_len) hev0
    rw [hev] at hsame
    have hfc : flatCheck (x ++ w) = true := (Option.some.inj hsame).symm
    have hsp_eq : findSplitW c k (x ++ w) = pairWord [true] (unaryWord x.length) :=
      findSplitW_eq_of_sum c k (x ++ w) (by rw [List.length_append, hw_len]; rfl)
    dsimp only [flatCheck] at hfc
    rw [hsp_eq] at hfc
    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
      takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, List.take_left, List.drop_left,
      Bool.and_eq_true, unaryLeW_eq, decide_eq_true_eq] at hfc
    exact ⟨fstWord w, hfc.1.2, hfc.2⟩

/-- Downward closure of `UniversalMachineNKt.InBM_NP` under `ClockedPolyManyOneReduces`. -/
theorem inBM_NP_closed_clockedPolyManyOneRed {L₁ L₂ : Word → Bool}
    (hRed : ClockedPolyManyOneReduces L₁ L₂)
    (h₂ : PNP.UniversalMachineNKt.InBM_NP L₂) :
    PNP.UniversalMachineNKt.InBM_NP L₁ := by
  rcases hRed with ⟨R⟩
  exact PNP.PolyTimeTransducerBridge.inBM_NP_of_corePolyTimeReduces R.map
    ((corePolyTimeFn_iff_bmPolyTimeFn R.map).mpr R.computable) R.correct h₂

/-- Downward closure of `InBM_coNP` under `ClockedPolyManyOneReduces`. -/
theorem inBM_coNP_closed_clockedPolyManyOneRed {L₁ L₂ : Word → Bool}
    (hRed : ClockedPolyManyOneReduces L₁ L₂) (h₂ : InBM_coNP L₂) : InBM_coNP L₁ := by
  rcases hRed with ⟨R⟩
  exact inBM_NP_closed_clockedPolyManyOneRed ⟨R.compl⟩ h₂

end ClockedBMNPBridge

/-! ## Section 2: `CorePolyTimeFn` Prefix-Free `CNF` Codec & `satWordCNF ∈ InBM_NP` -/

section CorePolyCNFCodec
private def decNatStepW (st : Word) : Word :=
  if (fstWord st).headD false then st
  else
    let uVal := fstWord (sndWord st)
    let rem := sndWord (sndWord st)
    if rem.isEmpty then st
    else if rem.headD false then
      pairWord [false] (pairWord (true :: uVal) rem.tail)
    else
      pairWord [true] (pairWord uVal rem.tail)
private def decNatOptW (w : Word) : Word :=
  let res := Nat.repeat decNatStepW w.length (pairWord [false] (pairWord [] w))
  if (fstWord res).headD false then res else pairWord [false] []
private theorem repeat_decNatStepW_done (uVal rem : Word) :
    ∀ s : Nat, Nat.repeat decNatStepW s (pairWord [true] (pairWord uVal rem)) =
      pairWord [true] (pairWord uVal rem)
  | 0 => rfl
  | s + 1 => by
      change decNatStepW (Nat.repeat decNatStepW s (pairWord [true] (pairWord uVal rem))) = _
      rw [repeat_decNatStepW_done uVal rem s]
      simp [decNatStepW, fstWord_pairWord]
private theorem repeat_decNatStepW_nil (acc : Nat) :
    ∀ s : Nat, Nat.repeat decNatStepW s (pairWord [false] (pairWord (unaryWord acc) [])) =
      pairWord [false] (pairWord (unaryWord acc) [])
  | 0 => rfl
  | s + 1 => by
      change decNatStepW (Nat.repeat decNatStepW s _) = _
      rw [repeat_decNatStepW_nil acc s]; simp [decNatStepW, fstWord_pairWord, sndWord_pairWord]
private theorem repeat_decNatStepW_spec :
    ∀ (rem : Word) (s : Nat) (acc : Nat), rem.length ≤ s →
      let res := Nat.repeat decNatStepW s (pairWord [false] (pairWord (unaryWord acc) rem))
      match decNat rem with
      | some (m, r) => res = pairWord [true] (pairWord (unaryWord (acc + m)) r)
      | none => (fstWord res).headD false = false
  | [], s, acc, _ => by
      dsimp only [decNat]; rw [repeat_decNatStepW_nil]; simp [fstWord_pairWord]
  | false :: rs, s + 1, acc, _ => by
      rw [nat_repeat_succ_inner]
      have h1 : decNatStepW (pairWord [false] (pairWord (unaryWord acc) (false :: rs))) =
          pairWord [true] (pairWord (unaryWord acc) rs) := by
        simp [decNatStepW, fstWord_pairWord, sndWord_pairWord]
      dsimp only [decNat]
      rw [h1, repeat_decNatStepW_done, Nat.add_zero]
  | true :: rs, s + 1, acc, hle => by
      rw [nat_repeat_succ_inner]
      have h1 : decNatStepW (pairWord [false] (pairWord (unaryWord acc) (true :: rs))) =
          pairWord [false] (pairWord (unaryWord (acc + 1)) rs) := by
        simp [decNatStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
      have ih := repeat_decNatStepW_spec rs s (acc + 1) (by simp at hle; omega)
      dsimp only at ih ⊢
      rw [h1]
      unfold decNat
      cases hd : decNat rs with
      | none => simpa [hd] using ih
      | some p =>
          rcases p with ⟨m, r⟩
          rw [hd] at ih; dsimp only at ih ⊢
          rw [ih]
          exact congrArg (fun k => pairWord [true] (pairWord (unaryWord k) r)) (by omega)
  | _ :: _, 0, _, hle => by simp at hle
private theorem decNatOptW_spec (w : Word) :
    decNatOptW w =
      match decNat w with
      | some (n, r) => pairWord [true] (pairWord (unaryWord n) r)
      | none => pairWord [false] [] := by
  unfold decNatOptW
  have h := repeat_decNatStepW_spec w w.length 0 le_rfl
  dsimp only [unaryWord, List.replicate] at h ⊢
  cases hd : decNat w with
  | none =>
      rw [hd] at h; dsimp only at h
      rw [h]; simp
  | some p =>
      rcases p with ⟨n, r⟩
      rw [hd] at h; dsimp only at h
      rw [Nat.zero_add] at h
      rw [h]; simp [fstWord_pairWord]
private theorem decNat_len_drop {w r : Word} {n : Nat} (h : decNat w = some (n, r)) :
    w.length = n + 1 + r.length := by
  induction w generalizing n r with
  | nil => simp [decNat] at h
  | cons b ws ih =>
      cases b
      · simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp; omega
      · simp only [decNat] at h
        cases hd : decNat ws with
        | none => simp [hd] at h
        | some p =>
            rcases p with ⟨m, r'⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ihm := ih hd; simp; omega
private theorem core_decNatOptW {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => decNatOptW (fw u)) := by
  rcases hw with ⟨ww⟩
  have hst := core_fst_of core_snd
  have huV := core_fst_of (core_snd_of hst); have hrem := core_snd_of (core_snd_of hst)
  have hstep : CorePolyTimeFn (fun p => decNatStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_headD_false (core_fst_of hst)) hst
      (core_iteBool (core_isNil_of hrem) hst
        (core_iteBool (core_headD_false hrem)
          (core_pair (core_const [false]) (core_pair (core_consBit_of huV true) (core_tailW_of hrem)))
          (core_pair (core_const [true]) (core_pair huV (core_tailW_of hrem)))))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded fw
    (fun u => pairWord [false] (pairWord [] (fw u))) (fun st _ => decNatStepW st)
    ⟨ww⟩ (core_pair (core_const [false]) (core_pair (core_const []) ⟨ww⟩)) hstep
    (fun u st => ∃ flag uV rem, st = pairWord flag (pairWord uV rem) ∧
      flag.length = 1 ∧ uV.length + rem.length ≤ (fw u).length)
    (2 * ww.coeff + 6) ww.deg
    (fun u => ⟨[false], [], fw u, rfl, rfl, by simp⟩)
    (fun u st ⟨flag, uV, rem, hst_eq, hfl, hsum⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfw := ww.len_le u
      have hbd : (pairWord flag (pairWord uV rem)).length ≤
          (2 * ww.coeff + 6) * (u.length + 1) ^ ww.deg := by
        rw [pairWord_length, pairWord_length, hfl]
        have hlin : 2 * 1 + (2 * uV.length + rem.length + 1) + 1 ≤ 2 * (fw u).length + 6 := by
          omega
        calc _ ≤ 2 * (fw u).length + 6 := hlin
          _ ≤ 2 * (ww.coeff * (u.length + 1) ^ ww.deg) + 6 * (u.length + 1) ^ ww.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 hfw) (Nat.le_mul_of_pos_right 6 h1)
          _ = (2 * ww.coeff + 6) * (u.length + 1) ^ ww.deg := by ring
      refine ⟨hbd, ?_⟩
      unfold decNatStepW
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hf : flag.headD false = true
      · simp only [hf, ↓reduceIte]; exact ⟨flag, uV, rem, rfl, hfl, hsum⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases rem with
        | nil => exact ⟨flag, uV, [], rfl, hfl, hsum⟩
        | cons b rs =>
            cases b
            · exact ⟨[true], uV, rs, rfl, rfl, by simp at hsum; omega⟩
            · exact ⟨[false], true :: uV, rs, rfl, rfl, by simp at hsum ⊢; omega⟩)
  exact (core_iteBool (core_headD_false (core_fst_of hloop)) hloop
    (core_const (pairWord [false] []))).of_eq fun _ => rfl
private def decListStepW (decItemW : Word → Word) (st : Word) : Word :=
  if !(fstWord st).headD false then pairWord [false] []
  else
    let revAcc := fstWord (sndWord st)
    let rem := sndWord (sndWord st)
    let it := decItemW rem
    if !(fstWord it).headD false then pairWord [false] []
    else
      pairWord [true] (pairWord (pairWord (fstWord (sndWord it)) revAcc) (sndWord (sndWord it)))
private def decListOptW (decItemW : Word → Word) (w : Word) : Word :=
  let p0 := decNatOptW w
  if !(fstWord p0).headD false then pairWord [false] []
  else
    let kU := fstWord (sndWord p0)
    let r0 := sndWord (sndWord p0)
    let res := Nat.repeat (decListStepW decItemW) kU.length
      (pairWord [true] (pairWord [] r0))
    if (fstWord res).headD false then
      pairWord [true] (pairWord (revWordListW (fstWord (sndWord res))) (sndWord (sndWord res)))
    else pairWord [false] []
private theorem repeat_decListStepW_fail (decItemW : Word → Word) :
    ∀ s : Nat, Nat.repeat (decListStepW decItemW) s (pairWord [false] []) = pairWord [false] []
  | 0 => rfl
  | s + 1 => by
      change decListStepW decItemW (Nat.repeat (decListStepW decItemW) s (pairWord [false] [])) = _
      rw [repeat_decListStepW_fail decItemW s]
      simp [decListStepW, fstWord_pairWord]
private theorem repeat_decListStepW_spec {α : Type} (decItem : Word → Option (α × Word))
    (encVal : α → Word) (decItemW : Word → Word)
    (hItem : ∀ w, decItemW w = match decItem w with
      | some (a, r) => pairWord [true] (pairWord (encVal a) r)
      | none => pairWord [false] []) :
    ∀ (k : Nat) (revItems : List Word) (rem : Word), Nat.repeat (decListStepW decItemW) k
        (pairWord [true] (pairWord (encodeWordList revItems) rem)) =
      match decListN decItem k rem with
      | some (xs, r) =>
          pairWord [true] (pairWord (encodeWordList ((xs.map encVal).reverse ++ revItems)) r)
      | none => pairWord [false] []
  | 0, revItems, rem => by dsimp only [Nat.repeat, decListN]; simp
  | k + 1, revItems, rem => by
      rw [nat_repeat_succ_inner]
      unfold decListN
      cases hd : decItem rem with
      | none =>
          dsimp only
          have hstep : decListStepW decItemW
              (pairWord [true] (pairWord (encodeWordList revItems) rem)) = pairWord [false] [] := by
            simp [decListStepW, fstWord_pairWord, sndWord_pairWord, hItem rem, hd]
          rw [hstep, repeat_decListStepW_fail]
      | some p =>
          rcases p with ⟨a, r1⟩
          dsimp only
          have hstep : decListStepW decItemW
              (pairWord [true] (pairWord (encodeWordList revItems) rem)) =
              pairWord [true] (pairWord (encodeWordList (encVal a :: revItems)) r1) := by
            simp [decListStepW, fstWord_pairWord, sndWord_pairWord, hItem rem, hd, encodeWordList]
          rw [hstep, repeat_decListStepW_spec decItem encVal decItemW hItem k
            (encVal a :: revItems) r1]
          cases decListN decItem k r1 with
          | none => rfl
          | some q =>
              rcases q with ⟨xs, r2⟩
              dsimp only
              simp [List.reverse_cons, List.append_assoc]
private theorem decListOptW_spec {α : Type} (decItem : Word → Option (α × Word))
    (encVal : α → Word) (decItemW : Word → Word)
    (hItem : ∀ w, decItemW w = match decItem w with
      | some (a, r) => pairWord [true] (pairWord (encVal a) r)
      | none => pairWord [false] [])
    (w : Word) :
    decListOptW decItemW w =
      match decList decItem w with
      | some (xs, r) => pairWord [true] (pairWord (encodeWordList (xs.map encVal)) r)
      | none => pairWord [false] [] := by
  unfold decListOptW decList
  rw [decNatOptW_spec]
  cases decNat w with
  | none => simp [fstWord_pairWord]
  | some p =>
      rcases p with ⟨k, r0⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, unaryWord_length]
      have h := repeat_decListStepW_spec decItem encVal decItemW hItem k [] r0
      dsimp only [encodeWordList] at h
      rw [h]
      cases decListN decItem k r0 with
      | none => simp [fstWord_pairWord]
      | some q =>
          rcases q with ⟨xs, r⟩
          simp [fstWord_pairWord, sndWord_pairWord, List.append_nil, revWordListW_encodeWordList,
            List.reverse_reverse]
private theorem decList_size_telescope {α : Type} (decItem : Word → Option (α × Word))
    (encVal : α → Word) (cItem : Nat)
    (hDrop : ∀ w a r, decItem w = some (a, r) →
      r.length + 1 ≤ w.length ∧ (encVal a).length ≤ cItem * (w.length - r.length)) :
    ∀ {w : Word} {xs : List α} {r : Word}, decList decItem w = some (xs, r) →
      r.length + 1 ≤ w.length ∧
      (encodeWordList (xs.map encVal)).length ≤ (2 * cItem + 1) * (w.length - r.length) := by
  have hN : ∀ (k : Nat) (rem : Word) {xs : List α} {r : Word}, decListN decItem k rem = some (xs, r) →
      r.length ≤ rem.length ∧
      (encodeWordList (xs.map encVal)).length ≤ (2 * cItem + 1) * (rem.length - r.length) := by
    intro k; induction k with
    | zero =>
        intro rem xs r h; simp only [decListN, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp [encodeWordList]
    | succ k ih =>
        intro rem xs r h; simp only [decListN] at h
        cases hd : decItem rem with
        | none => simp [hd] at h
        | some p =>
            rcases p with ⟨a, r1⟩; simp only [hd] at h
            cases hdN : decListN decItem k r1 with
            | none => simp [hdN] at h
            | some q =>
                rcases q with ⟨ys, r2⟩; simp only [hdN, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hdr1, hva⟩ := hDrop rem a r1 hd
                obtain ⟨hdr2, ih_len⟩ := ih r1 hdN
                refine ⟨by omega, ?_⟩
                simp only [List.map_cons, encodeWordList, pairWord_length]
                have hstep : 2 * (encVal a).length + 1 ≤ (2 * cItem + 1) * (rem.length - r1.length) := by
                  have hmul := Nat.mul_le_mul_left 2 hva
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
                have hsplit : (2 * cItem + 1) * (rem.length - r1.length) +
                    (2 * cItem + 1) * (r1.length - r2.length) =
                    (2 * cItem + 1) * (rem.length - r2.length) := by
                  rw [← Nat.mul_add, show rem.length - r1.length + (r1.length - r2.length) =
                    rem.length - r2.length by omega]
                omega
  intro w xs r h; unfold decList at h
  cases hd0 : decNat w with
  | none => simp [hd0] at h
  | some p =>
      rcases p with ⟨k, r0⟩; simp only [hd0] at h
      have hw0 := decNat_len_drop hd0
      obtain ⟨hr_le, hlen⟩ := hN k r0 h
      refine ⟨by omega, le_trans hlen (Nat.mul_le_mul_left _ (by omega))⟩
private theorem core_decListOptW {α : Type} (decItem : Word → Option (α × Word))
    (encVal : α → Word) (decItemW : Word → Word) (cItem : Nat)
    (hCoreItem : CorePolyTimeFn decItemW)
    (hItem : ∀ w, decItemW w = match decItem w with
      | some (a, r) => pairWord [true] (pairWord (encVal a) r)
      | none => pairWord [false] [])
    (hDrop : ∀ w a r, decItem w = some (a, r) →
      r.length + 1 ≤ w.length ∧ (encVal a).length ≤ cItem * (w.length - r.length))
    {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => decListOptW decItemW (fw u)) := by
  rcases hw with ⟨ww⟩
  have hp0 := core_decNatOptW ⟨ww⟩
  have hkU := core_fst_of (core_snd_of hp0)
  have hr0 := core_snd_of (core_snd_of hp0)
  have hst := core_fst_of core_snd
  have hrevA := core_fst_of (core_snd_of hst); have hrem := core_snd_of (core_snd_of hst)
  have hit := core_comp hCoreItem hrem
  have hstep : CorePolyTimeFn (fun p => decListStepW decItemW (fstWord (sndWord p))) :=
    (core_iteBool (core_not_bool (core_headD_false (core_fst_of hst)))
      (core_const (pairWord [false] []))
      (core_iteBool (core_not_bool (core_headD_false (core_fst_of hit)))
        (core_const (pairWord [false] []))
        (core_pair (core_const [true])
          (core_pair (core_pair (core_fst_of (core_snd_of hit)) hrevA)
            (core_snd_of (core_snd_of hit)))))).of_eq fun _ => rfl
  let M := 2 * cItem + 1
  have hloop := @core_loopN_bounded (fun u => fstWord (sndWord (decNatOptW (fw u))))
    (fun u => pairWord [true] (pairWord [] (sndWord (sndWord (decNatOptW (fw u))))))
    (fun st _ => decListStepW decItemW st)
    hkU (core_pair (core_const [true]) (core_pair (core_const []) hr0)) hstep
    (fun u st => st = pairWord [false] [] ∨ ∃ revA rem, st = pairWord [true] (pairWord revA rem) ∧
        revA.length + M * rem.length ≤ M * (fw u).length)
    (2 * M * ww.coeff + 8) ww.deg
    (fun u => Or.inr ⟨[], sndWord (sndWord (decNatOptW (fw u))), rfl, by
      have hle : (sndWord (sndWord (decNatOptW (fw u)))).length ≤ (fw u).length := by
        rw [decNatOptW_spec]
        cases hd : decNat (fw u) with
        | none =>
            change (sndWord (sndWord (pairWord [false] []))).length ≤ (fw u).length
            rw [sndWord_pairWord]
            have h0 : sndWord [] = [] := rfl
            rw [h0]; exact Nat.zero_le _
        | some p =>
            rcases p with ⟨n, r⟩; dsimp only
            have := decNat_len_drop hd
            simp only [sndWord_pairWord]; omega
      simpa using Nat.mul_le_mul_left M hle⟩)
    (fun u st hP => by
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfw := ww.len_le u
      rcases hP with rfl | ⟨revA, rem, rfl, hinv⟩
      · refine ⟨?_, Or.inl ?_⟩
        · rw [pairWord_length]; simp
          have : 3 ≤ (2 * M * ww.coeff + 8) * (u.length + 1) ^ ww.deg :=
            le_trans (by omega : 3 ≤ 2 * M * ww.coeff + 8) (Nat.le_mul_of_pos_right _ h1)
          exact this
        · simp [decListStepW, fstWord_pairWord]
      · have hbd : (pairWord [true] (pairWord revA rem)).length ≤
            (2 * M * ww.coeff + 8) * (u.length + 1) ^ ww.deg := by
          rw [pairWord_length, pairWord_length]; simp only [List.length_singleton]
          have hM1 : 1 ≤ M := by dsimp only [M]; omega
          have hremM : rem.length ≤ M * rem.length := Nat.le_mul_of_pos_left rem.length hM1
          have hlin : 2 * 1 + (2 * revA.length + rem.length + 1) + 1 ≤
              2 * (M * (fw u).length) + 8 := by omega
          calc _ ≤ 2 * (M * (fw u).length) + 8 := hlin
            _ ≤ (2 * M * ww.coeff) * (u.length + 1) ^ ww.deg + 8 * (u.length + 1) ^ ww.deg := by
                refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right 8 h1)
                calc 2 * (M * (fw u).length)
                    ≤ 2 * (M * (ww.coeff * (u.length + 1) ^ ww.deg)) :=
                      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M hfw)
                  _ = (2 * M * ww.coeff) * (u.length + 1) ^ ww.deg := by ring
            _ = (2 * M * ww.coeff + 8) * (u.length + 1) ^ ww.deg := by ring
        refine ⟨hbd, ?_⟩
        unfold decListStepW
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hItem rem]
        cases hd : decItem rem with
        | none =>
            dsimp only
            simp only [fstWord_pairWord, List.headD_cons, Bool.not_false, ↓reduceIte]
            exact Or.inl trivial
        | some p =>
            rcases p with ⟨a, r1⟩
            dsimp only
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hdr, hva⟩ := hDrop rem a r1 hd
            refine Or.inr ⟨pairWord (encVal a) revA, r1, rfl, ?_⟩
            rw [pairWord_length]
            have hstepM : 2 * (encVal a).length + 1 ≤ M * (rem.length - r1.length) := by
              have hm := Nat.mul_le_mul_left 2 hva
              dsimp only [M]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
            have hsplit : M * (rem.length - r1.length) + M * r1.length = M * rem.length := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega)
  exact (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp0)))
    (core_const (pairWord [false] []))
    (core_iteBool (core_headD_false (core_fst_of hloop))
      (core_pair (core_const [true])
        (core_pair (core_revWordListW (core_fst_of (core_snd_of hloop)))
          (core_snd_of (core_snd_of hloop))))
      (core_const (pairWord [false] [])))).of_eq fun _ => rfl

/-- Structured `Word` encoding of a `Fortune79.Literal`: `pairWord [ℓ.pos] (unaryWord ℓ.var)`. -/
def structLit (ℓ : Literal) : Word :=
  pairWord [ℓ.pos] (unaryWord ℓ.var)

/-- Structured `Word` encoding of a `Fortune79.Clause`. -/
def structClause (c : Clause) : Word :=
  encodeWordList (c.map structLit)

/-- Structured `Word` encoding of a `Fortune79.CNFFormula`. -/
def structCNF (φ : CNFFormula) : Word :=
  pairWord (unaryWord φ.numVars) (encodeWordList (φ.clauses.map structClause))
private def encLiteralW (litW : Word) : Word :=
  [(fstWord litW).headD false] ++ sndWord litW ++ [false]
private def concatWordListW (wsW : Word) : Word :=
  (decodeWordList (revWordListW wsW)).foldl (fun acc w => w ++ acc) []
private theorem concatWordListW_encodeWordList :
    ∀ ws : List Word, concatWordListW (encodeWordList ws) = ws.flatten := by
  have hfold : ∀ (ys : List Word) (acc : Word), ys.foldl (fun a w => w ++ a) acc = ys.reverse.flatten ++ acc := by
    intro ys; induction ys with
    | nil => intro acc; simp
    | cons y ys ih =>
        intro acc; simp only [List.foldl_cons, ih, List.reverse_cons, List.flatten_append,
          List.flatten_singleton, List.append_assoc]
  intro ws; unfold concatWordListW
  rw [revWordListW_encodeWordList, decodeWordList_encodeWordList, hfold, List.reverse_reverse, List.append_nil]
private theorem core_concatWordListW {xsFn : Word → Word} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => concatWordListW (xsFn u)) := by
  have hrev := core_revWordListW hxs
  rcases hrev with ⟨wr⟩
  exact core_foldWordList_add ⟨wr⟩ (core_const [])
    (core_append core_fst (core_fst_of core_snd))
    wr.coeff wr.deg fun u w acc hw => by
      rw [List.length_append]; have := wr.len_le u; omega
private theorem core_mapWordListW_auto {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun u => mapWordListW f (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hctx with ⟨wctx⟩; rcases hf with ⟨wf⟩
  let D := max wxs.deg wctx.deg
  refine core_mapWordListW ⟨wxs⟩ ⟨wctx⟩ ⟨wf⟩
    (wf.coeff * (2 * wxs.coeff + wctx.coeff + 2) ^ wf.deg) (D * wf.deg) fun u w hw => ?_
  have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1D : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow D _ hn
  have hxs_le : w.length ≤ wxs.coeff * (u.length + 1) ^ D :=
    le_trans hw (le_trans (wxs.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
  have hctx_le : (ctxFn u).length ≤ wctx.coeff * (u.length + 1) ^ D :=
    le_trans (wctx.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
  have hpair : (pairWord w (ctxFn u)).length + 1 ≤
      (2 * wxs.coeff + wctx.coeff + 2) * (u.length + 1) ^ D := by
    rw [pairWord_length, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  have hwf := wf.len_le (pairWord w (ctxFn u))
  simp only [fstWord_pairWord, sndWord_pairWord] at hwf
  calc (f w (ctxFn u)).length
      ≤ wf.coeff * ((pairWord w (ctxFn u)).length + 1) ^ wf.deg := hwf
    _ ≤ wf.coeff * ((2 * wxs.coeff + wctx.coeff + 2) * (u.length + 1) ^ D) ^ wf.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair _)
    _ = (wf.coeff * (2 * wxs.coeff + wctx.coeff + 2) ^ wf.deg) * (u.length + 1) ^ (D * wf.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring
private theorem core_flatMapWordListW_auto {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun u => flatMapWordListW f (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hctx with ⟨wctx⟩; rcases hf with ⟨wf⟩
  let D := max wxs.deg wctx.deg
  refine core_flatMapWordListW ⟨wxs⟩ ⟨wctx⟩ ⟨wf⟩
    (wf.coeff * (2 * wxs.coeff + wctx.coeff + 2) ^ wf.deg) (D * wf.deg) fun u w hw => ?_
  have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1D : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow D _ hn
  have hxs_le : w.length ≤ wxs.coeff * (u.length + 1) ^ D :=
    le_trans hw (le_trans (wxs.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
  have hctx_le : (ctxFn u).length ≤ wctx.coeff * (u.length + 1) ^ D :=
    le_trans (wctx.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
  have hpair : (pairWord w (ctxFn u)).length + 1 ≤
      (2 * wxs.coeff + wctx.coeff + 2) * (u.length + 1) ^ D := by
    rw [pairWord_length, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  have hwf := wf.len_le (pairWord w (ctxFn u))
  simp only [fstWord_pairWord, sndWord_pairWord] at hwf
  calc (f w (ctxFn u)).length
      ≤ wf.coeff * ((pairWord w (ctxFn u)).length + 1) ^ wf.deg := hwf
    _ ≤ wf.coeff * ((2 * wxs.coeff + wctx.coeff + 2) * (u.length + 1) ^ D) ^ wf.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair _)
    _ = (wf.coeff * (2 * wxs.coeff + wctx.coeff + 2) ^ wf.deg) * (u.length + 1) ^ (D * wf.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring
private def encClauseFastW (cW : Word) : Word :=
  countWordListW cW ++ [false] ++ concatWordListW (mapWordListW (fun lw _ => encLiteralW lw) cW [])

/-- Exact `CorePolyTimeFn` encoder reconstructing `Fortune79.encCNF φ` from `structCNF φ`. -/
def encStructCNFFastW (sφ : Word) : Word :=
  fstWord sφ ++ [false] ++ countWordListW (sndWord sφ) ++ [false] ++
    concatWordListW (mapWordListW (fun cw _ => encClauseFastW cw) (sndWord sφ) [])

/-- `encStructCNFFastW (structCNF φ) = encCNF φ` for every `φ : CNFFormula`. -/
theorem encStructCNFFastW_structCNF (φ : CNFFormula) :
    encStructCNFFastW (structCNF φ) = encCNF φ := by
  have hlit : ∀ ℓ : Literal, encLiteralW (structLit ℓ) = encLiteral ℓ := fun ℓ => by
    simp [encLiteralW, structLit, encLiteral, encNat, unaryWord, fstWord_pairWord, sndWord_pairWord]
  have hcl : ∀ c : Clause, encClauseFastW (structClause c) = encList encLiteral c := fun c => by
    unfold encClauseFastW structClause encList encNat
    rw [countWordListW_eq, decodeWordList_encodeWordList, List.length_map,
      mapWordListW_encodeWordList, List.map_map, concatWordListW_encodeWordList]
    have hmap : (c.map ((fun lw => encLiteralW lw) ∘ structLit)).flatten =
        c.flatMap encLiteral := by
      induction c with
      | nil => rfl
      | cons ℓ ls ih => simp [Function.comp, hlit ℓ, ih]
    rw [hmap]; simp [unaryWord, List.append_assoc]
  unfold encStructCNFFastW structCNF encCNF
  rw [fstWord_pairWord, sndWord_pairWord, countWordListW_eq, decodeWordList_encodeWordList,
    List.length_map, mapWordListW_encodeWordList, List.map_map, concatWordListW_encodeWordList]
  have hmapC : (φ.clauses.map ((fun cw => encClauseFastW cw) ∘ structClause)).flatten =
      φ.clauses.flatMap (encList encLiteral) := by
    induction φ.clauses with
    | nil => rfl
    | cons c cs ih => simp [Function.comp, hcl c, ih]
  rw [hmapC]; simp [encList, encNat, unaryWord, List.append_assoc]
private theorem core_encStructCNFFastW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => encStructCNFFastW (f u)) := by
  have hlit : CorePolyTimeFn (fun q => encLiteralW (fstWord q)) :=
    core_append
      (core_append (core_headD_false (core_fst_of core_fst)) (core_snd_of core_fst))
      (core_const [false])
  have hcl : CorePolyTimeFn (fun q => encClauseFastW (fstWord q)) :=
    core_append (core_append (core_countWordListW core_fst) (core_const [false]))
      (core_concatWordListW (core_mapWordListW_auto core_fst (core_const []) hlit))
  exact core_append
    (core_append
      (core_append (core_append (core_fst_of hf) (core_const [false]))
        (core_countWordListW (core_snd_of hf)))
      (core_const [false]))
    (core_concatWordListW (core_mapWordListW_auto (core_snd_of hf) (core_const []) hcl))
private def decLitOptW (w : Word) : Word :=
  if w.isEmpty then pairWord [false] []
  else
    let p := decNatOptW w.tail
    if (fstWord p).headD false then
      pairWord [true] (pairWord (pairWord [w.headD false] (fstWord (sndWord p)))
        (sndWord (sndWord p)))
    else pairWord [false] []
private theorem decLitOptW_spec (w : Word) :
    decLitOptW w = match decLiteral w with
      | some (ℓ, r) => pairWord [true] (pairWord (structLit ℓ) r)
      | none => pairWord [false] [] := by
  cases w with
  | nil => rfl
  | cons pos rest =>
      unfold decLitOptW decLiteral
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, decNatOptW_spec]
      cases decNat rest with
      | none => simp [fstWord_pairWord]
      | some p =>
          rcases p with ⟨v, r⟩
          simp [fstWord_pairWord, sndWord_pairWord, structLit]
private theorem core_decLitOptW : CorePolyTimeFn decLitOptW := by
  have hp := core_decNatOptW core_tailW
  have hpos := core_iteBool (core_headD_false core_id) (core_const [true]) (core_const [false])
  exact (core_iteBool core_isNil (core_const (pairWord [false] []))
    (core_iteBool (core_headD_false (core_fst_of hp))
      (core_pair (core_const [true])
        (core_pair (core_pair hpos (core_fst_of (core_snd_of hp)))
          (core_snd_of (core_snd_of hp))))
      (core_const (pairWord [false] [])))).of_eq fun w => by
    cases w with | nil => rfl | cons b _ => unfold decLitOptW; cases b <;> rfl
private theorem decLiteral_drop (w : Word) (ℓ : Literal) (r : Word)
    (h : decLiteral w = some (ℓ, r)) :
    r.length + 1 ≤ w.length ∧ (structLit ℓ).length ≤ 2 * (w.length - r.length) := by
  cases w with
  | nil => simp [decLiteral] at h
  | cons pos rest =>
      simp only [decLiteral] at h
      cases hd : decNat rest with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨v, r'⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hlen := decNat_len_drop hd
          simp only [structLit, pairWord_length, unaryWord_length, List.length_cons, List.length_nil]
          omega
private def decClauseOptW : Word → Word :=
  decListOptW decLitOptW
private def decCNFClausesOptW : Word → Word :=
  decListOptW decClauseOptW

/-- `CorePolyTimeFn` parser for `Fortune79.decCNF`: returns `pairWord [true] (structCNF φ)` when
`decCNF w = some φ`, and `pairWord [false] []` otherwise. -/
def decCNFOptW (w : Word) : Word :=
  let pnv := decNatOptW w
  if !(fstWord pnv).headD false then pairWord [false] []
  else
    let pcs := decCNFClausesOptW (sndWord (sndWord pnv))
    if (fstWord pcs).headD false && (sndWord (sndWord pcs)).isEmpty then
      pairWord [true] (pairWord (fstWord (sndWord pnv)) (fstWord (sndWord pcs)))
    else pairWord [false] []

/-- Exact specification of `decCNFOptW` against `Fortune79.decCNF`. -/
theorem decCNFOptW_spec (w : Word) :
    decCNFOptW w = match decCNF w with
      | some φ => pairWord [true] (structCNF φ)
      | none => pairWord [false] [] := by
  have hcl := decListOptW_spec decLiteral structLit decLitOptW
    (fun u => by rw [decLitOptW_spec]; cases decLiteral u <;> rfl)
  have hcls := decListOptW_spec (decList decLiteral) structClause decClauseOptW
    (fun u => by unfold decClauseOptW; rw [hcl]; cases decList decLiteral u <;> rfl)
  unfold decCNFOptW decCNF decCNFClausesOptW
  rw [decNatOptW_spec]
  cases decNat w with
  | none => dsimp only; simp [fstWord_pairWord]
  | some p =>
      rcases p with ⟨nv, r1⟩; dsimp only
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hcls r1]
      cases decList (decList decLiteral) r1 with
      | none => dsimp only; simp [fstWord_pairWord]
      | some q =>
          rcases q with ⟨cs, r2⟩
          cases r2 <;> simp [fstWord_pairWord, sndWord_pairWord, structCNF]
private theorem core_decCNFOptW {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => decCNFOptW (fw u)) := by
  have hcl_spec := decListOptW_spec decLiteral structLit decLitOptW
    (fun u => by rw [decLitOptW_spec]; cases decLiteral u <;> rfl)
  have hcore_cl : CorePolyTimeFn decClauseOptW :=
    core_decListOptW decLiteral structLit decLitOptW 2 core_decLitOptW
      (fun u => by rw [decLitOptW_spec]; cases decLiteral u <;> rfl)
      decLiteral_drop core_id
  have hcore_cls : ∀ {g : Word → Word}, CorePolyTimeFn g →
      CorePolyTimeFn (fun u => decCNFClausesOptW (g u)) := fun hg =>
    core_decListOptW (decList decLiteral) structClause decClauseOptW 5
      hcore_cl (fun u => by unfold decClauseOptW; rw [hcl_spec]; cases decList decLiteral u <;> rfl)
      (fun _ _ _ h => decList_size_telescope decLiteral structLit 2 decLiteral_drop h) hg
  have hpnv := core_decNatOptW hw
  have hpcs := hcore_cls (core_snd_of (core_snd_of hpnv))
  exact (core_iteBool (core_not_bool (core_headD_false (core_fst_of hpnv)))
    (core_const (pairWord [false] []))
    (core_iteBool
      (core_and_bool (core_headD_false (core_fst_of hpcs))
        (core_isNil_of (core_snd_of (core_snd_of hpcs))))
      (core_pair (core_const [true])
        (core_pair (core_fst_of (core_snd_of hpnv)) (core_fst_of (core_snd_of hpcs))))
      (core_const (pairWord [false] [])))).of_eq fun _ => rfl
private def isWellFormedStructCNFW (sφ : Word) : Bool :=
  !anyWordListW (fun cW nvU =>
    anyWordListW (fun litW nvU' => !unaryLeW (true :: sndWord litW) nvU') cW nvU)
    (sndWord sφ) (fstWord sφ)
private theorem isWellFormedStructCNFW_spec (φ : CNFFormula) :
    isWellFormedStructCNFW (structCNF φ) = isWellFormedCNF φ := by
  unfold isWellFormedStructCNFW structCNF isWellFormedCNF
  rw [fstWord_pairWord, sndWord_pairWord, anyWordListW_encodeWordList]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map, List.all_eq_true,
    decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ => ?_
  unfold structClause
  rw [anyWordListW_encodeWordList]
  simp only [Bool.not_eq_true, List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, structLit, sndWord_pairWord, Bool.not_eq_false', unaryLeW_eq,
    List.length_cons, unaryWord_length, decide_eq_true_eq]
  exact forall₂_congr fun ℓ _ => by omega
private theorem drop_headD_eq_getElem?_getD :
    ∀ (n : Nat) (xs : Word), (xs.drop n).headD false = xs[n]?.getD false
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => drop_headD_eq_getElem?_getD n xs
private def evalLitWordW (litW σW : Word) : Bool :=
  let val := (dropUnaryW (sndWord litW) σW).headD false
  if (fstWord litW).headD false then val else !val
private def evalStructCNFW (sφ σW : Word) : Bool :=
  !anyWordListW (fun cW σ => !anyWordListW (fun litW σ' => evalLitWordW litW σ') cW σ)
    (sndWord sφ) σW
private theorem evalStructCNFW_spec (φ : CNFFormula) (σW : Word) :
    evalStructCNFW (structCNF φ) σW = evalCNF (fun i => σW[i]?.getD false) φ := by
  have hlit : ∀ ℓ : Literal, evalLitWordW (structLit ℓ) σW =
      evalLiteral (fun i => σW[i]?.getD false) ℓ := fun ℓ => by
    unfold evalLitWordW structLit evalLiteral
    dsimp only
    rw [fstWord_pairWord, sndWord_pairWord, dropUnaryW_eq, unaryWord_length, drop_headD_eq_getElem?_getD]
    simp
  unfold evalStructCNFW structCNF evalCNF evalClause
  rw [sndWord_pairWord, anyWordListW_encodeWordList, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map, List.all_eq_true,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ => ?_
  unfold structClause
  rw [anyWordListW_encodeWordList]
  simp [Bool.not_eq_false, List.any_map, Function.comp, hlit]
private def satWordCNFVerifyW (w σW : Word) : Bool :=
  let d := decCNFOptW w
  (fstWord d).headD false && isWellFormedStructCNFW (sndWord d) && evalStructCNFW (sndWord d) σW
private theorem core_satWordCNFVerifyW :
    CorePolyTimeFn (fun pkt => [satWordCNFVerifyW (fstWord pkt) (sndWord pkt)]) := by
  have hd := core_decCNFOptW core_fst
  have hsφ := core_snd_of hd
  have hwf_lit : CorePolyTimeFn (fun q => [!unaryLeW (true :: sndWord (fstWord q)) (sndWord q)]) :=
    core_not_bool (core_unaryLeW (core_consBit_of (core_snd_of core_fst) true) core_snd)
  have hwf_cl : CorePolyTimeFn (fun q =>
      [anyWordListW (fun litW nvU' => !unaryLeW (true :: sndWord litW) nvU')
        (fstWord q) (sndWord q)]) :=
    core_anyWordListW core_fst core_snd hwf_lit
  have hwf : CorePolyTimeFn (fun pkt => [isWellFormedStructCNFW (sndWord (decCNFOptW (fstWord pkt)))]) :=
    core_not_bool (core_anyWordListW (core_snd_of hsφ) (core_fst_of hsφ) hwf_cl)
  have hev_lit : CorePolyTimeFn (fun q => [evalLitWordW (fstWord q) (sndWord q)]) := by
    have hval := core_headD_false (core_dropUnaryW (core_snd_of core_fst) core_snd)
    exact (core_iteBool (core_headD_false (core_fst_of core_fst)) hval (core_not_bool hval)).of_eq
      fun q => by unfold evalLitWordW; cases (fstWord (fstWord q)).headD false <;> rfl
  have hev_cl : CorePolyTimeFn (fun q =>
      [!anyWordListW (fun litW σ' => evalLitWordW litW σ') (fstWord q) (sndWord q)]) :=
    core_not_bool (core_anyWordListW core_fst core_snd hev_lit)
  have hev : CorePolyTimeFn (fun pkt =>
      [evalStructCNFW (sndWord (decCNFOptW (fstWord pkt))) (sndWord pkt)]) :=
    core_not_bool (core_anyWordListW (core_snd_of hsφ) core_snd hev_cl)
  exact core_and_bool (core_and_bool (core_headD_false (core_fst_of hd)) hwf) hev

/-- **Clocked `InBM_NP` Membership of `Fortune79.satWordCNF` (`satWordCNF_inBM_NP`):**
`Fortune79.satWordCNF` belongs to both `ClockedAlternationCore.InBM_NP` and
`UniversalMachineNKt.InBM_NP`. -/
theorem satWordCNF_inBM_NP :
    PNP.ClockedAlternationCore.InBM_NP satWordCNF ∧ PNP.UniversalMachineNKt.InBM_NP satWordCNF := by
  refine inBM_NP_of_corePolyTimeVerifier 1 1 core_satWordCNFVerifyW fun w => ?_
  unfold satWordCNF satWordCNFVerifyW
  rw [decCNFOptW_spec]
  cases hd : decCNF w with
  | none => simp [fstWord_pairWord]
  | some φ =>
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and,
        isWellFormedStructCNFW_spec, evalStructCNFW_spec]
      by_cases hwf : isWellFormedCNF φ = true
      · have hWF : WellFormedCNF φ := (isWellFormedCNF_iff φ).mp hwf
        simp only [hwf, Bool.true_and, PNP.Fortune79.isSatDec_iff hWF, IsSat]
        constructor
        · rintro ⟨σ, hσ⟩
          let u := (List.range φ.numVars).map σ
          have hu_len : u.length ≤ 1 * (w.length + 1) ^ 1 := by
            have hnv : φ.numVars ≤ w.length := by
              unfold decCNF at hd
              cases hdn : decNat w with
              | none => rw [hdn] at hd; simp at hd
              | some p =>
                  rcases p with ⟨nv, r1⟩
                  have hdrop := decNat_len_drop hdn
                  rw [hdn] at hd; dsimp only at hd
                  cases hdl : decList (decList decLiteral) r1 with
                  | none => rw [hdl] at hd; simp at hd
                  | some q =>
                      rcases q with ⟨cs, r2⟩; rw [hdl] at hd
                      cases r2 with
                      | cons _ _ => simp at hd
                      | nil =>
                          simp only [Option.some.injEq] at hd
                          have hnv_eq : nv = φ.numVars := congrArg CNFFormula.numVars hd
                          omega
            simp [u]; omega
          refine ⟨u, hu_len, ?_⟩
          have hag : evalCNF (fun i => u[i]?.getD false) φ = evalCNF σ φ := by
            have hcl_eq : ∀ c ∈ φ.clauses, evalClause (fun i => u[i]?.getD false) c = evalClause σ c := fun c hc => by
              have hlit_eq : ∀ ℓ ∈ c, evalLiteral (fun i => u[i]?.getD false) ℓ = evalLiteral σ ℓ := fun ℓ hℓ => by
                have hlt : ℓ.var < φ.numVars := hWF c hc ℓ hℓ
                have hlen : ℓ.var < u.length := by simp [u, hlt]
                unfold evalLiteral; dsimp only
                rw [List.getElem?_eq_getElem hlen]; simp [u]
              unfold evalClause
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
              exact ⟨fun ⟨ℓ, hℓ, hv⟩ => ⟨ℓ, hℓ, (hlit_eq ℓ hℓ) ▸ hv⟩,
                fun ⟨ℓ, hℓ, hv⟩ => ⟨ℓ, hℓ, (hlit_eq ℓ hℓ).symm ▸ hv⟩⟩
            unfold evalCNF
            rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
            exact ⟨fun h c hc => (hcl_eq c hc) ▸ h c hc, fun h c hc => (hcl_eq c hc).symm ▸ h c hc⟩
          rwa [hag]
        · rintro ⟨u, _, hev⟩
          exact ⟨fun i => u[i]?.getD false, hev⟩
      · simp [hwf]

end CorePolyCNFCodec

/-! ## Section 3: `CorePolyTimeFn` Tseitin `SAT` Compiler & Cook–Levin `NP`-Completeness -/

section CorePolyTseitinCompiler
private theorem decNat_eq_parseUnary :
    ∀ w : Word, decNat w = PNP.SATCertificate.parseUnary w
  | [] => rfl
  | false :: _ => rfl
  | true :: ws => by
      unfold decNat PNP.SATCertificate.parseUnary
      rw [decNat_eq_parseUnary ws]
      cases PNP.SATCertificate.parseUnary ws with
      | none => rfl
      | some p => rcases p with ⟨m, r⟩; rfl
private theorem encNat_eq_satUnary (n : Nat) :
    encNat n = PNP.SATCertificate.unary n := rfl
private inductive FormulaTok where
  | falsum : FormulaTok
  | neg : FormulaTok
  | conj : FormulaTok
  | var : Nat → FormulaTok
private def tokValid (n : Nat) : FormulaTok → Prop
  | .falsum | .neg | .conj => True
  | .var i => i < n
private def tokBits : FormulaTok → Word
  | .falsum => [false, false]
  | .neg => [false, true]
  | .conj => [true, false]
  | .var i => [true, true, true] ++ PNP.SATCertificate.unary i
private def toksOf {n : Nat} : Formula n → List FormulaTok
  | .falsum => [.falsum]
  | .var i => [.var i.val]
  | .neg g => .neg :: toksOf g
  | .conj g₁ g₂ => .conj :: (toksOf g₁ ++ toksOf g₂)
private def tokenizeBody (n : Nat) : Nat → Word → List FormulaTok → Option (List FormulaTok)
  | _, [], revAcc => some revAcc
  | 0, _ :: _, _ => none
  | s + 1, false :: false :: r, revAcc => tokenizeBody n s r (.falsum :: revAcc)
  | s + 1, false :: true :: r, revAcc => tokenizeBody n s r (.neg :: revAcc)
  | s + 1, true :: false :: r, revAcc => tokenizeBody n s r (.conj :: revAcc)
  | s + 1, true :: true :: true :: r, revAcc =>
      match decNat r with
      | some (i, r') => if i < n then tokenizeBody n s r' (.var i :: revAcc) else none
      | none => none
  | _ + 1, _, _ => none
private theorem tokenizeBody_encodeBody_aux {n : Nat} (f : Formula n) :
    ∀ (rest : Word) (s : Nat) (revAcc : List FormulaTok), (PNP.SATCertificate.encodeBody f ++ rest).length ≤ s →
      ∃ s' : Nat, rest.length ≤ s' ∧ tokenizeBody n s (PNP.SATCertificate.encodeBody f ++ rest) revAcc =
          tokenizeBody n s' rest ((toksOf f).reverse ++ revAcc) := by
  induction f with
  | falsum =>
      intro rest s revAcc hle
      cases s with
      | zero => simp [PNP.SATCertificate.encodeBody] at hle
      | succ s₁ =>
          refine ⟨s₁, by simp [PNP.SATCertificate.encodeBody] at hle; omega, ?_⟩
          simp [PNP.SATCertificate.encodeBody, tokenizeBody, toksOf]
  | var i =>
      intro rest s revAcc hle
      cases s with
      | zero => simp [PNP.SATCertificate.encodeBody] at hle
      | succ s₁ =>
          have hrest : rest.length ≤ s₁ := by
            simp [PNP.SATCertificate.encodeBody] at hle; omega
          refine ⟨s₁, hrest, ?_⟩
          have hdn : decNat (PNP.SATCertificate.unary i.val ++ rest) = some (i.val, rest) := by
            rw [← encNat_eq_satUnary]; exact decNat_encNat_append i.val rest
          simp [PNP.SATCertificate.encodeBody, tokenizeBody, hdn, i.isLt, toksOf]
  | neg g ih =>
      intro rest s revAcc hle
      cases s with
      | zero => simp [PNP.SATCertificate.encodeBody] at hle
      | succ s₁ =>
          have hle₁ : (PNP.SATCertificate.encodeBody g ++ rest).length ≤ s₁ := by
            simp [PNP.SATCertificate.encodeBody] at hle ⊢; omega
          obtain ⟨s', hs', heq⟩ := ih rest s₁ (.neg :: revAcc) hle₁
          refine ⟨s', hs', ?_⟩
          simp only [PNP.SATCertificate.encodeBody, List.cons_append, List.nil_append,
            tokenizeBody, heq, toksOf, List.reverse_cons, List.append_assoc]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest s revAcc hle
      cases s with
      | zero => simp [PNP.SATCertificate.encodeBody] at hle
      | succ s₁ =>
          have hle₁ : (PNP.SATCertificate.encodeBody g₁ ++
              (PNP.SATCertificate.encodeBody g₂ ++ rest)).length ≤ s₁ := by
            simp [PNP.SATCertificate.encodeBody] at hle ⊢; omega
          obtain ⟨s₂, hs₂, heq₁⟩ :=
            ih₁ (PNP.SATCertificate.encodeBody g₂ ++ rest) s₁ (.conj :: revAcc) hle₁
          obtain ⟨s', hs', heq₂⟩ := ih₂ rest s₂ ((toksOf g₁).reverse ++ (.conj :: revAcc)) hs₂
          refine ⟨s', hs', ?_⟩
          simp only [PNP.SATCertificate.encodeBody, List.cons_append, List.nil_append,
            List.append_assoc, tokenizeBody] at heq₁ ⊢
          rw [heq₁, heq₂]
          simp [toksOf, List.reverse_append, List.append_assoc]
private theorem tokenizeBody_encodeBody {n : Nat} (f : Formula n) :
    tokenizeBody n (PNP.SATCertificate.encodeBody f).length
      (PNP.SATCertificate.encodeBody f) [] = some (toksOf f).reverse := by
  obtain ⟨s', _, heq⟩ := tokenizeBody_encodeBody_aux f []
    (PNP.SATCertificate.encodeBody f).length [] (by simp)
  simpa [tokenizeBody] using heq
private theorem tokenizeBody_sound (n : Nat) :
    ∀ (s : Nat) (body : Word) (revAcc revRes : List FormulaTok), (∀ t ∈ revAcc, tokValid n t) →
      tokenizeBody n s body revAcc = some revRes →
      (∀ t ∈ revRes, tokValid n t) ∧
        (revAcc.reverse.map tokBits).flatten ++ body = (revRes.reverse.map tokBits).flatten
  | _, [], revAcc, revRes, hval, h => by
      simp only [tokenizeBody, Option.some.injEq] at h; subst h
      exact ⟨hval, by simp⟩
  | 0, _ :: _, _, _, _, h => by simp [tokenizeBody] at h
  | s + 1, b0 :: rest0, revAcc, revRes, hval, h => by
      rcases rest0 with _ | ⟨b1, r⟩
      · cases b0 <;> simp [tokenizeBody] at h
      · cases b0 <;> cases b1
        · simp only [tokenizeBody] at h
          obtain ⟨hv, hb⟩ := tokenizeBody_sound n s r (.falsum :: revAcc) revRes
            (fun t ht => (List.mem_cons.mp ht).elim (fun h0 => h0 ▸ trivial) (hval t)) h
          refine ⟨hv, ?_⟩
          simpa [tokBits, List.append_assoc] using hb
        · simp only [tokenizeBody] at h
          obtain ⟨hv, hb⟩ := tokenizeBody_sound n s r (.neg :: revAcc) revRes
            (fun t ht => (List.mem_cons.mp ht).elim (fun h0 => h0 ▸ trivial) (hval t)) h
          refine ⟨hv, ?_⟩
          simpa [tokBits, List.append_assoc] using hb
        · simp only [tokenizeBody] at h
          obtain ⟨hv, hb⟩ := tokenizeBody_sound n s r (.conj :: revAcc) revRes
            (fun t ht => (List.mem_cons.mp ht).elim (fun h0 => h0 ▸ trivial) (hval t)) h
          refine ⟨hv, ?_⟩
          simpa [tokBits, List.append_assoc] using hb
        · rcases r with _ | ⟨b2, r2⟩
          · simp [tokenizeBody] at h
          · cases b2
            · simp [tokenizeBody] at h
            · simp only [tokenizeBody] at h
              cases hdn : decNat r2 with
              | none => simp [hdn] at h
              | some p =>
                  rcases p with ⟨i, r'⟩
                  simp only [hdn] at h
                  by_cases hi : i < n
                  · simp only [hi, ↓reduceIte] at h
                    obtain ⟨hv, hb⟩ := tokenizeBody_sound n s r' (.var i :: revAcc) revRes
                      (fun t ht => by
                        rcases List.mem_cons.mp ht with rfl | h'
                        · exact hi
                        · exact hval t h') h
                    have hr2 : r2 = PNP.SATCertificate.unary i ++ r' :=
                      PNP.SATCertificate.parseUnary_sound ((decNat_eq_parseUnary r2).symm.trans hdn)
                    refine ⟨hv, ?_⟩
                    subst hr2
                    simpa [tokBits, List.append_assoc] using hb
                  · simp [hi] at h
private def tseitinStep (st : Nat × List Nat × List Clause) :
    FormulaTok → Option (Nat × List Nat × List Clause)
  | .falsum =>
      let (nv, stk, cls) := st
      some (nv + 1, nv :: stk, [⟨nv, false⟩] :: cls)
  | .var i =>
      let (nv, stk, cls) := st
      some (nv, i :: stk, cls)
  | .neg =>
      match st with
      | (nv, w₁ :: stk, cls) =>
          some (nv + 1, nv :: stk, [⟨nv, false⟩, ⟨w₁, false⟩] :: [⟨nv, true⟩, ⟨w₁, true⟩] :: cls)
      | _ => none
  | .conj =>
      match st with
      | (nv, w₁ :: w₂ :: stk, cls) =>
          some (nv + 1, nv :: stk, [⟨nv, false⟩, ⟨w₁, true⟩] :: [⟨nv, false⟩, ⟨w₂, true⟩] ::
              [⟨nv, true⟩, ⟨w₁, false⟩, ⟨w₂, false⟩] :: cls)
      | _ => none
private def tseitinFold (n : Nat) (revToks : List FormulaTok) :
    Option (Nat × List Nat × List Clause) :=
  revToks.foldl (fun acc t => acc.bind fun s => tseitinStep s t) (some (n, [], []))
private def compileFormulaToCNF (xs : Word) : Option CNFFormula :=
  match decNat xs with
  | none => none
  | some (n, body) =>
      match tokenizeBody n body.length body [] with
      | none => none
      | some revToks =>
          match tseitinFold n revToks with
          | some (nv, [root], cls) =>
              some { numVars := nv, clauses := [⟨root, true⟩] :: cls }
          | _ => none
private theorem tseitinFold_none :
    ∀ ts : List FormulaTok, ts.foldl (fun acc t => acc.bind fun s => tseitinStep s t) none = none
  | [] => rfl
  | _ :: ts => tseitinFold_none ts
private theorem tseitinFold_sound_parse (n : Nat) :
    ∀ (ts : List FormulaTok) (nv nv' : Nat) (stk stk' : List Nat)
      (cls cls' : List Clause) (fStk : List (Formula n)), (∀ t ∈ ts, tokValid n t) →
      stk.length = fStk.length →
      ts.foldl (fun acc t => acc.bind fun s => tseitinStep s t) (some (nv, stk, cls)) =
        some (nv', stk', cls') →
      ∃ fStk' : List (Formula n), stk'.length = fStk'.length ∧
        (ts.reverse.map tokBits).flatten ++ (fStk.map PNP.SATCertificate.encodeBody).flatten =
          (fStk'.map PNP.SATCertificate.encodeBody).flatten
  | [], _, _, stk, stk', _, _, fStk, _, hlen, h => by
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨fStk, hlen, by simp⟩
  | t :: ts, nv, nv', stk, stk', cls, cls', fStk, hval, hlen, h => by
      simp only [List.foldl_cons, Option.bind_some] at h
      have ht : tokValid n t := hval t List.mem_cons_self
      have hts : ∀ u ∈ ts, tokValid n u := fun u hu => hval u (List.mem_cons_of_mem t hu)
      cases t with
      | falsum =>
          obtain ⟨fStk', hlen', heq⟩ := tseitinFold_sound_parse n ts (nv + 1) nv'
            (nv :: stk) stk' ([⟨nv, false⟩] :: cls) cls' (.falsum :: fStk)
            hts (by simp [hlen]) h
          refine ⟨fStk', hlen', ?_⟩
          simpa [tokBits, PNP.SATCertificate.encodeBody, List.append_assoc] using heq
      | var i =>
          have hi : i < n := ht
          obtain ⟨fStk', hlen', heq⟩ := tseitinFold_sound_parse n ts nv nv'
            (i :: stk) stk' cls cls' (.var ⟨i, hi⟩ :: fStk)
            hts (by simp [hlen]) h
          refine ⟨fStk', hlen', ?_⟩
          simpa [tokBits, PNP.SATCertificate.encodeBody, List.append_assoc] using heq
      | neg =>
          cases stk with
          | nil => rw [show tseitinStep (nv, [], cls) .neg = none from rfl, tseitinFold_none] at h; cases h
          | cons w₁ stkR =>
              cases fStk with
              | nil => simp at hlen
              | cons g₁ fsR =>
                  obtain ⟨fStk', hlen', heq⟩ := tseitinFold_sound_parse n ts (nv + 1) nv'
                    (nv :: stkR) stk'
                    ([⟨nv, false⟩, ⟨w₁, false⟩] :: [⟨nv, true⟩, ⟨w₁, true⟩] :: cls) cls'
                    (.neg g₁ :: fsR) hts (by simp at hlen ⊢; omega) h
                  refine ⟨fStk', hlen', ?_⟩
                  simpa [tokBits, PNP.SATCertificate.encodeBody, List.append_assoc] using heq
      | conj =>
          rcases stk with _ | ⟨w₁, _ | ⟨w₂, stkR⟩⟩
          · rw [show tseitinStep (nv, [], cls) .conj = none from rfl, tseitinFold_none] at h; cases h
          · rw [show tseitinStep (nv, [w₁], cls) .conj = none from rfl, tseitinFold_none] at h; cases h
          · rcases fStk with _ | ⟨g₁, _ | ⟨g₂, fsR⟩⟩
            · simp at hlen
            · simp at hlen
            · obtain ⟨fStk', hlen', heq⟩ := tseitinFold_sound_parse n ts (nv + 1) nv'
                (nv :: stkR) stk'
                ([⟨nv, false⟩, ⟨w₁, true⟩] :: [⟨nv, false⟩, ⟨w₂, true⟩] ::
                  [⟨nv, true⟩, ⟨w₁, false⟩, ⟨w₂, false⟩] :: cls) cls'
                (.conj g₁ g₂ :: fsR) hts (by simp at hlen ⊢; omega) h
              refine ⟨fStk', hlen', ?_⟩
              simpa [tokBits, PNP.SATCertificate.encodeBody, List.append_assoc] using heq
private def clausesWF (nv : Nat) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, ∀ ℓ ∈ c, ℓ.var < nv
private def clausesSat (σ : Nat → Bool) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, evalClause σ c = true
private theorem evalClause_mono_agree {σ τ : Nat → Bool} {nv : Nat}
    (hag : ∀ v < nv, τ v = σ v) {c : Clause} (hc : ∀ ℓ ∈ c, ℓ.var < nv) :
    evalClause τ c = evalClause σ c := by
  unfold evalClause
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
  exact ⟨fun ⟨ℓ, hℓ, hv⟩ => ⟨ℓ, hℓ, by unfold evalLiteral at hv ⊢; rwa [← hag ℓ.var (hc ℓ hℓ)]⟩,
    fun ⟨ℓ, hℓ, hv⟩ => ⟨ℓ, hℓ, by unfold evalLiteral at hv ⊢; rwa [hag ℓ.var (hc ℓ hℓ)]⟩⟩
private theorem tseitin_toksOf_spec {n : Nat} (f : Formula n) :
    ∀ (nv : Nat) (stk : List Nat) (cls : List Clause) (restToks : List FormulaTok), n ≤ nv → clausesWF nv cls →
      ∃ (nv' : Nat) (root : Nat) (cls' : List Clause), nv ≤ nv' ∧ root < nv' ∧ clausesWF nv' cls' ∧
        ((toksOf f).reverse ++ restToks).foldl
          (fun acc t => acc.bind fun s => tseitinStep s t) (some (nv, stk, cls)) =
          restToks.foldl (fun acc t => acc.bind fun s => tseitinStep s t)
            (some (nv', root :: stk, cls')) ∧ (∀ σ : Nat → Bool, clausesSat σ cls' →
          clausesSat σ cls ∧ σ root = f.eval (fun i => σ i.val)) ∧ (∀ σ : Nat → Bool, clausesSat σ cls →
          ∃ τ : Nat → Bool, (∀ v < nv, τ v = σ v) ∧ clausesSat τ cls' ∧ τ root = f.eval (fun i => σ i.val)) := by
  induction f with
  | falsum =>
      intro nv stk cls restToks hnv hwf
      refine ⟨nv + 1, nv, [⟨nv, false⟩] :: cls, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro c hc ℓ hℓ
        rcases List.mem_cons.mp hc with rfl | hc'
        · simp only [List.mem_singleton] at hℓ; subst hℓ; dsimp only; omega
        · exact Nat.lt_succ_of_lt (hwf c hc' ℓ hℓ)
      · simp [toksOf, tseitinStep]
      · intro σ hsat
        have h0 : evalClause σ [⟨nv, false⟩] = true := hsat _ List.mem_cons_self
        have hnv_f : σ nv = false := by
          simp [evalClause, evalLiteral] at h0; exact h0
        exact ⟨fun c hc => hsat c (List.mem_cons_of_mem _ hc), by simp [Formula.eval, hnv_f]⟩
      · intro σ hsat
        let τ : Nat → Bool := fun v => if v = nv then false else σ v
        refine ⟨τ, fun v hv => by simp [τ, Nat.ne_of_lt hv], ?_, by simp [τ, Formula.eval]⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · simp [evalClause, evalLiteral, τ]
        · rw [evalClause_mono_agree (σ := σ)
              (fun v hv => by simp [τ, Nat.ne_of_lt hv]) (hwf c hc')]
          exact hsat c hc'
  | var i =>
      intro nv stk cls restToks hnv hwf
      have hi_nv : i.val < nv := Nat.lt_of_lt_of_le i.isLt hnv
      refine ⟨nv, i.val, cls, le_rfl, hi_nv, hwf, ?_, ?_, ?_⟩
      · simp [toksOf, tseitinStep]
      · intro σ hsat; exact ⟨hsat, rfl⟩
      · intro σ hsat; exact ⟨σ, fun _ _ => rfl, hsat, rfl⟩
  | neg g ih =>
      intro nv stk cls restToks hnv hwf
      obtain ⟨nv₁, w₁, cls₁, hnv₁, hw₁, hwf₁, hfold₁, hsound₁, hcomp₁⟩ :=
        ih nv stk cls (.neg :: restToks) hnv hwf
      let cA : Clause := [⟨nv₁, false⟩, ⟨w₁, false⟩]
      let cB : Clause := [⟨nv₁, true⟩, ⟨w₁, true⟩]
      refine ⟨nv₁ + 1, nv₁, cA :: cB :: cls₁, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro c hc ℓ hℓ
        rcases List.mem_cons.mp hc with rfl | hc1
        · simp only [cA, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
          rcases hℓ with rfl | rfl <;> dsimp only <;> omega
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · simp only [cB, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
            rcases hℓ with rfl | rfl <;> dsimp only <;> omega
          · exact Nat.lt_succ_of_lt (hwf₁ c hc2 ℓ hℓ)
      · have hrev : (toksOf (.neg g)).reverse ++ restToks =
            (toksOf g).reverse ++ (.neg :: restToks) := by
          simp [toksOf, List.append_assoc]
        rw [hrev, hfold₁]; rfl
      · intro σ hsat
        have hsA : evalClause σ cA = true := hsat cA List.mem_cons_self
        have hsB : evalClause σ cB = true := hsat cB (List.mem_cons_of_mem _ List.mem_cons_self)
        have hcls₁ : clausesSat σ cls₁ :=
          fun c hc => hsat c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        obtain ⟨hcls, hw₁_eq⟩ := hsound₁ σ hcls₁
        have hneg : σ nv₁ = !σ w₁ := by
          simp only [cA, cB, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false] at hsA hsB
          cases h1 : σ nv₁ <;> cases h2 : σ w₁ <;> simp [h1, h2] at hsA hsB ⊢
        exact ⟨hcls, by simp [Formula.eval, hneg, hw₁_eq]⟩
      · intro σ hsat
        obtain ⟨τ₁, hag₁, hsat₁, hw₁_eq⟩ := hcomp₁ σ hsat
        let τ : Nat → Bool := fun v => if v = nv₁ then !τ₁ w₁ else τ₁ v
        have hag_nv₁ : ∀ v < nv₁, τ v = τ₁ v := fun v hv => by simp [τ, Nat.ne_of_lt hv]
        refine ⟨τ, fun v hv => (hag_nv₁ v (Nat.lt_of_lt_of_le hv hnv₁)).trans (hag₁ v hv), ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · simp only [cA, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false]
            rw [show τ nv₁ = !τ₁ w₁ by simp [τ], hag_nv₁ w₁ hw₁]
            cases τ₁ w₁ <;> rfl
          · rcases List.mem_cons.mp hc1 with rfl | hc2
            · simp only [cB, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false]
              rw [show τ nv₁ = !τ₁ w₁ by simp [τ], hag_nv₁ w₁ hw₁]
              cases τ₁ w₁ <;> rfl
            · rw [evalClause_mono_agree (σ := τ₁) hag_nv₁ (hwf₁ c hc2)]
              exact hsat₁ c hc2
        · simp [τ, Formula.eval, hw₁_eq]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro nv stk cls restToks hnv hwf
      obtain ⟨nv₂, w₂, cls₂, hnv₂, hw₂, hwf₂, hfold₂, hsound₂, hcomp₂⟩ :=
        ih₂ nv stk cls ((toksOf g₁).reverse ++ (.conj :: restToks)) hnv hwf
      obtain ⟨nv₁, w₁, cls₁, hnv₁, hw₁, hwf₁, hfold₁, hsound₁, hcomp₁⟩ :=
        ih₁ nv₂ (w₂ :: stk) cls₂ (.conj :: restToks) (le_trans hnv hnv₂) hwf₂
      have hw₂' : w₂ < nv₁ := Nat.lt_of_lt_of_le hw₂ hnv₁
      let c1 : Clause := [⟨nv₁, false⟩, ⟨w₁, true⟩]
      let c2 : Clause := [⟨nv₁, false⟩, ⟨w₂, true⟩]
      let c3 : Clause := [⟨nv₁, true⟩, ⟨w₁, false⟩, ⟨w₂, false⟩]
      refine ⟨nv₁ + 1, nv₁, c1 :: c2 :: c3 :: cls₁, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro c hc ℓ hℓ
        rcases List.mem_cons.mp hc with rfl | hc1
        · simp only [c1, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
          rcases hℓ with rfl | rfl <;> dsimp only <;> omega
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · simp only [c2, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
            rcases hℓ with rfl | rfl <;> dsimp only <;> omega
          · rcases List.mem_cons.mp hc2 with rfl | hc3
            · simp only [c3, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
              rcases hℓ with rfl | rfl | rfl <;> dsimp only <;> omega
            · exact Nat.lt_succ_of_lt (hwf₁ c hc3 ℓ hℓ)
      · have hrev : (toksOf (.conj g₁ g₂)).reverse ++ restToks =
            (toksOf g₂).reverse ++ ((toksOf g₁).reverse ++ (.conj :: restToks)) := by
          simp [toksOf, List.reverse_append, List.append_assoc]
        rw [hrev, hfold₂, hfold₁]; rfl
      · intro σ hsat
        have hs1 : evalClause σ c1 = true := hsat c1 List.mem_cons_self
        have hs2 : evalClause σ c2 = true := hsat c2 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hs3 : evalClause σ c3 = true :=
          hsat c3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hcls₁ : clausesSat σ cls₁ := fun c hc =>
          hsat c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
        obtain ⟨hcls₂, hw₁_eq⟩ := hsound₁ σ hcls₁
        obtain ⟨hcls, hw₂_eq⟩ := hsound₂ σ hcls₂
        have hconj : σ nv₁ = (σ w₁ && σ w₂) := by
          simp only [c1, c2, c3, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false] at hs1 hs2 hs3
          cases h0 : σ nv₁ <;> cases ha : σ w₁ <;> cases hb : σ w₂ <;>
            simp [h0, ha, hb] at hs1 hs2 hs3 ⊢
        exact ⟨hcls, by simp [Formula.eval, hconj, hw₁_eq, hw₂_eq]⟩
      · intro σ hsat
        obtain ⟨τ₂, hag₂, hsat₂, hw₂_eq⟩ := hcomp₂ σ hsat
        obtain ⟨τ₁, hag₁, hsat₁, hw₁_eq⟩ := hcomp₁ τ₂ hsat₂
        have hw₂_τ₁ : τ₁ w₂ = g₂.eval (fun i => σ i.val) :=
          (hag₁ w₂ hw₂).trans hw₂_eq
        have hw₁_σ : τ₁ w₁ = g₁.eval (fun i => σ i.val) := by
          rw [hw₁_eq]; congr 1; funext i
          exact hag₂ i.val (Nat.lt_of_lt_of_le i.isLt hnv)
        let τ : Nat → Bool := fun v => if v = nv₁ then (τ₁ w₁ && τ₁ w₂) else τ₁ v
        have hag_nv₁ : ∀ v < nv₁, τ v = τ₁ v := fun v hv => by simp [τ, Nat.ne_of_lt hv]
        refine ⟨τ, fun v hv =>
            (hag_nv₁ v (Nat.lt_of_lt_of_le hv (le_trans hnv₂ hnv₁))).trans
              ((hag₁ v (Nat.lt_of_lt_of_le hv hnv₂)).trans (hag₂ v hv)), ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · simp only [c1, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false]
            rw [show τ nv₁ = (τ₁ w₁ && τ₁ w₂) by simp [τ], hag_nv₁ w₁ hw₁]
            cases τ₁ w₁ <;> cases τ₁ w₂ <;> rfl
          · rcases List.mem_cons.mp hc1 with rfl | hc2
            · simp only [c2, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false]
              rw [show τ nv₁ = (τ₁ w₁ && τ₁ w₂) by simp [τ], hag_nv₁ w₂ hw₂']
              cases τ₁ w₁ <;> cases τ₁ w₂ <;> rfl
            · rcases List.mem_cons.mp hc2 with rfl | hc3
              · simp only [c3, evalClause, evalLiteral, List.any_cons, List.any_nil, Bool.or_false]
                rw [show τ nv₁ = (τ₁ w₁ && τ₁ w₂) by simp [τ], hag_nv₁ w₁ hw₁, hag_nv₁ w₂ hw₂']
                cases τ₁ w₁ <;> cases τ₁ w₂ <;> rfl
              · rw [evalClause_mono_agree (σ := τ₁) hag_nv₁ (hwf₁ c hc3)]
                exact hsat₁ c hc3
        · simp [τ, Formula.eval, hw₁_σ, hw₂_τ₁]
private theorem compileFormulaToCNF_spec (xs : Word) :
    (match compileFormulaToCNF xs with
     | some φ => satWordCNF (encCNF φ)
     | none => false) = PNP.SATCertificate.satWord xs := by
  by_cases hform : ∃ (n : Nat) (f : Formula n), xs = PNP.SATCertificate.encodeFormula f
  · rcases hform with ⟨n, f, rfl⟩
    unfold compileFormulaToCNF
    have hdn : decNat (PNP.SATCertificate.encodeFormula f) =
        some (n, PNP.SATCertificate.encodeBody f) := by
      unfold PNP.SATCertificate.encodeFormula
      rw [← encNat_eq_satUnary]; exact decNat_encNat_append n _
    rw [hdn]; dsimp only
    rw [tokenizeBody_encodeBody f]; dsimp only
    obtain ⟨nv', root, cls', _, hroot, hwf, hfold, hsound, hcomp⟩ :=
      tseitin_toksOf_spec f n [] [] [] le_rfl (fun _ h => by cases h)
    simp only [List.append_nil] at hfold
    unfold tseitinFold
    rw [hfold]; simp only [List.foldl_nil]
    let φ : CNFFormula := { numVars := nv', clauses := [⟨root, true⟩] :: cls' }
    have hWF : WellFormedCNF φ := by
      intro c hc ℓ hℓ
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [List.mem_singleton] at hℓ; subst hℓ; exact hroot
      · exact hwf c hc' ℓ hℓ
    rw [Bool.eq_iff_iff, satWordCNF_encCNF_iff hWF, PNP.SATCertificate.satWord_encodeFormula_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      unfold evalCNF at hσ; rw [List.all_cons, Bool.and_eq_true] at hσ
      have hroot_t : σ root = true := by
        simpa [evalClause, evalLiteral] using hσ.1
      have hcls' : clausesSat σ cls' := by
        simpa [clausesSat, List.all_eq_true] using hσ.2
      obtain ⟨_, hev⟩ := hsound σ hcls'
      exact ⟨fun i => σ i.val, hev.symm.trans hroot_t⟩
    · rintro ⟨a, ha⟩
      let σ₀ : Nat → Bool := fun v => if h : v < n then a ⟨v, h⟩ else false
      obtain ⟨τ, _, hcls', hev⟩ := hcomp σ₀ (fun _ hc => by cases hc)
      refine ⟨τ, ?_⟩
      unfold evalCNF; rw [List.all_cons, Bool.and_eq_true]
      have ha_eq : f.eval (fun i => σ₀ i.val) = f.eval a := by
        congr 1; funext i; simp [σ₀, i.isLt]
      refine ⟨?_, ?_⟩
      · simp [evalClause, evalLiteral, hev, ha_eq, ha]
      · rw [List.all_eq_true]; exact hcls'
  · cases hc : compileFormulaToCNF xs with
    | none =>
        have hmal : PNP.SATCertificate.decodeFormula xs = none := by
          cases hd : PNP.SATCertificate.decodeFormula xs with
          | none => rfl
          | some p =>
              rcases p with ⟨n, f⟩
              exact absurd ⟨n, f, PNP.SATCertificate.decodeFormula_sound hd⟩ hform
        exact (PNP.SATCertificate.satWord_malformed hmal).symm
    | some φ =>
        exfalso
        unfold compileFormulaToCNF at hc
        cases hdn : decNat xs with
        | none => simp [hdn] at hc
        | some p =>
            rcases p with ⟨n, body⟩; rw [hdn] at hc; dsimp only at hc
            cases htok : tokenizeBody n body.length body [] with
            | none => simp [htok] at hc
            | some revToks =>
                rw [htok] at hc; dsimp only at hc
                cases hts : tseitinFold n revToks with
                | none => simp [hts] at hc
                | some q =>
                    rcases q with ⟨nv, stk, cls⟩; rw [hts] at hc
                    rcases stk with _ | ⟨root, _ | _⟩
                    · simp at hc
                    · obtain ⟨hval, hbits⟩ := tokenizeBody_sound n body.length body [] revToks
                        (fun _ h => by cases h) htok
                      simp only [List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append] at hbits
                      obtain ⟨fStk', hlen', hfbody⟩ :=
                        tseitinFold_sound_parse n revToks n nv [] [root] [] cls []
                          hval rfl hts
                      simp only [List.map_nil, List.flatten_nil, List.append_nil] at hfbody
                      rcases fStk' with _ | ⟨f, _ | _⟩
                      · simp at hlen'
                      · have hbody : body = PNP.SATCertificate.encodeBody f := by
                          simpa using hbits.trans hfbody
                        have hxs : xs = PNP.SATCertificate.unary n ++ body :=
                          PNP.SATCertificate.parseUnary_sound
                            ((decNat_eq_parseUnary xs).symm.trans hdn)
                        exact hform ⟨n, f, by rw [hxs, hbody]; rfl⟩
                      · simp at hlen'
                    · simp at hc
private def encTok (t : FormulaTok) : Word :=
  match t with
  | .falsum => pairWord [false, false] []
  | .neg => pairWord [false, true] []
  | .conj => pairWord [true, false] []
  | .var i => pairWord [true, true] (unaryWord i)
private def tokStepW (st nU : Word) : Word :=
  if !(fstWord st).headD false then pairWord [false] []
  else
    let revToks := fstWord (sndWord st)
    let rem := sndWord (sndWord st)
    if rem.isEmpty then st
    else
      let r1 := rem.tail
      if r1.isEmpty then pairWord [false] []
      else
        let b0 := rem.headD false
        let b1 := r1.headD false
        let r2 := r1.tail
        if !b0 && !b1 then
          pairWord [true] (pairWord (pairWord (pairWord [false, false] []) revToks) r2)
        else if !b0 && b1 then
          pairWord [true] (pairWord (pairWord (pairWord [false, true] []) revToks) r2)
        else if b0 && !b1 then
          pairWord [true] (pairWord (pairWord (pairWord [true, false] []) revToks) r2)
        else
          if r2.isEmpty || !(r2.headD false) then pairWord [false] []
          else
            let p := decNatOptW r2.tail
            if !(fstWord p).headD false then pairWord [false] []
            else
              let iU := fstWord (sndWord p)
              let r' := sndWord (sndWord p)
              if unaryLeW (true :: iU) nU then
                pairWord [true] (pairWord (pairWord (pairWord [true, true] iU) revToks) r')
              else pairWord [false] []
private def tokenizeBodyW (nU body : Word) : Word :=
  let res := Nat.repeat (fun st => tokStepW st nU) body.length
    (pairWord [true] (pairWord [] body))
  if (fstWord res).headD false && (sndWord (sndWord res)).isEmpty then
    pairWord [true] (fstWord (sndWord res))
  else pairWord [false] []
private theorem repeat_tokStepW_fail (nU : Word) :
    ∀ s : Nat, Nat.repeat (fun st => tokStepW st nU) s (pairWord [false] []) = pairWord [false] []
  | 0 => rfl
  | s + 1 => by
      change tokStepW (Nat.repeat (fun st => tokStepW st nU) s (pairWord [false] [])) nU = _
      rw [repeat_tokStepW_fail nU s]; simp [tokStepW, fstWord_pairWord]
private theorem repeat_tokStepW_nil (nU revW : Word) :
    ∀ s : Nat, Nat.repeat (fun st => tokStepW st nU) s (pairWord [true] (pairWord revW [])) =
      pairWord [true] (pairWord revW [])
  | 0 => rfl
  | s + 1 => by
      change tokStepW (Nat.repeat (fun st => tokStepW st nU) s (pairWord [true] (pairWord revW []))) nU = _
      rw [repeat_tokStepW_nil nU revW s]; simp [tokStepW, fstWord_pairWord, sndWord_pairWord]
private theorem repeat_tokStepW_spec (nU : Word) :
    ∀ (s : Nat) (rem : Word) (revAcc : List FormulaTok), Nat.repeat (fun st => tokStepW st nU) s
        (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok)) rem)) =
      match tokenizeBody nU.length s rem revAcc with
      | some revRes => pairWord [true] (pairWord (encodeWordList (revRes.map encTok)) [])
      | none =>
          let r := Nat.repeat (fun st => tokStepW st nU) s
            (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok)) rem))
          if (fstWord r).headD false && (sndWord (sndWord r)).isEmpty then pairWord [false] []
          else r := by
  intro s; induction s with
  | zero =>
      intro rem revAcc
      cases rem with
      | nil => dsimp only [Nat.repeat, tokenizeBody]
      | cons b rs =>
          dsimp only [Nat.repeat, tokenizeBody]
          simp [fstWord_pairWord, sndWord_pairWord]
  | succ s ih =>
      intro rem revAcc
      cases rem with
      | nil =>
          dsimp only [tokenizeBody]
          rw [repeat_tokStepW_nil]
      | cons b0 rest0 =>
          rw [nat_repeat_succ_inner]
          rcases rest0 with _ | ⟨b1, r2⟩
          · have hfail : tokStepW
                (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok)) [b0])) nU =
                pairWord [false] [] := by
              cases b0 <;> simp [tokStepW, fstWord_pairWord, sndWord_pairWord]
            rw [hfail, repeat_tokStepW_fail]
            cases b0 <;> simp [tokenizeBody, fstWord_pairWord]
          · cases b0 <;> cases b1
            · have h1 : tokStepW
                  (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                    (false :: false :: r2))) nU =
                  pairWord [true] (pairWord
                    (encodeWordList ((.falsum :: revAcc).map encTok)) r2) := by
                simp [tokStepW, fstWord_pairWord, sndWord_pairWord, encodeWordList, encTok]
              rw [h1]; dsimp only [tokenizeBody]; exact ih r2 (.falsum :: revAcc)
            · have h1 : tokStepW
                  (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                    (false :: true :: r2))) nU =
                  pairWord [true] (pairWord
                    (encodeWordList ((.neg :: revAcc).map encTok)) r2) := by
                simp [tokStepW, fstWord_pairWord, sndWord_pairWord, encodeWordList, encTok]
              rw [h1]; dsimp only [tokenizeBody]; exact ih r2 (.neg :: revAcc)
            · have h1 : tokStepW
                  (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                    (true :: false :: r2))) nU =
                  pairWord [true] (pairWord
                    (encodeWordList ((.conj :: revAcc).map encTok)) r2) := by
                simp [tokStepW, fstWord_pairWord, sndWord_pairWord, encodeWordList, encTok]
              rw [h1]; dsimp only [tokenizeBody]; exact ih r2 (.conj :: revAcc)
            · rcases r2 with _ | ⟨b2, r3⟩
              · have hfail : tokStepW
                    (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                      [true, true])) nU = pairWord [false] [] := by
                  simp [tokStepW, fstWord_pairWord, sndWord_pairWord]
                rw [hfail, repeat_tokStepW_fail]; simp [tokenizeBody, fstWord_pairWord]
              · cases b2
                · have hfail : tokStepW
                      (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                        (true :: true :: false :: r3))) nU = pairWord [false] [] := by
                    simp [tokStepW, fstWord_pairWord, sndWord_pairWord]
                  rw [hfail, repeat_tokStepW_fail]; simp [tokenizeBody, fstWord_pairWord]
                · unfold tokenizeBody
                  cases hdn : decNat r3 with
                  | none =>
                      have hfail : tokStepW
                          (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                            (true :: true :: true :: r3))) nU = pairWord [false] [] := by
                        simp [tokStepW, fstWord_pairWord, sndWord_pairWord, decNatOptW_spec, hdn]
                      rw [hfail, repeat_tokStepW_fail]; simp [fstWord_pairWord]
                  | some p =>
                      rcases p with ⟨i, r'⟩; dsimp only
                      by_cases hi : i < nU.length
                      · have h1 : tokStepW
                            (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                              (true :: true :: true :: r3))) nU =
                            pairWord [true] (pairWord
                              (encodeWordList ((.var i :: revAcc).map encTok)) r') := by
                          simp [tokStepW, fstWord_pairWord, sndWord_pairWord, decNatOptW_spec,
                            hdn, encodeWordList, encTok]; omega
                        simp only [hi, ↓reduceIte]; rw [h1]; exact ih r' (.var i :: revAcc)
                      · have hfail : tokStepW
                            (pairWord [true] (pairWord (encodeWordList (revAcc.map encTok))
                              (true :: true :: true :: r3))) nU = pairWord [false] [] := by
                          simp [tokStepW, fstWord_pairWord, sndWord_pairWord, decNatOptW_spec, hdn]; omega
                        simp only [hi, ↓reduceIte]; rw [hfail, repeat_tokStepW_fail]
                        simp [fstWord_pairWord]
private theorem tokenizeBodyW_spec (nU body : Word) :
    tokenizeBodyW nU body =
      match tokenizeBody nU.length body.length body [] with
      | some revRes => pairWord [true] (encodeWordList (revRes.map encTok))
      | none => pairWord [false] [] := by
  unfold tokenizeBodyW
  dsimp only
  have h := repeat_tokStepW_spec nU body.length body []
  have hnil : encodeWordList (([] : List FormulaTok).map encTok) = [] := rfl
  rw [hnil] at h
  cases ht : tokenizeBody nU.length body.length body [] with
  | some revRes =>
      rw [ht] at h; dsimp only at h ⊢
      rw [h]; simp [fstWord_pairWord, sndWord_pairWord]
  | none =>
      rw [ht] at h; dsimp only at h ⊢
      set res := Nat.repeat (fun st => tokStepW st nU) body.length
        (pairWord [true] (pairWord [] body))
      cases hc : (fstWord res).headD false && (sndWord (sndWord res)).isEmpty with
      | false => simp
      | true =>
          rw [hc] at h; simp only [↓reduceIte] at h
          have hbad : ((fstWord res).headD false && (sndWord (sndWord res)).isEmpty) = false := by
            rw [h]; simp [fstWord_pairWord]
          rw [hc] at hbad; cases hbad
private theorem core_tokenizeBodyW {nUFn bodyFn : Word → Word}
    (hnU : CorePolyTimeFn nUFn) (hbody : CorePolyTimeFn bodyFn) :
    CorePolyTimeFn (fun u => tokenizeBodyW (nUFn u) (bodyFn u)) := by
  rcases hbody with ⟨wb⟩
  have hst := core_fst_of core_snd
  have hnU_arg := core_comp hnU (core_snd_of core_snd)
  have hrev := core_fst_of (core_snd_of hst)
  have hrem := core_snd_of (core_snd_of hst)
  have hr1 := core_tailW_of hrem
  have hr2 := core_tailW_of hr1
  have hr3 := core_tailW_of hr2
  have hb0 := core_headD_false hrem
  have hb1 := core_headD_false hr1
  have hp := core_decNatOptW hr3
  have hiU := core_fst_of (core_snd_of hp)
  have hr' := core_snd_of (core_snd_of hp)
  have hfail := core_const (pairWord [false] [])
  have htokFF := core_pair (core_const [true])
    (core_pair (core_pair (core_const (pairWord [false, false] [])) hrev) hr2)
  have htokFT := core_pair (core_const [true])
    (core_pair (core_pair (core_const (pairWord [false, true] [])) hrev) hr2)
  have htokTF := core_pair (core_const [true])
    (core_pair (core_pair (core_const (pairWord [true, false] [])) hrev) hr2)
  have htokVar := core_iteBool
    (core_or_bool (core_isNil_of hr2) (core_not_bool (core_headD_false hr2))) hfail
    (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp))) hfail
      (core_iteBool (core_unaryLeW (core_consBit_of hiU true) hnU_arg)
        (core_pair (core_const [true])
          (core_pair (core_pair (core_pair (core_const [true, true]) hiU) hrev) hr'))
        hfail))
  have hstep : CorePolyTimeFn (fun p => tokStepW (fstWord (sndWord p)) (nUFn (sndWord (sndWord p)))) :=
    (core_iteBool (core_not_bool (core_headD_false (core_fst_of hst))) hfail
      (core_iteBool (core_isNil_of hrem) hst
        (core_iteBool (core_isNil_of hr1) hfail
          (core_iteBool (core_and_bool (core_not_bool hb0) (core_not_bool hb1)) htokFF
            (core_iteBool (core_and_bool (core_not_bool hb0) hb1) htokFT
              (core_iteBool (core_and_bool hb0 (core_not_bool hb1)) htokTF htokVar)))))).of_eq
      fun _ => rfl
  have hloop := @core_loopN_bounded bodyFn
    (fun u => pairWord [true] (pairWord [] (bodyFn u)))
    (fun st u => tokStepW st (nUFn u))
    ⟨wb⟩ (core_pair (core_const [true]) (core_pair (core_const []) ⟨wb⟩)) hstep
    (fun u st => st = pairWord [false] [] ∨ ∃ revW rem, st = pairWord [true] (pairWord revW rem) ∧
        revW.length + 6 * rem.length ≤ 6 * (bodyFn u).length)
    (12 * wb.coeff + 8) wb.deg
    (fun _ => Or.inr ⟨[], _, rfl, by simp⟩)
    (fun u st hP => by
      have h1 : 1 ≤ (u.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hwb := wb.len_le u
      rcases hP with rfl | ⟨revW, rem, rfl, hinv⟩
      · refine ⟨?_, Or.inl ?_⟩
        · rw [pairWord_length]; simp
          exact le_trans (by omega : 3 ≤ 12 * wb.coeff + 8) (Nat.le_mul_of_pos_right _ h1)
        · simp [tokStepW, fstWord_pairWord]
      · have hbd : (pairWord [true] (pairWord revW rem)).length ≤
            (12 * wb.coeff + 8) * (u.length + 1) ^ wb.deg := by
          rw [pairWord_length, pairWord_length]; simp only [List.length_cons, List.length_nil]
          have hlin : 2 * 1 + (2 * revW.length + rem.length + 1) + 1 ≤
              12 * (bodyFn u).length + 8 := by omega
          calc _ ≤ 12 * (bodyFn u).length + 8 := hlin
            _ ≤ (12 * wb.coeff) * (u.length + 1) ^ wb.deg + 8 * (u.length + 1) ^ wb.deg := by
                refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right 8 h1)
                calc 12 * (bodyFn u).length ≤ 12 * (wb.coeff * (u.length + 1) ^ wb.deg) :=
                      Nat.mul_le_mul_left 12 hwb
                  _ = (12 * wb.coeff) * (u.length + 1) ^ wb.deg := by ring
            _ = (12 * wb.coeff + 8) * (u.length + 1) ^ wb.deg := by ring
        refine ⟨hbd, ?_⟩
        unfold tokStepW
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases rem with _ | ⟨b0, _ | ⟨b1, r2⟩⟩
        · exact Or.inr ⟨revW, [], rfl, hinv⟩
        · exact Or.inl rfl
        · cases b0 <;> cases b1
          · refine Or.inr ⟨pairWord (pairWord [false, false] []) revW, r2, rfl, ?_⟩
            simp only [pairWord_length, List.length_cons, List.length_nil] at hinv ⊢; omega
          · refine Or.inr ⟨pairWord (pairWord [false, true] []) revW, r2, rfl, ?_⟩
            simp only [pairWord_length, List.length_cons, List.length_nil] at hinv ⊢; omega
          · refine Or.inr ⟨pairWord (pairWord [true, false] []) revW, r2, rfl, ?_⟩
            simp only [pairWord_length, List.length_cons, List.length_nil] at hinv ⊢; omega
          · rcases r2 with _ | ⟨b2, r3⟩
            · exact Or.inl rfl
            · cases b2
              · exact Or.inl rfl
              · simp only [List.isEmpty_cons, List.headD_cons, Bool.not_true, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons, decNatOptW_spec]
                cases hdn : decNat r3 with
                | none =>
                    dsimp only
                    simp only [fstWord_pairWord, List.headD_cons, Bool.not_false, ↓reduceIte]
                    exact Or.inl rfl
                | some p =>
                    rcases p with ⟨i, r'⟩; dsimp only
                    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]
                    by_cases hle : unaryLeW (true :: unaryWord i) (nUFn u) = true
                    · simp only [hle, ↓reduceIte]
                      have hdrop := decNat_len_drop hdn
                      refine Or.inr ⟨pairWord (pairWord [true, true] (unaryWord i)) revW, r', rfl, ?_⟩
                      simp only [pairWord_length, unaryWord_length, List.length_cons, List.length_nil] at hinv ⊢
                      omega
                    · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl)
  exact (core_iteBool
    (core_and_bool (core_headD_false (core_fst_of hloop))
      (core_isNil_of (core_snd_of (core_snd_of hloop))))
    (core_pair (core_const [true]) (core_fst_of (core_snd_of hloop)))
    hfail).of_eq fun _ => rfl
private def mkLitW (pos : Bool) (vU : Word) : Word :=
  pairWord [pos] vU
private def mkCls1W (l1 : Word) : Word :=
  pairWord l1 []
private def mkCls2W (l1 l2 : Word) : Word :=
  pairWord l1 (pairWord l2 [])
private def mkCls3W (l1 l2 l3 : Word) : Word :=
  pairWord l1 (pairWord l2 (pairWord l3 []))
private def tseitinStepW (tokW acc : Word) : Word :=
  if !(fstWord acc).headD false then pairWord [false] []
  else
    let nvU := fstWord (sndWord acc)
    let stkW := fstWord (sndWord (sndWord acc))
    let clsW := sndWord (sndWord (sndWord acc))
    let tag := fstWord tokW
    let pay := sndWord tokW
    let b0 := tag.headD false
    let b1 := tag.tail.headD false
    if !b0 && !b1 then
      let c0 := mkCls1W (mkLitW false nvU)
      pairWord [true] (pairWord (true :: nvU) (pairWord (pairWord nvU stkW) (pairWord c0 clsW)))
    else if b0 && b1 then
      pairWord [true] (pairWord nvU (pairWord (pairWord pay stkW) clsW))
    else if !b0 && b1 then
      if !isPairWord stkW then pairWord [false] []
      else
        let w1U := fstWord stkW
        let stkR := sndWord stkW
        let cA := mkCls2W (mkLitW false nvU) (mkLitW false w1U)
        let cB := mkCls2W (mkLitW true nvU) (mkLitW true w1U)
        pairWord [true] (pairWord (true :: nvU)
          (pairWord (pairWord nvU stkR) (pairWord cA (pairWord cB clsW))))
    else
      if !isPairWord stkW then pairWord [false] []
      else
        let w1U := fstWord stkW
        let stk1 := sndWord stkW
        if !isPairWord stk1 then pairWord [false] []
        else
          let w2U := fstWord stk1
          let stkR := sndWord stk1
          let c1 := mkCls2W (mkLitW false nvU) (mkLitW true w1U)
          let c2 := mkCls2W (mkLitW false nvU) (mkLitW true w2U)
          let c3 := mkCls3W (mkLitW true nvU) (mkLitW false w1U) (mkLitW false w2U)
          pairWord [true] (pairWord (true :: nvU)
            (pairWord (pairWord nvU stkR) (pairWord c1 (pairWord c2 (pairWord c3 clsW)))))
private def encTseitinState : Option (Nat × List Nat × List Clause) → Word
  | none => pairWord [false] []
  | some (nv, stk, cls) =>
      pairWord [true] (pairWord (unaryWord nv)
        (pairWord (encodeWordList (stk.map unaryWord)) (encodeWordList (cls.map structClause))))
private theorem tseitinStepW_spec (st : Option (Nat × List Nat × List Clause)) (t : FormulaTok) :
    tseitinStepW (encTok t) (encTseitinState st) =
      encTseitinState (st.bind fun s => tseitinStep s t) := by
  cases st with
  | none => simp [encTseitinState, tseitinStepW, fstWord_pairWord]
  | some s =>
      rcases s with ⟨nv, stk, cls⟩
      cases t with
      | falsum =>
          simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
            sndWord_pairWord, unaryWord, List.replicate_succ, encodeWordList, structClause,
            structLit, mkCls1W, mkLitW]
      | var i =>
          simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
            sndWord_pairWord, encodeWordList]
      | neg =>
          cases stk with
          | nil =>
              simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
                sndWord_pairWord, encodeWordList, show isPairWord [] = false from rfl]
          | cons w₁ stkR =>
              simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
                sndWord_pairWord, unaryWord, List.replicate_succ, encodeWordList,
                isPairWord_pairWord, structClause, structLit, mkCls2W, mkLitW]
      | conj =>
          rcases stk with _ | ⟨w₁, _ | ⟨w₂, stkR⟩⟩
          · simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
              sndWord_pairWord, encodeWordList, show isPairWord [] = false from rfl]
          · simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
              sndWord_pairWord, encodeWordList, isPairWord_pairWord, show isPairWord [] = false from rfl]
          · simp [encTok, encTseitinState, tseitinStepW, tseitinStep, fstWord_pairWord,
              sndWord_pairWord, unaryWord, List.replicate_succ, encodeWordList,
              isPairWord_pairWord, structClause, structLit, mkCls2W, mkCls3W, mkLitW]
private def tseitinFoldW (nU revToksW : Word) : Word :=
  (decodeWordList revToksW).foldl (fun acc tokW => tseitinStepW tokW acc)
    (pairWord [true] (pairWord nU (pairWord [] [])))
private theorem tseitinFoldW_spec (n : Nat) (revToks : List FormulaTok) :
    tseitinFoldW (unaryWord n) (encodeWordList (revToks.map encTok)) =
      encTseitinState (tseitinFold n revToks) := by
  unfold tseitinFoldW tseitinFold
  rw [decodeWordList_encodeWordList]
  have hinit : pairWord [true] (pairWord (unaryWord n) (pairWord [] [])) =
      encTseitinState (some (n, [], [])) := rfl
  rw [hinit]
  generalize (some (n, ([] : List Nat), ([] : List Clause))) = st0
  induction revToks generalizing st0 with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, List.foldl_cons, tseitinStepW_spec]
      exact ih _
private theorem core_tseitinStepW :
    CorePolyTimeFn (fun p => tseitinStepW (fstWord p) (fstWord (sndWord p))) := by
  have htok := core_fst
  have hacc := core_fst_of core_snd
  have hfail := core_const (pairWord [false] [])
  have hnvU := core_fst_of (core_snd_of hacc)
  have hstkW := core_fst_of (core_snd_of (core_snd_of hacc))
  have hclsW := core_snd_of (core_snd_of (core_snd_of hacc))
  have htag := core_fst_of htok
  have hpay := core_snd_of htok
  have hb0 := core_headD_false htag
  have hb1 := core_headD_false (core_tailW_of htag)
  have hlit (b : Bool) (v : Word → Word) (hv : CorePolyTimeFn v) :
      CorePolyTimeFn (fun p => mkLitW b (v p)) :=
    core_pair (core_const [b]) hv
  have hc1 (l1 : Word → Word) (h1 : CorePolyTimeFn l1) :
      CorePolyTimeFn (fun p => mkCls1W (l1 p)) :=
    core_pair h1 (core_const [])
  have hc2 (l1 l2 : Word → Word) (h1 : CorePolyTimeFn l1) (h2 : CorePolyTimeFn l2) :
      CorePolyTimeFn (fun p => mkCls2W (l1 p) (l2 p)) :=
    core_pair h1 (core_pair h2 (core_const []))
  have hc3 (l1 l2 l3 : Word → Word)
      (h1 : CorePolyTimeFn l1) (h2 : CorePolyTimeFn l2) (h3 : CorePolyTimeFn l3) :
      CorePolyTimeFn (fun p => mkCls3W (l1 p) (l2 p) (l3 p)) :=
    core_pair h1 (core_pair h2 (core_pair h3 (core_const [])))
  have hw1U := core_fst_of hstkW
  have hstk1 := core_snd_of hstkW
  have hw2U := core_fst_of hstk1
  have hstkR2 := core_snd_of hstk1
  have hbrFalsum := core_pair (core_const [true])
    (core_pair (core_consBit_of hnvU true)
      (core_pair (core_pair hnvU hstkW)
        (core_pair (hc1 _ (hlit false _ hnvU)) hclsW)))
  have hbrVar := core_pair (core_const [true])
    (core_pair hnvU (core_pair (core_pair hpay hstkW) hclsW))
  have hbrNeg := core_iteBool (core_not_bool (core_isPairWord hstkW)) hfail
    (core_pair (core_const [true])
      (core_pair (core_consBit_of hnvU true)
        (core_pair (core_pair hnvU hstk1)
          (core_pair (hc2 _ _ (hlit false _ hnvU) (hlit false _ hw1U))
            (core_pair (hc2 _ _ (hlit true _ hnvU) (hlit true _ hw1U)) hclsW)))))
  have hbrConj := core_iteBool (core_not_bool (core_isPairWord hstkW)) hfail
    (core_iteBool (core_not_bool (core_isPairWord hstk1)) hfail
      (core_pair (core_const [true])
        (core_pair (core_consBit_of hnvU true)
          (core_pair (core_pair hnvU hstkR2)
            (core_pair (hc2 _ _ (hlit false _ hnvU) (hlit true _ hw1U))
              (core_pair (hc2 _ _ (hlit false _ hnvU) (hlit true _ hw2U))
                (core_pair
                  (hc3 _ _ _ (hlit true _ hnvU) (hlit false _ hw1U) (hlit false _ hw2U))
                  hclsW)))))))
  exact (core_iteBool (core_not_bool (core_headD_false (core_fst_of hacc))) hfail
    (core_iteBool (core_and_bool (core_not_bool hb0) (core_not_bool hb1)) hbrFalsum
      (core_iteBool (core_and_bool hb0 hb1) hbrVar
        (core_iteBool (core_and_bool (core_not_bool hb0) hb1) hbrNeg hbrConj)))).of_eq fun _ => rfl
private theorem step_linear_bound (c wLen sLen M k k' : Nat)
    (hw : wLen ≤ c * M) (hs : sLen ≤ c * M * k) (hkk : k + 1 ≤ k') :
    wLen + sLen ≤ c * M * k' := by
  calc wLen + sLen ≤ c * M + c * M * k := Nat.add_le_add hw hs
    _ = c * M * (k + 1) := by ring
    _ ≤ c * M * k' := Nat.mul_le_mul_left (c * M) hkk
private theorem core_tseitinFoldW {nUFn revFn : Word → Word}
    (hnU : CorePolyTimeFn nUFn) (hrev : CorePolyTimeFn revFn) :
    CorePolyTimeFn (fun u => tseitinFoldW (nUFn u) (revFn u)) := by
  rcases hnU with ⟨wn⟩; rcases hrev with ⟨wr⟩
  let D := max wn.deg wr.deg
  let CM := wn.coeff + wr.coeff + 1
  have hM_bd : ∀ u : Word, (nUFn u).length + (revFn u).length + 1 ≤
      CM * (u.length + 1) ^ D := fun u => by
    have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow D _ hn
    have h1n : (nUFn u).length ≤ wn.coeff * (u.length + 1) ^ D :=
      le_trans (wn.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
    have h1r : (revFn u).length ≤ wr.coeff * (u.length + 1) ^ D :=
      le_trans (wr.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
    dsimp only [CM]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  refine core_foldWordList ⟨wr⟩
    (core_pair (core_const [true]) (core_pair ⟨wn⟩ (core_pair (core_const []) (core_const []))))
    core_tseitinStepW
    (fun u rem acc =>
      let M := (nUFn u).length + (revFn u).length + 1
      let k := (revFn u).length - rem.length
      acc = pairWord [false] [] ∨ ∃ nvU stkW clsW, acc = pairWord [true] (pairWord nvU (pairWord stkW clsW)) ∧
          nvU.length ≤ (nUFn u).length + k ∧ (∀ w ∈ decodeWordList stkW, w.length ≤ M) ∧ stkW.length ≤ 3 * M * k ∧
          clsW.length ≤ 165 * M * k)
    (500 * CM ^ 2) (2 * D)
    (fun u => Or.inr ⟨nUFn u, [], [], rfl, by simp, fun _ h => by simp [decodeWordList_nil] at h, by simp, by simp⟩)
    (fun u rem acc hrem_le hp hQ => ?_)
    (fun u rem acc hrem_le _ hQ => ?_)
  · let M := (nUFn u).length + (revFn u).length + 1
    let k := (revFn u).length - rem.length
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hkM : k ≤ M := by dsimp only [M, k]; omega
    have hMM : M ^ 2 ≤ CM ^ 2 * (u.length + 1) ^ (2 * D) := by
      have hm := hM_bd u
      calc M ^ 2 ≤ (CM * (u.length + 1) ^ D) ^ 2 := Nat.pow_le_pow_left hm 2
        _ = CM ^ 2 * (u.length + 1) ^ (2 * D) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have h1_2D : 1 ≤ CM ^ 2 * (u.length + 1) ^ (2 * D) :=
      le_trans (Nat.one_le_pow 2 M hM1) hMM
    rcases hQ with rfl | ⟨nvU, stkW, clsW, rfl, hnv_le, hstk_mem, hstk_le, hcls_le⟩
    · refine ⟨?_, Or.inl ?_⟩
      · rw [pairWord_length]; simp
        calc 3 ≤ 500 * (CM ^ 2 * (u.length + 1) ^ (2 * D)) := by omega
          _ = (500 * CM ^ 2) * (u.length + 1) ^ (2 * D) := by ring
      · simp [tseitinStepW, fstWord_pairWord]
    · have hnvM : nvU.length ≤ M := by dsimp only [M, k] at hnv_le ⊢; omega
      have hacc_bd : (pairWord [true] (pairWord nvU (pairWord stkW clsW))).length ≤
          (500 * CM ^ 2) * (u.length + 1) ^ (2 * D) := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        simp only [List.length_cons, List.length_nil]
        have hstkM2 : stkW.length ≤ 3 * M ^ 2 := by
          calc stkW.length ≤ 3 * M * k := hstk_le
            _ ≤ 3 * M * M := Nat.mul_le_mul_left _ hkM
            _ = 3 * M ^ 2 := by ring
        have hclsM2 : clsW.length ≤ 165 * M ^ 2 := by
          calc clsW.length ≤ 165 * M * k := hcls_le
            _ ≤ 165 * M * M := Nat.mul_le_mul_left _ hkM
            _ = 165 * M ^ 2 := by ring
        have hnvM2 : nvU.length ≤ M ^ 2 :=
          le_trans hnvM (by simpa [Nat.pow_two] using Nat.le_mul_of_pos_right M hM1)
        have htot : 2 * 1 + (2 * nvU.length + (2 * stkW.length + clsW.length + 1) + 1) + 1 ≤
            500 * M ^ 2 := by
          have h1M2 := Nat.one_le_pow 2 M hM1
          clear * - hstkM2 hclsM2 hnvM2 h1M2; omega
        calc _ ≤ 500 * M ^ 2 := htot
          _ ≤ 500 * (CM ^ 2 * (u.length + 1) ^ (2 * D)) := Nat.mul_le_mul_left 500 hMM
          _ = (500 * CM ^ 2) * (u.length + 1) ^ (2 * D) := by ring
      refine ⟨hacc_bd, ?_⟩
      have hrem_drop : (sndWord rem).length + 1 ≤ rem.length := by
        have heq : rem = pairWord (fstWord rem) (sndWord rem) := by
          simp only [isPairWord, beq_iff_eq] at hp; exact hp.symm
        conv_rhs => rw [heq]
        rw [pairWord_length]; omega
      let k' := (revFn u).length - (sndWord rem).length
      have hkk' : k + 1 ≤ k' := by dsimp only [k, k']; omega
      have hpayM : (sndWord (fstWord rem)).length ≤ M := by
        have h1 := sndWord_length_le (fstWord rem)
        have h2 := fstWord_length_le rem
        dsimp only [M]; omega
      have hstk_pop : ∀ {s : Word}, isPairWord s = true →
          (∀ w ∈ decodeWordList s, w.length ≤ M) →
          (fstWord s).length ≤ M ∧ (sndWord s).length ≤ s.length ∧
            (∀ w ∈ decodeWordList (sndWord s), w.length ≤ M) := fun {s} hs hmem => by
        have hdec : decodeWordList s = fstWord s :: decodeWordList (sndWord s) := by
          rw [PNP.OgiwaraWatanabePeqNPTheorem.decodeWordList]; simp [hs]
        refine ⟨hmem (fstWord s) (by rw [hdec]; exact List.mem_cons_self), sndWord_length_le s,
          fun w hw => hmem w (by rw [hdec]; exact List.mem_cons_of_mem _ hw)⟩
      have hpush_mem : ∀ {x s : Word}, x.length ≤ M →
          (∀ w ∈ decodeWordList s, w.length ≤ M) →
          ∀ w ∈ decodeWordList (pairWord x s), w.length ≤ M := fun hx hms w hw => by
        rw [decodeWordList_pairWord] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hx
        · exact hms w hw'
      have hpush_stk : ∀ {x s : Word}, x.length ≤ M → s.length ≤ 3 * M * k →
          (pairWord x s).length ≤ 3 * M * k' := fun {x s} hx hs => by
        rw [pairWord_length, show 2 * x.length + s.length + 1 = (2 * x.length + 1) + s.length by omega]
        exact step_linear_bound 3 _ _ M k k' (by clear * - hx hM1; omega) hs hkk'
      unfold tseitinStepW
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set tokW := fstWord rem
      cases hb0 : (fstWord tokW).headD false <;> cases hb1 : (fstWord tokW).tail.headD false
      · -- falsum
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        refine Or.inr ⟨true :: nvU, pairWord nvU stkW, pairWord (mkCls1W (mkLitW false nvU)) clsW, rfl,
          by simp; omega, hpush_mem hnvM hstk_mem, hpush_stk hnvM hstk_le, ?_⟩
        simp only [mkCls1W, mkLitW, pairWord_length, List.length_cons, List.length_nil]
        rw [show 2 * (2 * (2 * 1 + nvU.length + 1) + 0 + 1) + clsW.length + 1 =
          (4 * nvU.length + 15) + clsW.length by omega]
        exact step_linear_bound 165 _ _ M k k' (by clear * - hnvM hM1; omega) hcls_le hkk'
      · -- neg
        simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : isPairWord stkW = true
        · simp only [hs1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hw1M, hstk1_le, hstk1_mem⟩ := hstk_pop hs1 hstk_mem
          refine Or.inr ⟨true :: nvU, pairWord nvU (sndWord stkW),
            pairWord (mkCls2W (mkLitW false nvU) (mkLitW false (fstWord stkW)))
              (pairWord (mkCls2W (mkLitW true nvU) (mkLitW true (fstWord stkW))) clsW),
            rfl, by simp; omega, hpush_mem hnvM hstk1_mem, hpush_stk hnvM (le_trans hstk1_le hstk_le), ?_⟩
          simp only [mkCls2W, mkLitW, pairWord_length, List.length_cons, List.length_nil]
          set Lnew := 2 * (2 * (2 * 1 + nvU.length + 1) +
            (2 * (2 * 1 + (fstWord stkW).length + 1) + 0 + 1) + 1) +
            (2 * (2 * (2 * 1 + nvU.length + 1) +
              (2 * (2 * 1 + (fstWord stkW).length + 1) + 0 + 1) + 1) + 1) + 1
          have hsplit : 2 * (2 * (2 * 1 + nvU.length + 1) +
              (2 * (2 * 1 + (fstWord stkW).length + 1) + 0 + 1) + 1) +
              (2 * (2 * (2 * 1 + nvU.length + 1) +
                (2 * (2 * 1 + (fstWord stkW).length + 1) + 0 + 1) + 1) + clsW.length + 1) + 1 =
              Lnew + clsW.length := by dsimp only [Lnew]; omega
          rw [hsplit]
          exact step_linear_bound 165 Lnew clsW.length M k k'
            (by dsimp only [Lnew]; clear * - hnvM hw1M hM1; omega) hcls_le hkk'
        · simp [hs1]
      · -- conj
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : isPairWord stkW = true
        · simp only [hs1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hw1M, hstk1_le, hstk1_mem⟩ := hstk_pop hs1 hstk_mem
          by_cases hs2 : isPairWord (sndWord stkW) = true
          · simp only [hs2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hw2M, hstk2_le, hstk2_mem⟩ := hstk_pop hs2 hstk1_mem
            refine Or.inr ⟨true :: nvU, pairWord nvU (sndWord (sndWord stkW)),
              pairWord (mkCls2W (mkLitW false nvU) (mkLitW true (fstWord stkW)))
                (pairWord (mkCls2W (mkLitW false nvU) (mkLitW true (fstWord (sndWord stkW))))
                  (pairWord (mkCls3W (mkLitW true nvU) (mkLitW false (fstWord stkW))
                    (mkLitW false (fstWord (sndWord stkW)))) clsW)), rfl, by simp; omega, hpush_mem hnvM hstk2_mem,
              hpush_stk hnvM (le_trans hstk2_le (le_trans hstk1_le hstk_le)), ?_⟩
            let c1W := mkCls2W (mkLitW false nvU) (mkLitW true (fstWord stkW))
            let c2W := mkCls2W (mkLitW false nvU) (mkLitW true (fstWord (sndWord stkW)))
            let c3W := mkCls3W (mkLitW true nvU) (mkLitW false (fstWord stkW))
              (mkLitW false (fstWord (sndWord stkW)))
            have hc1 : c1W.length ≤ 6 * M + 21 := by
              dsimp only [c1W, mkCls2W, mkLitW]
              simp only [pairWord_length, List.length_cons, List.length_nil]
              clear * - hnvM hw1M; omega
            have hc2 : c2W.length ≤ 6 * M + 21 := by
              dsimp only [c2W, mkCls2W, mkLitW]
              simp only [pairWord_length, List.length_cons, List.length_nil]
              clear * - hnvM hw2M; omega
            have hc3 : c3W.length ≤ 6 * M + 21 := by
              dsimp only [c3W, mkCls3W, mkLitW]
              simp only [pairWord_length, List.length_cons, List.length_nil]
              clear * - hnvM hw1M hw2M; omega
            change (pairWord c1W (pairWord c2W (pairWord c3W clsW))).length ≤ 165 * M * k'
            rw [pairWord_length, pairWord_length, pairWord_length]
            rw [show 2 * c1W.length + (2 * c2W.length + (2 * c3W.length + clsW.length + 1) + 1) + 1 =
              (2 * c1W.length + 2 * c2W.length + 2 * c3W.length + 3) + clsW.length by omega]
            exact step_linear_bound 165 _ _ M k k'
              (by clear * - hc1 hc2 hc3 hM1; omega) hcls_le hkk'
          · simp [hs2]
        · simp [hs1]
      · -- var
        simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        refine Or.inr ⟨nvU, pairWord (sndWord tokW) stkW, clsW, rfl,
          by omega, hpush_mem hpayM hstk_mem, hpush_stk hpayM hstk_le, ?_⟩
        exact le_trans hcls_le (Nat.mul_le_mul_left (165 * M) (by omega))
  · let M := (nUFn u).length + (revFn u).length + 1
    let k := (revFn u).length - rem.length
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hkM : k ≤ M := by dsimp only [M, k]; omega
    have hMM : M ^ 2 ≤ CM ^ 2 * (u.length + 1) ^ (2 * D) := by
      have hm := hM_bd u
      calc M ^ 2 ≤ (CM * (u.length + 1) ^ D) ^ 2 := Nat.pow_le_pow_left hm 2
        _ = CM ^ 2 * (u.length + 1) ^ (2 * D) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    rcases hQ with rfl | ⟨nvU, stkW, clsW, rfl, hnv_le, _, hstk_le, hcls_le⟩
    · rw [pairWord_length]; simp
      have h1_2D : 1 ≤ CM ^ 2 * (u.length + 1) ^ (2 * D) :=
        le_trans (Nat.one_le_pow 2 M hM1) hMM
      calc 3 ≤ 500 * (CM ^ 2 * (u.length + 1) ^ (2 * D)) := by omega
        _ = (500 * CM ^ 2) * (u.length + 1) ^ (2 * D) := by ring
    · rw [pairWord_length, pairWord_length, pairWord_length]
      simp only [List.length_cons, List.length_nil]
      have hnvM : nvU.length ≤ M := by dsimp only [M, k] at hnv_le ⊢; omega
      have hstkM2 : stkW.length ≤ 3 * M ^ 2 := by
        calc stkW.length ≤ 3 * M * k := hstk_le
          _ ≤ 3 * M * M := Nat.mul_le_mul_left _ hkM
          _ = 3 * M ^ 2 := by ring
      have hclsM2 : clsW.length ≤ 165 * M ^ 2 := by
        calc clsW.length ≤ 165 * M * k := hcls_le
          _ ≤ 165 * M * M := Nat.mul_le_mul_left _ hkM
          _ = 165 * M ^ 2 := by ring
      have hnvM2 : nvU.length ≤ M ^ 2 :=
        le_trans hnvM (by simpa [Nat.pow_two] using Nat.le_mul_of_pos_right M hM1)
      have htot : 2 * 1 + (2 * nvU.length + (2 * stkW.length + clsW.length + 1) + 1) + 1 ≤
          500 * M ^ 2 := by
        have h1M2 := Nat.one_le_pow 2 M hM1
        clear * - hstkM2 hclsM2 hnvM2 h1M2; omega
      calc _ ≤ 500 * M ^ 2 := htot
        _ ≤ 500 * (CM ^ 2 * (u.length + 1) ^ (2 * D)) := Nat.mul_le_mul_left 500 hMM
        _ = (500 * CM ^ 2) * (u.length + 1) ^ (2 * D) := by ring

/-- `CorePolyTimeFn` Tseitin transducer mapping any `SATCertificate.satWord` candidate `xs` to an
equisatisfiable `Fortune79.satWordCNF` word (or `[]` on malformed inputs). -/
def satWordToCNFWord (xs : Word) : Word :=
  let p0 := decNatOptW xs
  if !(fstWord p0).headD false then []
  else
    let nU := fstWord (sndWord p0)
    let body := sndWord (sndWord p0)
    let pt := tokenizeBodyW nU body
    if !(fstWord pt).headD false then []
    else
      let pf := tseitinFoldW nU (sndWord pt)
      if !(fstWord pf).headD false then []
      else
        let nvU := fstWord (sndWord pf)
        let stkW := fstWord (sndWord (sndWord pf))
        let clsW := sndWord (sndWord (sndWord pf))
        if isPairWord stkW && (sndWord stkW).isEmpty then
          let rootU := fstWord stkW
          let unitRoot := mkCls1W (mkLitW true rootU)
          encStructCNFFastW (pairWord nvU (pairWord unitRoot clsW))
        else []

/-- `satWordToCNFWord` is computable in `CorePolyTimeFn`. -/
theorem core_satWordToCNFWord : CorePolyTimeFn satWordToCNFWord := by
  have hp0 := core_decNatOptW core_id
  have hnU := core_fst_of (core_snd_of hp0)
  have hbody := core_snd_of (core_snd_of hp0)
  have hpt := core_tokenizeBodyW hnU hbody
  have hpf := core_tseitinFoldW hnU (core_snd_of hpt)
  have hnvU := core_fst_of (core_snd_of hpf)
  have hstkW := core_fst_of (core_snd_of (core_snd_of hpf))
  have hclsW := core_snd_of (core_snd_of (core_snd_of hpf))
  have hrootU := core_fst_of hstkW
  have hunit := core_pair (core_pair (core_const [true]) hrootU) (core_const [])
  have hsφ := core_pair hnvU (core_pair hunit hclsW)
  exact (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp0))) (core_const [])
    (core_iteBool (core_not_bool (core_headD_false (core_fst_of hpt))) (core_const [])
      (core_iteBool (core_not_bool (core_headD_false (core_fst_of hpf))) (core_const [])
        (core_iteBool
          (core_and_bool (core_isPairWord hstkW) (core_isNil_of (core_snd_of hstkW)))
          (core_encStructCNFFastW hsφ)
          (core_const []))))).of_eq fun _ => rfl

/-- Exact reduction correctness: `SATCertificate.satWord xs = Fortune79.satWordCNF (satWordToCNFWord xs)`. -/
theorem satWordToCNFWord_correct (xs : Word) :
    PNP.SATCertificate.satWord xs = satWordCNF (satWordToCNFWord xs) := by
  rw [← compileFormulaToCNF_spec xs]
  unfold satWordToCNFWord compileFormulaToCNF
  rw [decNatOptW_spec]
  cases decNat xs with
  | none => dsimp only; simp [fstWord_pairWord, satWordCNF, decCNF, decNat]
  | some p =>
      rcases p with ⟨n, body⟩; dsimp only
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, tokenizeBodyW_spec, unaryWord_length]
      cases tokenizeBody n body.length body [] with
      | none => dsimp only; simp [fstWord_pairWord, satWordCNF, decCNF, decNat]
      | some revToks =>
          dsimp only
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, tseitinFoldW_spec]
          cases htf : tseitinFold n revToks with
          | none =>
              dsimp only [encTseitinState]
              simp [fstWord_pairWord, satWordCNF, decCNF, decNat]
          | some q =>
              rcases q with ⟨nv, stk, cls⟩
              dsimp only [encTseitinState]
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              rcases stk with _ | ⟨root, _ | ⟨w₂, stkR⟩⟩
              · have h0 : isPairWord (encodeWordList ([] : List Word)) = false := rfl
                simp [List.map_nil, h0, satWordCNF, decCNF, decNat]
              · simp only [List.map_cons, List.map_nil, encodeWordList, isPairWord_pairWord,
                  sndWord_pairWord, List.isEmpty_nil, Bool.and_self, ↓reduceIte, fstWord_pairWord]
                have hsφ : pairWord (unaryWord nv)
                    (pairWord (mkCls1W (mkLitW true (unaryWord root)))
                      (encodeWordList (cls.map structClause))) =
                    structCNF { numVars := nv, clauses := [⟨root, true⟩] :: cls } := by
                  simp [structCNF, structClause, structLit, encodeWordList, mkCls1W, mkLitW]
                rw [hsφ, encStructCNFFastW_structCNF]
              · simp only [List.map_cons, encodeWordList, isPairWord_pairWord, sndWord_pairWord, Bool.true_and]
                have hne : (pairWord (unaryWord w₂)
                    (encodeWordList (stkR.map unaryWord))).isEmpty = false := by
                  have hlen := pairWord_length (unaryWord w₂) (encodeWordList (stkR.map unaryWord))
                  cases hp : pairWord (unaryWord w₂) (encodeWordList (stkR.map unaryWord)) with
                  | nil => rw [hp] at hlen; simp at hlen
                  | cons _ _ => rfl
                simp [hne, satWordCNF, decCNF, decNat]

/-- **Clocked Cook–Levin `NP`-Completeness of `Fortune79.satWordCNF` (`satWordCNF_clocked_np_complete`):**
Every language `L` in `UniversalMachineNKt.InBM_NP` reduces to `Fortune79.satWordCNF` via an
explicit clocked polynomial-time transducer (`ClockedPolyManyOneReduces L satWordCNF`). -/
theorem satWordCNF_clocked_np_complete (L : Word → Bool)
    (hL : PNP.UniversalMachineNKt.InBM_NP L) :
    ClockedPolyManyOneReduces L satWordCNF := by
  obtain ⟨f, hf_core, hf_corr⟩ := PNP.PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction hL
  refine ⟨{
    map := fun x => satWordToCNFWord (f x)
    computable := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_satWordToCNFWord hf_core)
    correct := fun x => (hf_corr x).trans (satWordToCNFWord_correct (f x))
  }⟩

end CorePolyTseitinCompiler

/-! ## Section 4: Compiled `fortuneDecideSAT`, Non-Collapsed `ClockedFortune79World`, & Re-Anchored Theorems -/

section ClockedFortune79WorldAndCompiler
private def litSatVar0W (b : Bool) (litW : Word) : Bool :=
  (sndWord litW).isEmpty && ((fstWord litW).headD false == b)
private def clauseSatByVar0W (b : Bool) (cW : Word) : Bool :=
  anyWordListW (fun lw ctx => litSatVar0W (ctx.headD false) lw) cW [b]
private def shiftClauseW (cW : Word) : Word :=
  mapWordListW (fun lw _ => pairWord (fstWord lw) (sndWord lw).tail)
    (filterWordListW (fun lw _ => !(sndWord lw).isEmpty) cW []) []
private def restrictVar0W (b : Bool) (sφ : Word) : Word :=
  pairWord (fstWord sφ).tail
    (mapWordListW (fun cw _ => shiftClauseW cw)
      (filterWordListW (fun cw ctx => !clauseSatByVar0W (ctx.headD false) cw)
        (sndWord sφ) [b]) [])
private theorem clauseSatByVar0W_spec (b : Bool) (c : Clause) :
    clauseSatByVar0W b (structClause c) = clauseSatByVar0 b c := by
  unfold clauseSatByVar0W structClause clauseSatByVar0
  rw [anyWordListW_encodeWordList, List.any_map]
  refine List.any_congr rfl fun ℓ => ?_
  unfold litSatVar0W structLit
  rw [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.headD_cons]
  cases h : ℓ.var with
  | zero => simp [unaryWord]
  | succ k => simp [unaryWord, List.replicate_succ]
private theorem shiftClauseW_spec :
    ∀ c : Clause, shiftClauseW (structClause c) = structClause (shiftClause c) := by
  unfold shiftClauseW structClause
  intro c
  rw [filterWordListW_encodeWordList, mapWordListW_encodeWordList]
  refine congrArg encodeWordList ?_
  induction c with
  | nil => rfl
  | cons ℓ ls ih =>
      rcases ℓ with ⟨v, pos⟩
      cases v with
      | zero =>
          simp [structLit, sndWord_pairWord, unaryWord, shiftClause, ih]
      | succ k =>
          simp [structLit, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ, shiftClause, ih]
private theorem restrictVar0W_spec (b : Bool) (φ : CNFFormula) :
    restrictVar0W b (structCNF φ) = structCNF (restrictVar0 φ b) := by
  unfold restrictVar0W structCNF restrictVar0
  rw [fstWord_pairWord, sndWord_pairWord, filterWordListW_encodeWordList, mapWordListW_encodeWordList]
  have hnv : (unaryWord φ.numVars).tail = unaryWord (φ.numVars - 1) := by
    cases φ.numVars with
    | zero => rfl
    | succ k => simp [unaryWord, List.replicate_succ]
  rw [hnv]
  simp only [List.headD_cons]
  refine congrArg (pairWord _) (congrArg encodeWordList ?_)
  induction φ.clauses with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, List.filter_cons, clauseSatByVar0W_spec, List.filterMap_cons]
      cases clauseSatByVar0 b c with
      | true => simp [ih]
      | false => simp [shiftClauseW_spec, ih]
private theorem structClause_shiftClause_length_le :
    ∀ c : Clause, (structClause (shiftClause c)).length ≤ (structClause c).length
  | [] => le_rfl
  | ⟨0, pos⟩ :: ls => by
      have ih := structClause_shiftClause_length_le ls
      simp only [shiftClause, structClause, List.map_cons, encodeWordList, pairWord_length] at ih ⊢
      omega
  | ⟨k + 1, pos⟩ :: ls => by
      have ih := structClause_shiftClause_length_le ls
      simp only [shiftClause, structClause, List.map_cons, encodeWordList, pairWord_length,
        structLit, unaryWord_length] at ih ⊢
      omega
private theorem structCNF_restrictVar0_length_le (φ : CNFFormula) (b : Bool) :
    (structCNF (restrictVar0 φ b)).length ≤ (structCNF φ).length := by
  unfold structCNF restrictVar0; dsimp only
  rw [pairWord_length, pairWord_length, unaryWord_length, unaryWord_length]
  have hnv : φ.numVars - 1 ≤ φ.numVars := Nat.sub_le _ _
  have hcls : ∀ cs : List Clause, (encodeWordList ((cs.filterMap fun c =>
        if clauseSatByVar0 b c then none else some (shiftClause c)).map structClause)).length ≤
      (encodeWordList (cs.map structClause)).length := by
    intro cs; induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.filterMap_cons, List.map_cons, encodeWordList, pairWord_length]
        cases clauseSatByVar0 b c with
        | true => simp only [↓reduceIte]; omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, encodeWordList, pairWord_length]
            have hsh := structClause_shiftClause_length_le c
            omega
  have hc := hcls φ.clauses
  omega
private theorem core_restrictVar0W (b : Bool) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => restrictVar0W b (f u)) := by
  have heq_bit : CorePolyTimeFn (fun q =>
      [(fstWord (fstWord q)).headD false == (sndWord q).headD false]) :=
    (core_eq (core_headD_false (core_fst_of core_fst)) (core_headD_false core_snd)).of_eq
      fun _ => by simp
  have hlitSat : CorePolyTimeFn (fun q => [litSatVar0W ((sndWord q).headD false) (fstWord q)]) :=
    core_and_bool (core_isNil_of (core_snd_of core_fst)) heq_bit
  have hclNotSat : CorePolyTimeFn (fun q =>
      [!clauseSatByVar0W ((sndWord q).headD false) (fstWord q)]) :=
    core_not_bool
      ((core_anyWordListW core_fst
        (core_iteBool (core_headD_false core_snd) (core_const [true]) (core_const [false]))
        hlitSat).of_eq fun q => by
          unfold clauseSatByVar0W; cases (sndWord q).headD false <;> rfl)
  have hsh : CorePolyTimeFn (fun q => shiftClauseW (fstWord q)) :=
    core_mapWordListW_auto
      (core_filterWordListW core_fst (core_const [])
        (core_not_bool (core_isNil_of (core_snd_of core_fst))))
      (core_const [])
      (core_pair (core_fst_of core_fst) (core_tailW_of (core_snd_of core_fst)))
  exact core_pair (core_tailW_of (core_fst_of hf))
    (core_mapWordListW_auto
      (core_filterWordListW (core_snd_of hf) (core_const [b]) hclNotSat)
      (core_const []) hsh)
private def expandFrontierW (FW : Word) : Word :=
  flatMapWordListW
    (fun sψ _ => pairWord (restrictVar0W false sψ) (pairWord (restrictVar0W true sψ) []))
    FW []
private theorem expandFrontierW_spec (F : List CNFFormula) :
    expandFrontierW (encodeWordList (F.map structCNF)) =
      encodeWordList ((expandFrontier F).map structCNF) := by
  unfold expandFrontierW
  rw [flatMapWordListW_encodeWordList]
  simp only [decodeWordList_pairWord, decodeWordList_nil]
  refine congrArg encodeWordList ?_
  induction F with
  | nil => rfl
  | cons ψ Fs ih =>
      simp [expandFrontier, restrictVar0W_spec, ih]
private theorem core_expandFrontierW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => expandFrontierW (f u)) :=
  core_flatMapWordListW_auto hf (core_const [])
    (core_pair (core_restrictVar0W false core_fst)
      (core_pair (core_restrictVar0W true core_fst) (core_const [])))
private def dedupCappedStepW (redMap : Word → Word) (sψ acc boundU : Word) : Word :=
  if !isPairWord acc then acc
  else
    let revKeptW := fstWord acc
    let revSeenW := sndWord acc
    if !unaryLeW (countWordListW revSeenW) boundU then acc
    else
      let lbl := redMap (encStructCNFFastW sψ)
      if containsWordListW revSeenW lbl then acc
      else pairWord (pairWord sψ revKeptW) (pairWord lbl revSeenW)
private def dedupByLabelCappedW (redMap : Word → Word) (boundU FW : Word) : Word :=
  revWordListW (fstWord ((decodeWordList FW).foldl
    (fun acc sψ => dedupCappedStepW redMap sψ acc boundU) (pairWord [] [])))
private theorem foldl_dedupCappedStepW_spec (redMap : Word → Word) (bound : Nat) :
    ∀ (xs : List CNFFormula) (revKept : List Word) (revSeen : List Word), fstWord ((xs.map structCNF).foldl
        (fun acc sψ => dedupCappedStepW redMap sψ acc (unaryWord bound))
        (pairWord (encodeWordList revKept) (encodeWordList revSeen))) =
      encodeWordList (((PNP.Fortune79.dedupByLabelCappedAux
        (fun ψ => redMap (encCNF ψ)) bound revSeen xs).map structCNF).reverse ++ revKept)
  | [], revKept, _ => by
      dsimp only [List.map_nil, List.foldl_nil, PNP.Fortune79.dedupByLabelCappedAux]
      simp [fstWord_pairWord]
  | ψ :: xs, revKept, revSeen => by
      simp only [List.map_cons, List.foldl_cons, PNP.Fortune79.dedupByLabelCappedAux]
      have hstep_gt : ∀ (ys : List CNFFormula) (rkW : Word), revSeen.length > bound →
          (ys.map structCNF).foldl
            (fun acc sψ => dedupCappedStepW redMap sψ acc (unaryWord bound))
            (pairWord rkW (encodeWordList revSeen)) =
          pairWord rkW (encodeWordList revSeen) := by
        intro ys; induction ys with
        | nil => intros; rfl
        | cons y ys' ihy =>
            intro rkW hgt
            simp only [List.map_cons, List.foldl_cons]
            have h0 : dedupCappedStepW redMap (structCNF y)
                (pairWord rkW (encodeWordList revSeen)) (unaryWord bound) =
                pairWord rkW (encodeWordList revSeen) := by
              unfold dedupCappedStepW
              simp [isPairWord_pairWord, sndWord_pairWord, countWordListW_eq,
                decodeWordList_encodeWordList, show ¬(revSeen.length ≤ bound) by omega]
            rw [h0]; exact ihy rkW hgt
      by_cases hgt : revSeen.length > bound
      · simp only [hgt, ↓reduceIte]
        have hall := hstep_gt (ψ :: xs) (encodeWordList revKept) hgt
        simp only [List.map_cons, List.foldl_cons] at hall
        rw [hall]; simp [fstWord_pairWord]
      · have hle : revSeen.length ≤ bound := by omega
        simp only [hgt, ↓reduceIte]
        by_cases hmem : redMap (encCNF ψ) ∈ revSeen
        · have h0 : dedupCappedStepW redMap (structCNF ψ)
              (pairWord (encodeWordList revKept) (encodeWordList revSeen)) (unaryWord bound) =
              pairWord (encodeWordList revKept) (encodeWordList revSeen) := by
            unfold dedupCappedStepW
            simp [isPairWord_pairWord, sndWord_pairWord, countWordListW_eq,
              decodeWordList_encodeWordList, hle, encStructCNFFastW_structCNF, hmem]
          simp only [hmem, ↓reduceIte]; rw [h0]
          exact foldl_dedupCappedStepW_spec redMap bound xs revKept revSeen
        · have h0 : dedupCappedStepW redMap (structCNF ψ)
              (pairWord (encodeWordList revKept) (encodeWordList revSeen)) (unaryWord bound) =
              pairWord (encodeWordList (structCNF ψ :: revKept))
                (encodeWordList (redMap (encCNF ψ) :: revSeen)) := by
            unfold dedupCappedStepW
            simp [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, countWordListW_eq,
              decodeWordList_encodeWordList, hle, encStructCNFFastW_structCNF, hmem, encodeWordList]
          simp only [hmem, ↓reduceIte]; rw [h0]
          have ih := foldl_dedupCappedStepW_spec redMap bound xs
            (structCNF ψ :: revKept) (redMap (encCNF ψ) :: revSeen)
          simpa [List.reverse_cons, List.append_assoc] using ih
private theorem dedupByLabelCappedW_spec (redMap : Word → Word) (bound : Nat)
    (F : List CNFFormula) :
    dedupByLabelCappedW redMap (unaryWord bound) (encodeWordList (F.map structCNF)) =
      encodeWordList ((dedupByLabelCapped (fun ψ => redMap (encCNF ψ)) bound F).map structCNF) := by
  unfold dedupByLabelCappedW dedupByLabelCapped
  rw [decodeWordList_encodeWordList]
  have h := foldl_dedupCappedStepW_spec redMap bound F [] []
  have hnil : encodeWordList ([] : List Word) = [] := rfl
  rw [hnil] at h
  rw [h, List.append_nil, revWordListW_encodeWordList, List.reverse_reverse]
private theorem core_dedupByLabelCappedW {redMap boundFn FFn : Word → Word}
    (hRed : CorePolyTimeFn redMap) (hbound : CorePolyTimeFn boundFn)
    (hF : CorePolyTimeFn FFn) :
    CorePolyTimeFn (fun u => dedupByLabelCappedW redMap (boundFn u) (FFn u)) := by
  have hsψ := core_fst
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hbound_u := core_comp hbound hu
  have hrevKept := core_fst_of hacc
  have hrevSeen := core_snd_of hacc
  have hlbl := core_comp hRed (core_encStructCNFFastW hsψ)
  have hstep : CorePolyTimeFn (fun p =>
      dedupCappedStepW redMap (fstWord p) (fstWord (sndWord p)) (boundFn (sndWord (sndWord p)))) :=
    (core_iteBool (core_not_bool (core_isPairWord hacc)) hacc
      (core_iteBool
        (core_not_bool (core_unaryLeW (core_countWordListW hrevSeen) hbound_u))
        hacc
        (core_iteBool (core_containsWordListW hrevSeen hlbl) hacc
          (core_pair (core_pair hsψ hrevKept) (core_pair hlbl hrevSeen))))).of_eq fun _ => rfl
  rcases hF with ⟨wF⟩
  have hlblF : CorePolyTimeFn (fun u => redMap (encStructCNFFastW u)) :=
    core_comp hRed (core_encStructCNFFastW core_id)
  rcases hlblF with ⟨wL⟩
  let cL := wL.coeff * (wF.coeff + 1) ^ wL.deg
  have hfold := @core_foldWordList_add FFn (fun _ => pairWord [] [])
    (fun sψ acc u => dedupCappedStepW redMap sψ acc (boundFn u))
    ⟨wF⟩ (core_pair (core_const []) (core_const [])) hstep
    (4 * wF.coeff + 2 * cL + 4)
    (wF.deg + wF.deg * wL.deg)
    (fun u sψ acc hsψ_le => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      let E := wF.deg + wF.deg * wL.deg
      have h1E : 1 ≤ (u.length + 1) ^ E := Nat.one_le_pow E _ hn
      have hF_le : sψ.length ≤ wF.coeff * (u.length + 1) ^ wF.deg :=
        le_trans hsψ_le (wF.len_le u)
      have hF_E : sψ.length ≤ wF.coeff * (u.length + 1) ^ E :=
        le_trans hF_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_right _ _)))
      have hlbl_le : (redMap (encStructCNFFastW sψ)).length ≤ cL * (u.length + 1) ^ E := by
        have hs1 : sψ.length + 1 ≤ (wF.coeff + 1) * (u.length + 1) ^ wF.deg := by
          have h1d : 1 ≤ (u.length + 1) ^ wF.deg := Nat.one_le_pow _ _ hn
          rw [Nat.add_mul, Nat.one_mul]; omega
        calc (redMap (encStructCNFFastW sψ)).length
            ≤ wL.coeff * (sψ.length + 1) ^ wL.deg := wL.len_le sψ
          _ ≤ wL.coeff * ((wF.coeff + 1) * (u.length + 1) ^ wF.deg) ^ wL.deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs1 _)
          _ = cL * (u.length + 1) ^ (wF.deg * wL.deg) := by
              dsimp only [cL]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
          _ ≤ cL * (u.length + 1) ^ E :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_left _ _))
      unfold dedupCappedStepW
      by_cases hp : isPairWord acc = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (!unaryLeW (countWordListW (sndWord acc)) (boundFn u)) = true
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : containsWordListW (sndWord acc) (redMap (encStructCNFFastW sψ)) = true
          · simp only [h2, ↓reduceIte]; omega
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, pairWord_length]
            have hacc_eq : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
              have heq : acc = pairWord (fstWord acc) (sndWord acc) := by
                simp only [isPairWord, beq_iff_eq] at hp; exact hp.symm
              conv_lhs => rw [heq]
              exact pairWord_length _ _
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
            dsimp only [E] at hF_E hlbl_le h1E
            clear * - hacc_eq hF_E hlbl_le h1E; omega
      · simp [hp])
  exact core_revWordListW (core_fst_of hfold)
private def fortuneStepW (redMap : Word → Word) (boundU st : Word) : Word :=
  if (fstWord st).headD false then st
  else
    let dU := fstWord (sndWord st)
    let FW := sndWord (sndWord st)
    if dU.isEmpty then
      pairWord [true] [anyWordListW (fun sψ _ => evalStructCNFW sψ []) FW []]
    else if dU.tail.isEmpty then
      if !unaryLeW (countWordListW FW) boundU then pairWord [true] [true]
      else
        let leaves := expandFrontierW FW
        pairWord [true] [anyWordListW (fun sψ _ => evalStructCNFW sψ []) leaves []]
    else
      if !unaryLeW (countWordListW FW) boundU then pairWord [true] [true]
      else
        let children := expandFrontierW FW
        let nextFW := dedupByLabelCappedW redMap boundU children
        if !unaryLeW (countWordListW nextFW) boundU then pairWord [true] [true]
        else pairWord [false] (pairWord dU.tail nextFW)
private theorem repeat_fortuneStepW_done (redMap : Word → Word) (boundU : Word) (b : Bool) :
    ∀ s : Nat, Nat.repeat (fortuneStepW redMap boundU) s (pairWord [true] [b]) =
      pairWord [true] [b]
  | 0 => rfl
  | s + 1 => by
      change fortuneStepW redMap boundU (Nat.repeat (fortuneStepW redMap boundU) s _) = _
      rw [repeat_fortuneStepW_done redMap boundU b s]
      simp [fortuneStepW, fstWord_pairWord]
private theorem any_evalStructCNFW_empty (F : List CNFFormula) :
    anyWordListW (fun sψ _ => evalStructCNFW sψ []) (encodeWordList (F.map structCNF)) [] =
      F.any (evalCNF (fun _ => false)) := by
  rw [anyWordListW_encodeWordList, List.any_map]
  refine List.any_congr rfl fun ψ => ?_
  rw [Function.comp_apply, evalStructCNFW_spec]
  rfl
private theorem repeat_fortuneStepW_spec (redMap : Word → Word) (bound : Nat) :
    ∀ (d s : Nat) (F : List CNFFormula), d < s →
      Nat.repeat (fortuneStepW redMap (unaryWord bound)) s
        (pairWord [false] (pairWord (unaryWord d) (encodeWordList (F.map structCNF)))) =
      pairWord [true] [(fortuneLoopWithCost (fun ψ => redMap (encCNF ψ)) bound d F).1]
  | 0, s + 1, F, _ => by
      rw [nat_repeat_succ_inner]
      have h1 : fortuneStepW redMap (unaryWord bound)
          (pairWord [false] (pairWord (unaryWord 0) (encodeWordList (F.map structCNF)))) =
          pairWord [true] [F.any (evalCNF (fun _ => false))] := by
        simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, any_evalStructCNFW_empty]
      rw [h1, repeat_fortuneStepW_done]
      simp [fortuneLoopWithCost]
  | 1, s + 1, F, _ => by
      rw [nat_repeat_succ_inner]
      by_cases hgt : F.length > bound
      · have h1 : fortuneStepW redMap (unaryWord bound)
            (pairWord [false] (pairWord (unaryWord 1) (encodeWordList (F.map structCNF)))) =
            pairWord [true] [true] := by
          simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, countWordListW_eq,
            decodeWordList_encodeWordList]; omega
        rw [h1, repeat_fortuneStepW_done]; simp [fortuneLoopWithCost, hgt]
      · have h1 : fortuneStepW redMap (unaryWord bound)
            (pairWord [false] (pairWord (unaryWord 1) (encodeWordList (F.map structCNF)))) =
            pairWord [true] [(expandFrontier F).any (evalCNF (fun _ => false))] := by
          simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, countWordListW_eq,
            decodeWordList_encodeWordList, expandFrontierW_spec, any_evalStructCNFW_empty]; omega
        rw [h1, repeat_fortuneStepW_done]; simp [fortuneLoopWithCost, hgt]
  | d + 2, s + 1, F, hlt => by
      rw [nat_repeat_succ_inner]
      have htail : (unaryWord (d + 2)).tail = unaryWord (d + 1) := by
        simp [unaryWord, List.replicate_succ]
      have hne0 : (unaryWord (d + 2)).isEmpty = false := by
        simp [unaryWord, List.replicate_succ]
      have hne1 : (unaryWord (d + 1)).isEmpty = false := by
        simp [unaryWord, List.replicate_succ]
      by_cases hgt : F.length > bound
      · have h1 : fortuneStepW redMap (unaryWord bound)
            (pairWord [false] (pairWord (unaryWord (d + 2)) (encodeWordList (F.map structCNF)))) =
            pairWord [true] [true] := by
          unfold fortuneStepW
          simp [fstWord_pairWord, sndWord_pairWord, hne0, htail, hne1, countWordListW_eq,
            decodeWordList_encodeWordList]; omega
        rw [h1, repeat_fortuneStepW_done]; simp [fortuneLoopWithCost, hgt]
      · have hle_t : unaryLeW (unaryWord F.length) (unaryWord bound) = true := by
          simp [unaryLeW_eq]; omega
        let f := fun ψ => redMap (encCNF ψ)
        let children := expandFrontier F
        by_cases hover : (dedupByLabel f children).length > bound
        · have hcap_len : (dedupByLabelCapped f bound children).length = bound + 1 :=
            (dedupByLabelCapped_overflow_iff f bound children).mpr hover
          have hle_cap_f : unaryLeW (unaryWord (dedupByLabelCapped f bound children).length)
              (unaryWord bound) = false := by
            rw [hcap_len]; simp [unaryLeW_eq]
          have h1 : fortuneStepW redMap (unaryWord bound)
              (pairWord [false] (pairWord (unaryWord (d + 2))
                (encodeWordList (F.map structCNF)))) = pairWord [true] [true] := by
            unfold fortuneStepW
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true,
              ↓reduceIte, hne0, htail, hne1, countWordListW_eq, decodeWordList_encodeWordList,
              List.length_map, hle_t, Bool.not_true, expandFrontierW_spec, dedupByLabelCappedW_spec]
            change (if !unaryLeW (unaryWord (dedupByLabelCapped f bound children).length)
                (unaryWord bound) then pairWord [true] [true] else _) = _
            rw [hle_cap_f]; rfl
          rw [h1, repeat_fortuneStepW_done]
          simp [fortuneLoopWithCost, hgt, f, children, hover]
        · have hcap_eq : dedupByLabelCapped f bound children = dedupByLabel f children :=
            dedupByLabelCapped_eq_dedupByLabel f bound children (by omega)
          have hle_cap_t : unaryLeW (unaryWord (dedupByLabelCapped f bound children).length)
              (unaryWord bound) = true := by
            rw [hcap_eq]; simp [unaryLeW_eq]; omega
          have h1 : fortuneStepW redMap (unaryWord bound)
              (pairWord [false] (pairWord (unaryWord (d + 2))
                (encodeWordList (F.map structCNF)))) =
              pairWord [false] (pairWord (unaryWord (d + 1))
                (encodeWordList ((dedupByLabel f children).map structCNF))) := by
            unfold fortuneStepW
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true,
              ↓reduceIte, hne0, htail, hne1, countWordListW_eq, decodeWordList_encodeWordList,
              List.length_map, hle_t, Bool.not_true, expandFrontierW_spec, dedupByLabelCappedW_spec]
            change (if !unaryLeW (unaryWord (dedupByLabelCapped f bound children).length)
                (unaryWord bound) then pairWord [true] [true] else _) = _
            rw [hle_cap_t, hcap_eq]; rfl
          rw [h1, repeat_fortuneStepW_spec redMap bound (d + 1) s (dedupByLabel f children)
            (by omega)]
          simp [fortuneLoopWithCost, hgt, f, children, hover]
  | _, 0, _, hlt => by omega
private def fortuneDecideStructW (redMap : Word → Word) (boundU sφ : Word) : Bool :=
  let nvU := fstWord sφ
  let initSt := pairWord [false] (pairWord nvU (pairWord sφ []))
  let res := Nat.repeat (fortuneStepW redMap boundU) (true :: nvU).length initSt
  (sndWord res).headD false
private theorem fortuneDecideStructW_spec (redMap : Word → Word) (bound : Nat) (φ : CNFFormula) :
    fortuneDecideStructW redMap (unaryWord bound) (structCNF φ) =
      fortuneDecideSAT (fun ψ => redMap (encCNF ψ)) bound φ := by
  unfold fortuneDecideStructW fortuneDecideSAT PNP.Fortune79.fortuneDecideSATWithCost
  dsimp only
  have hnv : fstWord (structCNF φ) = unaryWord φ.numVars := by
    simp [structCNF, fstWord_pairWord]
  have hF0 : pairWord (structCNF φ) [] = encodeWordList ([φ].map structCNF) := rfl
  rw [hnv, hF0]
  have hlen : (true :: unaryWord φ.numVars).length = φ.numVars + 1 := by simp
  rw [hlen, repeat_fortuneStepW_spec redMap bound φ.numVars (φ.numVars + 1) [φ]
    (Nat.lt_succ_self _)]
  simp [sndWord_pairWord]
private theorem encodeWordList_uniform_length_le (L : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ L) →
      (encodeWordList ws).length ≤ ws.length * (2 * L + 1)
  | [], _ => by simp [encodeWordList]
  | w :: ws, hbd => by
      have hw : w.length ≤ L := hbd w List.mem_cons_self
      have ih := encodeWordList_uniform_length_le L ws
        (fun u hu => hbd u (List.mem_cons_of_mem w hu))
      simp only [encodeWordList, pairWord_length, List.length_cons]
      calc 2 * w.length + (encodeWordList ws).length + 1
          ≤ (2 * L + 1) + ws.length * (2 * L + 1) := by omega
        _ = (ws.length + 1) * (2 * L + 1) := by ring
private def safeCNF (w : Word) : CNFFormula :=
  match decCNF w with
  | some φ => φ
  | none => ⟨0, []⟩
private def safeStructCNFW (w : Word) : Word :=
  let d := decCNFOptW w
  if (fstWord d).headD false then sndWord d else structCNF ⟨0, []⟩
private theorem safeStructCNFW_eq (w : Word) :
    safeStructCNFW w = structCNF (safeCNF w) := by
  unfold safeStructCNFW safeCNF
  rw [decCNFOptW_spec]
  cases decCNF w <;> simp [fstWord_pairWord, sndWord_pairWord]
private theorem core_safeStructCNFW : CorePolyTimeFn safeStructCNFW := by
  have hd := core_decCNFOptW core_id
  exact (core_iteBool (core_headD_false (core_fst_of hd)) (core_snd_of hd)
    (core_const (structCNF ⟨0, []⟩))).of_eq fun _ => rfl
private theorem core_fortuneDecideStructW_safe {redMap boundFn : Word → Word}
    (hRed : CorePolyTimeFn redMap) (hbound : CorePolyTimeFn boundFn) :
    CorePolyTimeFn (fun u => [fortuneDecideStructW redMap (boundFn u) (safeStructCNFW u)]) := by
  have hsφ := core_safeStructCNFW
  rcases hsφ with ⟨wsφ⟩; rcases hbound with ⟨wB⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hbound_u := core_comp ⟨wB⟩ hu
  have hdU := core_fst_of (core_snd_of hst)
  have hFW := core_snd_of (core_snd_of hst)
  have hev0_item : CorePolyTimeFn (fun q => [evalStructCNFW (fstWord q) []]) := by
    have hev_lit : CorePolyTimeFn (fun q => [evalLitWordW (fstWord q) (sndWord q)]) := by
      have hval := core_headD_false (core_dropUnaryW (core_snd_of core_fst) core_snd)
      exact (core_iteBool (core_headD_false (core_fst_of core_fst)) hval (core_not_bool hval)).of_eq
        fun q => by unfold evalLitWordW; cases (fstWord (fstWord q)).headD false <;> rfl
    have hev_cl : CorePolyTimeFn (fun q =>
        [!anyWordListW (fun litW σ' => evalLitWordW litW σ') (fstWord q) (sndWord q)]) :=
      core_not_bool (core_anyWordListW core_fst core_snd hev_lit)
    exact core_not_bool (core_anyWordListW (core_snd_of core_fst) (core_const []) hev_cl)
  have hanyEv (fF : Word → Word) (hfF : CorePolyTimeFn fF) :
      CorePolyTimeFn (fun p => [anyWordListW (fun sψ _ => evalStructCNFW sψ []) (fF p) []]) :=
    core_anyWordListW hfF (core_const []) hev0_item
  have hDoneT := core_const (pairWord [true] [true])
  have hoverF := core_not_bool (core_unaryLeW (core_countWordListW hFW) hbound_u)
  have hchildren := core_expandFrontierW hFW
  have hnextFW := core_dedupByLabelCappedW hRed hbound_u hchildren
  have hoverNext := core_not_bool (core_unaryLeW (core_countWordListW hnextFW) hbound_u)
  have hstep : CorePolyTimeFn (fun p =>
      fortuneStepW redMap (boundFn (sndWord (sndWord p))) (fstWord (sndWord p))) :=
    (core_iteBool (core_headD_false (core_fst_of hst)) hst
      (core_iteBool (core_isNil_of hdU)
        (core_pair (core_const [true]) (hanyEv _ hFW))
        (core_iteBool (core_isNil_of (core_tailW_of hdU))
          (core_iteBool hoverF hDoneT (core_pair (core_const [true]) (hanyEv _ hchildren)))
          (core_iteBool hoverF hDoneT
            (core_iteBool hoverNext hDoneT
              (core_pair (core_const [false]) (core_pair (core_tailW_of hdU) hnextFW))))))).of_eq
      fun _ => rfl
  let D := wsφ.deg + wB.deg
  let C := 2 * wsφ.coeff + 2 * ((wB.coeff + 1) * (2 * wsφ.coeff + 1)) + 12
  have hloop := @core_loopN_bounded
    (fun u => true :: fstWord (safeStructCNFW u))
    (fun u => pairWord [false] (pairWord (fstWord (safeStructCNFW u))
      (pairWord (safeStructCNFW u) [])))
    (fun st u => fortuneStepW redMap (boundFn u) st)
    (core_consBit_of (core_fst_of ⟨wsφ⟩) true)
    (core_pair (core_const [false])
      (core_pair (core_fst_of ⟨wsφ⟩) (core_pair ⟨wsφ⟩ (core_const []))))
    hstep
    (fun u st =>
      (∃ b : Bool, st = pairWord [true] [b]) ∨ ∃ (d : Nat) (F : List CNFFormula),
        st = pairWord [false] (pairWord (unaryWord d) (encodeWordList (F.map structCNF))) ∧
        d ≤ (safeStructCNFW u).length ∧ F.length ≤ (boundFn u).length + 1 ∧
        ∀ ψ ∈ F, (structCNF ψ).length ≤ (safeStructCNFW u).length)
    C D
    (fun u => by
      refine Or.inr ⟨(safeCNF u).numVars, [safeCNF u], ?_, ?_, by simp, ?_⟩
      · rw [safeStructCNFW_eq u]; simp [structCNF, fstWord_pairWord, encodeWordList]
      · rw [safeStructCNFW_eq u, structCNF, pairWord_length, unaryWord_length]; omega
      · intro ψ hψ; simp only [List.mem_singleton] at hψ; subst hψ
        rw [safeStructCNFW_eq u])
    (fun u st hP => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1D : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow D _ hn
      rcases hP with ⟨b, rfl⟩ | ⟨d, F, rfl, hd_le, hF_card, hF_sz⟩
      · refine ⟨?_, Or.inl ⟨b, ?_⟩⟩
        · rw [pairWord_length]; simp
          have hC : 6 ≤ C := by dsimp only [C]; omega
          exact le_trans (by omega : 4 ≤ C) (Nat.le_mul_of_pos_right C h1D)
        · exact repeat_fortuneStepW_done redMap (boundFn u) b 1
      · have hbd : (pairWord [false]
            (pairWord (unaryWord d) (encodeWordList (F.map structCNF)))).length ≤
            C * (u.length + 1) ^ D := by
          have hFW_le : (encodeWordList (F.map structCNF)).length ≤
              ((boundFn u).length + 1) * (2 * (safeStructCNFW u).length + 1) := by
            have h1 := encodeWordList_uniform_length_le (safeStructCNFW u).length
              (F.map structCNF) (fun w hw => by
                rcases List.mem_map.mp hw with ⟨ψ, hψ, rfl⟩; exact hF_sz ψ hψ)
            rw [List.length_map] at h1
            exact le_trans h1 (Nat.mul_le_mul_right _ hF_card)
          have hsφ_le := wsφ.len_le u
          have hB_le := wB.len_le u
          have h1s : 1 ≤ (u.length + 1) ^ wsφ.deg := Nat.one_le_pow _ _ hn
          have h1b : 1 ≤ (u.length + 1) ^ wB.deg := Nat.one_le_pow _ _ hn
          have hB1 : (boundFn u).length + 1 ≤ (wB.coeff + 1) * (u.length + 1) ^ wB.deg := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hS2 : 2 * (safeStructCNFW u).length + 1 ≤
              (2 * wsφ.coeff + 1) * (u.length + 1) ^ wsφ.deg := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
          have hprod : ((boundFn u).length + 1) * (2 * (safeStructCNFW u).length + 1) ≤
              ((wB.coeff + 1) * (2 * wsφ.coeff + 1)) * (u.length + 1) ^ D := by
            calc _ ≤ ((wB.coeff + 1) * (u.length + 1) ^ wB.deg) *
                    ((2 * wsφ.coeff + 1) * (u.length + 1) ^ wsφ.deg) :=
                  Nat.mul_le_mul hB1 hS2
              _ = ((wB.coeff + 1) * (2 * wsφ.coeff + 1)) *
                    ((u.length + 1) ^ wsφ.deg * (u.length + 1) ^ wB.deg) := by ring
              _ = ((wB.coeff + 1) * (2 * wsφ.coeff + 1)) * (u.length + 1) ^ D := by
                  dsimp only [D]; rw [Nat.pow_add]
          have hd_D : d ≤ wsφ.coeff * (u.length + 1) ^ D :=
            le_trans hd_le (le_trans hsφ_le
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_right _ _))))
          rw [pairWord_length, pairWord_length, unaryWord_length]
          simp only [List.length_cons, List.length_nil]
          dsimp only [C]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
          have hFW_D := le_trans hFW_le hprod
          clear * - hd_D hFW_D h1D; omega
        refine ⟨hbd, ?_⟩
        -- Check `fortuneStepW` transition! Note `(boundFn u)` has length `(boundFn u).length`,
        -- wait: `dedupByLabelCappedW` only inspects `(boundFn u)` via `unaryLeW _ (boundFn u)`,
        -- which depends ONLY on `(boundFn u).length` (`unaryLeW a b = decide (a.length ≤ b.length)`)!
        have hbU_eq : fortuneStepW redMap (boundFn u) =
            fortuneStepW redMap (unaryWord (boundFn u).length) := by
          funext x
          have hul : ∀ a : Word, unaryLeW a (boundFn u) =
              unaryLeW a (unaryWord (boundFn u).length) := fun a => by
            simp [unaryLeW_eq]
          have hded : ∀ FW : Word, dedupByLabelCappedW redMap (boundFn u) FW =
              dedupByLabelCappedW redMap (unaryWord (boundFn u).length) FW := fun FW => by
            unfold dedupByLabelCappedW
            have hfn : (fun acc sψ => dedupCappedStepW redMap sψ acc (boundFn u)) =
                (fun acc sψ => dedupCappedStepW redMap sψ acc (unaryWord (boundFn u).length)) := by
              funext acc sψ; unfold dedupCappedStepW; simp only [hul]
            rw [hfn]
          unfold fortuneStepW; simp only [hul, hded]
        rw [hbU_eq]
        set B := (boundFn u).length
        rcases d with _ | _ | d'
        · refine Or.inl ⟨anyWordListW (fun sψ _ => evalStructCNFW sψ [])
            (encodeWordList (F.map structCNF)) [], ?_⟩
          simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord]
        · by_cases hgt : F.length > B
          · refine Or.inl ⟨true, ?_⟩
            simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, countWordListW_eq,
              decodeWordList_encodeWordList]; omega
          · refine Or.inl ⟨anyWordListW (fun sψ _ => evalStructCNFW sψ [])
              (expandFrontierW (encodeWordList (F.map structCNF))) [], ?_⟩
            simp [fortuneStepW, fstWord_pairWord, sndWord_pairWord, unaryWord, countWordListW_eq,
              decodeWordList_encodeWordList]; omega
        · have htail : (unaryWord (d' + 2)).tail = unaryWord (d' + 1) := by
            simp [unaryWord, List.replicate_succ]
          have hne0 : (unaryWord (d' + 2)).isEmpty = false := by
            simp [unaryWord, List.replicate_succ]
          have hne1 : (unaryWord (d' + 1)).isEmpty = false := by
            simp [unaryWord, List.replicate_succ]
          by_cases hgt : F.length > B
          · refine Or.inl ⟨true, ?_⟩
            unfold fortuneStepW
            simp [fstWord_pairWord, sndWord_pairWord, hne0, htail, hne1, countWordListW_eq,
              decodeWordList_encodeWordList]; omega
          · have ht : unaryLeW (unaryWord F.length) (unaryWord B) = true := by
              simp [unaryLeW_eq]; omega
            let nextF := dedupByLabelCapped (fun ψ => redMap (encCNF ψ)) B (expandFrontier F)
            by_cases hover : nextF.length > B
            · have hfN : unaryLeW (unaryWord nextF.length) (unaryWord B) = false := by
                simp [unaryLeW_eq]; omega
              refine Or.inl ⟨true, ?_⟩
              unfold fortuneStepW
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true,
                ↓reduceIte, hne0, htail, hne1, countWordListW_eq, decodeWordList_encodeWordList,
                List.length_map, ht, Bool.not_true, expandFrontierW_spec, dedupByLabelCappedW_spec]
              change (if !unaryLeW (unaryWord nextF.length) (unaryWord B) then _ else _) = _
              rw [hfN]; rfl
            · have htN : unaryLeW (unaryWord nextF.length) (unaryWord B) = true := by
                simp [unaryLeW_eq]; omega
              refine Or.inr ⟨d' + 1, nextF, ?_, by omega,
                fortune79_frontier_card_le_sparse_plus_one _ B _, fun ψ' hψ' => ?_⟩
              · unfold fortuneStepW
                simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  Bool.false_eq_true, ↓reduceIte, hne0, htail, hne1, countWordListW_eq,
                  decodeWordList_encodeWordList, List.length_map, ht, Bool.not_true,
                  expandFrontierW_spec, dedupByLabelCappedW_spec]
                change (if !unaryLeW (unaryWord nextF.length) (unaryWord B) then _ else _) = _
                rw [htN]; rfl
              · have hch := PNP.Fortune79.mem_of_mem_dedupByLabelCapped _ B hψ'
                rw [PNP.Fortune79.mem_expandFrontier_iff] at hch
                rcases hch with ⟨ψ, hψ, rfl | rfl⟩
                · exact le_trans (structCNF_restrictVar0_length_le ψ false) (hF_sz ψ hψ)
                · exact le_trans (structCNF_restrictVar0_length_le ψ true) (hF_sz ψ hψ))
  exact core_headD_false (core_snd_of hloop)

/-- Clocked polynomial-time `CNF` `SAT` solver certificate (`ClockedPolyCNFDeciderCert`),
replacing `Fortune79.PolyCNFDeciderCert` with an actual `ClockedAlternationCore.InBM_P` decider. -/
structure ClockedPolyCNFDeciderCert where
  -- Underlying Boolean decider on binary words.
  decideWord : Word → Bool
  -- Physical clocked `BinaryMachine` polynomial-time membership certificate.
  inP : PNP.ClockedAlternationCore.InBM_P decideWord
  -- Exact soundness and completeness on all well-formed `CNFFormula` encodings.
  correct : ∀ φ : CNFFormula, WellFormedCNF φ → (decideWord (encCNF φ) = true ↔ IsSat φ)

/-- Any `ClockedPolyCNFDeciderCert` places `Fortune79.satWordCNF` into
`ClockedAlternationCore.InBM_P` without any unverified realizability axiom. -/
theorem satWordCNF_inBM_P_of_clockedCert (cert : ClockedPolyCNFDeciderCert) :
    PNP.ClockedAlternationCore.InBM_P satWordCNF := by
  have hdec : CorePolyTimeFn (fun w => [cert.decideWord w]) :=
    (corePolyTimeBool_iff_inBM_P cert.decideWord).mpr cert.inP
  have hd := core_decCNFOptW core_id
  have hsφ := core_snd_of hd
  have hwf_lit : CorePolyTimeFn (fun q => [!unaryLeW (true :: sndWord (fstWord q)) (sndWord q)]) :=
    core_not_bool (core_unaryLeW (core_consBit_of (core_snd_of core_fst) true) core_snd)
  have hwf_cl : CorePolyTimeFn (fun q =>
      [anyWordListW (fun litW nvU' => !unaryLeW (true :: sndWord litW) nvU')
        (fstWord q) (sndWord q)]) :=
    core_anyWordListW core_fst core_snd hwf_lit
  have hwf : CorePolyTimeFn (fun w => [isWellFormedStructCNFW (sndWord (decCNFOptW w))]) :=
    core_not_bool (core_anyWordListW (core_snd_of hsφ) (core_fst_of hsφ) hwf_cl)
  have hcall : CorePolyTimeFn (fun w => [cert.decideWord (encStructCNFFastW (sndWord (decCNFOptW w)))]) :=
    core_comp hdec (core_encStructCNFFastW hsφ)
  have htot := core_and_bool (core_and_bool (core_headD_false (core_fst_of hd)) hwf) hcall
  refine (corePolyTimeBool_iff_inBM_P satWordCNF).mp (htot.of_eq fun w => ?_)
  congr 1; unfold satWordCNF
  rw [decCNFOptW_spec]
  cases decCNF w with
  | none => simp [fstWord_pairWord]
  | some φ =>
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and,
        isWellFormedStructCNFW_spec, encStructCNFFastW_structCNF]
      by_cases h : isWellFormedCNF φ = true
      · have hWF : WellFormedCNF φ := (isWellFormedCNF_iff φ).mp h
        simp only [h, Bool.true_and]
        exact Bool.eq_iff_iff.mpr ((cert.correct φ hWF).trans (PNP.Fortune79.isSatDec_iff hWF).symm)
      · simp [h]

/-- **Compiled Fortune (`1979`) `SAT` Solver Certificate (`clocked_fortune79_unsat_sparse_implies_cert`):**
Compiles `Fortune79.fortuneDecideSAT` into a genuine `ClockedAlternationCore.InBM_P` decider
whenever `unsatWordCNF` reduces via `ClockedPolyManyOneRed` to a polynomially sparse set `S`. -/
theorem clocked_fortune79_unsat_sparse_implies_cert {S : Word → Bool}
    (hS : IsPolySparse S) (R : ClockedPolyManyOneRed unsatWordCNF S) :
    Nonempty ClockedPolyCNFDeciderCert := by
  rcases hS with ⟨hp, hSp⟩
  have hcoreR : CorePolyTimeFn R.map := (corePolyTimeFn_iff_bmPolyTimeFn R.map).mpr R.computable
  rcases hcoreR with ⟨wR⟩
  let qR : PolyBound := ⟨wR.coeff, wR.deg⟩
  let pq : PolyBound := hp.comp qR
  let boundFn : Word → Word := fun w =>
    unaryWord (pq.coeff * ((encStructCNFFastW (safeStructCNFW w)).length + 1) ^ pq.deg)
  have hbound_core : CorePolyTimeFn boundFn :=
    core_polyUnary pq.coeff pq.deg (core_encStructCNFFastW core_safeStructCNFW)
  let decideFn : Word → Bool := fun w =>
    fortuneDecideStructW R.map (boundFn w) (safeStructCNFW w)
  have hdec_inP : PNP.ClockedAlternationCore.InBM_P decideFn :=
    (corePolyTimeBool_iff_inBM_P decideFn).mp
      (core_fortuneDecideStructW_safe ⟨wR⟩ hbound_core)
  refine ⟨⟨decideFn, hdec_inP, fun φ hWF => ?_⟩⟩
  dsimp only [decideFn, boundFn]
  have hsafe : safeCNF (encCNF φ) = φ := by unfold safeCNF; rw [decCNF_encCNF]
  rw [safeStructCNFW_eq (encCNF φ), hsafe, encStructCNFFastW_structCNF]
  have hbound_eq : pq.coeff * ((encCNF φ).length + 1) ^ pq.deg = pq.eval (cnfSize φ) := rfl
  rw [hbound_eq, fortuneDecideStructW_spec]
  refine fortune79_sat_decider_correct hSp ?_ hWF ?_ (PolyBound.eval_comp_ge hp qR (cnfSize φ))
  · intro ψ hWFψ
    rw [← unsatWordCNF_encCNF_iff hWFψ, R.correct (encCNF ψ)]
  · intro ψ hsz
    exact le_trans (wR.toPolyWitness.len_le (encCNF ψ)) (qR.eval_mono hsz)

/-- Clocked repair of `Fortune79ComplexityWorld` parameterized over physical `BMPolyTimeFn`
many-one reductions (`ClockedPolyManyOneReduces`) and clocked `ClockedPolyCNFDeciderCert` solvers. -/
structure ClockedFortune79World where
  -- Deterministic polynomial-time languages `P`.
  InP : (Word → Bool) → Prop
  -- Nondeterministic polynomial-time languages `NP`.
  InNP : (Word → Bool) → Prop
  -- Co-nondeterministic polynomial-time languages `coNP`.
  InCoNP : (Word → Bool) → Prop
  -- Complement characterization `L ∈ coNP ↔ Lᶜ ∈ NP`.
  inCoNP_iff : ∀ L : Word → Bool, InCoNP L ↔ InNP (langCompl L)
  -- Inclusion `P ⊆ NP`.
  P_subset_NP : ∀ L : Word → Bool, InP L → InNP L
  -- Closure of `P` under complementation.
  P_closed_compl : ∀ L : Word → Bool, InP L → InP (langCompl L)
  -- Downward closure of `P` under `ClockedPolyManyOneReduces`.
  P_closed_polyRed : ∀ {L₁ L₂ : Word → Bool}, ClockedPolyManyOneReduces L₁ L₂ → InP L₂ → InP L₁
  -- Canonical `satWordCNF` belongs to `NP`.
  satWord_inNP : InNP satWordCNF
  -- Cook–Levin `NP`-completeness of `satWordCNF` under `ClockedPolyManyOneReduces`.
  satWord_np_complete : ∀ L : Word → Bool, InNP L → ClockedPolyManyOneReduces L satWordCNF
  -- Lifting any clocked `ClockedPolyCNFDeciderCert` into `InP satWordCNF`.
  satWord_inP_of_cert : ClockedPolyCNFDeciderCert → InP satWordCNF

/-- `NP`-hardness in `W : ClockedFortune79World` under `ClockedPolyManyOneReduces`. -/
def ClockedFortune79World.NPHard (W : ClockedFortune79World) (C : Word → Bool) : Prop :=
  ∀ L : Word → Bool, W.InNP L → ClockedPolyManyOneReduces L C

/-- `coNP`-hardness in `W : ClockedFortune79World` under `ClockedPolyManyOneReduces`. -/
def ClockedFortune79World.CoNPHard (W : ClockedFortune79World) (S : Word → Bool) : Prop :=
  ∀ L : Word → Bool, W.InCoNP L → ClockedPolyManyOneReduces L S

/-- `unsatWordCNF` belongs to `W.InCoNP` in every `ClockedFortune79World`. -/
theorem ClockedFortune79World.unsatWord_inCoNP (W : ClockedFortune79World) :
    W.InCoNP unsatWordCNF := by
  rw [W.inCoNP_iff]
  change W.InNP (langCompl (langCompl satWordCNF))
  rw [langCompl_involutive]
  exact W.satWord_inNP

/-- Duality of clocked hardness: `C` is `NP`-hard iff `langCompl C` is `coNP`-hard. -/
theorem ClockedFortune79World.npHard_iff_coNPHard_compl (W : ClockedFortune79World)
    (C : Word → Bool) :
    W.NPHard C ↔ W.CoNPHard (langCompl C) := by
  constructor
  · intro hC L hL
    rcases hC (langCompl L) ((W.inCoNP_iff L).mp hL) with ⟨R⟩
    have Rc := R.compl
    rw [langCompl_involutive] at Rc
    exact ⟨Rc⟩
  · intro hCc L hL
    have hLc : W.InCoNP (langCompl L) := by
      rw [W.inCoNP_iff, langCompl_involutive]; exact hL
    rcases hCc (langCompl L) hLc with ⟨R⟩
    have Rc := R.compl
    rw [langCompl_involutive, langCompl_involutive] at Rc
    exact ⟨Rc⟩

/-- In any `ClockedFortune79World`, `W.InP satWordCNF` implies `P = NP = coNP`. -/
theorem ClockedFortune79World.sat_inP_implies_p_eq_np_eq_conp (W : ClockedFortune79World)
    (hsat : W.InP satWordCNF) :
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧ (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  have hPNP : ∀ L : Word → Bool, W.InP L ↔ W.InNP L := fun L =>
    ⟨W.P_subset_NP L, fun hL => W.P_closed_polyRed (W.satWord_np_complete L hL) hsat⟩
  refine ⟨hPNP, fun L => ?_⟩
  rw [W.inCoNP_iff, ← hPNP (langCompl L)]
  refine ⟨W.P_closed_compl L, fun h => ?_⟩
  have h2 := W.P_closed_compl (langCompl L) h
  rwa [langCompl_involutive] at h2

/-- **Concrete Non-Collapsed `ClockedFortune79World` (`bmClockedFortune79World`):**
Instantiates `ClockedFortune79World` on `(ClockedAlternationCore.InBM_P,
UniversalMachineNKt.InBM_NP, InBM_coNP)` with zero unverified axioms. -/
def bmClockedFortune79World : ClockedFortune79World where
  InP := PNP.ClockedAlternationCore.InBM_P
  InNP := PNP.UniversalMachineNKt.InBM_NP
  InCoNP := InBM_coNP
  inCoNP_iff := fun _ => Iff.rfl
  P_subset_NP := fun _ h => inBM_P_subset_inBM_NP h
  P_closed_compl := fun _ h => inBM_P_closed_compl h
  P_closed_polyRed := fun hRed hP => inBM_P_closed_clockedPolyManyOneRed hRed hP
  satWord_inNP := satWordCNF_inBM_NP.2
  satWord_np_complete := satWordCNF_clocked_np_complete
  satWord_inP_of_cert := satWordCNF_inBM_P_of_clockedCert

/-- **Non-Collapse Witness for `bmClockedFortune79World`:** unlike `Fortune79.collapsedWorld`
(`InP := True`), `bmClockedFortune79World` omits diagonal languages outside `InBM_NP` and `InBM_P`. -/
theorem bmClockedFortune79World_non_collapsed :
    ∃ L : Word → Bool, ¬ bmClockedFortune79World.InNP L ∧ ¬ bmClockedFortune79World.InP L :=
  exists_not_inBM_NP_and_P

/-- The sparse singleton language `fun x => decide (x = [])` belongs to `ClockedAlternationCore.InBM_P`. -/
theorem singletonNil_inBM_P :
    PNP.ClockedAlternationCore.InBM_P (fun x : Word => decide (x = [])) := by
  refine (corePolyTimeBool_iff_inBM_P _).mp (core_isNil.of_eq fun x => ?_)
  cases x <;> rfl

/-- **Refutation of Singleton Reduction Collapse (`exists_not_clockedPolyManyOneReduces_to_singletonNil`):**
Unlike unclocked `Fortune79.PolyManyOneReduces` (under which EVERY language reduces to the
1-element sparse singleton `fun x => decide (x = [])`), a non-`InBM_P` diagonal language cannot
reduce to `fun x => decide (x = [])` under `ClockedPolyManyOneReduces`. -/
theorem exists_not_clockedPolyManyOneReduces_to_singletonNil :
    ∃ L_diag : Word → Bool, ¬ ClockedPolyManyOneReduces L_diag (fun x : Word => decide (x = [])) := by
  obtain ⟨L_diag, hnotP⟩ := exists_not_inBM_P
  exact ⟨L_diag, fun hRed => hnotP (inBM_P_closed_clockedPolyManyOneRed hRed singletonNil_inBM_P)⟩

/-- **Re-Anchored Fortune (`1979`) Main Theorem (Sparse `coNP`-Hard Version):**
In any `W : ClockedFortune79World` (in particular `bmClockedFortune79World`), if ANY polynomially
sparse language `S` is `coNP`-hard under `ClockedPolyManyOneReduces`, then `W.InP satWordCNF` and
`W.InP = W.InNP = W.InCoNP`. -/
theorem clocked_fortune79_sparse_conp_hard_implies_p_eq_np
    (W : ClockedFortune79World) {S : Word → Bool}
    (hS : IsPolySparse S) (hhard : W.CoNPHard S) :
    W.InP satWordCNF ∧ (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧ (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  rcases hhard unsatWordCNF W.unsatWord_inCoNP with ⟨R⟩
  rcases clocked_fortune79_unsat_sparse_implies_cert hS R with ⟨cert⟩
  have hSatP : W.InP satWordCNF := W.satWord_inP_of_cert cert
  exact ⟨hSatP, W.sat_inP_implies_p_eq_np_eq_conp hSatP⟩

/-- **Re-Anchored Fortune (`1979`) Main Theorem (Co-Sparse `NP`-Hard Version):**
In any `W : ClockedFortune79World`, if ANY polynomially co-sparse language `C` is `NP`-hard under
`ClockedPolyManyOneReduces`, then `W.InP satWordCNF` and `W.InP = W.InNP = W.InCoNP`. -/
theorem clocked_fortune79_cosparse_np_hard_implies_p_eq_np
    (W : ClockedFortune79World) {C : Word → Bool}
    (hC : IsPolyCoSparse C) (hhard : W.NPHard C) :
    W.InP satWordCNF ∧ (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧ (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) :=
  clocked_fortune79_sparse_conp_hard_implies_p_eq_np W hC
    ((W.npHard_iff_coNPHard_compl C).mp hhard)

/-- **Re-Anchored Fortune–Berman Tally Corollary (`clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np`):**
In any `W : ClockedFortune79World`, if ANY tally language `T ⊆ 1*` is `coNP`-hard or its co-tally
complement `langCompl T` is `NP`-hard under `ClockedPolyManyOneReduces`, then `W.InP satWordCNF`
and `W.InP = W.InNP = W.InCoNP`. -/
theorem clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np
    (W : ClockedFortune79World) {T : Word → Bool} (hT : IsTally T)
    (hhard : W.CoNPHard T ∨ W.NPHard (langCompl T)) :
    W.InP satWordCNF ∧ (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧ (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  have hSp : IsPolySparse T := isTally_isPolySparse hT
  rcases hhard with hco | hnp
  · exact clocked_fortune79_sparse_conp_hard_implies_p_eq_np W hSp hco
  · have hco : W.CoNPHard T := by
      have h := (W.npHard_iff_coNPHard_compl (langCompl T)).mp hnp
      rwa [langCompl_involutive] at h
    exact clocked_fortune79_sparse_conp_hard_implies_p_eq_np W hSp hco

/-- Concrete `(InBM_P, InBM_NP, InBM_coNP)` specialization of Fortune's sparse `coNP`-hard collapse. -/
theorem bm_fortune79_sparse_conp_hard_implies_p_eq_np {S : Word → Bool}
    (hS : IsPolySparse S) (hhard : bmClockedFortune79World.CoNPHard S) :
    PNP.ClockedAlternationCore.InBM_P satWordCNF ∧ (∀ L : Word → Bool,
      PNP.ClockedAlternationCore.InBM_P L ↔ PNP.UniversalMachineNKt.InBM_NP L) ∧ (∀ L : Word → Bool,
      PNP.ClockedAlternationCore.InBM_P L ↔ InBM_coNP L) :=
  clocked_fortune79_sparse_conp_hard_implies_p_eq_np bmClockedFortune79World hS hhard

end ClockedFortune79WorldAndCompiler

/-! ## Section 5: Lightweight `GJS76` Clocked `InBM_NP` Bridge -/

section ClockedGJS76Bridge

open PNP.IndependentSetAndVertexCoverCNFCore (HasVertexCover HasIndSet)
open PNP.GJS76PlanarAndDegreeGraphCore (NPVerifier GJS2SAT GJS3SAT IsSat3SAT HasMax2SAT
  decRawLit decRaw3Clause dec3SAT threeSATLang threeSAT_npVerifier decodeBoolAssign evalGJS2Lit
  evalGJS3Clause HasSimpleMaxCut)
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76DegreeReductionCore
open PNP.GJS76ReductionAndBrooksCore

/-- Additive note: treated in isolation without a machine clock, `GJS76PlanarAndDegreeGraphCore.NPVerifier`
admits a zero-certificate witness for every language `L`. -/
theorem gjs76_unclocked_npVerifier_collapses_all (L : Word → Bool) :
    Nonempty (NPVerifier L) :=
  ⟨{ verify := fun x _ => L x
     certLen := PolyBound.const 0
     timeBound := PolyBound.const 0
     correct := fun x =>
       ⟨fun h => ⟨[], by simp [PolyBound.eval_const], h⟩, fun ⟨_, _, h⟩ => h⟩ }⟩

/-- Clocked pairing of a `GJS76.NPVerifier` with a physical `CorePolyTimeFn` packet evaluator. -/
structure ClockedGJS76NPVerifier (L : Word → Bool) extends NPVerifier L where
  -- Physical polynomial-time `CorePolyTimeFn` packet verification witness.
  core_verify : CorePolyTimeFn (fun pkt => [verify (fstWord pkt) (sndWord pkt)])

/-- **Universal `GJS76 → InBM_NP` Lift (`clockedGJS76NPVerifier_implies_inBM_NP`):**
Every `ClockedGJS76NPVerifier L` places `L` simultaneously into `ClockedAlternationCore.InBM_NP`,
`UniversalMachineNKt.InBM_NP`, and `SATCertificate.InNP`. -/
theorem clockedGJS76NPVerifier_implies_inBM_NP {L : Word → Bool}
    (V : ClockedGJS76NPVerifier L) :
    PNP.ClockedAlternationCore.InBM_NP L ∧ PNP.UniversalMachineNKt.InBM_NP L ∧ PNP.SATCertificate.InNP L := by
  have h12 := inBM_NP_of_corePolyTimeVerifier V.certLen.coeff V.certLen.deg V.core_verify V.correct
  exact ⟨h12.1, h12.2, (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp h12.2⟩
private def raw3ToClause (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) : Clause :=
  [⟨c.1.1, !c.1.2⟩, ⟨c.2.1.1, !c.2.1.2⟩, ⟨c.2.2.1, !c.2.2.2⟩]
private def decRawLitFlipOptW (w : Word) : Word :=
  if w.isEmpty then pairWord [false] []
  else
    let p := decNatOptW w.tail
    if (fstWord p).headD false then
      pairWord [true] (pairWord (pairWord [!w.headD false] (fstWord (sndWord p)))
        (sndWord (sndWord p)))
    else pairWord [false] []
private theorem decRawLitFlipOptW_spec (w : Word) :
    decRawLitFlipOptW w = match decRawLit w with
      | some (l, r) => pairWord [true] (pairWord (structLit ⟨l.1, !l.2⟩) r)
      | none => pairWord [false] [] := by
  cases w with
  | nil => rfl
  | cons neg rest =>
      unfold decRawLitFlipOptW decRawLit
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, decNatOptW_spec]
      cases decNat rest with
      | none => dsimp only; simp [fstWord_pairWord]
      | some p => rcases p with ⟨v, r⟩; dsimp only; simp [fstWord_pairWord, sndWord_pairWord, structLit]
private def decRaw3ClauseOptW (w : Word) : Word :=
  let p1 := decRawLitFlipOptW w
  if !(fstWord p1).headD false then pairWord [false] []
  else
    let p2 := decRawLitFlipOptW (sndWord (sndWord p1))
    if !(fstWord p2).headD false then pairWord [false] []
    else
      let p3 := decRawLitFlipOptW (sndWord (sndWord p2))
      if !(fstWord p3).headD false then pairWord [false] []
      else
        pairWord [true] (pairWord
          (pairWord (fstWord (sndWord p1))
            (pairWord (fstWord (sndWord p2)) (pairWord (fstWord (sndWord p3)) [])))
          (sndWord (sndWord p3)))
private theorem decRaw3ClauseOptW_spec (w : Word) :
    decRaw3ClauseOptW w = match decRaw3Clause w with
      | some (c, r) => pairWord [true] (pairWord (structClause (raw3ToClause c)) r)
      | none => pairWord [false] [] := by
  unfold decRaw3ClauseOptW decRaw3Clause
  rw [decRawLitFlipOptW_spec w]
  cases decRawLit w with
  | none => dsimp only; simp [fstWord_pairWord]
  | some p1 =>
      rcases p1 with ⟨l1, r1⟩; dsimp only
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, decRawLitFlipOptW_spec r1]
      cases decRawLit r1 with
      | none => dsimp only; simp [fstWord_pairWord]
      | some p2 =>
          rcases p2 with ⟨l2, r2⟩; dsimp only
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, decRawLitFlipOptW_spec r2]
          cases decRawLit r2 with
          | none => dsimp only; simp [fstWord_pairWord]
          | some p3 =>
              rcases p3 with ⟨l3, r3⟩; dsimp only
              simp [fstWord_pairWord, sndWord_pairWord, structClause, raw3ToClause, encodeWordList]
private theorem decRaw3Clause_drop (w : Word)
    (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) (r : Word)
    (h : decRaw3Clause w = some (c, r)) :
    r.length + 1 ≤ w.length ∧ (structClause (raw3ToClause c)).length ≤ 5 * (w.length - r.length) := by
  have hlit : ∀ (u : Word) (l : Nat × Bool) (ru : Word), decRawLit u = some (l, ru) →
      ru.length + 1 ≤ u.length ∧ (structLit ⟨l.1, !l.2⟩).length ≤ 2 * (u.length - ru.length) := by
    intro u l ru hu; cases u with
    | nil => simp [decRawLit] at hu
    | cons neg rest =>
        simp only [decRawLit] at hu
        cases hd : decNat rest with
        | none => simp [hd] at hu
        | some p =>
            rcases p with ⟨v, r'⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at hu
            rcases hu with ⟨rfl, rfl⟩; have := decNat_len_drop hd
            simp only [structLit, pairWord_length, unaryWord_length, List.length_cons, List.length_nil]; omega
  unfold decRaw3Clause at h
  cases h1 : decRawLit w with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨l1, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : decRawLit r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨l2, r2⟩; rw [h2] at h; dsimp only at h
          cases h3 : decRawLit r2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨l3, r3⟩; rw [h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              obtain ⟨d1, s1⟩ := hlit w l1 r1 h1
              obtain ⟨d2, s2⟩ := hlit r1 l2 r2 h2
              obtain ⟨d3, s3⟩ := hlit r2 l3 r3 h3
              refine ⟨by omega, ?_⟩
              simp only [structClause, raw3ToClause, List.map_cons, List.map_nil, encodeWordList,
                pairWord_length, List.length_nil]
              omega

/-- Physical `CorePolyTimeFn`-backed `ClockedGJS76NPVerifier` lifting `GJS76.threeSAT_npVerifier`. -/
def clockedThreeSAT_npVerifier : ClockedGJS76NPVerifier threeSATLang where
  toNPVerifier := threeSAT_npVerifier
  core_verify := by
    have hcore_lit : CorePolyTimeFn decRawLitFlipOptW := by
      have hp := core_decNatOptW core_tailW
      have hnneg := core_not_bool (core_headD_false core_id)
      exact (core_iteBool core_isNil (core_const (pairWord [false] []))
        (core_iteBool (core_headD_false (core_fst_of hp))
          (core_pair (core_const [true])
            (core_pair (core_pair hnneg (core_fst_of (core_snd_of hp)))
              (core_snd_of (core_snd_of hp))))
          (core_const (pairWord [false] [])))).of_eq fun w => by
        cases w with | nil => rfl | cons b _ => unfold decRawLitFlipOptW; cases b <;> rfl
    have hfail := core_const (pairWord [false] [])
    have hcore_c3 : CorePolyTimeFn decRaw3ClauseOptW := by
      have hp1 := hcore_lit
      have hp2 := core_comp hcore_lit (core_snd_of (core_snd_of hp1))
      have hp3 := core_comp hcore_lit (core_snd_of (core_snd_of hp2))
      exact (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp1))) hfail
        (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp2))) hfail
          (core_iteBool (core_not_bool (core_headD_false (core_fst_of hp3))) hfail
            (core_pair (core_const [true])
              (core_pair
                (core_pair (core_fst_of (core_snd_of hp1))
                  (core_pair (core_fst_of (core_snd_of hp2))
                    (core_pair (core_fst_of (core_snd_of hp3)) (core_const []))))
                (core_snd_of (core_snd_of hp3))))))).of_eq fun _ => rfl
    have hpn := core_decNatOptW core_fst
    have hpcs := core_decListOptW decRaw3Clause (structClause ∘ raw3ToClause) decRaw3ClauseOptW 5
      hcore_c3 (fun u => by rw [decRaw3ClauseOptW_spec]; cases decRaw3Clause u <;> rfl)
      decRaw3Clause_drop (core_snd_of (core_snd_of hpn))
    have hsφ := core_pair (core_fst_of (core_snd_of hpn)) (core_fst_of (core_snd_of hpcs))
    have hwf_lit : CorePolyTimeFn (fun q => [!unaryLeW (true :: sndWord (fstWord q)) (sndWord q)]) :=
      core_not_bool (core_unaryLeW (core_consBit_of (core_snd_of core_fst) true) core_snd)
    have hwf_cl : CorePolyTimeFn (fun q =>
        [anyWordListW (fun litW nvU' => !unaryLeW (true :: sndWord litW) nvU')
          (fstWord q) (sndWord q)]) :=
      core_anyWordListW core_fst core_snd hwf_lit
    have hwf : CorePolyTimeFn (fun pkt =>
        [isWellFormedStructCNFW (pairWord (fstWord (sndWord (decNatOptW (fstWord pkt))))
          (fstWord (sndWord (decListOptW decRaw3ClauseOptW
            (sndWord (sndWord (decNatOptW (fstWord pkt))))))))]) :=
      core_not_bool (core_anyWordListW (core_snd_of hsφ) (core_fst_of hsφ) hwf_cl)
    have hev_lit : CorePolyTimeFn (fun q => [evalLitWordW (fstWord q) (sndWord q)]) := by
      have hval := core_headD_false (core_dropUnaryW (core_snd_of core_fst) core_snd)
      exact (core_iteBool (core_headD_false (core_fst_of core_fst)) hval (core_not_bool hval)).of_eq
        fun q => by unfold evalLitWordW; cases (fstWord (fstWord q)).headD false <;> rfl
    have hev_cl : CorePolyTimeFn (fun q =>
        [!anyWordListW (fun litW σ' => evalLitWordW litW σ') (fstWord q) (sndWord q)]) :=
      core_not_bool (core_anyWordListW core_fst core_snd hev_lit)
    have hev : CorePolyTimeFn (fun pkt =>
        [evalStructCNFW (pairWord (fstWord (sndWord (decNatOptW (fstWord pkt))))
          (fstWord (sndWord (decListOptW decRaw3ClauseOptW
            (sndWord (sndWord (decNatOptW (fstWord pkt)))))))) (sndWord pkt)]) :=
      core_not_bool (core_anyWordListW (core_snd_of hsφ) core_snd hev_cl)
    have htot := core_and_bool
      (core_and_bool
        (core_and_bool (core_headD_false (core_fst_of hpn))
          (core_and_bool (core_headD_false (core_fst_of hpcs))
            (core_isNil_of (core_snd_of (core_snd_of hpcs)))))
        hwf)
      hev
    refine htot.of_eq fun pkt => ?_
    congr 1; dsimp only [threeSAT_npVerifier]
    set x := fstWord pkt; set u := sndWord pkt
    have hcls_spec := decListOptW_spec decRaw3Clause (structClause ∘ raw3ToClause) decRaw3ClauseOptW
      (fun z => by rw [decRaw3ClauseOptW_spec]; cases decRaw3Clause z <;> rfl)
    unfold dec3SAT
    rw [decNatOptW_spec x]
    cases decNat x with
    | none => dsimp only; simp [fstWord_pairWord]
    | some pn =>
        rcases pn with ⟨n, r1⟩; dsimp only
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and, hcls_spec r1]
        cases decList decRaw3Clause r1 with
        | none => dsimp only; simp [fstWord_pairWord]
        | some pq =>
            rcases pq with ⟨cs, r2⟩; dsimp only
            cases r2 with
            | cons _ _ => simp [fstWord_pairWord, sndWord_pairWord]
            | nil =>
                simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.isEmpty_nil,
                  Bool.and_self, Bool.true_and]
                let φ : CNFFormula := ⟨n, cs.map raw3ToClause⟩
                have hsφ_eq : pairWord (unaryWord n)
                    (encodeWordList (cs.map (structClause ∘ raw3ToClause))) = structCNF φ := by
                  simp [structCNF, φ, List.map_map]
                rw [hsφ_eq, isWellFormedStructCNFW_spec, evalStructCNFW_spec]
                have hwf_eq : isWellFormedCNF φ =
                    cs.all (fun c => decide (c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n)) := by
                  unfold isWellFormedCNF; dsimp only [φ]
                  rw [List.all_map]; refine List.all_congr rfl fun c => ?_
                  simp [raw3ToClause]
                rw [hwf_eq]
                split_ifs with hall
                · simp only [hall, Bool.true_and]
                  unfold evalCNF; dsimp only [φ]
                  rw [Bool.eq_iff_iff]
                  simp only [List.all_eq_true, List.mem_map, List.mem_pmap, forall_exists_index,
                    and_imp, forall_apply_eq_imp_iff₂]
                  have hitem : ∀ (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool))
                      (h1 : c.1.1 < n) (h2 : c.2.1.1 < n) (h3 : c.2.2.1 < n),
                      evalClause (fun i => u[i]?.getD false) (raw3ToClause c) =
                        evalGJS3Clause (decodeBoolAssign n u)
                          (⟨⟨c.1.1, h1⟩, c.1.2⟩, ⟨⟨c.2.1.1, h2⟩, c.2.1.2⟩, ⟨⟨c.2.2.1, h3⟩, c.2.2.2⟩) := by
                    rintro ⟨⟨v1, b1⟩, ⟨v2, b2⟩, ⟨v3, b3⟩⟩ _ _ _
                    cases b1 <;> cases b2 <;> cases b3 <;>
                      simp [raw3ToClause, evalClause, evalLiteral, evalGJS3Clause,
                        evalGJS2Lit, decodeBoolAssign, Bool.or_assoc]
                  constructor
                  · rintro h _ c hc rfl
                    rw [← hitem c _ _ _]; exact h c hc
                  · intro h c hc
                    have hlt : c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n := by
                      have := List.all_eq_true.mp hall c hc; simpa using this
                    rw [hitem c hlt.1 hlt.2.1 hlt.2.2]; exact h _ c hc rfl
                · have hfl : cs.all (fun c => decide (c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n)) =
                      false := Bool.eq_false_iff.mpr hall
                  rw [hfl]; rfl

/-- **Clocked `InBM_NP` Membership & Combinatorial `GJS76` Bridge (`gjs76_clocked_inBM_NP_and_reductions`):**
Places `GJS76.threeSATLang` into `ClockedAlternationCore.InBM_NP`, `UniversalMachineNKt.InBM_NP`,
and `SATCertificate.InNP`, paired with Garey–Johnson–Stockmeyer's (`1976`) bidirectional
combinatorial gadget equivalences. -/
theorem gjs76_clocked_inBM_NP_and_reductions :
    (PNP.ClockedAlternationCore.InBM_NP threeSATLang ∧ PNP.UniversalMachineNKt.InBM_NP threeSATLang ∧
      PNP.SATCertificate.InNP threeSATLang) ∧ (∀ {n : Nat} (φ : GJS3SAT n),
      IsSat3SAT φ ↔ PNP.GraphKColoringCNFCore.IsKColorable
        (PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToPlanarDeg4_3Color φ) 3) ∧
    (∀ {n : Nat} (φ : GJS2SAT n) (k : Nat),
      HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k)) ∧
    (∀ {n : Nat} (φ : GJS3SAT n), IsSat3SAT φ ↔ HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ)) ∧
    (∀ {n : Nat} (φ : GJS3SAT n), IsSat3SAT φ ↔ HasIndSet (threeSATToCubicVC φ) (threeSATToCubicISTarget φ)) :=
  ⟨clockedGJS76NPVerifier_implies_inBM_NP clockedThreeSAT_npVerifier,
   fun φ => PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToPlanarDeg4_3Color_iff φ,
   fun φ k => PNP.GJS76SimplifiedNPCompleteTheorem.max2SATToSimpleMaxCut_iff φ k,
   fun φ => PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToCubicVC_iff φ,
   fun φ => PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToCubicIndSet_iff φ⟩

end ClockedGJS76Bridge

end PNP.ClockedFortune79RepairCore
