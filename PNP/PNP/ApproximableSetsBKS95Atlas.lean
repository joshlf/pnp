/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.BKS95SatCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Approximable Sets Atlas and Cross-Module Complexity Bridges

This module assembles the full theory of approximable sets from Richard Beigel, Martin Kummer,
and Frank Stephan, *"Approximable Sets"*, Information and Computation 120(2):304–314 (1995),
`doi:10.1006/inco.1995.1115` (conference version: *9th IEEE Structure in Complexity Theory
Conference (SCT '94)*, pp. 12–23, `doi:10.1109/sct.1994.315822`), together with five substantive
bridges into existing repository infrastructure:

1. **Finite Automata (`PNP.FiniteAutomata`):**
   Every finite language compiled by `FiniteAutomata.compile` lies in `InP`, `InPSelective`,
   `InPFreq m n` (`m ≤ n`), and `InPVerbose n 1` (`1 ≤ n`), and every fixed-length slice of any
   (possibly undecidable) BKS95 `P`-selective left cut compiles to an explicit finite DFA.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):**
   The primitive-recursive Peano proof stream `peanoProofSeq φ` induces a computable `P`-selective
   left cut in `PF(m, n)` (`2 * m ≤ n`), specializing at `φ = 13 = ⌜⊥⌝` to connect with
   `FiniteObstruction.badCode` and contrasting with the undecidable `leftCut diagSeq`.
3. **Alternation and Circuit Value (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Every well-formed Boolean circuit `gs : List Gate` evaluated by `cvpATM gs` induces a finite
   polynomial-time and exact-frequency language in `PF(m, n)` (`m ≤ n`), juxtaposed with the
   `ALOGSPACE`/`PTIME1` and `APTIME`/`PSPACE` alternation simulations.
4. **Self-Reducible `QBF` and Uniformity Barriers (`PNP.SelfReduciblePSPACE`):**
   An explicit globally injective polynomial-time many-one reduction `satToQbfWord` from
   `SATCertificate.satWord` to `SelfReduciblePSPACE.qbfWord` lifts BKS95 SAT collapse to `QBF`
   (`InPMc d qbfWord → InP satWord` and `InPFreq m d qbfWord → InP satWord`), paired with
   `bstarQBF_primrec` and `no_uniform_qbf_collapsing_solver`.
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   Unconditional `¬ InP diagonalHardLang` (and `¬ InPFreq n n`, `¬ InPVerbose n 1` for `n ≥ 1`),
   an extended equivalence linking `seven_way_not_inP_satWord_equivalence` with the BKS95
   non-approximability of `satWord`, and the unified capstone `bks95_approximable_sets_grand_atlas`.

**Scope boundary.** All collapse implications on `satWord` and `qbfWord` are conditional;
unrelativized `P vs NP` and `P vs PSPACE` remain open.
-/

namespace PNP.ApproximableSetsBKS95Atlas

open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_pair core_ite core_eq core_append
  core_consBit_of core_fst_of core_snd_of)
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.SATCertificate hiding Word InP InNP
open PNP.FiniteSearch
open PNP.BKS95FrequencyAndVerboseCore
open PNP.BKS95TrakhtenbrotDichotomyAndCollapseCore
open PNP.BKS95SatCollapseAndSharpnessTheorem

/-! ## Bridge 1: Finite Automata (`PNP.FiniteAutomata`) -/

/-- Deciding membership in any explicit finite word list `words : List Word` is computable in
`CorePolyTimeFn`. -/
theorem core_mem_wordList (words : List Word) :
    CorePolyTimeFn (fun x : Word => [decide (x ∈ words)]) := by
  induction words with
  | nil =>
      exact CorePolyTimeFn.of_eq (core_const [false]) (fun _ => by simp)
  | cons w ws ih =>
      have hite := core_ite (core_eq core_id (core_const w)) (core_const [true]) ih
      refine CorePolyTimeFn.of_eq hite (fun x => ?_)
      by_cases h : x = w
      · subst h; simp
      · have hbeq : (x == w) = false := beq_false_of_ne h
        simp [h, hbeq]

/-- Every finite word-list language decided by `FiniteAutomata.decideWord words` belongs to `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  rw [inP_iff_corePolyTimeFn]
  refine CorePolyTimeFn.of_eq (core_mem_wordList words) (fun x => ?_)
  have hiff := PNP.FiniteAutomata.decideWord_iff words x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [hiff]

/-- Every finite word-list language compiled by `FiniteAutomata.compile words` lies in `InP`,
`InPSelective`, `InPFreq m n` (for all `m ≤ n`), and `InPVerbose n 1` (for all `1 ≤ n`), while
its characteristic predicate matches acceptance of the explicit DFA `FiniteAutomata.compile words`. -/
theorem finiteAutomata_compile_approximable (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InPSelective (PNP.FiniteAutomata.decideWord words) ∧
    (∀ m n, m ≤ n → InPFreq m n (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ n, 1 ≤ n → InPVerbose n 1 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ x : Word,
      PNP.FiniteAutomata.decideWord words x = true ↔
        x ∈ (PNP.FiniteAutomata.compile words).accepts) := by
  have hP := finiteAutomata_decideWord_inP words
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · have hcore := (inP_iff_corePolyTimeFn _).mp hP
    refine ⟨fun z => if PNP.FiniteAutomata.decideWord words (fstWord z) then fstWord z else sndWord z,
      ?_, fun x y => ⟨?_, ?_⟩⟩
    · have hite := core_ite (core_comp hcore core_fst) core_fst core_snd
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases PNP.FiniteAutomata.decideWord words (fstWord z) <;> simp
    · simp only [fstWord_pairWord, sndWord_pairWord]
      cases PNP.FiniteAutomata.decideWord words x <;> simp
    · intro h
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases hx : PNP.FiniteAutomata.decideWord words x with
      | true => exact hx
      | false =>
          rcases h with hx' | hy
          · exact absurd hx' (by simp [hx])
          · exact hy
  · intro m n hmn
    cases n with
    | zero =>
        have hm0 : m = 0 := by omega
        subst hm0
        exact inPFreq_zero_trivial 0 _
    | succ n =>
        exact inPFreq_mono_m hmn ((inP_iff_inPFreq_self (Nat.succ_pos n) _).mp hP)
  · intro n hn
    exact (inP_iff_inPVerbose_one hn _).mp hP
  · intro x
    rw [PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.compile_accepts]

/-- Fixed-length slice of a `leftCut α` language at word length `L`: the explicit list of all
length-`L` binary words belonging to `leftCut α`. -/
def leftCutSliceWords (α : Nat → Bool) (L : Nat) : List Word :=
  (allBitVecs L).filter (fun w => leftCut α w)

/-- Every fixed-length slice of any (even undecidable) `P`-selective left cut `leftCut α` is
accepted by the explicit finite automaton `FiniteAutomata.compile (leftCutSliceWords α L)` and
lies in `InP` and `InPFreq m n` for all `m ≤ n`. -/
theorem leftCut_slice_dfa_bridge (α : Nat → Bool) (L : Nat) :
    (∀ w : Word,
      w ∈ (PNP.FiniteAutomata.compile (leftCutSliceWords α L)).accepts ↔
        w.length = L ∧ leftCut α w = true) ∧
    (∀ m n, m ≤ n → InPFreq m n (PNP.FiniteAutomata.decideWord (leftCutSliceWords α L))) := by
  refine ⟨fun w => ?_, fun m n hmn => (finiteAutomata_compile_approximable _).2.2.1 m n hmn⟩
  rw [PNP.FiniteAutomata.compile_accepts]
  simp [leftCutSliceWords, mem_allBitVecs_iff]

/-! ## Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- Boolean stream recording whether code `k` is a valid Peano arithmetic proof of sentence code `φ`. -/
def peanoProofSeq (φ : Nat) (k : Nat) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat k φ

/-- For every fixed sentence code `φ`, `peanoProofSeq φ` is primitive recursive. -/
theorem peanoProofSeq_primrec (φ : Nat) : Primrec (peanoProofSeq φ) :=
  PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const φ)

/-- Helper: `lexLe` is primitive recursive in both word arguments. -/
private theorem lexLe_primrec : Primrec₂ lexLe := by
  -- Use `Nat.rec` on `min a.length b.length` via index lookup, checking the first mismatch index.
  have hgetB : Primrec₂ (fun (w : Word) (i : Nat) => w.getD i false) := by
    have h1 : Primrec (fun p : Word × Nat => p.1[p.2]?) :=
      Primrec.list_getElem?.comp (Primrec.fst : Primrec (fun p : Word × Nat => p.1))
        (Primrec.snd : Primrec (fun p : Word × Nat => p.2))
    exact Primrec.option_getD.comp h1 (Primrec.const false)
  -- State along prefix `0 .. k - 1`: `0` = all equal so far, `1` = strictly `<`, `2` = strictly `>`.
  let stepLex (a b : Word) (i st : Nat) : Nat :=
    if st ≠ 0 then st
    else if a.getD i false = b.getD i false then 0
    else if a.getD i false = false then 1
    else 2
  have hstep : Primrec (fun p : (Word × Word) × (Nat × Nat) =>
      stepLex p.1.1 p.1.2 p.2.1 p.2.2) := by
    let p1 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.1) := Primrec.fst
    let p2 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.2) := Primrec.snd
    have hp11 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.1.1) :=
      (Primrec.fst : Primrec (fun q : Word × Word => q.1)).comp p1
    have hp12 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.1.2) :=
      (Primrec.snd : Primrec (fun q : Word × Word => q.2)).comp p1
    have hp21 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.2.1) :=
      (Primrec.fst : Primrec (fun q : Nat × Nat => q.1)).comp p2
    have hst : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.2.2) :=
      (Primrec.snd : Primrec (fun q : Nat × Nat => q.2)).comp p2
    have ha := hgetB.comp hp11 hp21
    have hb := hgetB.comp hp12 hp21
    have hne0 : PrimrecPred (fun p : (Word × Word) × (Nat × Nat) => p.2.2 ≠ 0) :=
      PrimrecPred.not (Primrec.eq.comp hst (Primrec.const 0))
    have heqB : PrimrecPred (fun p : (Word × Word) × (Nat × Nat) =>
        p.1.1.getD p.2.1 false = p.1.2.getD p.2.1 false) := Primrec.eq.comp ha hb
    have haF : PrimrecPred (fun p : (Word × Word) × (Nat × Nat) =>
        p.1.1.getD p.2.1 false = false) := Primrec.eq.comp ha (Primrec.const false)
    exact Primrec.ite hne0 hst
      (Primrec.ite heqB (Primrec.const 0)
        (Primrec.ite haF (Primrec.const 1) (Primrec.const 2)))
  let cmpPrefix (a b : Word) (k : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun i st => stepLex a b i st) k
  have hcmp : Primrec (fun p : Word × Word => cmpPrefix p.1 p.2 (min p.1.length p.2.length)) := by
    have hlen1 : Primrec (fun p : Word × Word => p.1.length) :=
      Primrec.list_length.comp (Primrec.fst : Primrec (fun p : Word × Word => p.1))
    have hlen2 : Primrec (fun p : Word × Word => p.2.length) :=
      Primrec.list_length.comp (Primrec.snd : Primrec (fun p : Word × Word => p.2))
    have hmin : Primrec (fun p : Word × Word => min p.1.length p.2.length) :=
      Primrec.nat_min.comp hlen1 hlen2
    exact Primrec.nat_rec' hmin (Primrec.const 0) hstep.to₂
  have hres : Primrec (fun p : Word × Word =>
      let c : Nat := cmpPrefix p.1 p.2 (min p.1.length p.2.length)
      if c == 1 then true
      else if c == 2 then false
      else decide (p.1.length ≤ p.2.length)) := by
    have hc1 := Primrec.eq.comp hcmp (Primrec.const 1)
    have hc2 := Primrec.eq.comp hcmp (Primrec.const 2)
    have hlen1 : Primrec (fun p : Word × Word => p.1.length) :=
      Primrec.list_length.comp (Primrec.fst : Primrec (fun p : Word × Word => p.1))
    have hlen2 : Primrec (fun p : Word × Word => p.2.length) :=
      Primrec.list_length.comp (Primrec.snd : Primrec (fun p : Word × Word => p.2))
    have hle := Primrec.nat_le.comp hlen1 hlen2
    exact (Primrec.ite hc1 (Primrec.const true)
      (Primrec.ite hc2 (Primrec.const false)
        (Primrec.ite hle (Primrec.const true) (Primrec.const false)))).of_eq (fun p => by
          by_cases h1 : cmpPrefix p.1 p.2 (min p.1.length p.2.length) = 1
          · simp [h1]
          · by_cases h2 : cmpPrefix p.1 p.2 (min p.1.length p.2.length) = 2
            · simp [h2]
            · by_cases h3 : p.1.length ≤ p.2.length <;> simp [h1, h2, h3])
  refine hres.of_eq (fun p => ?_)
  rcases p with ⟨a, b⟩
  have haux : ∀ (u v : Word),
      (let c : Nat := cmpPrefix u v (min u.length v.length)
       if c == 1 then true else if c == 2 then false else decide (u.length ≤ v.length)) =
      lexLe u v := by
    -- Helper relating `cmpPrefix (x :: u) (y :: v) (k + 1)` to `cmpPrefix u v k`.
    have hshift : ∀ (x y : Bool) (u v : Word) (k : Nat),
        cmpPrefix (x :: u) (y :: v) (k + 1) =
          if x = y then cmpPrefix u v k else if x = false then 1 else 2 := by
      intro x y u v k
      induction k with
      | zero =>
          simp only [cmpPrefix, stepLex, List.getD_cons_zero]
          by_cases hxy : x = y
          · simp [hxy]
          · cases x <;> cases y <;> simp at hxy ⊢
      | succ k ih =>
          have hst_cons : cmpPrefix (x :: u) (y :: v) (k + 1 + 1) =
              stepLex (x :: u) (y :: v) (k + 1) (cmpPrefix (x :: u) (y :: v) (k + 1)) := rfl
          rw [hst_cons, ih]
          by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte]
            change stepLex (y :: u) (y :: v) (k + 1) (cmpPrefix u v k) = cmpPrefix u v (k + 1)
            simp [cmpPrefix, stepLex]
          · cases x <;> cases y <;> simp [stepLex] at hxy ⊢
    intro u
    induction u with
    | nil =>
        intro v
        simp [cmpPrefix, lexLe]
    | cons x us ih =>
        intro v
        cases v with
        | nil => simp [cmpPrefix, lexLe]
        | cons y vs =>
            have hminS : min (x :: us).length (y :: vs).length = min us.length vs.length + 1 := by
              simp only [List.length_cons]; omega
            rw [hminS, hshift]
            by_cases hxy : x = y
            · subst hxy
              simp only [↓reduceIte, lexLe]
              have hlen_iff : ((x :: us).length ≤ (x :: vs).length) ↔ (us.length ≤ vs.length) := by
                simp
              rw [← ih vs]
              by_cases h1 : cmpPrefix us vs (min us.length vs.length) = 1
              · simp [h1]
              · by_cases h2 : cmpPrefix us vs (min us.length vs.length) = 2
                · simp [h2]
                · simp [h1, h2]
            · cases x <;> cases y <;> simp [lexLe] at hxy ⊢
  exact haux a b

/-- The Peano proof-search left cut `leftCut (peanoProofSeq φ)` is primitive recursive (hence
decidable), `P`-selective, and belongs to `PF(m, n)` for every `2 * m ≤ n`; specializing at
`φ = 13 = ⌜⊥⌝` links directly to `FiniteObstruction.badCode` via `checkProofPeanoNat_thirteen_iff`. -/
theorem peanoProofLeftCut_bridge (φ : Nat) :
    InPSelective (leftCut (peanoProofSeq φ)) ∧
    (∀ m n, 2 * m ≤ n → InPFreq m n (leftCut (peanoProofSeq φ))) ∧
    Primrec (fun k : Nat => leftCut (peanoProofSeq φ) (natToWord k)) ∧
    (∀ m : Nat, peanoProofSeq 13 m = true ↔ PNP.FiniteObstruction.badCode m) := by
  refine ⟨leftCut_inPSelective _, fun _ _ h => leftCut_inPFreq_half h _, ?_, ?_⟩
  · have hpref : Primrec (fun n : Nat => List.ofFn (fun i : Fin n => peanoProofSeq φ i.val)) := by
      have hstep : Primrec (fun p : Nat × (Nat × List Bool) =>
          p.2.2 ++ [peanoProofSeq φ p.2.1]) :=
        Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.list_cons.comp ((peanoProofSeq_primrec φ).comp (Primrec.fst.comp Primrec.snd))
            (Primrec.const []))
      have hrec := Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool)) hstep.to₂
      have haux : ∀ m : Nat,
          Nat.rec (motive := fun _ => List Bool) []
            (fun i acc => acc ++ [peanoProofSeq φ i]) m =
          List.ofFn (fun i : Fin m => peanoProofSeq φ i.val) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
            change (Nat.rec (motive := fun _ => List Bool) []
              (fun i acc => acc ++ [peanoProofSeq φ i]) m) ++ [peanoProofSeq φ m] =
              List.ofFn (fun i : Fin (m + 1) => peanoProofSeq φ i.val)
            rw [ih]
            apply List.ext_getElem (by simp)
            intro i hi1 _
            by_cases hlt : i < m
            · rw [List.getElem_append_left (by simp [hlt])]
              simp only [List.getElem_ofFn]
            · have heq : i = m := by simp at hi1; omega
              subst i
              rw [List.getElem_append_right (by simp)]
              simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      exact hrec.of_eq haux
    have hcomp := lexLe_primrec.comp natToWord_primrec
      (hpref.comp (Primrec.list_length.comp natToWord_primrec))
    exact hcomp
  · intro m
    exact PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff m

/-! ## Bridge 3: Alternation and Circuit Value (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Finite gate-evaluation word language for a fixed Boolean circuit `gs : List Gate`: accepts the
unary gate index `List.replicate g true` iff `g < gs.length` and `cval gs g = true`. -/
def cvpGateLang (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate) : Word → Bool :=
  PNP.FiniteAutomata.decideWord
    ((List.range gs.length).filter (fun g => PNP.CKSAPTimeEqPSPACETheorem.cval gs g)
      |>.map (fun g => List.replicate g true))

/-- Every well-formed Boolean circuit `gs` evaluated by `cvpATM gs` in logarithmic space
(`cvp_space_bound`) induces an exact polynomial-time and `(m, n)`-frequency language `cvpGateLang gs`
matching `cval gs g` on all unary gate indices `g < gs.length`, juxtaposed with the `ALOGSPACE`
complementation and `PSPACE ⊆ APSPACE` alternation theorems. -/
theorem cks_cvp_and_alternation_bridge
    (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate)
    (hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs) :
    (∀ g < gs.length,
      cvpGateLang gs (List.replicate g true) = PNP.CKSAPTimeEqPSPACETheorem.cval gs g) ∧
    InP (cvpGateLang gs) ∧
    (∀ m n, m ≤ n → InPFreq m n (cvpGateLang gs)) ∧
    (∀ g < gs.length, ∀ t, g + 1 ≤ t →
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, true) =
        PNP.CKSAPTimeEqPSPACETheorem.cval gs g) ∧
    (∀ g : Nat, (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).SpaceBound
      (fun c => Nat.size c.1 + 1) (Nat.size g + 1) (g, true)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    unfold cvpGateLang
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨g', ⟨_, hcval⟩, hrep⟩
      have hlen := congrArg List.length hrep
      simp only [List.length_replicate] at hlen
      subst hlen
      exact hcval
    · intro hcval
      exact ⟨g, ⟨hg, hcval⟩, rfl⟩
  · exact finiteAutomata_decideWord_inP _
  · intro m n hmn
    exact (finiteAutomata_compile_approximable _).2.2.1 m n hmn
  · intro g hg t ht
    have hev := PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval gs hwf g hg t ht true
    simpa using hev
  · intro g
    exact PNP.CKSAPTimeEqPSPACETheorem.cvp_space_bound gs hwf g true
  · exact ⟨fun _ h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h,
      fun _ h => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace
        (PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h)⟩

/-! ## Bridge 4: Self-Reducible `QBF` and Uniformity Barriers (`PNP.SelfReduciblePSPACE`) -/

/-- Evaluating a purely existential prenex QBF `evalQBF (List.replicate n true) f` agrees with
propositional satisfiability `FiniteSearch.sat f`. -/
theorem evalQBF_replicate_true :
    ∀ (n : Nat) (qs : List Bool), qs = List.replicate n true → ∀ (f : Formula qs.length),
      PNP.SelfReduciblePSPACE.evalQBF qs f = sat f := by
  intro n
  induction n with
  | zero =>
      intro qs hqs f
      subst hqs
      rfl
  | succ n ih =>
      intro qs hqs f
      subst hqs
      simp only [List.replicate_succ, PNP.SelfReduciblePSPACE.evalQBF, sat]
      rw [ih (List.replicate n true) rfl (f.restrict false),
        ih (List.replicate n true) rfl (f.restrict true)]

/-- Helper: transporting a `Formula` across an arity equality preserves `encodeBody`. -/
private theorem encodeBody_cast {m n : Nat} (h : m = n) (f : Formula m) :
    encodeBody (cast (congrArg Formula h) f) = encodeBody f := by
  subst h; rfl

/-- Helper: transporting a `Formula` across an arity equality preserves `sat`. -/
private theorem sat_cast {m n : Nat} (h : m = n) (f : Formula m) :
    sat (cast (congrArg Formula h) f) = sat f := by
  subst h; rfl

/-- Globally injective polynomial-time reduction from `SATCertificate.satWord` to
`SelfReduciblePSPACE.qbfWord`:
- valid encoded `Formula n` (`unary n ++ body`) maps to `unary n ++ 1^n ++ body`
  (`encodeQBF (List.replicate n true) f`);
- malformed words `x` map to `[false, true, true] ++ x`, which is rejected by `decodeQBF` and
  disjoint from every valid `encodeQBF (List.replicate n true) f`. -/
def satToQbfWord (x : Word) : Word :=
  if validFormulaWord x then
    let sp := splitUnaryWord x
    let nUnary := fstWord (sndWord sp)
    let body := sndWord (sndWord sp)
    nUnary ++ [false] ++ nUnary ++ body
  else
    [false, true, true] ++ x

/-- `satToQbfWord` is computable in `CorePolyTimeFn`. -/
theorem core_satToQbfWord : CorePolyTimeFn satToQbfWord := by
  have hsp := core_splitUnaryWord
  have hn := core_fst_of (core_snd_of hsp)
  have hb := core_snd_of (core_snd_of hsp)
  have hvalid := core_append hn (core_append (core_const [false]) (core_append hn hb))
  have hmal := core_append (core_const [false, true, true]) core_id
  have hite := core_ite core_validFormulaWord hvalid hmal
  refine CorePolyTimeFn.of_eq hite (fun x => ?_)
  dsimp only [satToQbfWord]
  cases validFormulaWord x <;> simp [List.append_assoc]

/-- Helper: `decodeBody 0 fuel (true :: true :: xs)` always fails because no variable index
satisfies `i < 0`. -/
private theorem decodeBody_zero_true_true (fuel : Nat) (xs : Word) :
    decodeBody 0 fuel (true :: true :: xs) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases xs with
      | nil => rfl
      | cons b rs =>
          cases b with
          | false => rfl
          | true =>
              simp only [decodeBody]
              cases parseUnary rs with
              | none => rfl
              | some p => simp

/-- Helper: for any `f : Formula 0`, `encodeBody f` never starts with `true :: true`. -/
private theorem encodeBody_zero_not_true_true (f : Formula 0) (xs : Word) :
    encodeBody f ≠ true :: true :: xs := by
  cases f with
  | var i => exact Fin.elim0 i
  | falsum => simp [encodeBody]
  | neg _ => simp [encodeBody]
  | conj _ _ => simp [encodeBody]

/-- `satToQbfWord` is a globally injective polynomial-time many-one reduction from
`SATCertificate.satWord` to `SelfReduciblePSPACE.qbfWord`. -/
theorem satToQbfWord_injectiveManyOneRed :
    InjectiveManyOneRed satWord PNP.SelfReduciblePSPACE.qbfWord := by
  refine ⟨satToQbfWord, core_satToQbfWord, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : validFormulaWord x = true <;> by_cases hy : validFormulaWord y = true
    · rcases Option.isSome_iff_exists.mp ((validFormulaWord_iff x).mp hx) with ⟨⟨nx, fx⟩, hdx⟩
      rcases Option.isSome_iff_exists.mp ((validFormulaWord_iff y).mp hy) with ⟨⟨ny, fy⟩, hdy⟩
      have hxe := decodeFormula_sound hdx
      have hye := decodeFormula_sound hdy
      have hspx : splitUnaryWord x = pairWord [true] (pairWord (List.replicate nx true) (encodeBody fx)) := by
        unfold splitUnaryWord; rw [hxe, encodeFormula, parseUnary_append]
      have hspy : splitUnaryWord y = pairWord [true] (pairWord (List.replicate ny true) (encodeBody fy)) := by
        unfold splitUnaryWord; rw [hye, encodeFormula, parseUnary_append]
      simp only [satToQbfWord, hx, hy, ↓reduceIte, hspx, hspy, fstWord_pairWord,
        sndWord_pairWord] at hxy
      have hp := congrArg parseUnary hxy
      have hpx : parseUnary (List.replicate nx true ++ [false] ++ List.replicate nx true ++ encodeBody fx) =
          some (nx, List.replicate nx true ++ encodeBody fx) := by
        simpa [unary, List.append_assoc] using
          parseUnary_append nx (List.replicate nx true ++ encodeBody fx)
      have hpy : parseUnary (List.replicate ny true ++ [false] ++ List.replicate ny true ++ encodeBody fy) =
          some (ny, List.replicate ny true ++ encodeBody fy) := by
        simpa [unary, List.append_assoc] using
          parseUnary_append ny (List.replicate ny true ++ encodeBody fy)
      rw [hpx, hpy] at hp
      injection hp with hp
      rcases Prod.mk.inj hp with ⟨hneq, htail⟩
      subst hneq
      have hbody := List.append_cancel_left htail
      rw [hxe, hye, encodeFormula, encodeFormula, hbody]
    · exfalso
      rcases Option.isSome_iff_exists.mp ((validFormulaWord_iff x).mp hx) with ⟨⟨nx, fx⟩, hdx⟩
      have hxe := decodeFormula_sound hdx
      have hspx : splitUnaryWord x = pairWord [true] (pairWord (List.replicate nx true) (encodeBody fx)) := by
        unfold splitUnaryWord; rw [hxe, encodeFormula, parseUnary_append]
      have hyF : validFormulaWord y = false := Bool.eq_false_iff.mpr hy
      simp only [satToQbfWord, hx, hyF, ↓reduceIte, Bool.false_eq_true, hspx, fstWord_pairWord,
        sndWord_pairWord] at hxy
      cases nx with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons_append,
            List.cons.injEq, true_and] at hxy
          exact encodeBody_zero_not_true_true fx y hxy
      | succ nx =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hxy
          exact Bool.noConfusion hxy.1
    · exfalso
      rcases Option.isSome_iff_exists.mp ((validFormulaWord_iff y).mp hy) with ⟨⟨ny, fy⟩, hdy⟩
      have hye := decodeFormula_sound hdy
      have hspy : splitUnaryWord y = pairWord [true] (pairWord (List.replicate ny true) (encodeBody fy)) := by
        unfold splitUnaryWord; rw [hye, encodeFormula, parseUnary_append]
      have hxF : validFormulaWord x = false := Bool.eq_false_iff.mpr hx
      simp only [satToQbfWord, hxF, hy, ↓reduceIte, Bool.false_eq_true, hspy, fstWord_pairWord,
        sndWord_pairWord] at hxy
      cases ny with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons_append,
            List.cons.injEq, true_and] at hxy
          exact encodeBody_zero_not_true_true fy x hxy.symm
      | succ ny =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hxy
          exact Bool.noConfusion hxy.1
    · have hxF : validFormulaWord x = false := Bool.eq_false_iff.mpr hx
      have hyF : validFormulaWord y = false := Bool.eq_false_iff.mpr hy
      simp only [satToQbfWord, hxF, hyF, Bool.false_eq_true, ↓reduceIte] at hxy
      exact List.append_cancel_left hxy
  · intro x
    by_cases hx : validFormulaWord x = true
    · rcases Option.isSome_iff_exists.mp ((validFormulaWord_iff x).mp hx) with ⟨⟨n, f⟩, hdx⟩
      have hxe := decodeFormula_sound hdx
      have hspx : splitUnaryWord x = pairWord [true] (pairWord (List.replicate n true) (encodeBody f)) := by
        unfold splitUnaryWord; rw [hxe, encodeFormula, parseUnary_append]
      let hlen : n = (List.replicate n true).length := (List.length_replicate (n := n) (a := true)).symm
      let f' : Formula (List.replicate n true).length := cast (congrArg Formula hlen) f
      have hqbf_eq : satToQbfWord x =
          PNP.SelfReduciblePSPACE.encodeQBF (List.replicate n true) f' := by
        simp only [satToQbfWord, hx, ↓reduceIte, hspx, fstWord_pairWord, sndWord_pairWord,
          PNP.SelfReduciblePSPACE.encodeQBF, List.length_replicate, unary]
        rw [encodeBody_cast hlen f]
      rw [hqbf_eq, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF, hxe, satWord_encodeFormula]
      rw [evalQBF_replicate_true n (List.replicate n true) rfl f', sat_cast hlen f]
    · have hxF : validFormulaWord x = false := Bool.eq_false_iff.mpr hx
      have hnone : decodeFormula x = none := by
        cases hd : decodeFormula x with
        | none => rfl
        | some sf => exact absurd ((validFormulaWord_iff x).mpr (by simp [hd])) hx
      have hqbf_none : PNP.SelfReduciblePSPACE.decodeQBF (satToQbfWord x) = none := by
        cases hq : PNP.SelfReduciblePSPACE.decodeQBF (satToQbfWord x) with
        | none => rfl
        | some sf =>
            exfalso
            rcases sf with ⟨qs, f⟩
            have henc := PNP.SelfReduciblePSPACE.decodeQBF_sound hq
            simp only [satToQbfWord, hxF, Bool.false_eq_true, ↓reduceIte,
              PNP.SelfReduciblePSPACE.encodeQBF] at henc
            have hp := congrArg parseUnary henc
            have hpL : parseUnary ([false, true, true] ++ x) = some (0, true :: true :: x) := rfl
            have hpR : parseUnary (unary qs.length ++ qs ++ encodeBody f) =
                some (qs.length, qs ++ encodeBody f) := by
              rw [List.append_assoc, parseUnary_append]
            rw [hpL, hpR] at hp
            injection hp with hp
            rcases Prod.mk.inj hp with ⟨hqlen, htail⟩
            have hqnil : qs = [] := List.eq_nil_of_length_eq_zero hqlen.symm
            subst hqnil
            simp only [List.nil_append] at htail
            exact encodeBody_zero_not_true_true f x htail.symm
      rw [satWord_malformed hnone, PNP.SelfReduciblePSPACE.qbfWord_malformed hqbf_none]

/-- **QBF-to-SAT Approximability Collapse Bridge (`bks95_qbf_collapse_and_barrier_bridge`):**
Via the globally injective polynomial-time reduction `satToQbfWord`:
1. `InPMc d qbfWord → InP satWord` (for all `d ≥ 1`);
2. `InPFreq m d qbfWord → InP satWord` (for all `1 ≤ m ≤ d`);
3. `InPVerbose d k qbfWord → InP satWord` (for all `d ≥ 1`, `k < 2 ^ d`);
juxtaposed with `bstarQBF_primrec` and `no_uniform_qbf_collapsing_solver`. -/
theorem bks95_qbf_collapse_and_barrier_bridge :
    (∀ d, 1 ≤ d → InPMc d PNP.SelfReduciblePSPACE.qbfWord → InP satWord) ∧
    (∀ m d, 1 ≤ m → m ≤ d → InPFreq m d PNP.SelfReduciblePSPACE.qbfWord → InP satWord) ∧
    (∀ d k, 1 ≤ d → k < 2 ^ d → InPVerbose d k PNP.SelfReduciblePSPACE.qbfWord → InP satWord) ∧
    Primrec PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨?_, ?_, ?_, PNP.SelfReduciblePSPACE.bstarQBF_primrec,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  · intro d hd hqbf
    exact bks95_sat_pmc_implies_inP hd
      (inPVerbose_of_injectiveManyOneRed satToQbfWord_injectiveManyOneRed hqbf)
  · intro m d hm hmd hqbf
    exact bks95_sat_freq_implies_inP hm hmd
      (inPFreq_of_injectiveManyOneRed satToQbfWord_injectiveManyOneRed hqbf)
  · intro d k hd hk hqbf
    exact bks95_sat_verbose_implies_inP hd hk
      (inPVerbose_of_injectiveManyOneRed satToQbfWord_injectiveManyOneRed hqbf)

/-! ## Bridge 5: Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- Unconditional separation on `ConstructiveKarpLipton.diagonalHardLang`: because it lies outside
`P/poly`, it lies outside `InP`, outside `PF(n, n)` (`n ≥ 1`), and outside `P-verbose(n, 1)`
(`n ≥ 1`). -/
theorem diagonalHardLang_not_inP_and_not_exact_freq :
    ¬ InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ n, 1 ≤ n → ¬ InPFreq n n PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ n, 1 ≤ n → ¬ InPVerbose n 1 PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hnotP : ¬ InP PNP.ConstructiveKarpLipton.diagonalHardLang := fun hP =>
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly (inP_implies_inPPoly hP)
  refine ⟨hnotP, ?_, ?_⟩
  · intro n hn hfreq
    exact hnotP ((inP_iff_inPFreq_self hn _).mpr hfreq)
  · intro n hn hverb
    exact hnotP ((inP_iff_inPVerbose_one hn _).mpr hverb)

/-- Extended `¬ InP satWord` equivalence linking `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`
with the BKS95 non-approximability of `SATCertificate.satWord` across `P-mc(d)`, `PF(m, d)`, and
`P-verbose(d, k)`. -/
theorem bks95_extended_not_inP_satWord_equivalence :
    ((¬ InP satWord) ↔ (∀ d, 1 ≤ d → ¬ InPMc d satWord)) ∧
    ((¬ InP satWord) ↔ (∀ m d, 1 ≤ m → m ≤ d → ¬ InPFreq m d satWord)) ∧
    ((¬ InP satWord) ↔ (∀ d k, 1 ≤ d → k < 2 ^ d → ¬ InPVerbose d k satWord)) ∧
    ((¬ InP satWord) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · exact fun hnotP d hd h => hnotP (bks95_sat_pmc_implies_inP hd h)
    · intro hall hP
      exact hall 1 (Nat.le_refl 1) ((inP_iff_inPVerbose_one (Nat.le_refl 1) satWord).mp hP)
  · constructor
    · exact fun hnotP m d hm hmd h => hnotP (bks95_sat_freq_implies_inP hm hmd h)
    · intro hall hP
      exact hall 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
        ((inP_iff_inPFreq_self (Nat.le_refl 1) satWord).mp hP)
  · constructor
    · exact fun hnotP d k hd hk h => hnotP (bks95_sat_verbose_implies_inP hd hk h)
    · intro hall hP
      exact hall 1 1 (Nat.le_refl 1) (by decide)
        ((inP_iff_inPVerbose_one (Nat.le_refl 1) satWord).mp hP)
  · exact h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans
      (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))

/-! ## Unified Grand Atlas Capstone -/

/-- **Unified Approximable-Sets Grand Atlas (`bks95_approximable_sets_grand_atlas`):**
Packages the complete BKS95 theory together with all five repository bridges in a single
axiom-clean theorem:
1. **Trakhtenbrot–BKS95 Majority-vs-Half Phase Transition:** every `PF(m, n)` language with
   `2 * m > n` is decidable, while every `PF(m, n)` with `2 * m ≤ n` contains an undecidable
   `P`-selective left cut (`leftCut diagSeq`).
2. **Unconditional Hierarchy Separation (`P ⊊ PF(n - 1, n)`):** for every `n ≥ 2`, `towerDiagLang`
   lies in `PF(n - 1, n) \ P`.
3. **SAT and QBF Collapse to `P = NP`:** for every `d ≥ 1` and `1 ≤ m ≤ d`, placing `satWord` or
   `qbfWord` in `P-mc(d)` or `PF(m, d)` collapses `satWord` into `P` (and `NP ⊆ P`).
4. **Sharpness Boundaries:** `PF(0, n)` and `P-verbose(n, 2 ^ n)` are trivial for every language,
   while `diagonalHardLang` unconditionally separates `InP` / `PF(n, n)` / `P-verbose(n, 1)`.
5. **Cross-Module Anchors:** finite automata (`compile`), Peano proof-search left cuts
   (`peanoProofSeq 13 ↔ badCode`), alternating log-space/CVP circuits (`cvpATM`), QBF uniformity
   barriers (`bstarQBF`, `no_uniform_qbf_collapsing_solver`), and the extended 7-way
   `¬ InP satWord` equivalence (`GrandBarrierSynthesis`). -/
theorem bks95_approximable_sets_grand_atlas :
    -- (1) Majority-vs-half computability phase transition:
    ((∀ m n, m ≤ n → n < 2 * m → ∀ A, InPFreq m n A →
        Computable (fun k : Nat => A (natToWord k))) ∧
      (∀ m n, 2 * m ≤ n → ∃ A, InPFreq m n A ∧
        ¬ Computable (fun k : Nat => A (natToWord k)))) ∧
    -- (2) Unconditional P ⊊ PF(n - 1, n) separation for every n ≥ 2:
    (¬ InP towerDiagLang ∧ ∀ n, 2 ≤ n → InPFreq (n - 1) n towerDiagLang) ∧
    -- (3) Conditional SAT & QBF collapse to P = NP:
    ((∀ d, 1 ≤ d → (∀ L, InNP L → InPMc d L) → ∀ L, InNP L → InP L) ∧
      (∀ m d, 1 ≤ m → m ≤ d → (∀ L, InNP L → InPFreq m d L) → ∀ L, InNP L → InP L) ∧
      (∀ d, 1 ≤ d → InPMc d PNP.SelfReduciblePSPACE.qbfWord → InP satWord)) ∧
    -- (4) Sharpness & unconditional P/poly separation:
    ((∀ n A, InPFreq 0 n A ∧ InPVerbose n (2 ^ n) A) ∧
      ¬ InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Cross-module bridges (Peano left cut, QBF barrier, extended 7-way SAT equivalence):
    ((∀ m, peanoProofSeq 13 m = true ↔ PNP.FiniteObstruction.badCode m) ∧
      Primrec PNP.SelfReduciblePSPACE.bstarQBF ∧
      ((¬ InP satWord) ↔ (∀ d, 1 ≤ d → ¬ InPMc d satWord)) ∧
      ((¬ InP satWord) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) :=
  ⟨⟨fun _ _ hmn hmaj _ hA => bks95_majority_freq_recursive hmn hmaj hA,
    fun _ _ h => bks95_half_freq_undecidable h⟩,
   ⟨towerDiagLang_not_inP, fun _ hn => towerDiagLang_inPFreq_pred hn⟩,
   ⟨fun _ hd h => bks95_np_in_pmc_implies_P_eq_NP hd h,
    fun _ _ hm hmd h => bks95_np_in_freq_implies_P_eq_NP hm hmd h,
    bks95_qbf_collapse_and_barrier_bridge.1⟩,
   ⟨fun n A => ⟨inPFreq_zero_trivial n A, inPVerbose_full_trivial n A⟩,
    diagonalHardLang_not_inP_and_not_exact_freq.1⟩,
   ⟨(peanoProofLeftCut_bridge 13).2.2.2,
    PNP.SelfReduciblePSPACE.bstarQBF_primrec,
    bks95_extended_not_inP_satWord_equivalence.1,
    bks95_extended_not_inP_satWord_equivalence.2.2.2⟩⟩

end PNP.ApproximableSetsBKS95Atlas
