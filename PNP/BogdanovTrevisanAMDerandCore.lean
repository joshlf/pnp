import PNP.ImpagliazzoFiveWorldsCore
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.ConstructiveKarpLipton
import PNP.ClockedAlternationCore
import PNP.ClockedAlternationSelfReduce
import PNP.ClockedAlternationHierarchy
import PNP.KannanTheorem

/-!
# Adleman Derandomization and Exponential IP[2] Amplification Core

Formalization of the non-adaptive black-box worst-case-to-average-case complexity barrier of
Bogdanov and Trevisan (*SICOMP* 2006 / *CCC* 2003), together with Feigenbaum–Fortnow (1993)
random-self-reduction hiding, Goldwasser–Sipser (1986) private-coin-to-public-coin
compilation (`IP[2]/poly ⊆ AM/poly`), and Adleman's (1978) finite exponential-moment
derandomization (`AM/poly ⊆ NP/poly`).

Main contents:
1. **Non-Uniform Nondeterministic Classes (`Section 1`):**
   * Uniform polynomial-time verifier classes `InNPPoly`, `InCoNPPoly`, `InBM_NP_Poly`, and
     `InBM_CoNP_Poly`, plus `inBM_NP_Poly_implies_inNPPoly`, `inNP_implies_inNPPoly`,
     `inCoNP_implies_inCoNPPoly`, and `satWord_in_coNPPoly_iff_unsat_in_npPoly`.
2. **Finite Chebyshev Concentration and Adleman Derandomization (`Section 2`):**
   * Exact integer Chebyshev second-moment tail bound (`chebyshev_block_tail`).
   * Exponential-moment majority amplification (`16^s` vs `18^s`) and finite pigeonhole over `2^n`
     inputs proving `inCoreAMPoly_implies_inNPPoly` (`AM/poly ⊆ NP/poly`).
3. **Goldwasser–Sipser (`IP[2]/poly ⊆ AM/poly`) and Bogdanov–Trevisan Barrier (`Section 3`):**
   * Pairwise-independent `gf2Hash` concentration (`gf2Hash_zero_miss_ub`, `gf2Hash_zero_any_ub`),
     exponential amplification of `PrivateIP2`, Goldwasser–Sipser `privateIP2_implies_inCoreAMPoly`,
     and Bogdanov–Trevisan non-adaptive black-box barrier (`NonAdaptiveBBReduction`,
     heavy-hitter elimination, 1-query and `(B, q)`-quasi-uniform `InNPPoly ∩ InCoNPPoly` barrier).
   * Yap's (1983) third-level PH collapse (`satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3`)
     is proved in `PNP.WorstToAverageMetaComplexityAtlas`.

Literature context:
* Bogdanov & Trevisan (2006), *On worst-case to average-case reductions for NP problems*,
  *SIAM J. Comput.* 36(4):1119–1159 (*FOCS* 2003).
* Goldwasser & Sipser (1986), *Private coins versus public coins in interactive proof systems*,
  *STOC* 1986.
* Feigenbaum & Fortnow (1993), *Random-self-reducibility of complete sets*, *SIAM J. Comput.* 22(5).
* Adleman (1978), *Two theorems on random polynomial time*, *FOCS* 1978.
* Impagliazzo (1995), *A personal view of average-case complexity*, *SCT* 1995.
* Complementary meta-complexity formalizations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.BogdanovTrevisanAMDerandCore

open PNP.ImpagliazzoFiveWorldsCore
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_fst core_snd core_comp core_fst_of core_snd_of core_pair core_append core_eq
  core_iteBool core_const core_consBit_of core_loopBits_bounded)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.BinaryMachine (Program)
open PNP.ClockedAlternationCore (SB SBState sbUpd sbUpd_self sbUpd_ne sbUpd_override
  StackBlock sbSeq1 sbSeq2 sbSeq3 sbRet sb_ret sb_push sbClear sb_clear sb_weaken
  sb_seq1 sb_seq2_0 sb_seq2_1 sb_seq3_0 sb_seq3_1 sb_seq3_2 sb_copyWord sb_pushLenOnes
  sbUnaryScaleConst sbUnaryPowConst sb_unaryScaleConst sb_unaryPowConst sb_poly sbSimBM sb_simBM
  sbUnpackPair sb_unpackPair_some sbPackPair sb_packPair sbCopyWord sbPushLenOnes
  bmEvaluate bmEvaluate_eq_evaluate bmTuple3)
open PNP.ClockedAlternationSelfReduce (sbCleanSim sb_cleanSim cleanSimConst)
open PNP.ClockedAlternationHierarchy (sb_unpackPair_none)
open PNP.UniversalMachineNKt (runBMAccept_eq_evaluate_iff)
open PNP.OptimalProofSystems (pairProof unpackPairProof unpackPairProof_pairProof)
open PNP.SATCertificate (parseUnary parseUnary_sound unary)

/-! ## Section 1: Non-Uniform Nondeterministic Classes and Third-Level Alternation -/

/-- Complement class `coNP`: `L ∈ InCoNP` iff `fun x => !(L x)` belongs to `InNP`. -/
def InCoNP (L : Word → Bool) : Prop :=
  InNP (fun x => !(L x))

/-- Uniform `BinaryMachine` polynomial-time verifier formulation of `NP/poly`:
there exist a `BMPolyTimeFn` verifier `V` and polynomial-length advice `adv : Nat → Word`
such that `L x = true` iff `∃ w` of polynomial length with `V (pairWord (pairWord x (adv |x|)) w) = [true]`. -/
def InNPPoly (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word) (ca ka cw kw : Nat) (adv : Nat → Word),
    BMPolyTimeFn V ∧
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        V (pairWord (pairWord x (adv x.length)) w) = [true]

/-- Non-uniform co-nondeterministic polynomial time `coNP/poly`:
`L ∈ InCoNPPoly` iff its complement belongs to `InNPPoly`. -/
def InCoNPPoly (L : Word → Bool) : Prop :=
  InNPPoly (fun x => !(L x))

/-- Explicit clocked `BinaryMachine` formulation of `NP/poly` on `bmTuple3` packets. -/
def InBM_NP_Poly (L : Word → Bool) : Prop :=
  ∃ (p : Program) (adv : Nat → Word) (ca ka cw kw ct kt : Nat),
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        let pkt := bmTuple3 (adv x.length) x w
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Clocked `BinaryMachine` formulation of `coNP/poly`:
complement lies in `InBM_NP_Poly`. -/
def InBM_CoNP_Poly (L : Word → Bool) : Prop :=
  InBM_NP_Poly (fun x => !(L x))

/-- Complement predicate for propositional unsatisfiability `unsatWord φ = !(SATCertificate.satWord φ)`. -/
def unsatWord (φ : Word) : Bool :=
  !(SATCertificate.satWord φ)

/-- `InCoNPPoly L` holds iff the complemented language `fun x => !(L x)` belongs to `InNPPoly`. -/
theorem inCoNPPoly_iff_inNPPoly_neg (L : Word → Bool) :
    InCoNPPoly L ↔ InNPPoly (fun x => !(L x)) :=
  Iff.rfl

/-- `InCoNPPoly (fun x => !(L x))` is equivalent to `InNPPoly L`. -/
theorem inCoNPPoly_neg_iff_inNPPoly (L : Word → Bool) :
    InCoNPPoly (fun x => !(L x)) ↔ InNPPoly L := by
  simp only [InCoNPPoly, Bool.not_not]

/-- `SATCertificate.satWord ∈ InCoNPPoly` iff `unsatWord ∈ InNPPoly`. -/
theorem satWord_in_coNPPoly_iff_unsat_in_npPoly :
    InCoNPPoly SATCertificate.satWord ↔ InNPPoly unsatWord :=
  Iff.rfl

private theorem unpackPairProof_eq_some_aux {pkt x w : Word}
    (h : unpackPairProof pkt = some (x, w)) : pkt = pairProof x w := by
  unfold unpackPairProof at h
  cases hp : parseUnary pkt with
  | none => simp [hp, bind, Option.bind] at h
  | some nw =>
      rcases nw with ⟨n, rest⟩
      simp only [hp, bind, Option.bind] at h
      split_ifs at h with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen : (rest.take n).length = n := by rw [List.length_take]; omega
        rw [parseUnary_sound hp, pairProof, hlen]
        conv_rhs => rw [List.append_assoc, List.take_append_drop]

private theorem core_pairProof {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun z => pairProof (f z) (g z)) := by
  exact (core_append (core_unaryId hf)
    (core_append (core_const [false]) (core_append hf hg))).of_eq fun z => by
    simp only [pairProof, unary, List.append_assoc]

private theorem core_bmTuple3 {f g h : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) (hh : CorePolyTimeFn h) :
    CorePolyTimeFn (fun z => bmTuple3 (f z) (g z) (h z)) :=
  (core_pairProof hf (core_pairProof hg hh)).of_eq fun _ => rfl

private theorem core_boolOut {p : Word → Bool} (hp : CorePolyTimeFn (fun z => [p z]))
    (q : Word → Word) (hq : CorePolyTimeFn q) :
    CorePolyTimeFn (fun z => [p (q z)]) :=
  (core_comp hp hq).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for Boolean conjunction. -/
theorem core_andBit {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun z => [p z])) (hq : CorePolyTimeFn (fun z => [q z])) :
    CorePolyTimeFn (fun z => [p z && q z]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun z => by
    cases p z <;> rfl

/-- `CorePolyTimeFn` closure for Boolean disjunction. -/
theorem core_orBit {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun z => [p z])) (hq : CorePolyTimeFn (fun z => [q z])) :
    CorePolyTimeFn (fun z => [p z || q z]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun z => by
    cases p z <;> rfl

/-- `CorePolyTimeFn` closure for Boolean negation. -/
theorem core_notBit {p : Word → Bool}
    (hp : CorePolyTimeFn (fun z => [p z])) :
    CorePolyTimeFn (fun z => [!p z]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun z => by
    cases p z <;> rfl

/-- `CorePolyTimeFn` closure for word equality predicate bit. -/
theorem core_eqBit {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun z => [decide (f z = g z)]) :=
  (core_eq hf hg).of_eq fun z => by
    by_cases h : f z = g z <;> simp [h]

/-- Unary multiplication repeating `b` once per bit of `a`. -/
def btUnaryMul (a b : Word) : Word :=
  List.foldl (fun st _ => st ++ b) [] (List.range a.length)

/-- Length of unary product `btUnaryMul a b` equals `a.length * b.length`. -/
theorem btUnaryMul_len (a b : Word) : (btUnaryMul a b).length = a.length * b.length := by
  have hgen : ∀ n : Nat, (List.foldl (fun st (_ : Nat) => st ++ b) [] (List.range n)).length =
      n * b.length := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.length_append, ih, Nat.succ_mul]
  exact hgen a.length

/-- Every bit of `btUnaryMul a b` is `true` when every bit of `b` is `true`. -/
theorem btUnaryMul_allTrue (a : Word) {b : Word} (hb : ∀ x ∈ b, x = true) :
    ∀ x ∈ btUnaryMul a b, x = true := by
  have hgen : ∀ n : Nat, ∀ x ∈ List.foldl (fun st (_ : Nat) => st ++ b) [] (List.range n),
      x = true := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        intro x hx
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih x hx
        · exact hb x hx
  exact hgen a.length

/-- `CorePolyTimeFn` closure for `btUnaryMul`. -/
theorem core_btUnaryMul {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => btUnaryMul (aFn u) (bFn u)) := by
  rcases ha with ⟨wa⟩; rcases hb with ⟨wb⟩
  let P (u : Word) (k : Nat) (st : Word) : Prop :=
    st.length = k * (bFn u).length ∧ k ≤ (aFn u).length
  have hfold := core_boundedIndexFold (budgetFn := aFn) (initFn := fun _ => [])
    (stepFn := fun u _ st => st ++ bFn u) ⟨wa⟩ (core_const [])
    (core_append (core_snd_of core_snd) (core_comp ⟨wb⟩ core_fst))
    P (wa.coeff * wb.coeff + 1) (wa.deg + wb.deg)
    (fun _ => ⟨by simp, Nat.zero_le _⟩)
    (fun u k st hk ⟨hst, _⟩ => ⟨by rw [List.length_append, hst]; ring, hk⟩)
    (fun u k st ⟨hst, hkle⟩ => by
      have ha1 := wa.toPolyWitness.len_le u
      have hb1 := wb.toPolyWitness.len_le u
      have h1 : k * (bFn u).length ≤
          (wa.coeff * (u.length + 1) ^ wa.deg) * (wb.coeff * (u.length + 1) ^ wb.deg) :=
        Nat.mul_le_mul (hkle.trans ha1) hb1
      calc st.length = k * (bFn u).length := hst
        _ ≤ (wa.coeff * wb.coeff) * (u.length + 1) ^ (wa.deg + wb.deg) := by
            rw [Nat.pow_add]; linarith
        _ ≤ (wa.coeff * wb.coeff + 1) * (u.length + 1) ^ (wa.deg + wb.deg) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact hfold.of_eq fun _ => rfl

private def btUnaryPowConst : Nat → Word → Word
  | 0, _ => [true]
  | k + 1, w => btUnaryMul w (btUnaryPowConst k w)

private theorem btUnaryPowConst_len (k : Nat) (w : Word) :
    (btUnaryPowConst k w).length = w.length ^ k := by
  induction k with
  | zero => simp [btUnaryPowConst]
  | succ k ih => simp only [btUnaryPowConst, btUnaryMul_len, ih, Nat.pow_succ]; ring

private theorem btUnaryPowConst_allTrue (k : Nat) {w : Word} :
    ∀ x ∈ btUnaryPowConst k w, x = true := by
  induction k with
  | zero => intro x hx; simp only [btUnaryPowConst, List.mem_singleton] at hx; exact hx
  | succ k ih => exact btUnaryMul_allTrue w ih

private theorem core_btUnaryPowConst (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => btUnaryPowConst k (f u)) := by
  induction k with
  | zero => exact core_const [true]
  | succ k ih => exact core_btUnaryMul hf ih

/-- A word whose bits are all `true` equals `List.replicate w.length true`. -/
theorem bt_eq_replicate_of_allTrue {w : Word} (h : ∀ b ∈ w, b = true) :
    w = List.replicate w.length true :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- Every bit of `List.replicate m true` is `true`. -/
theorem bt_replicate_allTrue (m : Nat) :
    ∀ b ∈ List.replicate m true, b = true := fun _ hb => (List.mem_replicate.mp hb).2

/-- `CorePolyTimeFn` closure for polynomial unary length `c * (|nFn u| + 1) ^ d`. -/
theorem core_polyUnary (c d : Nat) {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (c * ((nFn u).length + 1) ^ d) true) := by
  have hmul := core_btUnaryMul (core_const (List.replicate c true))
    (core_btUnaryPowConst d (core_consBit_of hn true))
  exact hmul.of_eq fun u => by
    have hall := btUnaryMul_allTrue (List.replicate c true)
      (btUnaryPowConst_allTrue d (w := true :: nFn u))
    rw [bt_eq_replicate_of_allTrue hall, btUnaryMul_len, List.length_replicate,
      btUnaryPowConst_len, List.length_cons]

/-- `CorePolyTimeFn` closure for testing unary length equality to `c * (|nFn u| + 1) ^ d`. -/
theorem core_lenEqPoly {wFn nFn : Word → Word} (c d : Nat)
    (hw : CorePolyTimeFn wFn) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => [decide ((wFn u).length = c * ((nFn u).length + 1) ^ d)]) :=
  (core_eqBit (core_unaryId hw) (core_polyUnary c d hn)).of_eq fun u => by
    congr 1; apply decide_eq_decide.mpr
    exact ⟨fun h => by simpa using congrArg List.length h,
      fun h => by rw [h]⟩

/-- Deciding `bmEvaluate p pkt (ct * (|pkt| + 2)^kt) == some true` belongs to total halting `InP`. -/
theorem bmEvaluate_eq_true_inP (p : Program) (ct kt : Nat) :
    InP (fun pkt => bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true) := by
  refine sb_poly (k := 11) (by decide) (sbCleanSim p ct kt 0 false)
    (fun pkt => bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true)
    (cleanSimConst p ct kt) (kt + 1) fun pkt => ?_
  let st0 : SBState 11 := fun i => if i.val = 0 then pkt else []
  have hsb := sb_cleanSim (p := p) (ct := ct) (kt := kt) (k := 0) false pkt st0 rfl
    (fun i hi1 _ => by simp only [st0, show i.val ≠ 0 by omega, ↓reduceIte])
  dsimp only at hsb
  rw [Bool.xor_false] at hsb
  exact ⟨_, hsb⟩

/-- Every clocked `InBM_NP_Poly` language belongs to `InNPPoly`. -/
theorem inBM_NP_Poly_implies_inNPPoly {L : Word → Bool} (h : InBM_NP_Poly L) :
    InNPPoly L := by
  rcases h with ⟨p, adv, ca, ka, cw, kw, ct, kt, hadv, hspec⟩
  have hdecP : InP (fun pkt => bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true) :=
    bmEvaluate_eq_true_inP p ct kt
  have hcore : CorePolyTimeFn (fun pkt =>
      [bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inP_implies_bmPolyTimeBool hdecP)
  have h3 : CorePolyTimeFn (fun z =>
      bmTuple3 (sndWord (fstWord z)) (fstWord (fstWord z)) (sndWord z)) :=
    core_bmTuple3 (core_snd_of core_fst) (core_fst_of core_fst) core_snd
  refine ⟨_, ca, ka, cw, kw, adv, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hcore h3),
    hadv, fun x => ?_⟩
  rw [hspec x]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  simp only [fstWord_pairWord, sndWord_pairWord, List.cons.injEq, and_true, beq_iff_eq]

/-- Every polynomial-time language `InP L` belongs to `InNPPoly L`. -/
theorem inP_implies_inNPPoly {L : Word → Bool} (h : InP L) : InNPPoly L := by
  have hcore : CorePolyTimeFn (fun x => [L x]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inP_implies_bmPolyTimeBool h)
  have hV : BMPolyTimeFn (fun z => [L (fstWord (fstWord z))]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hcore (core_fst_of core_fst))
  refine ⟨_, 0, 0, 0, 0, fun _ => [], hV, fun _ => by simp, fun x => ?_⟩
  simp only [fstWord_pairWord, List.cons.injEq, and_true]
  constructor
  · intro hLx; exact ⟨[], by simp, hLx⟩
  · rintro ⟨_, _, hLx⟩; exact hLx

/-- Every polynomial-time language `InP L` belongs to `InCoNPPoly L`. -/
theorem inP_implies_inCoNPPoly {L : Word → Bool} (h : InP L) : InCoNPPoly L :=
  inP_implies_inNPPoly (inP_complement h)

/-- Helper unary constant-polynomial builder in `StackBlock 16`. -/
private theorem sb_unary_poly_reg16 (c d : Nat) {rN rOut s1 s2 s3 : Fin 16}
    (h13 : rN ≠ s1) (h14 : rN ≠ s2) (h15 : rN ≠ s3)
    (h23 : rOut ≠ s1) (h25 : rOut ≠ s3)
    (h34 : s1 ≠ s2) (h35 : s1 ≠ s3) (h45 : s2 ≠ s3) :
    ∃ (B : StackBlock 16 1) (C D : Nat),
      ∀ (st : SBState 16),
        st rOut = [] → st s1 = [] → st s2 = [] → st s3 = [] → 1 ≤ (st rN).length →
        SB B st 0
          (sbUpd st rOut (List.replicate (c * (st rN).length ^ d) true))
          (C * ((st rN).length + 2) ^ D) := by
  refine ⟨sbSeq1 (sbUnaryPowConst 16 d rN s1 s2 s3)
    (sbSeq1 (sbUnaryScaleConst 16 c s1 rOut s3) (sbClear 16 s1)), ?_⟩
  let Cpow := 14 * d + 20
  refine ⟨Cpow + 16 * c + 20, max (d + 1) 1, fun st hro hs1 hs2 hs3 hm => ?_⟩
  set pw := (st rN).length ^ d
  have e1 := sb_unaryPowConst d h13 h14 h15 h34 h35 h45 st hs1 hs2 hs3 hm
  set st1 := sbUpd st s1 (List.replicate pw true)
  have hs1_len : (st1 s1).length = pw := by dsimp [st1]; rw [sbUpd_self, List.length_replicate]
  have hs3_1 : st1 s3 = [] := by dsimp [st1]; rw [sbUpd_ne _ h35.symm]; exact hs3
  have hrOut_1 : st1 rOut = [] := by dsimp [st1]; rw [sbUpd_ne _ h23]; exact hro
  have e2 := sb_unaryScaleConst c h23.symm h35 h25 st1 hs3_1
  simp only [hs1_len, hrOut_1, List.append_nil] at e2
  set st2 := sbUpd st1 rOut (List.replicate (c * pw) true)
  have e3 := sb_clear s1 st2
  have hs1_2 : st2 s1 = List.replicate pw true := by
    dsimp [st2, st1]; rw [sbUpd_ne _ h23.symm, sbUpd_self]
  rw [hs1_2, List.length_replicate] at e3
  have hst3_eq : sbUpd st2 s1 [] = sbUpd st rOut (List.replicate (c * pw) true) := by
    funext r
    by_cases hr1 : r = s1
    · subst hr1; rw [sbUpd_self, sbUpd_ne _ h23.symm]; exact hs1.symm
    · by_cases hr2 : r = rOut
      · subst hr2; rw [sbUpd_ne _ hr1]; dsimp only [st2]; rw [sbUpd_self, sbUpd_self]
      · rw [sbUpd_ne _ hr1]; dsimp only [st2, st1]
        rw [sbUpd_ne _ hr2, sbUpd_ne _ hr1, sbUpd_ne _ hr2]
  rw [hst3_eq] at e3
  have e123 := sb_seq1 e1 (sb_seq1 e2 e3)
  refine sb_weaken e123 ?_
  have h1m : 1 ≤ (st rN).length + 2 := by omega
  have hpw_le_d : pw ≤ ((st rN).length + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have hpw_le : pw ≤ ((st rN).length + 2) ^ max (d + 1) 1 :=
    Nat.le_trans hpw_le_d (Nat.pow_le_pow_right h1m (by omega))
  have h1_le : 1 ≤ ((st rN).length + 2) ^ max (d + 1) 1 := Nat.one_le_pow _ _ h1m
  have hd1_le : ((st rN).length + 2) ^ (d + 1) ≤ ((st rN).length + 2) ^ max (d + 1) 1 :=
    Nat.pow_le_pow_right h1m (le_max_left _ _)
  have h_e1 : (d + 1) * (pw * (7 * (st rN).length + 14) + 5) ≤
      Cpow * ((st rN).length + 2) ^ max (d + 1) 1 := by
    have hpow_d1 : 1 ≤ ((st rN).length + 2) ^ (d + 1) := Nat.one_le_pow (d + 1) _ h1m
    have h7 : pw * (7 * (st rN).length + 14) + 5 ≤ 14 * ((st rN).length + 2) ^ (d + 1) := by
      have h7a : pw * (7 * (st rN).length + 14) ≤ 7 * ((st rN).length + 2) ^ (d + 1) := by
        rw [Nat.pow_succ]
        calc pw * (7 * (st rN).length + 14) = pw * (7 * ((st rN).length + 2)) := by ring
          _ ≤ ((st rN).length + 2) ^ d * (7 * ((st rN).length + 2)) :=
              Nat.mul_le_mul_right _ hpw_le_d
          _ = 7 * (((st rN).length + 2) ^ d * ((st rN).length + 2)) := by ring
      have h5 : 5 ≤ 5 * ((st rN).length + 2) ^ (d + 1) := by omega
      omega
    calc (d + 1) * (pw * (7 * (st rN).length + 14) + 5)
        ≤ (d + 1) * (14 * ((st rN).length + 2) ^ (d + 1)) := Nat.mul_le_mul_left _ h7
      _ = (14 * d + 14) * ((st rN).length + 2) ^ (d + 1) := by ring
      _ ≤ Cpow * ((st rN).length + 2) ^ max (d + 1) 1 :=
          Nat.mul_le_mul (by dsimp [Cpow]; omega) hd1_le
  have h_e2 : c * (7 * pw + 7) + 1 + (2 * pw + 2) ≤
      (16 * c + 20) * ((st rN).length + 2) ^ max (d + 1) 1 := by
    calc c * (7 * pw + 7) + 1 + (2 * pw + 2)
        = (7 * c + 2) * pw + (7 * c + 3) := by ring
      _ ≤ (7 * c + 2) * ((st rN).length + 2) ^ max (d + 1) 1 +
            (7 * c + 3) * ((st rN).length + 2) ^ max (d + 1) 1 := by
          gcongr; exact Nat.le_mul_of_pos_right _ h1_le
      _ = (14 * c + 5) * ((st rN).length + 2) ^ max (d + 1) 1 := by ring
      _ ≤ (16 * c + 20) * ((st rN).length + 2) ^ max (d + 1) 1 :=
          Nat.mul_le_mul_right _ (by omega)
  have hsplit : (Cpow + 16 * c + 20) * ((st rN).length + 2) ^ max (d + 1) 1 =
      Cpow * ((st rN).length + 2) ^ max (d + 1) 1 +
      (16 * c + 20) * ((st rN).length + 2) ^ max (d + 1) 1 := by ring
  rw [hsplit]
  exact Nat.add_le_add h_e1 h_e2

private theorem bmEvaluate_pair_bounded_inP (p : BinaryMachine.Program) (ct kt : Nat) :
    InP (fun pkt =>
      match unpackPairProof pkt with
      | some (x, w) => bmEvaluate p (x ++ w) (ct * (x.length + 1) ^ kt) == some true
      | none => false) := by
  let r0 : Fin 16 := ⟨0, by decide⟩
  let r1 : Fin 16 := ⟨1, by decide⟩
  let r7 : Fin 16 := ⟨7, by decide⟩
  let r8 : Fin 16 := ⟨8, by decide⟩
  let r9 : Fin 16 := ⟨9, by decide⟩
  let r10 : Fin 16 := ⟨10, by decide⟩
  let r11 : Fin 16 := ⟨11, by decide⟩
  let r12 : Fin 16 := ⟨12, by decide⟩
  let r13 : Fin 16 := ⟨13, by decide⟩
  obtain ⟨Bt, Ct, Dt, hBt⟩ := sb_unary_poly_reg16 ct kt (rN := r8) (rOut := r1)
    (s1 := r11) (s2 := r12) (s3 := r13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  let Bprep : StackBlock 16 2 :=
    sbSeq2 (sbUnpackPair 16 r0 r9 r10 r7)
      (sbSeq1 (sbPushLenOnes 16 r9 r8 r7)
        (sbSeq1 (.push r8 true)
          (sbSeq1 Bt
            (sbSeq1 (sbCopyWord 16 r10 r0 r7)
              (sbSeq1 (sbCopyWord 16 r9 r0 r7) (sbRet 0))))))
      (sbRet 1)
  let Bfull : StackBlock 16 2 :=
    sbSeq2 Bprep
      (sbSeq3 (sbSimBM p 9) (sbRet 1) (sbRet 0) (sbRet 0))
      (sbRet 0)
  let ans : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (x, w) => bmEvaluate p (x ++ w) (ct * (x.length + 1) ^ kt) == some true
    | none => false
  let Cfull := 25 + Ct * 2 ^ Dt + 8 +
    (ct * 2 ^ kt + 1) * (2 * p.length + 18) + 21
  let Dfull := max Dt kt + 1
  refine sb_poly (k := 16) (by decide) Bfull ans Cfull Dfull fun pkt => ?_
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  have hN1 : 1 ≤ pkt.length + 2 := by omega
  have hN1_pow : 1 ≤ (pkt.length + 2) ^ Dfull := Nat.one_le_pow _ _ hN1
  have hN1_le : pkt.length + 2 ≤ (pkt.length + 2) ^ Dfull := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.le_add_left 1 (max Dt kt))
  cases hunp : unpackPairProof pkt with
  | none =>
      have hans : ans pkt = false := by simp [ans, hunp]
      rw [hans]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨st1, e1, _, _, _, _, _⟩ := sb_unpackPair_none
        (by decide : r0 ≠ r9) (by decide : r0 ≠ r10) (by decide : r0 ≠ r7)
        (by decide : r9 ≠ r10) (by decide : r9 ≠ r7) (by decide : r10 ≠ r7)
        pkt st0 rfl rfl rfl rfl hunp
      have efull : SB Bfull st0 0 st1 (6 * pkt.length + 12) :=
        sb_weaken (sb_seq2_1 (sb_seq2_1 e1 (sb_ret 1 _)) (sb_ret 0 _)) (by omega)
      refine ⟨st1, sb_weaken efull ?_⟩
      have h1 : 6 * pkt.length + 12 ≤ 25 * (pkt.length + 2) ^ Dfull := by
        calc 6 * pkt.length + 12 ≤ 25 * (pkt.length + 2) := by omega
          _ ≤ 25 * (pkt.length + 2) ^ Dfull := Nat.mul_le_mul_left 25 hN1_le
      refine h1.trans (Nat.mul_le_mul_right _ (by dsimp [Cfull]; omega))
  | some pxy =>
      rcases pxy with ⟨x, w⟩
      have hpk : pkt = pairProof x w := unpackPairProof_eq_some_aux hunp
      have hlen_pk : pkt.length = 2 * x.length + w.length + 1 := by
        rw [hpk]; simp [pairProof, SATCertificate.unary_length]; omega
      have hans : ans pkt = (bmEvaluate p (x ++ w) (ct * (x.length + 1) ^ kt) == some true) := by
        simp [ans, hunp]
      rw [hans]
      have e_unp := sb_unpackPair_some
        (by decide : r0 ≠ r9) (by decide : r0 ≠ r10) (by decide : r0 ≠ r7)
        (by decide : r9 ≠ r10) (by decide : r9 ≠ r7) (by decide : r10 ≠ r7)
        x w st0 hpk rfl rfl rfl
      rw [← hpk] at e_unp
      let st1 := sbUpd (sbUpd (sbUpd st0 r0 []) r9 x) r10 w
      have e_len := sb_pushLenOnes (by decide : r9 ≠ r8) (by decide : r9 ≠ r7)
        (by decide : r8 ≠ r7) st1 (by simp [st1, st0, r7, r9, r10, r0])
      rw [show st1 r9 = x by simp [st1, r9, r10, r0],
          show st1 r8 = [] by simp [st1, st0, r8, r9, r10, r0], List.append_nil] at e_len
      let st2 := sbUpd st1 r8 (List.replicate x.length true)
      have e_p1 := sb_push r8 true st2
      let st3 := sbUpd st1 r8 (List.replicate (x.length + 1) true)
      have hst3_eq : sbUpd st2 r8 (true :: st2 r8) = st3 := by
        funext i; by_cases hi : i = r8
        · subst hi; simp [st2, st3, sbUpd_self, List.replicate_succ]
        · simp [st2, st3, sbUpd_ne _ hi]
      rw [hst3_eq] at e_p1
      have hst3_len : (st3 r8).length = x.length + 1 := by
        simp [st3, r8, sbUpd_self, List.length_replicate]
      have e_bt := hBt st3 (by simp [st3, st1, st0, r1, r8, r9, r10, r0])
        (by simp [st3, st1, st0, r11, r8, r9, r10, r0])
        (by simp [st3, st1, st0, r12, r8, r9, r10, r0])
        (by simp [st3, st1, st0, r13, r8, r9, r10, r0])
        (by rw [hst3_len]; omega)
      rw [hst3_len, Nat.add_assoc] at e_bt
      let fuel := ct * (x.length + 1) ^ kt
      let st4 := sbUpd st3 r1 (List.replicate fuel true)
      have e_cw1 := sb_copyWord (by decide : r10 ≠ r0) (by decide : r10 ≠ r7)
        (by decide : r0 ≠ r7) st4 (by simp [st4, st3, st1, st0, r7, r1, r8, r9, r10, r0])
      rw [show st4 r10 = w by simp [st4, st3, st1, r10, r1, r8],
          show st4 r0 = [] by simp [st4, st3, st1, r0, r1, r8, r9, r10], List.append_nil] at e_cw1
      let st5 := sbUpd st4 r0 w
      have e_cw2 := sb_copyWord (by decide : r9 ≠ r0) (by decide : r9 ≠ r7)
        (by decide : r0 ≠ r7) st5 (by simp [st5, st4, st3, st1, st0, r7, r0, r1, r8, r9, r10])
      rw [show st5 r9 = x by simp [st5, st4, st3, st1, r9, r0, r1, r8, r10],
          show st5 r0 = w by simp [st5, st4, r0, sbUpd_self]] at e_cw2
      let st6 := sbUpd st5 r0 (x ++ w)
      have h6_0 : st6 ⟨0, by omega⟩ = x ++ w := by simp [st6, r0, sbUpd_self]
      have h6_1 : st6 ⟨1, by omega⟩ = List.replicate fuel true := by
        simp [st6, st5, st4, r1, r0, sbUpd_self]
      have h6_2 : st6 ⟨2, by omega⟩ = [] := by
        simp [st6, st5, st4, st3, st1, st0, r0, r1, r8, r9, r10]
      have h6_3 : st6 ⟨3, by omega⟩ = [] := by
        simp [st6, st5, st4, st3, st1, st0, r0, r1, r8, r9, r10]
      have h6_4 : st6 ⟨4, by omega⟩ = [] := by
        simp [st6, st5, st4, st3, st1, st0, r0, r1, r8, r9, r10]
      have h6_5 : st6 ⟨5, by omega⟩ = [] := by
        simp [st6, st5, st4, st3, st1, st0, r0, r1, r8, r9, r10]
      have h6_6 : st6 ⟨6, by omega⟩ = [] := by
        simp [st6, st5, st4, st3, st1, st0, r0, r1, r8, r9, r10]
      obtain ⟨st7, e_sim, _⟩ := sb_simBM p 9 fuel (x ++ w) st6 h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6
      have e_prep := sb_seq2_0 (B₁ := sbRet (1 : Fin 2)) e_unp (sb_seq1 e_len (sb_seq1 e_p1
        (sb_seq1 e_bt (sb_seq1 e_cw1 (sb_seq1 e_cw2 (sb_ret (0 : Fin 2) st6))))))
      have hprep_bd : 6 * pkt.length + 10 + (7 * x.length + 7 + (1 + (Ct * (x.length + 3) ^ Dt +
          (7 * w.length + 5 + (7 * x.length + 5 + 1))))) ≤
          (25 + Ct * 2 ^ Dt) * (pkt.length + 2) ^ Dfull := by
        have hx_le : x.length + 3 ≤ 2 * (pkt.length + 2) := by rw [hlen_pk]; omega
        have hpow_dt : (x.length + 3) ^ Dt ≤ 2 ^ Dt * (pkt.length + 2) ^ Dfull := by
          calc (x.length + 3) ^ Dt ≤ (2 * (pkt.length + 2)) ^ Dt := Nat.pow_le_pow_left hx_le Dt
            _ = 2 ^ Dt * (pkt.length + 2) ^ Dt := Nat.mul_pow _ _ _
            _ ≤ 2 ^ Dt * (pkt.length + 2) ^ Dfull :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp [Dfull]; omega))
        have hxw_le : 6 * pkt.length + 10 + (7 * x.length + 7 + (1 + (7 * w.length + 5 + (7 * x.length + 5 + 1)))) ≤
            25 * (pkt.length + 2) := by rw [hlen_pk]; omega
        have h25 : 25 * (pkt.length + 2) ≤ 25 * (pkt.length + 2) ^ Dfull :=
          Nat.mul_le_mul_left 25 hN1_le
        have hct : Ct * (x.length + 3) ^ Dt ≤ Ct * (2 ^ Dt * (pkt.length + 2) ^ Dfull) :=
          Nat.mul_le_mul_left Ct hpow_dt
        calc 6 * pkt.length + 10 + (7 * x.length + 7 + (1 + (Ct * (x.length + 3) ^ Dt +
              (7 * w.length + 5 + (7 * x.length + 5 + 1)))))
            ≤ 25 * (pkt.length + 2) + Ct * (2 ^ Dt * (pkt.length + 2) ^ Dfull) := by omega
          _ ≤ 25 * (pkt.length + 2) ^ Dfull + (Ct * 2 ^ Dt) * (pkt.length + 2) ^ Dfull := by
              rw [Nat.mul_assoc]; exact Nat.add_le_add_right h25 _
          _ = (25 + Ct * 2 ^ Dt) * (pkt.length + 2) ^ Dfull := by ring
      have hsim_bd : 8 * (x ++ w).length + (fuel + 1) * (2 * p.length + 18) + 20 + 1 ≤
          (8 + (ct * 2 ^ kt + 1) * (2 * p.length + 18) + 21) * (pkt.length + 2) ^ Dfull := by
        have hx1 : x.length + 1 ≤ 2 * (pkt.length + 2) := by rw [hlen_pk]; omega
        have hfuel : fuel ≤ ct * 2 ^ kt * (pkt.length + 2) ^ Dfull := by
          dsimp only [fuel]
          calc ct * (x.length + 1) ^ kt ≤ ct * (2 * (pkt.length + 2)) ^ kt :=
                Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hx1 kt)
            _ = ct * (2 ^ kt * (pkt.length + 2) ^ kt) := by rw [Nat.mul_pow]
            _ ≤ ct * (2 ^ kt * (pkt.length + 2) ^ Dfull) :=
                Nat.mul_le_mul_left ct (Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right hN1 (by dsimp [Dfull]; omega)))
            _ = ct * 2 ^ kt * (pkt.length + 2) ^ Dfull := by ring
        have hlen_xw : 8 * (x ++ w).length ≤ 8 * (pkt.length + 2) ^ Dfull := by
          have h8 : 8 * (x ++ w).length ≤ 8 * (pkt.length + 2) := by
            rw [List.length_append, hlen_pk]; omega
          exact h8.trans (Nat.mul_le_mul_left 8 hN1_le)
        have h1f : fuel + 1 ≤ (ct * 2 ^ kt + 1) * (pkt.length + 2) ^ Dfull := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hfuel hN1_pow
        have h21 : 21 ≤ 21 * (pkt.length + 2) ^ Dfull := Nat.le_mul_of_pos_right 21 hN1_pow
        calc 8 * (x ++ w).length + (fuel + 1) * (2 * p.length + 18) + 20 + 1
            ≤ 8 * (pkt.length + 2) ^ Dfull +
              ((ct * 2 ^ kt + 1) * (pkt.length + 2) ^ Dfull) * (2 * p.length + 18) +
              21 * (pkt.length + 2) ^ Dfull := by
              have hmid := Nat.add_le_add
                (Nat.add_le_add hlen_xw (Nat.mul_le_mul_right (2 * p.length + 18) h1f)) h21
              omega
          _ = (8 + (ct * 2 ^ kt + 1) * (2 * p.length + 18) + 21) * (pkt.length + 2) ^ Dfull := by
              ring
      have htot_bd : (25 + Ct * 2 ^ Dt) * (pkt.length + 2) ^ Dfull +
          (8 + (ct * 2 ^ kt + 1) * (2 * p.length + 18) + 21) * (pkt.length + 2) ^ Dfull =
          Cfull * (pkt.length + 2) ^ Dfull := by
        dsimp only [Cfull]; ring
      change ∃ st', SB Bfull st0 (if bmEvaluate p (x ++ w) fuel == some true then 1 else 0) st'
        (Cfull * (pkt.length + 2) ^ Dfull)
      refine ⟨st7, ?_⟩
      cases hev : bmEvaluate p (x ++ w) fuel with
      | none =>
          rw [show (none == some true) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hev] at e_sim
          exact sb_weaken (sb_seq2_0 e_prep (sb_seq3_2 e_sim (sb_ret 0 st7)))
            (htot_bd ▸ Nat.add_le_add hprep_bd hsim_bd)
      | some b =>
          cases b with
          | false =>
              rw [show (some false == some true) = false from rfl]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hev] at e_sim
              exact sb_weaken (sb_seq2_0 e_prep (sb_seq3_1 e_sim (sb_ret 0 st7)))
                (htot_bd ▸ Nat.add_le_add hprep_bd hsim_bd)
          | true =>
              rw [show (some true == some true) = true from rfl]
              simp only [↓reduceIte]
              rw [hev] at e_sim
              exact sb_weaken (sb_seq2_0 e_prep (sb_seq3_0 e_sim (sb_ret 1 st7)))
                (htot_bd ▸ Nat.add_le_add hprep_bd hsim_bd)

/-- Every `InNP` language admits a `BMPolyTimeFn` polynomial-witness verifier (`InCoreNP`). -/
theorem inNP_implies_coreVerifier {L : Word → Bool} (h : InNP L) :
    ∃ (V : Word → Word) (cw kw : Nat),
      BMPolyTimeFn V ∧
      ∀ x : Word, L x = true ↔
        ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V (pairWord x w) = [true] := by
  rcases h with ⟨p, cw, kw, ct, kt, hspec⟩
  have hdecP := bmEvaluate_pair_bounded_inP p ct kt
  have hcorePair : CorePolyTimeFn (fun u =>
      [match unpackPairProof (pairProof (fstWord u) (sndWord u)) with
        | some (x, w) => bmEvaluate p (x ++ w) (ct * (x.length + 1) ^ kt) == some true
        | none => false]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inP_implies_bmPolyTimeBool hdecP))
      (core_pairProof core_fst core_snd)
  have hlen : CorePolyTimeFn (fun u =>
      [decide ((sndWord u).length = cw * ((fstWord u).length + 1) ^ kw)]) :=
    core_lenEqPoly cw kw core_snd core_fst
  have hV : BMPolyTimeFn (fun u =>
      [decide ((sndWord u).length = cw * ((fstWord u).length + 1) ^ kw) &&
        match unpackPairProof (pairProof (fstWord u) (sndWord u)) with
        | some (x, w) => bmEvaluate p (x ++ w) (ct * (x.length + 1) ^ kt) == some true
        | none => false]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_andBit hlen hcorePair)
  refine ⟨_, cw, kw, hV, fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨w, hw ▸ le_rfl, ?_⟩
    rw [runBMAccept_eq_evaluate_iff, ← bmEvaluate_eq_evaluate] at hacc
    simp [fstWord_pairWord, sndWord_pairWord, unpackPairProof_pairProof, hw, hacc]
  · rintro ⟨w, _, htrue⟩
    simp only [fstWord_pairWord, sndWord_pairWord, unpackPairProof_pairProof,
      List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
    exact ⟨w, htrue.1, (runBMAccept_eq_evaluate_iff _ _ _).mpr
      (bmEvaluate_eq_evaluate _ _ _ ▸ htrue.2)⟩

/-- Every `InNP` language belongs to `InNPPoly`. -/
theorem inNP_implies_inNPPoly {L : Word → Bool} (h : InNP L) : InNPPoly L := by
  obtain ⟨V, cw, kw, hV, hspec⟩ := inNP_implies_coreVerifier h
  have hV' : BMPolyTimeFn (fun z => V (pairWord (fstWord (fstWord z)) (sndWord z))) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_comp ((corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV)
        (core_pair (core_fst_of core_fst) core_snd))
  refine ⟨_, 0, 0, cw, kw, fun _ => [], hV', fun _ => by simp, fun x => ?_⟩
  rw [hspec x]
  simp only [fstWord_pairWord, sndWord_pairWord]

/-! ## Section 2: Finite Chebyshev Concentration and Adleman Derandomization (`AM/poly ⊆ NP/poly`) -/

/-- Splitting `wordsOfLen (k + m)` into prefix-suffix concatenation. -/
theorem wordsOfLen_add_eq_flatMap (k m : Nat) :
    wordsOfLen (k + m) = (wordsOfLen k).flatMap (fun u => (wordsOfLen m).map (fun v => u ++ v)) := by
  induction k with
  | zero =>
      simp only [Nat.zero_add, wordsOfLen, List.flatMap_cons, List.flatMap_nil,
        List.nil_append, List.append_nil]
      symm
      exact List.map_id _
  | succ k ih =>
      rw [Nat.succ_add, wordsOfLen, ih]
      simp only [wordsOfLen, List.flatMap_append, List.flatMap_map, List.map_flatMap,
        List.map_map, Function.comp_def, List.cons_append]

/-- Natural-number sum of a function over `xs.flatMap g`. -/
theorem bt_sum_flatMap_nat {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem bt_sum_flatMap_int {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- Right-distributivity of natural-number list sums. -/
theorem bt_sum_mul_const_nat {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- Left-distributivity of natural-number list sums. -/
theorem bt_sum_const_mul_nat {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem bt_sum_mul_const_int {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem bt_sum_const_mul_int {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem bt_sum_add_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sum of a constant over a list equals `xs.length * c`. -/
theorem bt_sum_map_const_nat {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem bt_sum_map_const_int {α : Type} (xs : List α) (c : Int) :
    (xs.map fun _ => c).sum = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons _ as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

/-- Indicator sum bound for filtered natural-number weights. -/
theorem bt_filter_le_sum_nat {α : Type} (xs : List α) (p : α → Bool)
    (w : α → Nat) (c : Nat) (h : ∀ x ∈ xs, p x = true → c ≤ w x) :
    c * (xs.filter p).length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ih' := ih fun x hx hp => h x (List.mem_cons_of_mem a hx) hp
      have ha := h a List.mem_cons_self
      cases hpa : p a with
      | false =>
          simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons]
          exact ih'.trans (Nat.le_add_left _ _)
      | true =>
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, List.map_cons,
            List.sum_cons, Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add_left (ha hpa) _ |>.trans (by omega)

private theorem bt_filter_le_sum_int {α : Type} (xs : List α) (p : α → Bool)
    (w : α → Int) (c : Int) (h0 : ∀ x ∈ xs, 0 ≤ w x)
    (h : ∀ x ∈ xs, p x = true → c ≤ w x) :
    c * ((xs.filter p).length : Int) ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have h0' : ∀ x ∈ as, 0 ≤ w x := fun x hx => h0 x (List.mem_cons_of_mem a hx)
      have ih' := ih h0' fun x hx hp => h x (List.mem_cons_of_mem a hx) hp
      have ha0 := h0 a List.mem_cons_self
      have ha := h a List.mem_cons_self
      cases hpa : p a with
      | false =>
          simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons]
          linarith
      | true =>
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, Nat.cast_add,
            Nat.cast_one, List.map_cons, List.sum_cons]
          have hc := ha hpa
          nlinarith

private theorem wordsOfLen_add_sum_nat (k m : Nat) (f g : Word → Nat) :
    ((wordsOfLen (k + m)).map fun w => f (w.take k) * g (w.drop k)).sum =
      ((wordsOfLen k).map f).sum * ((wordsOfLen m).map g).sum := by
  rw [wordsOfLen_add_eq_flatMap, bt_sum_flatMap_nat]
  have h1 : (wordsOfLen k).map (fun u =>
      (((wordsOfLen m).map fun v => u ++ v).map fun w => f (w.take k) * g (w.drop k)).sum) =
      (wordsOfLen k).map (fun u => f u * ((wordsOfLen m).map g).sum) := by
    refine List.map_congr_left fun u hu => ?_
    have huk : u.length = k := (mem_wordsOfLen_iff k u).mp hu
    rw [List.map_map]
    have hm : ((wordsOfLen m).map ((fun w => f (w.take k) * g (w.drop k)) ∘ fun v => u ++ v)) =
        (wordsOfLen m).map (fun v => f u * g v) := by
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_def]
      rw [List.take_left' huk, List.drop_left' huk]
    rw [hm, bt_sum_const_mul_nat]
  rw [h1, bt_sum_mul_const_nat]

private theorem wordsOfLen_add_sum_int (k m : Nat) (f g : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => f (w.take k) * g (w.drop k)).sum =
      ((wordsOfLen k).map f).sum * ((wordsOfLen m).map g).sum := by
  rw [wordsOfLen_add_eq_flatMap, bt_sum_flatMap_int]
  have h1 : (wordsOfLen k).map (fun u =>
      (((wordsOfLen m).map fun v => u ++ v).map fun w => f (w.take k) * g (w.drop k)).sum) =
      (wordsOfLen k).map (fun u => f u * ((wordsOfLen m).map g).sum) := by
    refine List.map_congr_left fun u hu => ?_
    have huk : u.length = k := (mem_wordsOfLen_iff k u).mp hu
    rw [List.map_map]
    have hm : ((wordsOfLen m).map ((fun w => f (w.take k) * g (w.drop k)) ∘ fun v => u ++ v)) =
        (wordsOfLen m).map (fun v => f u * g v) := by
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_def]
      rw [List.take_left' huk, List.drop_left' huk]
    rw [hm, bt_sum_const_mul_int]
  rw [h1, bt_sum_mul_const_int]

private theorem wordsOfLen_add_sum_int_left (k m : Nat) (f : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => f (w.take k)).sum =
      ((wordsOfLen k).map f).sum * (2 ^ m : Int) := by
  have h := wordsOfLen_add_sum_int k m f (fun _ => 1)
  simp only [mul_one] at h
  rw [h, bt_sum_map_const_int, wordsOfLen_length]
  simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat]

private theorem wordsOfLen_add_sum_int_right (k m : Nat) (g : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => g (w.drop k)).sum =
      (2 ^ k : Int) * ((wordsOfLen m).map g).sum := by
  have h := wordsOfLen_add_sum_int k m (fun _ => 1) g
  simp only [one_mul] at h
  rw [h, bt_sum_map_const_int, wordsOfLen_length]
  simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- Count how many of the `t` consecutive `m`-bit slices of `w` satisfy `P`. -/
def blockCount (P : Word → Bool) (m : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | t + 1, w => (if P (w.take m) then 1 else 0) + blockCount P m t (w.drop m)

private def blockProdWeight (W : Word → Nat) (m : Nat) : Nat → Word → Nat
  | 0, _ => 1
  | t + 1, w => W (w.take m) * blockProdWeight W m t (w.drop m)

private theorem wordsOfLen_blockProdWeight_sum (W : Word → Nat) (m t : Nat) :
    ((wordsOfLen (t * m)).map (blockProdWeight W m t)).sum =
      ((wordsOfLen m).map W).sum ^ t := by
  induction t with
  | zero => simp [wordsOfLen, blockProdWeight]
  | succ t ih =>
      have hmul : (t + 1) * m = m + t * m := by ring
      rw [hmul]
      have hs := wordsOfLen_add_sum_nat m (t * m) W (blockProdWeight W m t)
      have heq : ((wordsOfLen (m + t * m)).map (blockProdWeight W m (t + 1))).sum =
          ((wordsOfLen (m + t * m)).map fun w => W (w.take m) * blockProdWeight W m t (w.drop m)).sum := rfl
      rw [heq, hs, ih, Nat.pow_succ, Nat.mul_comm]

private theorem blockProdWeight_six_three_eq (P : Word → Bool) (m t : Nat) (w : Word) :
    blockProdWeight (fun u => if P u then 6 else 3) m t w =
      2 ^ blockCount P m t w * 3 ^ t := by
  induction t generalizing w with
  | zero => simp [blockProdWeight, blockCount]
  | succ t ih =>
      simp only [blockProdWeight, blockCount, ih (w.drop m)]
      cases P (w.take m) <;> simp [Nat.pow_add, Nat.pow_succ] <;> ring

/-- Finite `Nat` exponential-moment tail bound for independent blocks:
whenever `P` holds on at most `1 / 3` of `wordsOfLen m`, at most `(16/18)^s` of `(2*s)`-block
words achieve at least `s` hits. -/
theorem blockCount_expMoment_ub (P : Word → Bool) (m s : Nat)
    (hfrac : 3 * ((wordsOfLen m).filter P).length ≤ 2 ^ m) :
    18 ^ s * ((wordsOfLen (2 * s * m)).filter fun w =>
        decide (s ≤ blockCount P m (2 * s) w)).length ≤
      16 ^ s * 2 ^ (2 * s * m) := by
  let W : Word → Nat := fun u => if P u then 6 else 3
  have hsingle : ((wordsOfLen m).map W).sum ≤ 4 * 2 ^ m := by
    have hsplit : ((wordsOfLen m).map W).sum =
        ((wordsOfLen m).filter P).length * 3 + (wordsOfLen m).length * 3 := by
      clear hfrac
      induction wordsOfLen m with
      | nil => simp
      | cons a as ih =>
          cases hpa : P a <;>
            simp only [W, List.map_cons, List.sum_cons, List.filter_cons, hpa, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, ih] <;> ring
    rw [hsplit, wordsOfLen_length]
    omega
  have hsum_le : ((wordsOfLen (2 * s * m)).map (blockProdWeight W m (2 * s))).sum ≤
      16 ^ s * 2 ^ (2 * s * m) := by
    rw [wordsOfLen_blockProdWeight_sum]
    calc ((wordsOfLen m).map W).sum ^ (2 * s)
        ≤ (4 * 2 ^ m) ^ (2 * s) := Nat.pow_le_pow_left hsingle (2 * s)
      _ = 4 ^ (2 * s) * (2 ^ m) ^ (2 * s) := Nat.mul_pow _ _ _
      _ = (4 ^ 2) ^ s * 2 ^ (m * (2 * s)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 16 ^ s * 2 ^ (2 * s * m) := by rw [show m * (2 * s) = 2 * s * m by ring]; norm_num
  have hpt : ∀ w ∈ wordsOfLen (2 * s * m),
      decide (s ≤ blockCount P m (2 * s) w) = true →
      18 ^ s ≤ blockProdWeight W m (2 * s) w := by
    intro w _ hw
    rw [blockProdWeight_six_three_eq]
    have hcnt : s ≤ blockCount P m (2 * s) w := decide_eq_true_eq.mp hw
    have hp2 : 2 ^ s ≤ 2 ^ blockCount P m (2 * s) w :=
      Nat.pow_le_pow_right (by decide) hcnt
    have h9 : 3 ^ (2 * s) = 9 ^ s := by rw [Nat.pow_mul]
    rw [h9]
    calc 18 ^ s = 2 ^ s * 9 ^ s := by rw [← Nat.mul_pow]
      _ ≤ 2 ^ blockCount P m (2 * s) w * 9 ^ s := Nat.mul_le_mul_right _ hp2
  exact (bt_filter_le_sum_nat (wordsOfLen (2 * s * m)) _ _ (18 ^ s) hpt).trans hsum_le

private def blockDevSum (P : Word → Bool) (m K : Nat) : Nat → Word → Int
  | 0, _ => 0
  | t + 1, w =>
      ((if P (w.take m) then ((2 ^ m : Nat) : Int) else 0) - (K : Int)) +
        blockDevSum P m K t (w.drop m)

private theorem blockDevSum_eq (P : Word → Bool) (m K t : Nat) (w : Word) :
    blockDevSum P m K t w = (blockCount P m t w : Int) * (2 ^ m : Int) - ((t * K : Nat) : Int) := by
  induction t generalizing w with
  | zero => simp [blockDevSum, blockCount]
  | succ t ih =>
      simp only [blockDevSum, blockCount, ih (w.drop m), Nat.cast_add, Nat.succ_mul]
      cases P (w.take m) <;> simp <;> ring

private theorem single_dev_sum_zero (P : Word → Bool) (m : Nat) :
    let K := ((wordsOfLen m).filter P).length
    ((wordsOfLen m).map fun u => (if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)).sum = 0 := by
  intro K
  have hsplit : ∀ (xs : List Word),
      (xs.map fun u => (if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)).sum =
      ((xs.filter P).length : Int) * ((2 ^ m : Nat) : Int) - (xs.length : Int) * (K : Int) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hpa : P a
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpa, Bool.false_eq_true,
            ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpa, ↓reduceIte,
            List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
  rw [hsplit (wordsOfLen m), wordsOfLen_length]
  dsimp only [K]
  ring

private theorem single_dev_sq_sum_le (P : Word → Bool) (m : Nat) :
    let K := ((wordsOfLen m).filter P).length
    4 * ((wordsOfLen m).map fun u =>
      ((if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)) ^ 2).sum ≤ (2 ^ m : Int) ^ 3 := by
  intro K
  have hKle : K ≤ 2 ^ m := by
    simpa only [wordsOfLen_length] using List.length_filter_le P (wordsOfLen m)
  have hsum : ((wordsOfLen m).map fun u =>
      ((if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)) ^ 2).sum =
      ((2 ^ m : Int) - 2 * (K : Int)) * (K : Int) * (2 ^ m : Int) +
        (2 ^ m : Int) * (K : Int) ^ 2 := by
    have hsplit : ∀ (xs : List Word),
        (xs.map fun u => ((if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)) ^ 2).sum =
        ((xs.filter P).length : Int) * (((2 ^ m : Nat) : Int) ^ 2 - 2 * ((2 ^ m : Nat) : Int) * (K : Int)) +
          (xs.length : Int) * (K : Int) ^ 2 := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          cases hpa : P a
          · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpa, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
            ring
          · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpa, ↓reduceIte,
              List.length_cons, Nat.cast_add, Nat.cast_one, ih]
            ring
    rw [hsplit (wordsOfLen m), wordsOfLen_length]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hsum]
  have h1 : (0 : Int) ≤ ((2 ^ m : Int) - 2 * (K : Int)) ^ 2 := sq_nonneg _
  have hpow : (0 : Int) ≤ (2 ^ m : Int) := by positivity
  nlinarith

private theorem blockDevSum_sum_zero (P : Word → Bool) (m t : Nat) :
    let K := ((wordsOfLen m).filter P).length
    ((wordsOfLen (t * m)).map (blockDevSum P m K t)).sum = 0 := by
  intro K
  induction t with
  | zero => simp [wordsOfLen, blockDevSum]
  | succ t ih =>
      have hmul : (t + 1) * m = m + t * m := by ring
      rw [hmul]
      have h0 : ((wordsOfLen (m + t * m)).map (blockDevSum P m K (t + 1))).sum =
          ((wordsOfLen (m + t * m)).map fun w =>
            ((if P (w.take m) then ((2 ^ m : Nat) : Int) else 0) - (K : Int)) +
              blockDevSum P m K t (w.drop m)).sum := rfl
      have hL := wordsOfLen_add_sum_int_left m (t * m)
        (fun u => (if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int))
      have hR := wordsOfLen_add_sum_int_right m (t * m) (blockDevSum P m K t)
      rw [h0, bt_sum_add_int, hL, hR, single_dev_sum_zero P m, ih, zero_mul, mul_zero, add_zero]

private theorem blockDevSum_sq_sum_le (P : Word → Bool) (m t : Nat) :
    let K := ((wordsOfLen m).filter P).length
    4 * ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum ≤
      (t : Int) * (2 ^ m : Int) ^ (t + 2) := by
  intro K
  induction t with
  | zero => simp [wordsOfLen, blockDevSum]
  | succ t ih =>
      have hmul : (t + 1) * m = m + t * m := by ring
      rw [hmul]
      let d : Word → Int := fun u => (if P u then ((2 ^ m : Nat) : Int) else 0) - (K : Int)
      have hexp : ∀ w : Word, blockDevSum P m K (t + 1) w ^ 2 =
          d (w.take m) ^ 2 + (2 * d (w.take m) * blockDevSum P m K t (w.drop m) +
            blockDevSum P m K t (w.drop m) ^ 2) := fun w => by
        dsimp only [blockDevSum, d]; ring
      have hmap : ((wordsOfLen (m + t * m)).map fun w => blockDevSum P m K (t + 1) w ^ 2).sum =
          ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2).sum +
          ((wordsOfLen (m + t * m)).map fun w =>
            2 * d (w.take m) * blockDevSum P m K t (w.drop m)).sum +
          ((wordsOfLen (m + t * m)).map fun w => blockDevSum P m K t (w.drop m) ^ 2).sum := by
        have hm1 : ((wordsOfLen (m + t * m)).map fun w => blockDevSum P m K (t + 1) w ^ 2).sum =
            ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2 +
              (2 * d (w.take m) * blockDevSum P m K t (w.drop m) +
                blockDevSum P m K t (w.drop m) ^ 2)).sum :=
          congrArg List.sum (List.map_congr_left fun w _ => hexp w)
        rw [hm1, bt_sum_add_int, bt_sum_add_int]; ring
      have hcross : ((wordsOfLen (m + t * m)).map fun w =>
          2 * d (w.take m) * blockDevSum P m K t (w.drop m)).sum = 0 := by
        have h := wordsOfLen_add_sum_int m (t * m) (fun u => 2 * d u) (blockDevSum P m K t)
        rw [h, blockDevSum_sum_zero P m t, mul_zero]
      have hleft : ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2).sum =
          ((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ (t * m) : Int) := by
        have h := wordsOfLen_add_sum_int_left m (t * m) (fun u => d u ^ 2)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have hright : ((wordsOfLen (m + t * m)).map fun w => blockDevSum P m K t (w.drop m) ^ 2).sum =
          (2 ^ m : Int) * ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum := by
        exact wordsOfLen_add_sum_int_right m (t * m) (fun w => blockDevSum P m K t w ^ 2)
      have hs1 := single_dev_sq_sum_le P m
      have hpow1 : 4 * (((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ (t * m) : Int)) ≤
          (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t := by
        have heq_p : (2 ^ (t * m) : Int) = (2 ^ m : Int) ^ t := by
          rw [Nat.mul_comm, pow_mul]
        rw [heq_p]
        have hnn : (0 : Int) ≤ (2 ^ m : Int) ^ t := by positivity
        calc 4 * (((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ m : Int) ^ t)
            = (4 * ((wordsOfLen m).map fun u => d u ^ 2).sum) * (2 ^ m : Int) ^ t := by ring
          _ ≤ (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t := mul_le_mul_of_nonneg_right hs1 hnn
      have hpow2 : 4 * ((2 ^ m : Int) *
          ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum) ≤
          (t : Int) * (2 ^ m : Int) ^ (t + 3) := by
        have hnn : (0 : Int) ≤ (2 ^ m : Int) := by positivity
        calc 4 * ((2 ^ m : Int) *
              ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum)
            = (2 ^ m : Int) * (4 * ((wordsOfLen (t * m)).map fun w =>
                blockDevSum P m K t w ^ 2).sum) := by ring
          _ ≤ (2 ^ m : Int) * ((t : Int) * (2 ^ m : Int) ^ (t + 2)) :=
              mul_le_mul_of_nonneg_left ih hnn
          _ = (t : Int) * (2 ^ m : Int) ^ (t + 3) := by rw [pow_succ']; ring
      have hcomb : (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t + (t : Int) * (2 ^ m : Int) ^ (t + 3) =
          ((t + 1 : Nat) : Int) * (2 ^ m : Int) ^ (t + 1 + 2) := by
        rw [← pow_add, Nat.add_comm 3 t, Nat.cast_add, Nat.cast_one]; ring
      calc 4 * ((wordsOfLen (m + t * m)).map fun w => blockDevSum P m K (t + 1) w ^ 2).sum
          = 4 * (((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ (t * m) : Int)) +
            4 * ((2 ^ m : Int) * ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum) := by
              rw [hmap, hcross, add_zero, hleft, hright]; ring
        _ ≤ (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t + (t : Int) * (2 ^ m : Int) ^ (t + 3) :=
              add_le_add hpow1 hpow2
        _ = ((t + 1 : Nat) : Int) * (2 ^ m : Int) ^ (t + 1 + 2) := hcomb

/-- Integer Chebyshev second-moment tail bound for independent `m`-bit blocks in `wordsOfLen (t * m)`:
the number of `t`-block draws deviating by `≥ gap` from `t * K / 2^m` satisfies
`4 * gap^2 * count ≤ t * (2^m)^(t+2)`. -/
theorem chebyshev_block_tail (P : Word → Bool) (m t gap : Nat) :
    let K := ((wordsOfLen m).filter P).length
    4 * gap ^ 2 * ((wordsOfLen (t * m)).filter fun w =>
        decide (gap ≤ Int.natAbs ((blockCount P m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int)))).length ≤
      t * (2 ^ m) ^ (t + 2) := by
  intro K
  have hsq : 4 * ((gap : Int) ^ 2) * (((wordsOfLen (t * m)).filter fun w =>
      decide (gap ≤ Int.natAbs ((blockCount P m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int)))).length : Int) ≤
      (t : Int) * (2 ^ m : Int) ^ (t + 2) := by
    have hpt : ∀ w ∈ wordsOfLen (t * m),
        decide (gap ≤ Int.natAbs ((blockCount P m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int))) = true →
        (gap : Int) ^ 2 ≤ blockDevSum P m K t w ^ 2 := by
      intro w _ hw
      have hle : (gap : Int) ≤ Int.natAbs (blockDevSum P m K t w) := by
        rw [blockDevSum_eq]; exact Int.ofNat_le.mpr (decide_eq_true_eq.mp hw)
      have h1 := mul_self_le_mul_self (Int.natCast_nonneg gap) hle
      rwa [← sq, ← sq, Int.natAbs_sq] at h1
    have hfilt := bt_filter_le_sum_int (wordsOfLen (t * m))
      (fun w => decide (gap ≤ Int.natAbs ((blockCount P m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int))))
      (fun w => blockDevSum P m K t w ^ 2) ((gap : Int) ^ 2)
      (fun _ _ => sq_nonneg _) hpt
    have h4 : 4 * (((gap : Int) ^ 2) * (((wordsOfLen (t * m)).filter fun w =>
        decide (gap ≤ Int.natAbs ((blockCount P m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int)))).length : Int)) ≤
        4 * ((wordsOfLen (t * m)).map fun w => blockDevSum P m K t w ^ 2).sum :=
      mul_le_mul_of_nonneg_left hfilt (by norm_num)
    exact (by simpa only [mul_assoc] using h4.trans (blockDevSum_sq_sum_le P m t))
  exact Int.ofNat_le.mp (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsq)

section ClassicalAM
open Classical

/-- Non-uniform Arthur–Merlin class `InCoreAMPoly`:
`BMPolyTimeFn` verifier `V` taking `(x, adv |x|, r, w)` with polynomial-length randomness `r`,
Merlin witness `w`, completeness `≥ 2 / 3`, and soundness `≤ 1 / 3`. -/
def InCoreAMPoly (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word) (ca ka cr kr cw kw : Nat) (adv : Nat → Word),
    BMPolyTimeFn V ∧
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) ∧
    ∀ x : Word,
      let m := cw * (x.length + 1) ^ kw
      let rLen := cr * (x.length + 1) ^ kr
      (L x = true →
        2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])).length) ∧
      (L x = false →
        3 * ((wordsOfLen rLen).filter fun r =>
          decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])).length ≤ 2 ^ rLen)

/-- Non-uniform co-Arthur–Merlin class `InCoreCoAMPoly`: complement belongs to `InCoreAMPoly`. -/
def InCoreCoAMPoly (L : Word → Bool) : Prop :=
  InCoreAMPoly (fun x => !(L x))

end ClassicalAM

private theorem am_exp_base_ineq (n : Nat) :
    2 ^ (n + 2) * 16 ^ (8 * (n + 3)) < 18 ^ (8 * (n + 3)) := by
  have hbase : 2 * 8 ^ 8 < 9 ^ 8 := by decide
  have h1 : (2 * 8 ^ 8) ^ (n + 3) < (9 ^ 8) ^ (n + 3) :=
    Nat.pow_lt_pow_left hbase (by omega)
  have h2 : 2 ^ (n + 3) * 8 ^ (8 * (n + 3)) < 9 ^ (8 * (n + 3)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    exact h1
  have h3 : 2 ^ (n + 2) * 8 ^ (8 * (n + 3)) < 9 ^ (8 * (n + 3)) := by
    have hp : 2 ^ (n + 2) ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) h2
  have hmul := Nat.mul_lt_mul_of_pos_left h3 (Nat.two_pow_pos (8 * (n + 3)))
  calc 2 ^ (n + 2) * 16 ^ (8 * (n + 3))
      = 2 ^ (8 * (n + 3)) * (2 ^ (n + 2) * 8 ^ (8 * (n + 3))) := by
          rw [show (16 : Nat) = 2 * 8 by decide, Nat.mul_pow]; ring
    _ < 2 ^ (8 * (n + 3)) * 9 ^ (8 * (n + 3)) := hmul
    _ = 18 ^ (8 * (n + 3)) := by rw [← Nat.mul_pow]

private theorem am_adleman_pigeonhole {L R : Nat} (xs : List Word) (P : Word → Word → Bool)
    (hxlen : xs.length ≤ 2 ^ L)
    (hbad : ∀ x ∈ xs, 2 ^ (L + 2) * ((wordsOfLen R).filter fun r => P x r).length < 2 ^ R) :
    ∃ r ∈ wordsOfLen R, ∀ x ∈ xs, P x r = false := by
  by_cases hxs : xs = []
  · subst hxs
    refine ⟨List.replicate R false, (mem_wordsOfLen_iff R _).mpr (List.length_replicate ..),
      fun _ hx => by cases hx⟩
  · have hpos_xs : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hxs
    have hsum : 4 * ((wordsOfLen R).filter fun r => decide (∃ x ∈ xs, P x r = true)).length <
        2 ^ R := by
      have hsub : ((wordsOfLen R).filter fun r => decide (∃ x ∈ xs, P x r = true)).length ≤
          (xs.map fun x => ((wordsOfLen R).filter fun r => P x r).length).sum := by
        clear hxlen hbad hxs hpos_xs
        induction xs with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            have hle : ((wordsOfLen R).filter fun r => decide (∃ x ∈ a :: as, P x r = true)).length ≤
                ((wordsOfLen R).filter fun r => P a r).length +
                ((wordsOfLen R).filter fun r => decide (∃ x ∈ as, P x r = true)).length := by
              clear * -
              induction wordsOfLen R with
              | nil => simp
              | cons r rs ihr =>
                  simp only [List.filter_cons]
                  by_cases hpa : P a r = true <;> by_cases hpas : ∃ x ∈ as, P x r = true
                  · have hex : ∃ x ∈ a :: as, P x r = true := ⟨a, List.mem_cons_self, hpa⟩
                    rw [decide_eq_true hex, decide_eq_true hpas, hpa]
                    simp only [↓reduceIte, List.length_cons]
                    omega
                  · have hex : ∃ x ∈ a :: as, P x r = true := ⟨a, List.mem_cons_self, hpa⟩
                    rw [decide_eq_true hex, decide_eq_false hpas, hpa]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                  · have hex : ∃ x ∈ a :: as, P x r = true := by
                      obtain ⟨x, hx, hpx⟩ := hpas; exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
                    rw [decide_eq_true hex, decide_eq_true hpas, Bool.eq_false_iff.mpr hpa]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                  · have hnex : ¬ ∃ x ∈ a :: as, P x r = true := by
                      rintro ⟨x, hx, hpx⟩
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact hpa hpx
                      · exact hpas ⟨x, hx', hpx⟩
                    rw [decide_eq_false hnex, decide_eq_false hpas, Bool.eq_false_iff.mpr hpa]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihr
            exact hle.trans (Nat.add_le_add_left ih _)
      have htot_lt : 2 ^ L * (4 * (xs.map fun x => ((wordsOfLen R).filter fun r => P x r).length).sum) <
          2 ^ L * 2 ^ R := by
        have hlt_map : ∀ ys : List Word, ys ≠ [] →
            (∀ x ∈ ys, 2 ^ L * (4 * ((wordsOfLen R).filter fun r => P x r).length) < 2 ^ R) →
            2 ^ L * (4 * (ys.map fun x => ((wordsOfLen R).filter fun r => P x r).length).sum) <
              ys.length * 2 ^ R := by
          intro ys hne hys
          induction ys with
          | nil => exact absurd rfl hne
          | cons y ys' ih =>
              have hy0 := hys y List.mem_cons_self
              by_cases hys' : ys' = []
              · subst hys'
                simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Nat.add_zero, List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] using hy0
              · have ih' := ih hys' fun z hz => hys z (List.mem_cons_of_mem y hz)
                simp only [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_mul,
                  Nat.one_mul]
                omega
        have hbad' : ∀ x ∈ xs, 2 ^ L * (4 * ((wordsOfLen R).filter fun r => P x r).length) < 2 ^ R := by
          intro x hx
          have hb := hbad x hx
          rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide] at hb
          calc 2 ^ L * (4 * ((wordsOfLen R).filter fun r => P x r).length)
              = 2 ^ L * 4 * ((wordsOfLen R).filter fun r => P x r).length := by ring
            _ < 2 ^ R := hb
        exact (hlt_map xs hxs hbad').trans_le (Nat.mul_le_mul_right _ hxlen)
      have hlt_tot := Nat.lt_of_mul_lt_mul_left htot_lt
      calc 4 * ((wordsOfLen R).filter fun r => decide (∃ x ∈ xs, P x r = true)).length
          ≤ 4 * (xs.map fun x => ((wordsOfLen R).filter fun r => P x r).length).sum :=
            Nat.mul_le_mul_left 4 hsub
        _ < 2 ^ R := hlt_tot
    have hsplit : ((wordsOfLen R).filter fun r => !decide (∃ x ∈ xs, P x r = true)).length +
        ((wordsOfLen R).filter fun r => decide (∃ x ∈ xs, P x r = true)).length = 2 ^ R := by
      rw [← wordsOfLen_length R]
      clear * -
      induction wordsOfLen R with
      | nil => simp
      | cons r rs ih =>
          cases hq : decide (∃ x ∈ xs, P x r = true) <;>
            simp only [List.filter_cons, hq, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, List.length_cons] <;> omega
    have hpos_good : 0 < ((wordsOfLen R).filter fun r => !decide (∃ x ∈ xs, P x r = true)).length := by
      omega
    obtain ⟨r, hr_mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos_good)
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hr_mem
    refine ⟨r, hr_mem.1, fun x hx => ?_⟩
    cases hpx : P x r
    · rfl
    · exact absurd hpx (hr_mem.2 x hx)

private def amFoldStep (V : Word → Word) (cr kr cw kw : Nat) (u _kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let adv0 := fstWord (sndWord (fstWord u))
  let rLenW := List.replicate (cr * (x.length + 1) ^ kr) true
  let mLenW := List.replicate (cw * (x.length + 1) ^ kw) true
  let cnt := fstWord st
  let remR := fstWord (sndWord st)
  let remW := sndWord (sndWord st)
  let rk := takeUnary rLenW remR
  let remR' := dropUnary rLenW remR
  let slot := fstWord remW
  let remW' := sndWord remW
  let bk := fstWord slot
  let wk := sndWord slot
  let hit := decide (bk = [true] ∧ unaryLe (List.replicate wk.length true) mLenW = true ∧
    V (pairWord (pairWord x adv0) (pairWord rk wk)) = [true])
  pairWord (if hit then true :: cnt else cnt) (pairWord remR' remW')

private theorem bt_ite_and3_decide {α : Type} (P : Prop) (q : Bool) (R : Prop)
    [Decidable P] [Decidable R] (a b : α) :
    (if (decide P && (q && decide R)) = true then a else b) =
      if decide (P ∧ q = true ∧ R) = true then a else b := by
  by_cases hp : P <;> cases q <;> by_cases hr : R <;> simp [hp, hr]

private theorem core_amFoldStep (V : Word → Word) (hV : BMPolyTimeFn V) (cr kr cw kw : Nat) :
    CorePolyTimeFn fun p => amFoldStep V cr kr cw kw (fstWord p) (fstWord (sndWord p))
      (sndWord (sndWord p)) := by
  have hx : CorePolyTimeFn fun p => fstWord (fstWord (fstWord p)) :=
    core_fst_of (core_fst_of core_fst)
  have hadv0 : CorePolyTimeFn fun p => fstWord (sndWord (fstWord (fstWord p))) :=
    core_fst_of (core_snd_of (core_fst_of core_fst))
  have hrLenW := core_polyUnary cr kr hx
  have hmLenW := core_polyUnary cw kw hx
  have hst : CorePolyTimeFn fun p => sndWord (sndWord p) := core_snd_of core_snd
  have hcnt := core_fst_of hst
  have hremR := core_fst_of (core_snd_of hst)
  have hremW := core_snd_of (core_snd_of hst)
  have hrk := core_takeUnary hrLenW hremR
  have hremR' := core_dropUnary hrLenW hremR
  have hslot := core_fst_of hremW
  have hremW' := core_snd_of hremW
  have hbk := core_fst_of hslot
  have hwk := core_snd_of hslot
  have hVcore : CorePolyTimeFn V := (corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV
  have hVout := core_comp hVcore (core_pair (core_pair hx hadv0) (core_pair hrk hwk))
  have h1 := core_eqBit hbk (core_const [true])
  have h2 := core_unaryLe (core_unaryId hwk) hmLenW
  have h3 := core_eqBit hVout (core_const [true])
  have hhit := core_andBit h1 (core_andBit h2 h3)
  have hcnt' := core_iteBool hhit (core_consBit_of hcnt true) hcnt
  refine (core_pair hcnt' (core_pair hremR' hremW')).of_eq fun p => ?_
  dsimp only [amFoldStep]
  congr 1
  exact bt_ite_and3_decide _ _ _ _ _

private def amPackSlots : List (Bool × Word) → Word
  | [] => []
  | (b, w) :: rest => pairWord (pairWord [b] w) (amPackSlots rest)

private theorem amPackSlots_length_le (slots : List (Bool × Word)) (m : Nat)
    (hw : ∀ s ∈ slots, s.2.length ≤ m) :
    (amPackSlots slots).length ≤ slots.length * (4 * m + 9) := by
  induction slots with
  | nil => simp [amPackSlots]
  | cons s ss ih =>
      rcases s with ⟨b, w⟩
      have hwm : w.length ≤ m := hw (b, w) List.mem_cons_self
      have ih' := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
      have hlen_b : ([b] : Word).length = 1 := rfl
      simp only [amPackSlots, pairWord_length, hlen_b, List.length_cons, Nat.succ_mul] at ih' ⊢
      omega

private theorem amFoldStep_length_inv (V : Word → Word) (cr kr cw kw : Nat) :
    ∀ (u : Word) (_k : Nat) (st : Word),
      (isPairWord st = true ∧ isPairWord (sndWord st) = true ∧
        (fstWord st).length ≤ _k ∧ (fstWord (sndWord st)).length ≤ u.length ∧
        (sndWord (sndWord st)).length ≤ u.length) →
      (isPairWord (amFoldStep V cr kr cw kw u (List.replicate _k true) st) = true ∧
        isPairWord (sndWord (amFoldStep V cr kr cw kw u (List.replicate _k true) st)) = true ∧
        (fstWord (amFoldStep V cr kr cw kw u (List.replicate _k true) st)).length ≤ _k + 1 ∧
        (fstWord (sndWord (amFoldStep V cr kr cw kw u (List.replicate _k true) st))).length ≤
          u.length ∧
        (sndWord (sndWord (amFoldStep V cr kr cw kw u (List.replicate _k true) st))).length ≤
          u.length) := by
  intro u k st ⟨_, _, hcnt, hR, hW⟩
  dsimp only [amFoldStep]
  refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _, ?_, ?_, ?_⟩
  · rw [fstWord_pairWord]
    split_ifs <;> try simp only [List.length_cons]
    · omega
    · omega
  · rw [sndWord_pairWord, fstWord_pairWord, dropUnary_eq, List.length_drop]
    omega
  · rw [sndWord_pairWord, sndWord_pairWord]
    exact (sndWord_length_le _).trans hW

private theorem foldl_range_amFoldStep (V : Word → Word) (cr kr cw kw : Nat) (u : Word) :
    ∀ (t : Nat) (init : Word),
      (List.range t).foldl
        (fun st k => amFoldStep V cr kr cw kw u (List.replicate k true) st) init =
        (fun st => amFoldStep V cr kr cw kw u [] st)^[t] init := by
  intro t init
  induction t with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      rfl

/-- Block counts of `P` and `!P` sum to the number of blocks `t`. -/
theorem blockCount_add_neg (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockCount P m t w + blockCount (fun u => !(P u)) m t w = t := by
  intro t
  induction t with
  | zero => intro w; simp [blockCount]
  | succ t ih =>
      intro w
      cases hp : P (w.take m) <;>
        simp only [blockCount, hp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · have ih' := ih (w.drop m); omega
      · have ih' := ih (w.drop m); omega

section ClassicalAM
open Classical

private theorem amFold_upper (V : Word → Word) (cr kr cw kw : Nat)
    (x adv0 rStar : Word) (n rLen m : Nat)
    (hx : x.length = n) (hrLen : rLen = cr * (n + 1) ^ kr) (hm : m = cw * (n + 1) ^ kw) :
    ∀ (t : Nat) (cnt remR remW wFull : Word),
      let u := pairWord (pairWord x (pairWord adv0 rStar)) wFull
      let st0 := pairWord cnt (pairWord remR remW)
      let step := fun st => amFoldStep V cr kr cw kw u [] st
      (fstWord (step^[t] st0)).length ≤ cnt.length +
        blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
          V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen t remR := by
  intro t
  induction t with
  | zero => intro cnt remR remW wFull; simp [blockCount, fstWord_pairWord]
  | succ t ih =>
      intro cnt remR remW wFull
      dsimp only
      rw [Function.iterate_succ_apply]
      let u := pairWord (pairWord x (pairWord adv0 rStar)) wFull
      let st0 := pairWord cnt (pairWord remR remW)
      let rk := remR.take rLen
      let wk := sndWord (fstWord remW)
      let hit := decide (fstWord (fstWord remW) = [true] ∧
        unaryLe (List.replicate wk.length true) (List.replicate m true) = true ∧
        V (pairWord (pairWord x adv0) (pairWord rk wk)) = [true])
      let cnt1 := if hit then true :: cnt else cnt
      let st1 := pairWord cnt1 (pairWord (remR.drop rLen) (sndWord remW))
      have hst1 : amFoldStep V cr kr cw kw u [] st0 = st1 := by
        simp only [amFoldStep, u, st0, st1, cnt1, hit, wk, rk, fstWord_pairWord,
          sndWord_pairWord, hx, ← hrLen, ← hm, takeUnary_eq, dropUnary_eq, List.length_replicate]
      rw [hst1]
      have ih' := ih cnt1 (remR.drop rLen) (sndWord remW) wFull
      dsimp only [st1] at ih'
      have hstep_bd : cnt1.length ≤ cnt.length +
          if decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true]) then 1 else 0 := by
        cases hhit : hit
        · dsimp only [cnt1]; rw [hhit]; simp
        · have hhit' := hhit
          simp only [hit, decide_eq_true_eq, unaryLe_eq, List.length_replicate] at hhit'
          have hex : ∃ w : Word, w.length ≤ m ∧
              V (pairWord (pairWord x adv0) (pairWord rk w)) = [true] :=
            ⟨wk, hhit'.2.1, hhit'.2.2⟩
          dsimp only [cnt1]; rw [hhit]
          simp only [↓reduceIte, List.length_cons, hex, decide_true]
          omega
      have hfin : blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
          V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen (t + 1) remR =
          (if decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true]) then 1 else 0) +
          blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen t (remR.drop rLen) := rfl
      rw [hfin]
      exact Nat.le_trans ih' (by omega)

private noncomputable def amWitnessSlots (V : Word → Word) (x adv0 : Word) (m rLen : Nat) :
    Nat → Word → List (Bool × Word)
  | 0, _ => []
  | t + 1, remR =>
      let rk := remR.take rLen
      let slot : Bool × Word :=
        if h : ∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true] then
          (true, Classical.choose h)
        else (false, [])
      slot :: amWitnessSlots V x adv0 m rLen t (remR.drop rLen)

private theorem amWitnessSlots_length (V : Word → Word) (x adv0 : Word) (m rLen : Nat) :
    ∀ (t : Nat) (remR : Word), (amWitnessSlots V x adv0 m rLen t remR).length = t := by
  intro t
  induction t with
  | zero => intro remR; simp [amWitnessSlots]
  | succ t ih => intro remR; simp [amWitnessSlots, ih]

private theorem amWitnessSlots_bound (V : Word → Word) (x adv0 : Word) (m rLen : Nat) :
    ∀ (t : Nat) (remR : Word) (s : Bool × Word),
      s ∈ amWitnessSlots V x adv0 m rLen t remR → s.2.length ≤ m := by
  intro t
  induction t with
  | zero => intro remR s hs; simp [amWitnessSlots] at hs
  | succ t ih =>
      intro remR s hs
      simp only [amWitnessSlots, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · split_ifs with hex
        · exact (Classical.choose_spec hex).1
        · simp
      · exact ih (remR.drop rLen) s hs'

private theorem amFold_witness_lower (V : Word → Word) (cr kr cw kw : Nat)
    (x adv0 rStar : Word) (n rLen m : Nat)
    (hx : x.length = n) (hrLen : rLen = cr * (n + 1) ^ kr) (hm : m = cw * (n + 1) ^ kw) :
    ∀ (t : Nat) (cnt remR wFull : Word),
      wFull = amPackSlots (amWitnessSlots V x adv0 m rLen t remR) →
      let u := pairWord (pairWord x (pairWord adv0 rStar)) wFull
      let st0 := pairWord cnt (pairWord remR wFull)
      let step := fun st => amFoldStep V cr kr cw kw u [] st
      (fstWord (step^[t] st0)).length = cnt.length +
        blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
          V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen t remR := by
  intro t
  induction t with
  | zero => intro cnt remR wFull _; simp [blockCount, fstWord_pairWord]
  | succ t ih =>
      intro cnt remR wFull hwFull
      dsimp only
      rw [Function.iterate_succ_apply]
      let u := pairWord (pairWord x (pairWord adv0 rStar)) wFull
      let st0 := pairWord cnt (pairWord remR wFull)
      let rk := remR.take rLen
      let restSlots := amWitnessSlots V x adv0 m rLen t (remR.drop rLen)
      let restW := amPackSlots restSlots
      by_cases hex : ∃ w : Word, w.length ≤ m ∧
          V (pairWord (pairWord x adv0) (pairWord rk w)) = [true]
      · let w0 := Classical.choose hex
        have hw0 := Classical.choose_spec hex
        have hw_eq : wFull = pairWord (pairWord [true] w0) restW := by
          rw [hwFull]; simp [amWitnessSlots, hex, amPackSlots, restW, restSlots, w0, rk]
        have hhit : (fstWord (fstWord wFull) = [true] ∧
            unaryLe (List.replicate (sndWord (fstWord wFull)).length true)
              (List.replicate m true) = true ∧
            V (pairWord (pairWord x adv0) (pairWord rk (sndWord (fstWord wFull)))) = [true]) := by
          rw [hw_eq, fstWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          refine ⟨rfl, ?_, hw0.2⟩
          rw [unaryLe_eq, List.length_replicate, List.length_replicate, decide_eq_true_eq]
          exact hw0.1
        have hstep_eq : amFoldStep V cr kr cw kw u [] st0 =
            pairWord (true :: cnt) (pairWord (remR.drop rLen) restW) := by
          simp only [amFoldStep, u, st0, fstWord_pairWord, sndWord_pairWord, hx, ← hrLen,
            ← hm, takeUnary_eq, dropUnary_eq, List.length_replicate]
          rw [show decide _ = true from decide_eq_true hhit]
          simp only [↓reduceIte, hw_eq, sndWord_pairWord]
        rw [hstep_eq]
        have ih' := ih (true :: cnt) (remR.drop rLen) restW rfl
        have hstep_cast :
            (fun st => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord adv0 rStar)) wFull) [] st) =
            (fun st => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord adv0 rStar)) restW) [] st) := by
          funext st; simp only [amFoldStep, fstWord_pairWord, sndWord_pairWord]
        rw [hstep_cast, ih']
        have hbc : blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen (t + 1) remR =
            1 + blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen t (remR.drop rLen) := by
          simp only [blockCount, rk, decide_eq_true hex, ↓reduceIte]
        rw [hbc, List.length_cons]; omega
      · have hw_eq : wFull = pairWord (pairWord [false] []) restW := by
          rw [hwFull]; simp [amWitnessSlots, hex, amPackSlots, restW, restSlots, rk]
        have hstep_eq : amFoldStep V cr kr cw kw u [] st0 =
            pairWord cnt (pairWord (remR.drop rLen) restW) := by
          simp only [amFoldStep, u, st0, fstWord_pairWord, sndWord_pairWord, hx, ← hrLen,
            ← hm, takeUnary_eq, dropUnary_eq, List.length_replicate]
          rw [hw_eq, fstWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          simp only [decide_eq_true_eq, List.cons.injEq, reduceCtorEq, false_and, ↓reduceIte,
            sndWord_pairWord]
        rw [hstep_eq]
        have ih' := ih cnt (remR.drop rLen) restW rfl
        have hstep_cast :
            (fun st => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord adv0 rStar)) wFull) [] st) =
            (fun st => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord adv0 rStar)) restW) [] st) := by
          funext st; simp only [amFoldStep, fstWord_pairWord, sndWord_pairWord]
        rw [hstep_cast, ih']
        have hbc : blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen (t + 1) remR =
            blockCount (fun rk => decide (∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x adv0) (pairWord rk w)) = [true])) rLen t (remR.drop rLen) := by
          simp only [blockCount, rk, decide_eq_false hex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hbc]

/-- **Adleman's Derandomization (`AM/poly ⊆ NP/poly`):**
every non-uniform Arthur–Merlin language belongs to `InNPPoly`. -/
theorem inCoreAMPoly_implies_inNPPoly {L : Word → Bool} (hAM : InCoreAMPoly L) :
    InNPPoly L := by
  rcases hAM with ⟨V, ca, ka, cr, kr, cw, kw, adv, hV, hadv, hspec⟩
  have hEx : ∀ n : Nat, ∃ rStar : Word, rStar.length = 16 * (n + 3) * (cr * (n + 1) ^ kr) ∧
      ∀ x ∈ wordsOfLen n,
        let rLen := cr * (n + 1) ^ kr
        let m := cw * (n + 1) ^ kw
        let bad : Word → Bool := fun r =>
          decide (if L x = true then
            ¬ ∃ w : Word, w.length ≤ m ∧
              V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true]
          else
            ∃ w : Word, w.length ≤ m ∧
              V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true])
        blockCount bad rLen (2 * (8 * (n + 3))) rStar < 8 * (n + 3) := by
    intro n
    let s := 8 * (n + 3)
    let rLen := cr * (n + 1) ^ kr
    let m := cw * (n + 1) ^ kw
    let P : Word → Word → Bool := fun x rTuple =>
      let bad : Word → Bool := fun r =>
        decide (if L x = true then
          ¬ ∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true]
        else
          ∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])
      decide (s ≤ blockCount bad rLen (2 * s) rTuple)
    have hbad : ∀ x ∈ wordsOfLen n,
        2 ^ (n + 2) * ((wordsOfLen (2 * s * rLen)).filter fun rTuple => P x rTuple).length <
          2 ^ (2 * s * rLen) := by
      intro x hx
      have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      let bad : Word → Bool := fun r =>
        decide (if L x = true then
          ¬ ∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true]
        else
          ∃ w : Word, w.length ≤ m ∧
            V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])
      have hfrac : 3 * ((wordsOfLen rLen).filter bad).length ≤ 2 ^ rLen := by
        obtain ⟨hc, hs⟩ := hspec x
        rw [hxlen] at hc hs
        cases hLx : L x with
        | true =>
            have hgood : 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
                decide (∃ w : Word, w.length ≤ m ∧
                  V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])).length := by
              simpa only [rLen, m, hxlen] using hc hLx
            have hcomp : ((wordsOfLen rLen).filter bad).length +
                ((wordsOfLen rLen).filter fun r => decide (∃ w : Word, w.length ≤ m ∧
                  V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])).length =
                2 ^ rLen := by
              rw [← wordsOfLen_length rLen]
              clear * - hLx hxlen
              induction wordsOfLen rLen with
              | nil => simp
              | cons r rs ih =>
                  have hbad_eq : bad r = !decide (∃ w : Word, w.length ≤ m ∧
                      V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true]) := by
                    apply Bool.eq_iff_iff.mpr; simp [bad, hLx]
                  cases hd : decide (∃ w : Word, w.length ≤ m ∧
                      V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true]) <;>
                    simp [hbad_eq, hd] <;> omega
            omega
        | false =>
            have hbad_f : 3 * ((wordsOfLen rLen).filter fun r =>
                decide (∃ w : Word, w.length ≤ m ∧
                  V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])).length ≤
                2 ^ rLen := by
              simpa only [rLen, m, hxlen] using hs hLx
            have heq : ((wordsOfLen rLen).filter bad) =
                ((wordsOfLen rLen).filter fun r => decide (∃ w : Word, w.length ≤ m ∧
                  V (pairWord (pairWord x (adv x.length)) (pairWord r w)) = [true])) := by
              refine List.filter_congr fun r _ => ?_
              apply Bool.eq_iff_iff.mpr; simp [bad, hLx]
            rw [heq]
            exact hbad_f
      have hexp := blockCount_expMoment_ub bad rLen s hfrac
      have hbase := am_exp_base_ineq n
      have hmul1 := Nat.mul_le_mul_left (2 ^ (n + 2)) hexp
      have hmul2 : 18 ^ s * (2 ^ (n + 2) *
          ((wordsOfLen (2 * s * rLen)).filter fun rTuple => P x rTuple).length) <
          18 ^ s * 2 ^ (2 * s * rLen) := by
        calc 18 ^ s * (2 ^ (n + 2) *
              ((wordsOfLen (2 * s * rLen)).filter fun rTuple => P x rTuple).length)
            = 2 ^ (n + 2) * (18 ^ s *
                ((wordsOfLen (2 * s * rLen)).filter fun rTuple => P x rTuple).length) := by ring
          _ ≤ 2 ^ (n + 2) * (16 ^ s * 2 ^ (2 * s * rLen)) := hmul1
          _ = (2 ^ (n + 2) * 16 ^ s) * 2 ^ (2 * s * rLen) := by ring
          _ < 18 ^ s * 2 ^ (2 * s * rLen) :=
              Nat.mul_lt_mul_of_pos_right hbase (Nat.two_pow_pos _)
      exact Nat.lt_of_mul_lt_mul_left hmul2
    obtain ⟨rStar, hrMem, hrGood⟩ := am_adleman_pigeonhole (wordsOfLen n) P
      (by rw [wordsOfLen_length]) hbad
    refine ⟨rStar, ?_, fun x hx => ?_⟩
    · rw [show 16 * (n + 3) * (cr * (n + 1) ^ kr) = 2 * s * rLen by dsimp only [s, rLen]; ring]
      exact (mem_wordsOfLen_iff _ _).mp hrMem
    · have hg := hrGood x hx
      have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      simp only [P, decide_eq_false_iff_not, not_le, hxlen] at hg
      exact hg
  choose rStar hrStar_len hrStar_good using hEx
  let advFull : Nat → Word := fun n => pairWord (adv n) (rStar n)
  let V_np : Word → Word := fun u =>
    let x := fstWord (fstWord u)
    let bud := List.replicate (16 * (x.length + 3)) true
    let init := pairWord [] (pairWord (sndWord (sndWord (fstWord u))) (sndWord u))
    let fin := (List.range bud.length).foldl
      (fun st k => amFoldStep V cr kr cw kw u (List.replicate k true) st) init
    [unaryLe (List.replicate (8 * (x.length + 3) + 1) true) (fstWord fin)]
  have hVnp : BMPolyTimeFn V_np := by
    refine (corePolyTimeFn_iff_bmPolyTimeFn V_np).mp ?_
    have hx : CorePolyTimeFn fun u => fstWord (fstWord u) := core_fst_of core_fst
    have hbud : CorePolyTimeFn fun u => List.replicate (16 * ((fstWord (fstWord u)).length + 3)) true := by
      have h16 := core_polyUnary 16 1 (core_consBit_of (core_consBit_of hx true) true)
      exact h16.of_eq fun u => by simp [List.length_cons]
    have hinit : CorePolyTimeFn fun u =>
        pairWord [] (pairWord (sndWord (sndWord (fstWord u))) (sndWord u)) :=
      core_pair (core_const []) (core_pair (core_snd_of (core_snd_of core_fst)) core_snd)
    let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
      k ≤ 16 * ((fstWord (fstWord u)).length + 3) ∧
      isPairWord st = true ∧ isPairWord (sndWord st) = true ∧
      (fstWord st).length ≤ k ∧ (fstWord (sndWord st)).length ≤ u.length ∧
      (sndWord (sndWord st)).length ≤ u.length
    have hfold := core_boundedIndexFold (budgetFn := fun u =>
        List.replicate (16 * ((fstWord (fstWord u)).length + 3)) true)
      (initFn := fun u => pairWord [] (pairWord (sndWord (sndWord (fstWord u))) (sndWord u)))
      (stepFn := amFoldStep V cr kr cw kw) hbud hinit (core_amFoldStep V hV cr kr cw kw)
      Inv 98 1
      (fun u => ⟨Nat.zero_le _, isPairWord_pairWord _ _,
        by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp, by rw [sndWord_pairWord, fstWord_pairWord]
                    exact (sndWord_length_le _).trans ((sndWord_length_le _).trans (fstWord_length_le u)),
        by rw [sndWord_pairWord, sndWord_pairWord]; exact sndWord_length_le u⟩)
      (fun u k st hk ⟨_, h1, h2, h3, h4, h5⟩ => by
        rw [List.length_replicate] at hk
        refine ⟨hk, amFoldStep_length_inv V cr kr cw kw u k st ⟨h1, h2, h3, h4, h5⟩⟩)
      (fun u k st ⟨hk, h1, h2, h3, h4, h5⟩ => by
        have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
          simpa only [isPairWord, beq_iff_eq] using h1
        have hp_snd : pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) = sndWord st := by
          simpa only [isPairWord, beq_iff_eq] using h2
        have hlen1 : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
          conv_lhs => rw [← hp_eq]
          exact pairWord_length _ _
        have hlen2 : (sndWord st).length =
            2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1 := by
          conv_lhs => rw [← hp_snd]
          exact pairWord_length _ _
        have hx_le : (fstWord (fstWord u)).length ≤ u.length :=
          (fstWord_length_le _).trans (fstWord_length_le u)
        rw [Nat.pow_one]
        omega)
    have hthr : CorePolyTimeFn fun u => List.replicate (8 * ((fstWord (fstWord u)).length + 3) + 1) true := by
      have h8 := core_polyUnary 8 1 (core_consBit_of (core_consBit_of hx true) true)
      exact (core_consBit_of h8 true).of_eq fun u => by simp [List.length_cons, List.replicate_succ]
    exact (core_comp (core_unaryLe hthr (core_fst_of hfold)) (core_id)).of_eq fun u => by rfl
  refine ⟨V_np, 2 * ca + 48 * cr + 1, max ka kr + 1, 48 * (4 * cw + 9), kw + 1, advFull, hVnp,
    fun n => ?_, fun x => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hka : (n + 1) ^ ka ≤ (n + 1) ^ (max ka kr + 1) :=
      Nat.pow_le_pow_right hn1 (Nat.le_trans (le_max_left ka kr) (Nat.le_succ _))
    have hkr : (n + 1) ^ kr ≤ (n + 1) ^ (max ka kr) :=
      Nat.pow_le_pow_right hn1 (le_max_right ka kr)
    have h1_le : 1 ≤ (n + 1) ^ (max ka kr + 1) := Nat.one_le_pow _ _ hn1
    have hadv_bd : (adv n).length ≤ ca * (n + 1) ^ (max ka kr + 1) :=
      (hadv n).trans (Nat.mul_le_mul_left ca hka)
    have hr_bd : (rStar n).length ≤ 48 * cr * (n + 1) ^ (max ka kr + 1) := by
      rw [hrStar_len]
      have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
      calc 16 * (n + 3) * (cr * (n + 1) ^ kr)
          ≤ 16 * (3 * (n + 1)) * (cr * (n + 1) ^ (max ka kr)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn3) (Nat.mul_le_mul_left cr hkr)
        _ = 48 * cr * ((n + 1) ^ (max ka kr) * (n + 1)) := by ring
        _ = 48 * cr * (n + 1) ^ (max ka kr + 1) := by rw [← pow_succ]
    calc (advFull n).length
        = 2 * (adv n).length + (rStar n).length + 1 := pairWord_length _ _
      _ ≤ 2 * (ca * (n + 1) ^ (max ka kr + 1)) + 48 * cr * (n + 1) ^ (max ka kr + 1) +
            (n + 1) ^ (max ka kr + 1) := by omega
      _ = (2 * ca + 48 * cr + 1) * (n + 1) ^ (max ka kr + 1) := by ring
  · let n := x.length
    let rLen := cr * (n + 1) ^ kr
    let m := cw * (n + 1) ^ kw
    let t := 16 * (n + 3)
    let canWin : Word → Bool := fun rk => decide (∃ w : Word, w.length ≤ m ∧
      V (pairWord (pairWord x (adv n)) (pairWord rk w)) = [true])
    have hxmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr rfl
    have hgood := hrStar_good n x hxmem
    dsimp only at hgood
    constructor
    · intro hLx
      let slots := amWitnessSlots V x (adv n) m rLen t (rStar n)
      let w := amPackSlots slots
      refine ⟨w, ?_, ?_⟩
      · have hlen_s : slots.length = t := amWitnessSlots_length V x (adv n) m rLen t (rStar n)
        have hbd_s : ∀ s ∈ slots, s.2.length ≤ m :=
          amWitnessSlots_bound V x (adv n) m rLen t (rStar n)
        have hw_le := (amPackSlots_length_le slots m hbd_s).trans_eq (by rw [hlen_s])
        have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
        have h1_kw : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow _ _ hn1
        have hm_bd : 4 * m + 9 ≤ (4 * cw + 9) * (n + 1) ^ kw := by
          dsimp only [m]
          rw [Nat.add_mul, Nat.mul_assoc]
          exact Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 9 h1_kw) _
        have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
        calc w.length
            ≤ 16 * (n + 3) * (4 * m + 9) := hw_le
          _ ≤ 16 * (3 * (n + 1)) * ((4 * cw + 9) * (n + 1) ^ kw) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn3) hm_bd
          _ = 48 * (4 * cw + 9) * ((n + 1) ^ kw * (n + 1)) := by ring
          _ = 48 * (4 * cw + 9) * (n + 1) ^ (kw + 1) := by rw [← pow_succ]
      · have hbad_eq : (fun r => decide (if L x = true then
            ¬ ∃ w : Word, w.length ≤ m ∧
              V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true]
            else ∃ w : Word, w.length ≤ m ∧
              V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true])) =
            fun r => !(canWin r) := by
          funext r; apply Bool.eq_iff_iff.mpr; simp [canWin, hLx]
        rw [hbad_eq] at hgood
        have hgood' : blockCount (fun u => !(canWin u)) rLen t (rStar n) < 8 * (n + 3) := by
          simpa only [show 2 * (8 * (n + 3)) = 16 * (n + 3) by ring] using hgood
        have hsum := blockCount_add_neg canWin rLen t (rStar n)
        have hwin_ge : 8 * (n + 3) + 1 ≤ blockCount canWin rLen t (rStar n) := by omega
        have hlow := amFold_witness_lower V cr kr cw kw x (adv n) (rStar n) n rLen m rfl rfl rfl
          t [] (rStar n) w rfl
        rw [List.length_nil, Nat.zero_add] at hlow
        have heq_fin : (List.range (16 * (x.length + 3))).foldl
            (fun st k => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) (List.replicate k true) st)
            (pairWord [] (pairWord (rStar n) w)) =
            (fun st => amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) [] st)^[t]
              (pairWord [] (pairWord (rStar n) w)) :=
          foldl_range_amFoldStep V cr kr cw kw
            (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) t _
        simp only [V_np, advFull, fstWord_pairWord, sndWord_pairWord, List.cons.injEq, and_true,
          unaryLe_eq, List.length_replicate, decide_eq_true_eq]
        rw [heq_fin]
        change 8 * (n + 3) + 1 ≤ (fstWord ((fun st => amFoldStep V cr kr cw kw
          (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) [] st)^[t]
          (pairWord [] (pairWord (rStar n) w)))).length
        rw [hlow]
        exact hwin_ge
    · rintro ⟨w, _, htrue⟩
      cases hLx : L x with
      | true => rfl
      | false =>
          have hbad_eq : (fun r => decide (if L x = true then
              ¬ ∃ w : Word, w.length ≤ m ∧
                V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true]
              else ∃ w : Word, w.length ≤ m ∧
                V (pairWord (pairWord x (adv n)) (pairWord r w)) = [true])) = canWin := by
            funext r; apply Bool.eq_iff_iff.mpr; simp [canWin, hLx]
          rw [hbad_eq] at hgood
          have hup := amFold_upper V cr kr cw kw x (adv n) (rStar n) n rLen m rfl rfl rfl
            t [] (rStar n) w w
          rw [List.length_nil, Nat.zero_add] at hup
          have heq_fin : (List.range (16 * (x.length + 3))).foldl
              (fun st k => amFoldStep V cr kr cw kw
                (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) (List.replicate k true) st)
              (pairWord [] (pairWord (rStar n) w)) =
              (fun st => amFoldStep V cr kr cw kw
                (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) [] st)^[t]
                (pairWord [] (pairWord (rStar n) w)) :=
            foldl_range_amFoldStep V cr kr cw kw
              (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) t _
          simp only [V_np, advFull, fstWord_pairWord, sndWord_pairWord, List.cons.injEq, and_true,
            unaryLe_eq, List.length_replicate, decide_eq_true_eq] at htrue
          rw [heq_fin] at htrue
          have hle_bc : 8 * (n + 3) + 1 ≤ blockCount canWin rLen t (rStar n) := by
            have h1 : 8 * (n + 3) + 1 ≤ (fstWord ((fun st => amFoldStep V cr kr cw kw
                (pairWord (pairWord x (pairWord (adv n) (rStar n))) w) [] st)^[t]
                (pairWord [] (pairWord (rStar n) w)))).length := htrue
            exact h1.trans hup
          have hgood' : blockCount canWin rLen t (rStar n) < 8 * (n + 3) := by
            simpa only [show 2 * (8 * (n + 3)) = 16 * (n + 3) by ring] using hgood
          omega

end ClassicalAM



/-- Every `InCoNP` language belongs to `InCoNPPoly`. -/
theorem inCoNP_implies_inCoNPPoly {L : Word → Bool} (h : InCoNP L) : InCoNPPoly L :=
  inNP_implies_inNPPoly h

/-! ## Section 3: Goldwasser–Sipser (`IP[2]/poly ⊆ AM/poly`) and Bogdanov–Trevisan Barrier -/

section GoldwasserSipserAndBT

/-- Number of words in `S` hashing to the all-false vector under `gf2Hash`. -/
def gf2ZeroCount (d t : Nat) (S : List Word) (key : Word) : Nat :=
  (S.filter fun x => decide (gf2Hash d t key x = List.replicate t false)).length

/-- Linearity of `gf2ZeroCount` summed over GF(2) hash keys. -/
theorem gf2ZeroCount_sum (d t : Nat) (S : List Word) :
    ((wordsOfLen (t * (d + 1))).map (gf2ZeroCount d t S)).sum = S.length * 2 ^ (t * d) := by
  have hm : ((wordsOfLen (t * (d + 1))).map (gf2ZeroCount d t S)).sum =
      ((wordsOfLen (t * (d + 1))).map fun key =>
        (S.map fun x => if gf2Hash d t key x = List.replicate t false then 1 else 0).sum).sum :=
    congrArg List.sum (List.map_congr_left fun key _ => fw_filter_len_eq_sum S _)
  rw [hm, fw_sum_comm]
  have h1 : ∀ x ∈ S, ((wordsOfLen (t * (d + 1))).map fun key =>
      if gf2Hash d t key x = List.replicate t false then 1 else 0).sum = 2 ^ (t * d) := by
    intro x _
    rw [← fw_filter_len_eq_sum]
    exact gf2Hash_one_universal d t x (List.replicate t false) (List.length_replicate ..)
  rw [congrArg List.sum (List.map_congr_left h1), fw_sum_map_const]

private theorem bt_filter_len_sq {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    ((xs.filter fun x => decide (P x)).length) ^ 2 =
      (xs.map fun x => (xs.map fun x' => if P x ∧ P x' then 1 else 0).sum).sum := by
  rw [Nat.pow_two, fw_filter_len_eq_sum]
  set s := (xs.map fun x => if P x then 1 else 0).sum
  calc s * s = (xs.map fun x => s * (if P x then 1 else 0)).sum := by
        rw [Nat.mul_comm, fw_mul_sum]
    _ = (xs.map fun x => (xs.map fun x' => if P x ∧ P x' then 1 else 0).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
        by_cases hx : P x <;> simp [hx, s]

private theorem gf2ZeroCount_sq_sum (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) :
    ((wordsOfLen (t * (d + 1))).map fun key => (gf2ZeroCount d t S key) ^ 2).sum =
      S.length * 2 ^ (t * d) + S.length * (S.length - 1) * 2 ^ (t * (d - 1)) := by
  have hm : ((wordsOfLen (t * (d + 1))).map fun key => (gf2ZeroCount d t S key) ^ 2).sum =
      ((wordsOfLen (t * (d + 1))).map fun key =>
        (S.map fun x => (S.map fun x' =>
          if gf2Hash d t key x = List.replicate t false ∧
              gf2Hash d t key x' = List.replicate t false then 1 else 0).sum).sum).sum :=
    congrArg List.sum (List.map_congr_left fun key _ =>
      bt_filter_len_sq S (fun x => gf2Hash d t key x = List.replicate t false))
  rw [hm, fw_sum_comm]
  have hinner : (S.map fun x => ((wordsOfLen (t * (d + 1))).map fun key =>
      (S.map fun x' => if gf2Hash d t key x = List.replicate t false ∧
          gf2Hash d t key x' = List.replicate t false then 1 else 0).sum).sum).sum =
      (S.map fun x => (S.map fun x' =>
        if x = x' then 2 ^ (t * d) else 2 ^ (t * (d - 1))).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [fw_sum_comm]
    refine congrArg List.sum (List.map_congr_left fun x' hx' => ?_)
    rw [← fw_filter_len_eq_sum]
    by_cases heq : x = x'
    · subst heq
      have hcongr : (wordsOfLen (t * (d + 1))).filter (fun key =>
          decide (gf2Hash d t key x = List.replicate t false ∧
            gf2Hash d t key x = List.replicate t false)) =
          (wordsOfLen (t * (d + 1))).filter (fun key =>
            decide (gf2Hash d t key x = List.replicate t false)) :=
        List.filter_congr fun _ _ => by simp
      rw [hcongr, gf2Hash_one_universal d t x _ (List.length_replicate ..)]
      simp
    · simp only [heq, ↓reduceIte]
      exact gf2Hash_zero_pair_universal d t x x' (hLen x hx) (hLen x' hx') heq
  rw [hinner]
  have hdiag : ∀ x ∈ S, (S.map fun x' =>
      if x = x' then 2 ^ (t * d) else 2 ^ (t * (d - 1))).sum =
      2 ^ (t * d) + (S.length - 1) * 2 ^ (t * (d - 1)) := by
    intro x hx
    clear hm hinner hLen
    induction S with
    | nil => contradiction
    | cons y ys ih =>
        rw [List.nodup_cons] at hNodup
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        rcases List.mem_cons.mp hx with rfl | hm'
        · have hc : (ys.map fun z => if x = z then 2 ^ (t * d) else 2 ^ (t * (d - 1))) =
              ys.map fun _ => 2 ^ (t * (d - 1)) :=
            List.map_congr_left fun z hz => by simp [show x ≠ z from fun h => hNodup.1 (h ▸ hz)]
          rw [hc, fw_sum_map_const]
          simp
        · have hne : x ≠ y := fun h => hNodup.1 (h ▸ hm')
          have h1 : 1 ≤ ys.length := List.length_pos_iff_exists_mem.mpr ⟨x, hm'⟩
          simp only [hne, ↓reduceIte, ih hNodup.2 hm']
          have hsub : ys.length = (ys.length - 1) + 1 := by omega
          conv_rhs => rw [hsub, Nat.succ_mul]
          omega
  rw [congrArg List.sum (List.map_congr_left hdiag), fw_sum_map_const, Nat.mul_add, Nat.mul_assoc]

/-- Second-moment Chebyshev miss upper bound for pairwise-independent GF(2) hashing. -/
theorem gf2Hash_zero_miss_ub (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) (hne : 1 ≤ S.length) :
    ((wordsOfLen (t * (d + 1))).filter fun key =>
        decide (gf2ZeroCount d t S key = 0)).length * S.length ≤
      2 ^ t * 2 ^ (t * (d + 1)) := by
  let K := wordsOfLen (t * (d + 1))
  have hvar : (K.map fun key =>
      ((2 ^ t : Int) * (gf2ZeroCount d t S key : Int) - (S.length : Int)) ^ 2).sum =
      (2 ^ (2 * t) : Int) * (((K.map fun key => (gf2ZeroCount d t S key) ^ 2).sum : Nat) : Int) -
      2 * (2 ^ t : Int) * (S.length : Int) *
        (((K.map (gf2ZeroCount d t S)).sum : Nat) : Int) +
      ((K.length : Nat) : Int) * ((S.length : Int) ^ 2) := by
    clear hNodup hLen hne
    induction K with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          Nat.cast_pow, ih]
        have hp : (2 : Int) ^ (2 * t) = ((2 : Int) ^ t) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
        rw [hp]
        ring
  have hsum1 := gf2ZeroCount_sum d t S
  have hsum2 := gf2ZeroCount_sq_sum d t S hNodup hLen
  have hpow_bd : S.length * (S.length - 1) * 2 ^ (t * (d - 1)) * 2 ^ t ≤
      S.length * (S.length - 1) * 2 ^ (t * d) := by
    by_cases hd : d = 0
    · subst hd
      have hs1 : S.length ≤ 1 := by
        cases S with
        | nil => simp
        | cons a as =>
            cases as with
            | nil => simp
            | cons b _ =>
                have ha := hLen a (by simp)
                have hb := hLen b (by simp)
                have ha0 : a = [] := List.length_eq_zero_iff.mp ha
                have hb0 : b = [] := List.length_eq_zero_iff.mp hb
                rw [List.nodup_cons] at hNodup
                exact absurd (ha0 ▸ hb0 ▸ List.mem_cons_self) hNodup.1
      have h0 : S.length * (S.length - 1) = 0 := by cases hS : S.length <;> simp_all
      simp [h0]
    · have heq : 2 ^ (t * (d - 1)) * 2 ^ t = 2 ^ (t * d) := by
        rw [← Nat.pow_add, show t * (d - 1) + t = t * d by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]]
      rw [Nat.mul_assoc, heq]
  have hvar_bd : (K.map fun key =>
      ((2 ^ t : Int) * (gf2ZeroCount d t S key : Int) - (S.length : Int)) ^ 2).sum ≤
      ((2 ^ t * 2 ^ (t * (d + 1)) * S.length : Nat) : Int) := by
    rw [hvar, hsum1, hsum2, wordsOfLen_length]
    have hmul_eq : 2 ^ (t * d) * 2 ^ t = 2 ^ (t * (d + 1)) := by
      rw [← Nat.pow_add, show t * d + t = t * (d + 1) by ring]
    have h2t : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add, two_mul]
    have h1 : 2 ^ (2 * t) * (S.length * 2 ^ (t * d) + S.length * (S.length - 1) * 2 ^ (t * (d - 1))) ≤
        2 ^ t * (S.length * 2 ^ (t * (d + 1))) + (S.length ^ 2 - S.length) * 2 ^ (t * (d + 1)) := by
      rw [h2t, Nat.mul_add]
      have ha : 2 ^ t * 2 ^ t * (S.length * 2 ^ (t * d)) = 2 ^ t * (S.length * 2 ^ (t * (d + 1))) := by
        calc 2 ^ t * 2 ^ t * (S.length * 2 ^ (t * d))
            = 2 ^ t * (S.length * (2 ^ (t * d) * 2 ^ t)) := by ring
          _ = 2 ^ t * (S.length * 2 ^ (t * (d + 1))) := by rw [hmul_eq]
      have hb : 2 ^ t * 2 ^ t * (S.length * (S.length - 1) * 2 ^ (t * (d - 1))) ≤
          (S.length ^ 2 - S.length) * 2 ^ (t * (d + 1)) := by
        have hss : S.length * (S.length - 1) = S.length ^ 2 - S.length := by
          rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [show 2 ^ t * 2 ^ t * (S.length * (S.length - 1) * 2 ^ (t * (d - 1))) =
            (S.length * (S.length - 1) * 2 ^ (t * (d - 1)) * 2 ^ t) * 2 ^ t by ring]
        calc (S.length * (S.length - 1) * 2 ^ (t * (d - 1)) * 2 ^ t) * 2 ^ t
            ≤ (S.length * (S.length - 1) * 2 ^ (t * d)) * 2 ^ t := Nat.mul_le_mul_right _ hpow_bd
          _ = (S.length ^ 2 - S.length) * (2 ^ (t * d) * 2 ^ t) := by rw [hss]; ring
          _ = (S.length ^ 2 - S.length) * 2 ^ (t * (d + 1)) := by rw [hmul_eq]
      exact Nat.add_le_add (le_of_eq ha) hb
    have h2 : 2 * 2 ^ t * S.length * (S.length * 2 ^ (t * d)) =
        2 * (S.length ^ 2 * 2 ^ (t * (d + 1))) := by
      calc 2 * 2 ^ t * S.length * (S.length * 2 ^ (t * d))
          = 2 * (S.length * S.length * (2 ^ (t * d) * 2 ^ t)) := by ring
        _ = 2 * (S.length ^ 2 * 2 ^ (t * (d + 1))) := by rw [hmul_eq, Nat.pow_two]
    have hS2 : S.length ≤ S.length ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hne
    have hsub : (S.length ^ 2 - S.length) * 2 ^ (t * (d + 1)) +
        2 ^ (t * (d + 1)) * S.length ^ 2 ≤ 2 * (S.length ^ 2 * 2 ^ (t * (d + 1))) := by
      have hsl : (S.length ^ 2 - S.length) * 2 ^ (t * (d + 1)) ≤ S.length ^ 2 * 2 ^ (t * (d + 1)) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      linarith
    have hnat : 2 ^ (2 * t) * (S.length * 2 ^ (t * d) + S.length * (S.length - 1) * 2 ^ (t * (d - 1))) +
        2 ^ (t * (d + 1)) * S.length ^ 2 ≤
        2 * 2 ^ t * S.length * (S.length * 2 ^ (t * d)) +
        2 ^ t * 2 ^ (t * (d + 1)) * S.length := by
      rw [h2]; linarith [h1, hsub]
    have hz : ((2 ^ (2 * t) * (S.length * 2 ^ (t * d) + S.length * (S.length - 1) * 2 ^ (t * (d - 1))) +
        2 ^ (t * (d + 1)) * S.length ^ 2 : Nat) : Int) ≤
        ((2 * 2 ^ t * S.length * (S.length * 2 ^ (t * d)) +
        2 ^ t * 2 ^ (t * (d + 1)) * S.length : Nat) : Int) := Int.ofNat_le.mpr hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz ⊢
    linarith
  have hpt : ∀ key ∈ K, decide (gf2ZeroCount d t S key = 0) = true →
      ((S.length ^ 2 : Nat) : Int) ≤
        ((2 ^ t : Int) * (gf2ZeroCount d t S key : Int) - (S.length : Int)) ^ 2 := by
    intro key _ hk
    rw [decide_eq_true_eq.mp hk]
    simp only [Nat.cast_zero, mul_zero, zero_sub, even_two, Even.neg_pow, Nat.cast_pow, le_refl]
  have hfilt := bt_filter_le_sum_int K (fun key => decide (gf2ZeroCount d t S key = 0))
    (fun key => ((2 ^ t : Int) * (gf2ZeroCount d t S key : Int) - (S.length : Int)) ^ 2)
    ((S.length ^ 2 : Nat) : Int) (fun _ _ => sq_nonneg _) hpt
  have hfin : (K.filter fun key => decide (gf2ZeroCount d t S key = 0)).length * S.length ^ 2 ≤
      2 ^ t * 2 ^ (t * (d + 1)) * S.length := by
    have hi := hfilt.trans hvar_bd
    have hi_nat : S.length ^ 2 * (K.filter fun key => decide (gf2ZeroCount d t S key = 0)).length ≤
        2 ^ t * 2 ^ (t * (d + 1)) * S.length := by exact_mod_cast hi
    rw [Nat.mul_comm] at hi_nat
    exact hi_nat
  rw [Nat.pow_two, ← Nat.mul_assoc] at hfin
  exact Nat.le_of_mul_le_mul_right hfin hne

/-- Union-bound collision upper bound for GF(2) zero-hashing. -/
theorem gf2Hash_zero_any_ub (d t : Nat) (S : List Word) :
    ((wordsOfLen (t * (d + 1))).filter fun key =>
        decide (1 ≤ gf2ZeroCount d t S key)).length ≤
      S.length * 2 ^ (t * d) := by
  have h1 : ∀ key ∈ wordsOfLen (t * (d + 1)),
      decide (1 ≤ gf2ZeroCount d t S key) = true → 1 ≤ gf2ZeroCount d t S key :=
    fun _ _ h => decide_eq_true_eq.mp h
  have hle := bt_filter_le_sum_nat (wordsOfLen (t * (d + 1)))
    (fun key => decide (1 ≤ gf2ZeroCount d t S key)) (gf2ZeroCount d t S) 1 h1
  rw [Nat.one_mul, gf2ZeroCount_sum] at hle
  exact hle

/-- Two-message private-coin interactive proof with polynomial advice and arbitrary rational
completeness/soundness thresholds `(cNum / den, sNum / den)`. -/
def PrivateIP2Gap (L : Word → Bool) (cNum sNum den : Nat) : Prop :=
  ∃ (msgFn V : Word → Word) (ca ka cRho kRho cw kw : Nat) (adv : Nat → Word),
    BMPolyTimeFn msgFn ∧ BMPolyTimeFn V ∧
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) ∧
    ∀ x : Word,
      let rLen := cRho * (x.length + 1) ^ kRho
      let mw := cw * (x.length + 1) ^ kw
      (L x = true → ∃ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) ∧
        cNum * 2 ^ rLen ≤ den * ((wordsOfLen rLen).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length)) (pairWord ρ
            (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length) ∧
      (L x = false → ∀ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) →
        den * ((wordsOfLen rLen).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length)) (pairWord ρ
            (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          sNum * 2 ^ rLen)

/-- Standard non-uniform two-message private-coin interactive proof `IP[2]/poly` (`2/3` vs `1/3`). -/
def PrivateIP2 (L : Word → Bool) : Prop :=
  PrivateIP2Gap L 2 1 3

private def argmaxBy (score : Word → Nat) : Word → List Word → Word
  | best, [] => best
  | best, y :: ys => argmaxBy score (if score best < score y then y else best) ys

private theorem argmaxBy_mem (score : Word → Nat) (best : Word) (xs : List Word) :
    argmaxBy score best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => simp [argmaxBy]
  | cons y ys ih =>
      dsimp only [argmaxBy]
      by_cases hc : score best < score y
      · simp only [hc, ↓reduceIte]
        rcases List.mem_cons.mp (ih y) with h1 | hy
        · rw [h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
      · simp only [hc, ↓reduceIte]
        rcases List.mem_cons.mp (ih best) with h1 | hy
        · rw [h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)

private theorem argmaxBy_le (score : Word → Nat) (best : Word) (xs : List Word) :
    ∀ y ∈ best :: xs, score y ≤ score (argmaxBy score best xs) := by
  induction xs generalizing best with
  | nil =>
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy; simp [argmaxBy]
  | cons x xs ih =>
      intro y hy
      dsimp only [argmaxBy]
      let best' := if score best < score x then x else best
      have hbest : score best ≤ score best' ∧ score x ≤ score best' := by
        dsimp only [best']; split_ifs <;> omega
      have ih' := ih best'
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy'
      · exact hbest.1.trans (ih' best' List.mem_cons_self)
      · exact hbest.2.trans (ih' best' List.mem_cons_self)
      · exact ih' y (List.mem_cons_of_mem _ hy')

/-- Number of verifier coins accepted on a fixed prover message and answer. -/
def ip2MsgHitCount (msgFn V : Word → Word) (x adv0 : Word) (rhoLen : Nat)
    (m w : Word) : Nat :=
  ((wordsOfLen rhoLen).filter fun r =>
    decide (msgFn (pairWord (pairWord x adv0) r) = m ∧
      V (pairWord (pairWord x adv0) (pairWord r w)) = [true])).length

/-- Optimal bounded-length prover answer maximizing acceptance over verifier coins. -/
noncomputable def ip2BestW (msgFn V : Word → Word) (x adv0 : Word)
    (rhoLen mW : Nat) (m : Word) : Word :=
  argmaxBy (ip2MsgHitCount msgFn V x adv0 rhoLen m) []
    (PNP.UniversalMachineNKt.allWordsUpTo mW)

/-- Length bound for the optimal prover response `ip2BestW`. -/
theorem ip2BestW_len (msgFn V : Word → Word) (x adv0 : Word)
    (rhoLen mW : Nat) (m : Word) :
    (ip2BestW msgFn V x adv0 rhoLen mW m).length ≤ mW := by
  have hm := argmaxBy_mem (ip2MsgHitCount msgFn V x adv0 rhoLen m) []
    (PNP.UniversalMachineNKt.allWordsUpTo mW)
  simp only [List.mem_cons, PNP.UniversalMachineNKt.mem_allWordsUpTo_iff] at hm
  rcases hm with h0 | h1
  · dsimp only [ip2BestW]; rw [h0]; simp
  · exact h1

/-- Optimality of `ip2BestW` among all bounded-length prover answers. -/
theorem ip2BestW_spec (msgFn V : Word → Word) (x adv0 : Word)
    (rhoLen mW : Nat) (m w : Word) (hw : w.length ≤ mW) :
    ip2MsgHitCount msgFn V x adv0 rhoLen m w ≤
      ip2MsgHitCount msgFn V x adv0 rhoLen m (ip2BestW msgFn V x adv0 rhoLen mW m) := by
  exact argmaxBy_le _ _ _ w (List.mem_cons_of_mem _
    ((PNP.UniversalMachineNKt.mem_allWordsUpTo_iff mW w).mpr hw))

private def ip2MsgList (msgFn : Word → Word) (x adv0 : Word) (rhoLen : Nat) :
    Nat → Word → List Word
  | 0, _ => []
  | t + 1, rs => msgFn (pairWord (pairWord x adv0) (rs.take rhoLen)) ::
      ip2MsgList msgFn x adv0 rhoLen t (rs.drop rhoLen)

private def ip2Hits (V : Word → Word) (x adv0 : Word) (rhoLen : Nat) :
    Nat → Word → List Word → Nat
  | 0, _, _ => 0
  | t + 1, rs, ws =>
      (if V (pairWord (pairWord x adv0) (pairWord (rs.take rhoLen) (ws.headD []))) = [true] then 1 else 0) +
      ip2Hits V x adv0 rhoLen t (rs.drop rhoLen) ws.tail

private theorem ip2Hits_opt_eq_blockCount (msgFn V : Word → Word) (x adv0 : Word)
    (rhoLen mW : Nat) :
    ∀ (t : Nat) (rs : Word),
      ip2Hits V x adv0 rhoLen t rs
        ((ip2MsgList msgFn x adv0 rhoLen t rs).map (ip2BestW msgFn V x adv0 rhoLen mW)) =
      blockCount (fun r => decide (V (pairWord (pairWord x adv0) (pairWord r
        (ip2BestW msgFn V x adv0 rhoLen mW (msgFn (pairWord (pairWord x adv0) r))))) = [true]))
        rhoLen t rs := by
  intro t
  induction t with
  | zero => intro rs; simp [ip2Hits, blockCount]
  | succ t ih =>
      intro rs
      simp only [ip2MsgList, List.map_cons, ip2Hits, List.headD_cons, List.tail_cons, blockCount, ih]
      congr 1
      by_cases h : V (pairWord (pairWord x adv0) (pairWord (rs.take rhoLen)
          (ip2BestW msgFn V x adv0 rhoLen mW
            (msgFn (pairWord (pairWord x adv0) (rs.take rhoLen)))))) = [true]
      · simp [h]
      · simp [h]

/-- Partitioning a list sum by image fibers of `f : α → Word`. -/
theorem ip2_list_sum_partition {α : Type} (xs : List α) (f : α → Word) (g : α → Nat) :
    ∀ (ms : List Word), ms.Nodup → (∀ r ∈ xs, f r ∈ ms) →
      (xs.map g).sum = (ms.map fun m => ((xs.filter fun r => decide (f r = m)).map g).sum).sum := by
  intro ms
  induction ms generalizing xs with
  | nil =>
      intro _ hmem
      cases xs with
      | nil => simp
      | cons a _ => exact absurd (hmem a List.mem_cons_self) (by simp)
  | cons m ms ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      let xs2 := xs.filter fun r => decide (f r ≠ m)
      have hsplit : (xs.map g).sum =
          ((xs.filter fun r => decide (f r = m)).map g).sum + (xs2.map g).sum := by
        clear hnd hmem ih
        induction xs with
        | nil => simp [xs2]
        | cons r rs ihr =>
            dsimp only [xs2] at ihr ⊢
            by_cases hr : f r = m
            · have h1 : decide (f r = m) = true := decide_eq_true hr
              have h2 : decide (f r ≠ m) = false := decide_eq_false (not_not.mpr hr)
              simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, h2,
                ↓reduceIte, Bool.false_eq_true]
              omega
            · have h1 : decide (f r = m) = false := decide_eq_false hr
              have h2 : decide (f r ≠ m) = true := decide_eq_true hr
              simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, h2,
                ↓reduceIte, Bool.false_eq_true]
              omega
      have hmem2 : ∀ r ∈ xs2, f r ∈ ms := by
        intro r hr
        have hrm := (List.mem_filter.mp hr)
        rcases List.mem_cons.mp (hmem r hrm.1) with hEq | hIn
        · exact absurd hEq (decide_eq_true_eq.mp hrm.2)
        · exact hIn
      have ih2 := ih xs2 hnd.2 hmem2
      have hcongr : ms.map (fun m' => ((xs2.filter fun r => decide (f r = m')).map g).sum) =
          ms.map (fun m' => ((xs.filter fun r => decide (f r = m')).map g).sum) := by
        refine List.map_congr_left fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hnd.1 (h ▸ hm')
        congr 2
        rw [List.filter_filter]
        refine List.filter_congr fun r _ => ?_
        by_cases hr : f r = m'
        · simp [hr, hne]
        · simp [hr]
      simp only [List.map_cons, List.sum_cons, hsplit, ih2, hcongr]

/-- Filter length over `flatMap` equals the sum of fiber filter lengths. -/
theorem filter_flatMap_length {α β : Type} (xs : List α) (g : α → List β) (p : β → Bool) :
    ((xs.flatMap g).filter p).length = (xs.map fun x => ((g x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, ih]

private theorem ip2_product_optimal (msgFn V : Word → Word) (x adv0 : Word)
    (rhoLen mW : Nat) :
    ∀ (t k : Nat) (W : List Word → List Word),
      (∀ ms w, w ∈ W ms → w.length ≤ mW) →
      ((wordsOfLen (t * rhoLen)).filter fun rs =>
        decide (k ≤ ip2Hits V x adv0 rhoLen t rs (W (ip2MsgList msgFn x adv0 rhoLen t rs)))).length ≤
      ((wordsOfLen (t * rhoLen)).filter fun rs =>
        decide (k ≤ blockCount (fun r => decide (V (pairWord (pairWord x adv0) (pairWord r
          (ip2BestW msgFn V x adv0 rhoLen mW (msgFn (pairWord (pairWord x adv0) r))))) = [true]))
          rhoLen t rs)).length := by
  intro t
  induction t with
  | zero =>
      intro k W _
      simp [wordsOfLen, ip2Hits, blockCount]
  | succ t ih =>
      intro k W hW
      rw [show (t + 1) * rhoLen = rhoLen + t * rhoLen by ring, wordsOfLen_add_eq_flatMap,
        filter_flatMap_length, filter_flatMap_length]
      let fMsg : Word → Word := fun r => msgFn (pairWord (pairWord x adv0) r)
      let msList := ((wordsOfLen rhoLen).map fMsg).dedup
      have hnd : msList.Nodup := List.nodup_dedup _
      have hmem : ∀ r ∈ wordsOfLen rhoLen, fMsg r ∈ msList := fun r hr =>
        List.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [ip2_list_sum_partition (wordsOfLen rhoLen) fMsg _ msList hnd hmem,
        ip2_list_sum_partition (wordsOfLen rhoLen) fMsg _ msList hnd hmem]
      refine List.sum_le_sum fun m0 _ => ?_
      let bucket := (wordsOfLen rhoLen).filter fun r0 => decide (fMsg r0 = m0)
      have hstep_lhs :
          (bucket.map fun r0 =>
            ((wordsOfLen (t * rhoLen)).map (fun rs => r0 ++ rs) |>.filter fun w =>
              decide (k ≤ ip2Hits V x adv0 rhoLen (t + 1) w
                (W (ip2MsgList msgFn x adv0 rhoLen (t + 1) w)))).length).sum =
          ((wordsOfLen (t * rhoLen)).map fun rs =>
            (bucket.filter fun r0 =>
              let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
              decide (k ≤ (if V (pairWord (pairWord x adv0) (pairWord r0 (ws.headD []))) = [true] then 1 else 0) +
                ip2Hits V x adv0 rhoLen t rs ws.tail)).length).sum := by
        have hm1 : (bucket.map fun r0 =>
            ((wordsOfLen (t * rhoLen)).map (fun rs => r0 ++ rs) |>.filter fun w =>
              decide (k ≤ ip2Hits V x adv0 rhoLen (t + 1) w
                (W (ip2MsgList msgFn x adv0 rhoLen (t + 1) w)))).length).sum =
            (bucket.map fun r0 => ((wordsOfLen (t * rhoLen)).map fun rs =>
              if k ≤ (if V (pairWord (pairWord x adv0) (pairWord r0
                  ((W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)).headD []))) = [true] then 1 else 0) +
                  ip2Hits V x adv0 rhoLen t rs (W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)).tail
              then 1 else 0).sum).sum := by
          refine congrArg List.sum (List.map_congr_left fun r0 hr0 => ?_)
          have hr0_len : r0.length = rhoLen := (mem_wordsOfLen_iff _ _).mp (List.mem_filter.mp hr0).1
          have hr0_m : fMsg r0 = m0 := decide_eq_true_eq.mp (List.mem_filter.mp hr0).2
          rw [List.filter_map, List.length_map]
          have hflt : ((wordsOfLen (t * rhoLen)).filter
              ((fun w => decide (k ≤ ip2Hits V x adv0 rhoLen (t + 1) w
                (W (ip2MsgList msgFn x adv0 rhoLen (t + 1) w)))) ∘ fun rs => r0 ++ rs)).length =
              ((wordsOfLen (t * rhoLen)).map fun rs =>
                if k ≤ ip2Hits V x adv0 rhoLen (t + 1) (r0 ++ rs)
                    (W (ip2MsgList msgFn x adv0 rhoLen (t + 1) (r0 ++ rs))) then 1 else 0).sum :=
            fw_filter_len_eq_sum _ _
          rw [hflt]
          refine congrArg List.sum (List.map_congr_left fun rs _ => ?_)
          simp only [ip2MsgList, ip2Hits, List.take_left' hr0_len, List.drop_left' hr0_len]
          dsimp only [fMsg] at hr0_m
          rw [hr0_m]
        rw [hm1, fw_sum_comm]
        refine congrArg List.sum (List.map_congr_left fun rs _ => ?_)
        rw [← fw_filter_len_eq_sum]
      have hstep_mid :
          ((wordsOfLen (t * rhoLen)).map fun rs =>
            (bucket.filter fun r0 =>
              let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
              decide (k ≤ (if V (pairWord (pairWord x adv0) (pairWord r0 (ws.headD []))) = [true] then 1 else 0) +
                ip2Hits V x adv0 rhoLen t rs ws.tail)).length).sum ≤
          ((wordsOfLen (t * rhoLen)).map fun rs =>
            (bucket.filter fun r0 =>
              let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
              decide (k ≤ (if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true] then 1 else 0) +
                ip2Hits V x adv0 rhoLen t rs ws.tail)).length).sum := by
        refine List.sum_le_sum fun rs _ => ?_
        let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
        let ctail := ip2Hits V x adv0 rhoLen t rs ws.tail
        have hw0_len : (ws.headD []).length ≤ mW := by
          cases hws : ws with
          | nil => simp
          | cons w0 _ => exact hW _ w0 (hws ▸ List.mem_cons_self)
        by_cases h1 : k ≤ ctail
        · have hL : (bucket.filter fun r0 => decide (k ≤ (if V (pairWord (pairWord x adv0)
              (pairWord r0 (ws.headD []))) = [true] then 1 else 0) + ctail)) = bucket := by
            rw [List.filter_eq_self]; intro r0 _; simp only [decide_eq_true_eq]; omega
          have hR : (bucket.filter fun r0 => decide (k ≤ (if V (pairWord (pairWord x adv0)
              (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true] then 1 else 0) + ctail)) = bucket := by
            rw [List.filter_eq_self]; intro r0 _; simp only [decide_eq_true_eq]; omega
          rw [hL, hR]
        · by_cases h2 : ctail + 1 < k
          · have hL : (bucket.filter fun r0 => decide (k ≤ (if V (pairWord (pairWord x adv0)
                (pairWord r0 (ws.headD []))) = [true] then 1 else 0) + ctail)) = [] := by
              rw [List.filter_eq_nil_iff]; intro r0 _
              simp only [decide_eq_true_eq]; split_ifs <;> omega
            rw [hL, List.length_nil]; exact Nat.zero_le _
          · have hk_eq : k = ctail + 1 := by omega
            have hsub_eq : ∀ w : Word,
                (bucket.filter fun r0 => decide (k ≤ (if V (pairWord (pairWord x adv0)
                  (pairWord r0 w)) = [true] then 1 else 0) + ctail)).length =
                ip2MsgHitCount msgFn V x adv0 rhoLen m0 w := by
              intro w
              dsimp only [ip2MsgHitCount, bucket]
              rw [List.filter_filter]
              refine congrArg List.length (List.filter_congr fun r0 _ => ?_)
              by_cases hm0 : fMsg r0 = m0 <;> by_cases hv : V (pairWord (pairWord x adv0) (pairWord r0 w)) = [true]
              · simp [fMsg, hm0, hv, hk_eq]
              · simp [fMsg, hm0, hv, hk_eq]
              · simp [fMsg, hm0, hv, hk_eq]
              · simp [fMsg, hm0, hv, hk_eq]
            rw [hsub_eq (ws.headD []), hsub_eq (ip2BestW msgFn V x adv0 rhoLen mW m0)]
            exact ip2BestW_spec msgFn V x adv0 rhoLen mW m0 (ws.headD []) hw0_len
      have hstep_swap :
          ((wordsOfLen (t * rhoLen)).map fun rs =>
            (bucket.filter fun r0 =>
              let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
              decide (k ≤ (if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true] then 1 else 0) +
                ip2Hits V x adv0 rhoLen t rs ws.tail)).length).sum =
          (bucket.map fun r0 =>
            ((wordsOfLen (t * rhoLen)).filter fun rs =>
              decide ((if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true]
                then k - 1 else k) ≤
                ip2Hits V x adv0 rhoLen t rs (W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)).tail)).length).sum := by
        have hm2 : ((wordsOfLen (t * rhoLen)).map fun rs =>
            (bucket.filter fun r0 =>
              let ws := W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)
              decide (k ≤ (if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true] then 1 else 0) +
                ip2Hits V x adv0 rhoLen t rs ws.tail)).length).sum =
            ((wordsOfLen (t * rhoLen)).map fun rs => (bucket.map fun r0 =>
              if (if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true]
                then k - 1 else k) ≤
                ip2Hits V x adv0 rhoLen t rs (W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)).tail
              then 1 else 0).sum).sum := by
          refine congrArg List.sum (List.map_congr_left fun rs _ => ?_)
          rw [fw_filter_len_eq_sum]
          refine congrArg List.sum (List.map_congr_left fun r0 _ => ?_)
          by_cases hv : V (pairWord (pairWord x adv0)
              (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true]
          · simp only [hv, ↓reduceIte]; exact if_congr (by omega) rfl rfl
          · simp only [hv, ↓reduceIte, Nat.zero_add]
        rw [hm2, fw_sum_comm]
        refine congrArg List.sum (List.map_congr_left fun r0 _ => ?_)
        rw [← fw_filter_len_eq_sum]
      have hstep_rhs :
          (bucket.map fun r0 =>
            ((wordsOfLen (t * rhoLen)).filter fun rs =>
              decide ((if V (pairWord (pairWord x adv0)
                  (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true]
                then k - 1 else k) ≤
                ip2Hits V x adv0 rhoLen t rs (W (m0 :: ip2MsgList msgFn x adv0 rhoLen t rs)).tail)).length).sum ≤
          (bucket.map fun r0 =>
            ((wordsOfLen (t * rhoLen)).map (fun rs => r0 ++ rs) |>.filter fun w =>
              decide (k ≤ blockCount (fun r => decide (V (pairWord (pairWord x adv0) (pairWord r
                (ip2BestW msgFn V x adv0 rhoLen mW (msgFn (pairWord (pairWord x adv0) r))))) = [true]))
                rhoLen (t + 1) w)).length).sum := by
        refine List.sum_le_sum fun r0 hr0 => ?_
        have hr0_len : r0.length = rhoLen := (mem_wordsOfLen_iff _ _).mp (List.mem_filter.mp hr0).1
        have hr0_m : fMsg r0 = m0 := decide_eq_true_eq.mp (List.mem_filter.mp hr0).2
        have hW' : ∀ ms w, w ∈ (W (m0 :: ms)).tail → w.length ≤ mW := fun ms w hw =>
          hW _ w (List.mem_of_mem_tail hw)
        have hih := ih (if V (pairWord (pairWord x adv0)
            (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true] then k - 1 else k)
          (fun ms => (W (m0 :: ms)).tail) hW'
        refine hih.trans (le_of_eq ?_)
        rw [List.filter_map, List.length_map]
        refine congrArg List.length (List.filter_congr fun rs _ => ?_)
        simp only [Function.comp_def, blockCount, List.take_left' hr0_len, List.drop_left' hr0_len]
        dsimp only [fMsg] at hr0_m
        rw [hr0_m]
        by_cases hv : V (pairWord (pairWord x adv0)
            (pairWord r0 (ip2BestW msgFn V x adv0 rhoLen mW m0))) = [true]
        · simp only [hv, decide_true, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hstep_lhs]
      exact hstep_mid.trans (hstep_swap ▸ hstep_rhs)

private def ip2RevPack : List Word → Word
  | [] => []
  | m :: ms => pairWord m (ip2RevPack ms)

private theorem ip2RevPack_inj : ∀ {ms₁ ms₂ : List Word},
    ms₁.length = ms₂.length → ip2RevPack ms₁ = ip2RevPack ms₂ → ms₁ = ms₂ := by
  intro ms₁
  induction ms₁ with
  | nil =>
      intro ms₂ hlen _
      cases ms₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a as ih =>
      intro ms₂ hlen heq
      cases ms₂ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [ip2RevPack] at heq
          have ha : a = b := by
            have := congrArg fstWord heq
            simpa only [fstWord_pairWord] using this
          have has : ip2RevPack as = ip2RevPack bs := by
            have := congrArg sndWord heq
            simpa only [sndWord_pairWord] using this
          have hsub := ih (by simp only [List.length_cons] at hlen; omega) has
          rw [ha, hsub]

private def ip2RevPackFold : List Word → Word → Word
  | [], acc => acc
  | m :: ms, acc => ip2RevPackFold ms (pairWord m acc)

private theorem ip2RevPack_snoc (zs : List Word) (m acc : Word) :
    ip2RevPack zs ++ pairWord m acc = ip2RevPack (zs ++ [m]) ++ acc := by
  induction zs with
  | nil => simp [ip2RevPack, pairWord, List.append_assoc]
  | cons z zs ih => simp only [List.cons_append, ip2RevPack, pairWord, List.append_assoc] at ih ⊢; rw [ih]

private theorem ip2RevPackFold_eq (ms : List Word) (acc : Word) :
    ip2RevPackFold ms acc = (ip2RevPack ms.reverse) ++ acc := by
  induction ms generalizing acc with
  | nil => simp [ip2RevPackFold, ip2RevPack]
  | cons m ms ih =>
      simp only [ip2RevPackFold, ih, List.reverse_cons]
      exact ip2RevPack_snoc ms.reverse m acc

private theorem ip2RevPackFold_inj {ms₁ ms₂ : List Word} (hlen : ms₁.length = ms₂.length)
    (heq : ip2RevPackFold ms₁ [] = ip2RevPackFold ms₂ []) : ms₁ = ms₂ := by
  rw [ip2RevPackFold_eq, ip2RevPackFold_eq, List.append_nil, List.append_nil] at heq
  have hrev := ip2RevPack_inj (by simpa [List.length_reverse] using hlen) heq
  exact List.reverse_injective hrev

private theorem ip2MsgList_length (msgFn : Word → Word) (x adv0 : Word) (rhoLen : Nat) :
    ∀ (t : Nat) (rs : Word), (ip2MsgList msgFn x adv0 rhoLen t rs).length = t := by
  intro t
  induction t with
  | zero => intro rs; rfl
  | succ t ih => intro rs; simp [ip2MsgList, ih]

private def ip2MsgFoldStep (msgFn : Word → Word) (cRho kRho : Nat) (u _kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let rhoU := List.replicate (cRho * (x.length + 1) ^ kRho) true
  let remR := fstWord st
  let acc := sndWord st
  let r := takeUnary rhoU remR
  pairWord (dropUnary rhoU remR) (pairWord (msgFn (pairWord (fstWord u) r)) acc)

private theorem core_ip2MsgFoldStep (msgFn : Word → Word) (hmsg : BMPolyTimeFn msgFn)
    (cRho kRho : Nat) :
    CorePolyTimeFn (fun p => ip2MsgFoldStep msgFn cRho kRho (fstWord p)
      (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hu := core_fst
  have hx := core_fst_of (core_fst_of hu)
  have hst := core_snd_of core_snd
  have hremR := core_fst_of hst
  have hacc := core_snd_of hst
  have hrhoU := core_polyUnary cRho kRho hx
  have hr := core_takeUnary hrhoU hremR
  have hremR' := core_dropUnary hrhoU hremR
  have hmsgc := (corePolyTimeFn_iff_bmPolyTimeFn msgFn).mpr hmsg
  have hcall := core_comp hmsgc (core_pair (core_fst_of hu) hr)
  exact (core_pair hremR' (core_pair hcall hacc)).of_eq fun _ => rfl

private theorem foldl_range_ip2MsgFoldStep (msgFn : Word → Word) (cRho kRho : Nat) (u : Word) :
    ∀ (t : Nat) (init : Word),
      (List.range t).foldl (fun st k => ip2MsgFoldStep msgFn cRho kRho u (List.replicate k true) st)
        init = (fun st => ip2MsgFoldStep msgFn cRho kRho u [] st)^[t] init := by
  intro t
  induction t with
  | zero => intro init; rfl
  | succ t ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      simp only [ip2MsgFoldStep]

private theorem ip2MsgFold_spec (msgFn : Word → Word) (cRho kRho : Nat) (x adv0 : Word)
    (rhoLen : Nat) (hrho : rhoLen = cRho * (x.length + 1) ^ kRho) :
    ∀ (t : Nat) (remR acc : Word),
      let u := pairWord (pairWord x adv0) []
      (fun st => ip2MsgFoldStep msgFn cRho kRho u [] st)^[t] (pairWord remR acc) =
        pairWord (remR.drop (t * rhoLen))
          (ip2RevPackFold (ip2MsgList msgFn x adv0 rhoLen t remR) acc) := by
  intro t
  induction t with
  | zero => intro remR acc; simp [ip2MsgList, ip2RevPackFold]
  | succ t ih =>
      intro remR acc
      dsimp only
      rw [Function.iterate_succ_apply]
      have h1 : ip2MsgFoldStep msgFn cRho kRho (pairWord (pairWord x adv0) []) []
          (pairWord remR acc) =
          pairWord (remR.drop rhoLen)
            (pairWord (msgFn (pairWord (pairWord x adv0) (remR.take rhoLen))) acc) := by
        simp only [ip2MsgFoldStep, fstWord_pairWord, sndWord_pairWord, ← hrho,
          takeUnary_eq, dropUnary_eq, List.length_replicate]
      rw [h1, ih]
      simp only [ip2MsgList, ip2RevPackFold, List.drop_drop]
      congr 2; ring

private def ip2FoldStep (V : Word → Word) (cRho kRho cw kw : Nat) (u _kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let cnt := fstWord st
  let rem := sndWord st
  let remR := fstWord rem
  let remW := sndWord rem
  let rhoU := List.replicate (cRho * (x.length + 1) ^ kRho) true
  let mU := List.replicate (cw * (x.length + 1) ^ kw) true
  let rk := takeUnary rhoU remR
  let slot := fstWord remW
  let wk := sndWord slot
  let hit := decide (fstWord slot = [true]) &&
    (unaryLe (List.replicate wk.length true) mU &&
      decide (V (pairWord (fstWord u) (pairWord rk wk)) = [true]))
  let cnt' := if hit = true then true :: cnt else cnt
  pairWord cnt' (pairWord (dropUnary rhoU remR) (sndWord remW))

private theorem core_ip2FoldStep (V : Word → Word) (hV : BMPolyTimeFn V)
    (cRho kRho cw kw : Nat) :
    CorePolyTimeFn (fun p => ip2FoldStep V cRho kRho cw kw (fstWord p)
      (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hu := core_fst
  have hx := core_fst_of (core_fst_of hu)
  have hst := core_snd_of core_snd
  have hcnt := core_fst_of hst
  have hremR := core_fst_of (core_snd_of hst)
  have hremW := core_snd_of (core_snd_of hst)
  have hslot := core_fst_of hremW
  have hwk := core_snd_of hslot
  have hrhoU := core_polyUnary cRho kRho hx
  have hmU := core_polyUnary cw kw hx
  have hrk := core_takeUnary hrhoU hremR
  have hremR' := core_dropUnary hrhoU hremR
  have hVcore := (corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV
  have hVcall := core_comp hVcore (core_pair (core_fst_of hu) (core_pair hrk hwk))
  have h1 := core_eqBit (core_fst_of hslot) (core_const [true])
  have h2 := core_unaryLe (core_unaryId hwk) hmU
  have h3 := core_eqBit hVcall (core_const [true])
  have hhit := core_andBit h1 (core_andBit h2 h3)
  have hcnt' := core_iteBool hhit (core_consBit_of hcnt true) hcnt
  exact (core_pair hcnt' (core_pair hremR' (core_snd_of hremW))).of_eq fun _ => rfl

private theorem foldl_range_ip2FoldStep (V : Word → Word) (cRho kRho cw kw : Nat) (u : Word) :
    ∀ (t : Nat) (init : Word),
      (List.range t).foldl (fun st k => ip2FoldStep V cRho kRho cw kw u (List.replicate k true) st)
        init = (fun st => ip2FoldStep V cRho kRho cw kw u [] st)^[t] init := by
  intro t
  induction t with
  | zero => intro init; rfl
  | succ t ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      simp only [ip2FoldStep]

private def ip2UnpackSlots : Nat → Nat → Word → List Word
  | 0, _, _ => []
  | t + 1, mw, wFull =>
      let slot := fstWord wFull
      let w := if fstWord slot = [true] ∧ (sndWord slot).length ≤ mw then sndWord slot else []
      w :: ip2UnpackSlots t mw (sndWord wFull)

private theorem ip2UnpackSlots_bound (t mw : Nat) (wFull : Word) :
    ∀ w ∈ ip2UnpackSlots t mw wFull, w.length ≤ mw := by
  induction t generalizing wFull with
  | zero => intro w hw; simp [ip2UnpackSlots] at hw
  | succ t ih =>
      intro w hw
      simp only [ip2UnpackSlots, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · split_ifs with h
        · exact h.2
        · simp
      · exact ih (sndWord wFull) w hw'

private theorem ip2Fold_upper (V : Word → Word) (cRho kRho cw kw : Nat)
    (x adv0 : Word) (rhoLen mw : Nat)
    (hrho : rhoLen = cRho * (x.length + 1) ^ kRho) (hmw : mw = cw * (x.length + 1) ^ kw) :
    ∀ (t : Nat) (cnt remR remW : Word),
      let u := pairWord (pairWord x adv0) (pairWord remR remW)
      let st0 := pairWord cnt (pairWord remR remW)
      (fstWord ((fun st => ip2FoldStep V cRho kRho cw kw u [] st)^[t] st0)).length ≤
        cnt.length + ip2Hits V x adv0 rhoLen t remR (ip2UnpackSlots t mw remW) := by
  intro t
  induction t with
  | zero => intro cnt remR remW; simp [ip2Hits, fstWord_pairWord]
  | succ t ih =>
      intro cnt remR remW
      dsimp only
      rw [Function.iterate_succ_apply]
      let u := pairWord (pairWord x adv0) (pairWord remR remW)
      let st0 := pairWord cnt (pairWord remR remW)
      let slot := fstWord remW
      let wk := sndWord slot
      let rk := remR.take rhoLen
      let hit := decide (fstWord slot = [true]) &&
        (unaryLe (List.replicate wk.length true) (List.replicate mw true) &&
          decide (V (pairWord (pairWord x adv0) (pairWord rk wk)) = [true]))
      let cnt1 := if hit = true then true :: cnt else cnt
      have hst1 : ip2FoldStep V cRho kRho cw kw u [] st0 =
          pairWord cnt1 (pairWord (remR.drop rhoLen) (sndWord remW)) := by
        simp only [ip2FoldStep, u, st0, cnt1, hit, slot, wk, rk, fstWord_pairWord,
          sndWord_pairWord, ← hrho, ← hmw, takeUnary_eq, dropUnary_eq, List.length_replicate]
      rw [hst1]
      have hcast :
          (fun st => ip2FoldStep V cRho kRho cw kw (pairWord (pairWord x adv0) (pairWord remR remW)) [] st) =
          (fun st => ip2FoldStep V cRho kRho cw kw
            (pairWord (pairWord x adv0) (pairWord (remR.drop rhoLen) (sndWord remW))) [] st) := by
        funext st; simp only [ip2FoldStep, fstWord_pairWord]
      rw [hcast]
      have ih' := ih cnt1 (remR.drop rhoLen) (sndWord remW)
      dsimp only at ih'
      have hhit_bd : cnt1.length ≤ cnt.length +
          (if V (pairWord (pairWord x adv0) (pairWord rk
            ((ip2UnpackSlots (t + 1) mw remW).headD []))) = [true] then 1 else 0) := by
        cases hh : hit
        · dsimp only [cnt1]; rw [hh]; simp
        · have hh' := hh
          simp only [hit, Bool.and_eq_true, decide_eq_true_eq, unaryLe_eq, List.length_replicate] at hh'
          dsimp only [cnt1]; rw [hh]
          simp only [↓reduceIte, List.length_cons, ip2UnpackSlots, List.headD_cons, slot, wk,
            hh'.1, hh'.2.1, and_self, hh'.2.2, Nat.le_refl]
      have hfin : ip2Hits V x adv0 rhoLen (t + 1) remR (ip2UnpackSlots (t + 1) mw remW) =
          (if V (pairWord (pairWord x adv0) (pairWord rk
            ((ip2UnpackSlots (t + 1) mw remW).headD []))) = [true] then 1 else 0) +
          ip2Hits V x adv0 rhoLen t (remR.drop rhoLen) (ip2UnpackSlots t mw (sndWord remW)) := by
        rfl
      rw [hfin]
      exact ih'.trans (by omega)

private theorem ip2Fold_exact_wFn (V : Word → Word) (cRho kRho cw kw : Nat)
    (x adv0 : Word) (rhoLen mw : Nat)
    (hrho : rhoLen = cRho * (x.length + 1) ^ kRho) (hmw : mw = cw * (x.length + 1) ^ kw)
    (P : Word → Word) (hP : ∀ r, (P r).length ≤ mw) :
    ∀ (t : Nat) (cnt remR remW : Word) (wList : Nat → Word → List (Bool × Word)),
      (wList = fun n rs => match n with
        | 0 => []
        | n' + 1 => (true, P (rs.take rhoLen)) :: wList n' (rs.drop rhoLen)) →
      remW = amPackSlots (wList t remR) →
      let u := pairWord (pairWord x adv0) (pairWord remR remW)
      let st0 := pairWord cnt (pairWord remR remW)
      (fstWord ((fun st => ip2FoldStep V cRho kRho cw kw u [] st)^[t] st0)).length =
        cnt.length + blockCount (fun r => decide (V (pairWord (pairWord x adv0)
          (pairWord r (P r))) = [true])) rhoLen t remR := by
  intro t
  induction t with
  | zero => intro cnt remR remW _ _ _; simp [blockCount, fstWord_pairWord]
  | succ t ih =>
      intro cnt remR remW wList hwDef hremW
      dsimp only
      rw [Function.iterate_succ_apply]
      let restW := amPackSlots (wList t (remR.drop rhoLen))
      have hw_eq : remW = pairWord (pairWord [true] (P (remR.take rhoLen))) restW := by
        rw [hremW, hwDef]; rfl
      have hcast :
          (fun st => ip2FoldStep V cRho kRho cw kw (pairWord (pairWord x adv0) (pairWord remR remW)) [] st) =
          (fun st => ip2FoldStep V cRho kRho cw kw
            (pairWord (pairWord x adv0) (pairWord (remR.drop rhoLen) restW)) [] st) := by
        funext st; simp only [ip2FoldStep, fstWord_pairWord]
      by_cases hv : V (pairWord (pairWord x adv0) (pairWord (remR.take rhoLen) (P (remR.take rhoLen)))) = [true]
      · have hstep : ip2FoldStep V cRho kRho cw kw
            (pairWord (pairWord x adv0) (pairWord remR remW)) [] (pairWord cnt (pairWord remR remW)) =
            pairWord (true :: cnt) (pairWord (remR.drop rhoLen) restW) := by
          simp only [ip2FoldStep, fstWord_pairWord, sndWord_pairWord, ← hrho, ← hmw,
            takeUnary_eq, dropUnary_eq, List.length_replicate, hw_eq]
          have h2 : unaryLe (List.replicate (P (remR.take rhoLen)).length true)
              (List.replicate mw true) = true := by
            rw [unaryLe_eq, List.length_replicate, List.length_replicate, decide_eq_true_eq]
            exact hP _
          simp [hv, h2]
        rw [hstep, hcast, ih (true :: cnt) (remR.drop rhoLen) restW wList hwDef rfl]
        simp only [blockCount, hv, decide_true, ↓reduceIte, List.length_cons]
        omega
      · have hstep : ip2FoldStep V cRho kRho cw kw
            (pairWord (pairWord x adv0) (pairWord remR remW)) [] (pairWord cnt (pairWord remR remW)) =
            pairWord cnt (pairWord (remR.drop rhoLen) restW) := by
          simp only [ip2FoldStep, fstWord_pairWord, sndWord_pairWord, ← hrho, ← hmw,
            takeUnary_eq, dropUnary_eq, List.length_replicate, hw_eq]
          simp [hv]
        rw [hstep, hcast, ih cnt (remR.drop rhoLen) restW wList hwDef rfl]
        simp only [blockCount, hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem pairWord_drop_snd_length_le {N : Nat} (hN : 1 ≤ N) (t rem : Word)
    (hrem : rem.length ≤ N) :
    (pairWord (dropUnary t (fstWord rem)) (sndWord (sndWord rem))).length ≤ N := by
  have hunp : ∀ u : Word, u.length ≤ rem.length →
      (fstWord rem = [] ∧ sndWord rem = []) ∨
      2 * (fstWord rem).length + (sndWord rem).length + 1 ≤ rem.length := by
    intro _ _
    unfold fstWord sndWord PNP.HeytingRefutationLattice.unpairWord
    rcases hp : parseUnary rem with _ | ⟨n, rest⟩
    · simp
    · have hps := parseUnary_sound hp
      by_cases hn : n ≤ rest.length
      · right
        simp only [hn, ↓reduceIte, Option.getD_some, List.length_take_of_le hn, List.length_drop]
        have hlen : rem.length = n + 1 + rest.length := by
          rw [hps, List.length_append, SATCertificate.unary_length]
        omega
      · simp [hn]
  rcases hunp rem le_rfl with ⟨hf, hs⟩ | hbd
  · rw [hf, hs, dropUnary_eq, List.drop_nil, sndWord]
    simp [PNP.HeytingRefutationLattice.unpairWord, parseUnary, pairWord, unary]
    exact hN
  · rw [pairWord_length]
    have h1 : (dropUnary t (fstWord rem)).length ≤ (fstWord rem).length := by
      rw [dropUnary_eq, List.length_drop]; omega
    have h2 : (sndWord (sndWord rem)).length ≤ (sndWord rem).length := sndWord_length_le _
    omega

private theorem ip2MsgFoldStep_pairWord (msgFn : Word → Word) (cRho kRho : Nat)
    (u kW remR acc : Word) :
    ip2MsgFoldStep msgFn cRho kRho u kW (pairWord remR acc) =
      pairWord (dropUnary (List.replicate (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR)
        (pairWord (msgFn (pairWord (fstWord u)
          (takeUnary (List.replicate (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR)))
          acc) := by
  simp [ip2MsgFoldStep]

private theorem ip2_msg_wrapper_bmp (msgFn : Word → Word) (hmsg : BMPolyTimeFn msgFn)
    (cRho kRho : Nat) {tFn : Word → Word} (htFn : CorePolyTimeFn tFn) :
    BMPolyTimeFn (fun u =>
      sndWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
        (fun st k => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) [])
          (List.replicate k true) st)
        (pairWord (sndWord u) []))) := by
  have hbud : CorePolyTimeFn (fun u => tFn (fstWord (fstWord u))) :=
    core_comp htFn (core_fst_of core_fst)
  have hstep : CorePolyTimeFn (fun p =>
      ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord (fstWord p)) [])
        (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_pair (core_fst_of core_fst) (core_const [])
    have hx := core_fst_of (core_fst_of hu)
    have hst := core_snd_of core_snd
    have hrhoU := core_polyUnary cRho kRho hx
    have hr := core_takeUnary hrhoU (core_fst_of hst)
    have hremR' := core_dropUnary hrhoU (core_fst_of hst)
    have hmsgc := (corePolyTimeFn_iff_bmPolyTimeFn msgFn).mpr hmsg
    have hcall := core_comp hmsgc (core_pair (core_fst_of hu) hr)
    exact (core_pair hremR' (core_pair hcall (core_snd_of hst))).of_eq fun p => by
      simp only [ip2MsgFoldStep, fstWord_pairWord]
  obtain ⟨wmsg⟩ := (corePolyTimeFn_iff_bmPolyTimeFn msgFn).mpr hmsg
  obtain ⟨wt⟩ := htFn
  have hfold_main : ∀ (M_msg K_msg C_tot D_tot : Nat),
      M_msg = wmsg.coeff * 3 ^ wmsg.deg →
      K_msg = wmsg.deg →
      C_tot = 2 + wt.coeff * (2 * M_msg + 1) + 2 →
      D_tot = max (wt.deg + K_msg) 1 →
      CorePolyTimeFn (fun u =>
        (List.range (tFn (fstWord (fstWord u))).length).foldl
          (fun st k => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) [])
            (List.replicate k true) st)
          (pairWord (sndWord u) [])) := by
    intro M_msg K_msg C_tot D_tot hM hK hC hD
    let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
      ∃ remR acc : Word, st = pairWord remR acc ∧ k ≤ (tFn (fstWord (fstWord u))).length ∧
        remR.length ≤ u.length ∧ acc.length ≤ k * (2 * M_msg * (u.length + 1) ^ K_msg + 1)
    refine core_boundedIndexFold
      (budgetFn := fun u => tFn (fstWord (fstWord u)))
      (initFn := fun u => pairWord (sndWord u) [])
      (stepFn := fun u kW st => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) []) kW st)
      hbud (core_pair core_snd (core_const [])) hstep Inv C_tot D_tot
      (fun u => ⟨sndWord u, [], rfl, Nat.zero_le _, sndWord_length_le u, by simp⟩)
      (fun u k st hk ⟨remR, acc, hst, _, hrem, hacc⟩ => ?_)
      (fun u k st ⟨remR, acc, hst, hk, hrem, hacc⟩ => ?_)
    · subst hst
      rw [ip2MsgFoldStep_pairWord, fstWord_pairWord]
      have hr : (takeUnary (List.replicate (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true)
          remR).length ≤ u.length := by
        rw [takeUnary_eq, List.length_take]; exact (Nat.min_le_right ..).trans hrem
      have hrem' : (dropUnary (List.replicate (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true)
          remR).length ≤ u.length := by
        rw [dropUnary_eq, List.length_drop]; omega
      have hfst : (fstWord u).length ≤ u.length := fstWord_length_le u
      have hzp : (pairWord (fstWord u) (takeUnary (List.replicate
          (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR)).length + 1 ≤
          3 * (u.length + 1) := by
        rw [pairWord_length]; omega
      have hml : (msgFn (pairWord (fstWord u) (takeUnary (List.replicate
          (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR))).length ≤
          M_msg * (u.length + 1) ^ K_msg := by
        have h1 := wmsg.toPolyWitness.len_le (pairWord (fstWord u) (takeUnary (List.replicate
          (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR))
        have h2 := Nat.pow_le_pow_left hzp wmsg.deg
        rw [Nat.mul_pow] at h2
        have h3 : wmsg.coeff * (3 ^ wmsg.deg * (u.length + 1) ^ wmsg.deg) =
            M_msg * (u.length + 1) ^ K_msg := by rw [hM, hK]; ring
        exact h1.trans ((Nat.mul_le_mul_left _ h2).trans h3.le)
      refine ⟨_, _, rfl, hk, hrem', ?_⟩
      rw [pairWord_length]
      calc 2 * (msgFn (pairWord (fstWord u) (takeUnary (List.replicate
              (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR))).length +
            acc.length + 1
          = (2 * (msgFn (pairWord (fstWord u) (takeUnary (List.replicate
              (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) remR))).length + 1) +
            acc.length := by ring
        _ ≤ (2 * (M_msg * (u.length + 1) ^ K_msg) + 1) +
              k * (2 * M_msg * (u.length + 1) ^ K_msg + 1) :=
            Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hml)) hacc
        _ = (k + 1) * (2 * M_msg * (u.length + 1) ^ K_msg + 1) := by ring
    · subst hst
      have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hkl : k ≤ wt.coeff * (u.length + 1) ^ wt.deg := by
        have h1 := hk.trans (wt.toPolyWitness.len_le (fstWord (fstWord u)))
        have h2 := Nat.pow_le_pow_left (show (fstWord (fstWord u)).length + 1 ≤ u.length + 1 by
          have := (fstWord_length_le (fstWord u)).trans (fstWord_length_le u); omega) wt.deg
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have hpow : (u.length + 1) ^ (wt.deg + K_msg) ≤ (u.length + 1) ^ D_tot :=
        Nat.pow_le_pow_right h1u (hD ▸ le_max_left _ _)
      have h1l : 1 ≤ (u.length + 1) ^ D_tot := Nat.one_le_pow _ _ h1u
      have hul : u.length ≤ (u.length + 1) ^ D_tot :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by rw [hD]; omega) _)
      have hacc_bd : acc.length ≤ wt.coeff * (2 * M_msg + 1) * (u.length + 1) ^ D_tot := by
        calc acc.length ≤ k * (2 * M_msg * (u.length + 1) ^ K_msg + 1) := hacc
          _ ≤ (wt.coeff * (u.length + 1) ^ wt.deg) *
                (2 * M_msg * (u.length + 1) ^ K_msg + (u.length + 1) ^ K_msg) := by
              gcongr; exact Nat.one_le_pow _ _ h1u
          _ = wt.coeff * (2 * M_msg + 1) * ((u.length + 1) ^ (wt.deg + K_msg)) := by
              rw [Nat.pow_add]; ring
          _ ≤ wt.coeff * (2 * M_msg + 1) * (u.length + 1) ^ D_tot := Nat.mul_le_mul_left _ hpow
      rw [pairWord_length]
      calc 2 * remR.length + acc.length + 1
          ≤ 2 * u.length + wt.coeff * (2 * M_msg + 1) * (u.length + 1) ^ D_tot + 1 := by omega
        _ ≤ 2 * (u.length + 1) ^ D_tot + wt.coeff * (2 * M_msg + 1) * (u.length + 1) ^ D_tot +
              2 * (u.length + 1) ^ D_tot := by gcongr; omega
        _ = C_tot * (u.length + 1) ^ D_tot := by rw [hC]; ring
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_snd_of
    (hfold_main _ _ _ _ rfl rfl rfl rfl))

private theorem ip2FoldStep_pairWord (V : Word → Word) (cRho kRho cw kw : Nat)
    (u kW cnt rem : Word) :
    ip2FoldStep V cRho kRho cw kw u kW (pairWord cnt rem) =
      pairWord (if decide (fstWord (fstWord (sndWord rem)) = [true]) &&
          (unaryLe (List.replicate (sndWord (fstWord (sndWord rem))).length true)
            (List.replicate (cw * ((fstWord (fstWord u)).length + 1) ^ kw) true) &&
          decide (V (pairWord (fstWord u) (pairWord (takeUnary (List.replicate
            (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) (fstWord rem))
            (sndWord (fstWord (sndWord rem))))) = [true])) = true
        then true :: cnt else cnt)
        (pairWord (dropUnary (List.replicate (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true)
          (fstWord rem)) (sndWord (sndWord rem))) := by
  simp [ip2FoldStep]

private theorem ip2_verif_wrapper_bmp (V : Word → Word) (hV : BMPolyTimeFn V)
    (cRho kRho cw kw : Nat) {tFn thrFn : Word → Word}
    (htFn : CorePolyTimeFn tFn) (hthr : CorePolyTimeFn thrFn) :
    BMPolyTimeFn (fun u =>
      [unaryLe (thrFn (fstWord (fstWord u)))
        (fstWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
          (fun st k => ip2FoldStep V cRho kRho cw kw u (List.replicate k true) st)
          (pairWord [] (sndWord u))))]) := by
  have hbud : CorePolyTimeFn (fun u => tFn (fstWord (fstWord u))) :=
    core_comp htFn (core_fst_of core_fst)
  have hinit : CorePolyTimeFn (fun u => pairWord [] (sndWord u)) :=
    core_pair (core_const []) core_snd
  have hstep := core_ip2FoldStep V hV cRho kRho cw kw
  obtain ⟨wt⟩ := htFn
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ cnt rem : Word, st = pairWord cnt rem ∧
      cnt.length ≤ k ∧ k ≤ (tFn (fstWord (fstWord u))).length ∧ rem.length ≤ u.length + 1
  have hfold := core_boundedIndexFold
    (budgetFn := fun u => tFn (fstWord (fstWord u)))
    (initFn := fun u => pairWord [] (sndWord u))
    (stepFn := fun u kW st => ip2FoldStep V cRho kRho cw kw u kW st)
    hbud hinit hstep Inv (2 * wt.coeff + 4) (max wt.deg 1)
    (fun u => ⟨[], sndWord u, rfl, by simp, Nat.zero_le _,
      (sndWord_length_le u).trans (Nat.le_succ _)⟩)
    (fun u k st hk ⟨cnt, rem, hst, hcnt, _, hrem⟩ => ?_)
    (fun u k st ⟨cnt, rem, hst, hcnt, hk, hrem⟩ => ?_)
  · exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_unaryLe (core_comp hthr (core_fst_of core_fst)) (core_fst_of hfold))
  · subst hst
    rw [ip2FoldStep_pairWord]
    refine ⟨_, _, rfl, ?_, hk, pairWord_drop_snd_length_le (Nat.succ_pos _) _ rem hrem⟩
    have hite : (if decide (fstWord (fstWord (sndWord rem)) = [true]) &&
        (unaryLe (List.replicate (sndWord (fstWord (sndWord rem))).length true)
          (List.replicate (cw * ((fstWord (fstWord u)).length + 1) ^ kw) true) &&
        decide (V (pairWord (fstWord u) (pairWord (takeUnary (List.replicate
          (cRho * ((fstWord (fstWord u)).length + 1) ^ kRho) true) (fstWord rem))
          (sndWord (fstWord (sndWord rem))))) = [true])) = true
        then true :: cnt else cnt).length ≤ cnt.length + 1 := by
      split_ifs <;> simp
    exact hite.trans (Nat.add_le_add_right hcnt 1)
  · subst hst
    have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hkl : k ≤ wt.coeff * (u.length + 1) ^ max wt.deg 1 := by
      have h1 := hk.trans (wt.toPolyWitness.len_le (fstWord (fstWord u)))
      have h2 := Nat.pow_le_pow_left (show (fstWord (fstWord u)).length + 1 ≤ u.length + 1 by
        have := (fstWord_length_le (fstWord u)).trans (fstWord_length_le u); omega) wt.deg
      exact h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.pow_le_pow_right h1u (le_max_left _ _))))
    have hul : u.length + 1 ≤ (u.length + 1) ^ max wt.deg 1 :=
      Nat.le_self_pow (by omega) _
    have h1l : 1 ≤ (u.length + 1) ^ max wt.deg 1 := Nat.one_le_pow _ _ h1u
    rw [pairWord_length]
    calc 2 * cnt.length + rem.length + 1
        ≤ 2 * k + (u.length + 1) + 1 := by omega
      _ ≤ 2 * (wt.coeff * (u.length + 1) ^ max wt.deg 1) + (u.length + 1) ^ max wt.deg 1 +
            (u.length + 1) ^ max wt.deg 1 := by gcongr
      _ ≤ (2 * wt.coeff + 4) * (u.length + 1) ^ max wt.deg 1 := by linarith

private def ip2PullRevMsgs : Nat → Word → List Word
  | 0, _ => []
  | t + 1, acc => ip2PullRevMsgs t (sndWord acc) ++ [fstWord acc]

private theorem ip2PullRevMsgs_ip2RevPackFold (ms : List Word) (acc : Word) :
    ip2PullRevMsgs ms.length (ip2RevPackFold ms acc) = ms := by
  have hgen : ∀ (k : Nat) (revMs : List Word) (acc : Word),
      revMs.length = k →
      ip2PullRevMsgs k (ip2RevPack revMs ++ acc) = revMs.reverse := by
    intro k
    induction k with
    | zero =>
        intro revMs acc hlen
        cases revMs with
        | nil => rfl
        | cons _ _ => simp at hlen
    | succ k ih =>
        intro revMs acc hlen
        cases revMs with
        | nil => simp at hlen
        | cons r rs =>
            simp only [ip2RevPack, pairWord, List.append_assoc, List.length_cons,
              Nat.succ.injEq] at hlen ⊢
            have hpw : SATCertificate.unary r.length ++ (r ++ (ip2RevPack rs ++ acc)) =
                pairWord r (ip2RevPack rs ++ acc) := by simp [pairWord, List.append_assoc]
            rw [hpw, ip2PullRevMsgs, fstWord_pairWord, sndWord_pairWord,
              ih rs acc hlen, List.reverse_cons]
  rw [ip2RevPackFold_eq]
  simpa [List.length_reverse] using hgen ms.reverse.length ms.reverse acc rfl

private def ip2PackList (P : Word → Word) (msgFn : Word → Word) (x adv0 : Word)
    (rhoLen : Nat) : Nat → Word → List (Bool × Word)
  | 0, _ => []
  | n' + 1, rem =>
      (true, P (msgFn (pairWord (pairWord x adv0) (rem.take rhoLen)))) ::
        ip2PackList P msgFn x adv0 rhoLen n' (rem.drop rhoLen)

private theorem ip2_parallel_prob_bounds (msgFn V : Word → Word)
    (cRho kRho cw kw : Nat) (tFn thrFn : Word → Word) (x adv0 : Word) :
    let t := (tFn x).length
    let thr := (thrFn x).length
    let rhoLen := cRho * (x.length + 1) ^ kRho
    let mw := cw * (x.length + 1) ^ kw
    let msgFn' : Word → Word := fun u =>
      sndWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
        (fun st k => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) [])
          (List.replicate k true) st)
        (pairWord (sndWord u) []))
    let V' : Word → Word := fun u =>
      [unaryLe (thrFn (fstWord (fstWord u)))
        (fstWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
          (fun st k => ip2FoldStep V cRho kRho cw kw u (List.replicate k true) st)
          (pairWord [] (sndWord u))))]
    (∀ P : Word → Word, (∀ m, (P m).length ≤ mw) →
      ∃ wFn' : Word → Word, (∀ m, (wFn' m).length ≤ t * (4 * mw + 9)) ∧
        ((wordsOfLen (t * rhoLen)).filter fun rs =>
          decide (thr ≤ blockCount (fun r => decide (V (pairWord (pairWord x adv0)
            (pairWord r (P (msgFn (pairWord (pairWord x adv0) r))))) = [true]))
            rhoLen t rs)).length ≤
        ((wordsOfLen (t * rhoLen)).filter fun rs =>
          decide (V' (pairWord (pairWord x adv0)
            (pairWord rs (wFn' (msgFn' (pairWord (pairWord x adv0) rs))))) = [true])).length) ∧
    (∀ wFn' : Word → Word,
      ((wordsOfLen (t * rhoLen)).filter fun rs =>
        decide (V' (pairWord (pairWord x adv0)
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x adv0) rs))))) = [true])).length ≤
      ((wordsOfLen (t * rhoLen)).filter fun rs =>
        decide (thr ≤ blockCount (fun r => decide (V (pairWord (pairWord x adv0) (pairWord r
          (ip2BestW msgFn V x adv0 rhoLen mw (msgFn (pairWord (pairWord x adv0) r))))) = [true]))
          rhoLen t rs)).length) := by
  intro t thr rhoLen mw msgFn' V'
  constructor
  · intro P hP
    let wFn' : Word → Word := fun m => amPackSlots ((ip2PullRevMsgs t m).map fun mi => (true, P mi))
    refine ⟨wFn', fun m => ?_, ?_⟩
    · have hmap := amPackSlots_length_le ((ip2PullRevMsgs t m).map fun mi => (true, P mi)) mw
        (fun s hs => by
          rcases List.mem_map.mp hs with ⟨mi, _, rfl⟩
          exact hP mi)
      have hlen : ((ip2PullRevMsgs t m).map fun mi => (true, P mi)).length = t := by
        rw [List.length_map]
        clear hmap; induction t generalizing m with
        | zero => rfl
        | succ t ih => simp [ip2PullRevMsgs, ih]
      rw [hlen] at hmap; exact hmap
    · refine filter_length_le_of_imp _ _ _ fun rs _ => ?_
      intro hbc
      have hmsg_eq : msgFn' (pairWord (pairWord x adv0) rs) =
          ip2RevPackFold (ip2MsgList msgFn x adv0 rhoLen t rs) [] := by
        dsimp only [msgFn']
        rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, foldl_range_ip2MsgFoldStep,
          ip2MsgFold_spec msgFn cRho kRho x adv0 rhoLen rfl t rs [], sndWord_pairWord]
      have hpull : ip2PullRevMsgs t (msgFn' (pairWord (pairWord x adv0) rs)) =
          ip2MsgList msgFn x adv0 rhoLen t rs := by
        have htl : t = (ip2MsgList msgFn x adv0 rhoLen t rs).length :=
          (ip2MsgList_length msgFn x adv0 rhoLen t rs).symm
        rw [hmsg_eq]
        conv_lhs => lhs; rw [htl]
        exact ip2PullRevMsgs_ip2RevPackFold (ip2MsgList msgFn x adv0 rhoLen t rs) []
      have hwList_eq : ∀ n rem,
          (ip2MsgList msgFn x adv0 rhoLen n rem).map (fun mi => (true, P mi)) =
            ip2PackList P msgFn x adv0 rhoLen n rem := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro rem; simp [ip2MsgList, ip2PackList, ih]
      let remW := wFn' (msgFn' (pairWord (pairWord x adv0) rs))
      have hremW : remW = amPackSlots (ip2PackList P msgFn x adv0 rhoLen t rs) := by
        dsimp only [remW, wFn']; rw [hpull, hwList_eq]
      have hfold_eq := ip2Fold_exact_wFn V cRho kRho cw kw x adv0 rhoLen mw rfl rfl
        (fun r => P (msgFn (pairWord (pairWord x adv0) r))) (fun r => hP _) t [] rs remW
        (ip2PackList P msgFn x adv0 rhoLen) (by funext n rs; cases n <;> rfl) hremW
      simp only [V', fstWord_pairWord, sndWord_pairWord, foldl_range_ip2FoldStep,
        decide_eq_true_eq, List.cons.injEq, and_true, unaryLe_eq]
      rw [hfold_eq, List.length_nil, Nat.zero_add]
      exact decide_eq_true_eq.mp hbc
  · intro wFn'
    let W : List Word → List Word := fun ms => ip2UnpackSlots t mw (wFn' (ip2RevPackFold ms []))
    have hW : ∀ ms w, w ∈ W ms → w.length ≤ mw := fun ms w hw =>
      ip2UnpackSlots_bound t mw _ w hw
    have himp : ((wordsOfLen (t * rhoLen)).filter fun rs =>
        decide (V' (pairWord (pairWord x adv0)
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x adv0) rs))))) = [true])).length ≤
        ((wordsOfLen (t * rhoLen)).filter fun rs =>
          decide (thr ≤ ip2Hits V x adv0 rhoLen t rs (W (ip2MsgList msgFn x adv0 rhoLen t rs)))).length := by
      refine filter_length_le_of_imp _ _ _ fun rs _ hrs => ?_
      have hrs' := decide_eq_true_eq.mp hrs
      simp only [V', fstWord_pairWord, sndWord_pairWord, foldl_range_ip2FoldStep,
        List.cons.injEq, and_true, unaryLe_eq, decide_eq_true_eq] at hrs'
      have hmsg_eq : msgFn' (pairWord (pairWord x adv0) rs) =
          ip2RevPackFold (ip2MsgList msgFn x adv0 rhoLen t rs) [] := by
        dsimp only [msgFn']
        rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, foldl_range_ip2MsgFoldStep,
          ip2MsgFold_spec msgFn cRho kRho x adv0 rhoLen rfl t rs [], sndWord_pairWord]
      have hup := ip2Fold_upper V cRho kRho cw kw x adv0 rhoLen mw rfl rfl t [] rs
        (wFn' (msgFn' (pairWord (pairWord x adv0) rs)))
      simp only [List.length_nil, Nat.zero_add] at hup
      have hthr_le : thr ≤ ip2Hits V x adv0 rhoLen t rs
          (ip2UnpackSlots t mw (wFn' (msgFn' (pairWord (pairWord x adv0) rs)))) :=
        hrs'.trans hup
      simpa [W, hmsg_eq] using decide_eq_true hthr_le
    exact himp.trans (ip2_product_optimal msgFn V x adv0 rhoLen mw t thr W hW)

/-- Partition of list length into falsifying and satisfying filter counts. -/
theorem filter_neg_add_pos {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter fun a => !p a).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih => cases h : p a <;> simp [h] <;> omega

/-- Complement count bound from `2/3` majority acceptance. -/
theorem filter_neg_le_of_two_thirds {α : Type} (xs : List α) (p : α → Bool)
    (h : 2 * xs.length ≤ 3 * (xs.filter p).length) :
    3 * (xs.filter fun a => !p a).length ≤ xs.length := by
  have hsum := filter_neg_add_pos xs p
  omega

/-- Complement count bound from acceptance upper bound. -/
theorem filter_neg_le_of_pos_le {α : Type} (xs : List α) (p q : α → Bool)
    (h : (xs.filter p).length ≤ (xs.filter q).length) :
    (xs.filter fun a => !q a).length ≤ (xs.filter fun a => !p a).length := by
  have h1 := filter_neg_add_pos xs p
  have h2 := filter_neg_add_pos xs q
  omega

/-- Parallel-repetition exponential amplification of `PrivateIP2` error `(16/18)^s`. -/
theorem ip2_exp_amplify {L : Word → Bool}
    {msgFn V : Word → Word} {ca ka cRho kRho cw kw : Nat} {adv : Nat → Word}
    (hmsg : BMPolyTimeFn msgFn) (hV : BMPolyTimeFn V)
    (_hadv : ∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka)
    (hspec : ∀ x : Word,
      let rLen := cRho * (x.length + 1) ^ kRho
      let mw := cw * (x.length + 1) ^ kw
      (L x = true → ∃ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) ∧
        2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length)) (pairWord ρ
            (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length) ∧
      (L x = false → ∀ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) →
        3 * ((wordsOfLen rLen).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length)) (pairWord ρ
            (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          2 ^ rLen))
    (cS kS : Nat) :
    ∃ (msgFn' V' : Word → Word) (cw' kw' : Nat),
      BMPolyTimeFn msgFn' ∧ BMPolyTimeFn V' ∧
      ∀ x : Word,
        let rLen := (2 * cS * cRho) * (x.length + 1) ^ (kS + kRho)
        let mw := cw' * (x.length + 1) ^ kw'
        let s := cS * (x.length + 1) ^ kS
        (L x = true → ∃ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) ∧
          18 ^ s * ((wordsOfLen rLen).filter fun ρ =>
            decide (V' (pairWord (pairWord x (adv x.length))
              (pairWord ρ (wFn (msgFn' (pairWord (pairWord x (adv x.length)) ρ))))) ≠ [true])).length ≤
            16 ^ s * 2 ^ rLen) ∧
        (L x = false → ∀ wFn : Word → Word, (∀ m, (wFn m).length ≤ mw) →
          18 ^ s * ((wordsOfLen rLen).filter fun ρ =>
            decide (V' (pairWord (pairWord x (adv x.length))
              (pairWord ρ (wFn (msgFn' (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
            16 ^ s * 2 ^ rLen) := by
  let tFn : Word → Word := fun x => List.replicate (2 * cS * (x.length + 1) ^ kS) true
  let thrFn : Word → Word := fun x => List.replicate (cS * (x.length + 1) ^ kS) true
  have htFn : CorePolyTimeFn tFn := core_polyUnary (2 * cS) kS core_id
  have hthr : CorePolyTimeFn thrFn := core_polyUnary cS kS core_id
  refine ⟨_, _, 2 * cS * (4 * cw + 9), kS + kw,
    ip2_msg_wrapper_bmp msgFn hmsg cRho kRho htFn,
    ip2_verif_wrapper_bmp V hV cRho kRho cw kw htFn hthr, fun x => ?_⟩
  dsimp only
  let s := cS * (x.length + 1) ^ kS
  let rL := cRho * (x.length + 1) ^ kRho
  let msgFn' : Word → Word := fun u =>
    sndWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
      (fun st k => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) [])
        (List.replicate k true) st)
      (pairWord (sndWord u) []))
  let V' : Word → Word := fun u =>
    [unaryLe (thrFn (fstWord (fstWord u)))
      (fstWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
        (fun st k => ip2FoldStep V cRho kRho cw kw u (List.replicate k true) st)
        (pairWord [] (sndWord u))))]
  have ht_eq : (tFn x).length = 2 * s := by dsimp [tFn, s]; rw [List.length_replicate]; ring
  have hthr_eq : (thrFn x).length = s := by dsimp [thrFn, s]; rw [List.length_replicate]
  have hr_eq : (tFn x).length * rL = (2 * cS * cRho) * (x.length + 1) ^ (kS + kRho) := by
    rw [ht_eq]; dsimp [s, rL]; rw [Nat.pow_add]; ring
  have hmw : (tFn x).length * (4 * (cw * (x.length + 1) ^ kw) + 9) ≤
      (2 * cS * (4 * cw + 9)) * (x.length + 1) ^ (kS + kw) := by
    have h1 : 1 ≤ (x.length + 1) ^ kw := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [ht_eq]; dsimp [s]; rw [Nat.pow_add]
    calc 2 * (cS * (x.length + 1) ^ kS) * (4 * (cw * (x.length + 1) ^ kw) + 9)
        ≤ 2 * (cS * (x.length + 1) ^ kS) * ((4 * cw + 9) * (x.length + 1) ^ kw) := by
          gcongr; linarith
      _ = (2 * cS * (4 * cw + 9)) * ((x.length + 1) ^ kS * (x.length + 1) ^ kw) := by ring
  have hprob := ip2_parallel_prob_bounds msgFn V cRho kRho cw kw tFn thrFn x (adv x.length)
  dsimp only at hprob
  change (∀ P : Word → Word, (∀ m, (P m).length ≤ cw * (x.length + 1) ^ kw) →
      ∃ wFn' : Word → Word, (∀ m, (wFn' m).length ≤ (tFn x).length * (4 * (cw * (x.length + 1) ^ kw) + 9)) ∧
        ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
          decide ((thrFn x).length ≤ blockCount (fun r => decide (V (pairWord (pairWord x (adv x.length))
            (pairWord r (P (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
            rL (tFn x).length rs)).length ≤
        ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
          decide (V' (pairWord (pairWord x (adv x.length))
            (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true])).length) ∧
    (∀ wFn' : Word → Word,
      ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
        decide (V' (pairWord (pairWord x (adv x.length))
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true])).length ≤
      ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
        decide ((thrFn x).length ≤ blockCount (fun r => decide (V (pairWord (pairWord x (adv x.length)) (pairWord r
          (ip2BestW msgFn V x (adv x.length) rL (cw * (x.length + 1) ^ kw)
            (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
          rL (tFn x).length rs)).length) at hprob
  constructor
  · intro hLx
    obtain ⟨wFn, hwFn, hgood⟩ := (hspec x).1 hLx
    obtain ⟨wFn', hwFn', hle⟩ := hprob.1 wFn hwFn
    refine ⟨wFn', fun m => (hwFn' m).trans hmw, ?_⟩
    rw [← hr_eq, ht_eq]
    rw [ht_eq, hthr_eq] at hle
    let P : Word → Bool := fun r => decide (V (pairWord (pairWord x (adv x.length))
      (pairWord r (wFn (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true])
    have hfrac : 3 * ((wordsOfLen rL).filter fun r => !P r).length ≤ 2 ^ rL := by
      have hlen := wordsOfLen_length rL
      rw [← hlen]
      refine filter_neg_le_of_two_thirds (wordsOfLen rL) P ?_
      rw [hlen]
      exact hgood
    have hexp := blockCount_expMoment_ub (fun r => !P r) rL s hfrac
    have hbc_imp : ((wordsOfLen (2 * s * rL)).filter fun rs =>
        !decide (s ≤ blockCount P rL (2 * s) rs)).length ≤
        ((wordsOfLen (2 * s * rL)).filter fun rs =>
          decide (s ≤ blockCount (fun r => !P r) rL (2 * s) rs)).length := by
      refine filter_length_le_of_imp _ _ _ fun rs _ => ?_
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le, decide_eq_true_eq]
      have hadd := blockCount_add_neg P rL (2 * s) rs
      omega
    let qGood : Word → Bool := fun rs => decide (V' (pairWord (pairWord x (adv x.length))
      (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true])
    have hcongr_miss : ((wordsOfLen (2 * s * rL)).filter fun rs =>
        decide (V' (pairWord (pairWord x (adv x.length))
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) ≠ [true])).length =
        ((wordsOfLen (2 * s * rL)).filter fun rs => !qGood rs).length := by
      refine congrArg List.length (List.filter_congr fun rs _ => ?_)
      by_cases hq : V' (pairWord (pairWord x (adv x.length))
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true]
      · simp [qGood, hq]
      · simp [qGood, hq]
    have hle_miss : ((wordsOfLen (2 * s * rL)).filter fun rs => !qGood rs).length ≤
        ((wordsOfLen (2 * s * rL)).filter fun rs => !decide (s ≤ blockCount P rL (2 * s) rs)).length :=
      filter_neg_le_of_pos_le (wordsOfLen (2 * s * rL))
        (fun rs => decide (s ≤ blockCount P rL (2 * s) rs)) qGood hle
    rw [hcongr_miss]
    exact (Nat.mul_le_mul_left (18 ^ s) (hle_miss.trans hbc_imp)).trans hexp
  · intro hLx wFn' _
    rw [← hr_eq, ht_eq]
    have hle := hprob.2 wFn'
    rw [ht_eq, hthr_eq] at hle
    let optW := ip2BestW msgFn V x (adv x.length) rL (cw * (x.length + 1) ^ kw)
    have hopt_spec := (hspec x).2 hLx optW (fun m => ip2BestW_len _ _ _ _ _ _ m)
    let P : Word → Bool := fun r => decide (V (pairWord (pairWord x (adv x.length))
      (pairWord r (optW (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true])
    have hopt' : 3 * ((wordsOfLen rL).filter P).length ≤ 2 ^ rL := by
      simpa only [Nat.one_mul] using hopt_spec
    have hexp := blockCount_expMoment_ub P rL s hopt'
    exact (Nat.mul_le_mul_left (18 ^ s) hle).trans hexp

private theorem ip2Gap_cheb_comp (P : Word → Bool) (rL cNum sNum den : Nat)
    (hlt : sNum < cNum) (hden : 0 < den)
    (hK : cNum * 2 ^ rL ≤ den * ((wordsOfLen rL).filter P).length) :
    let t := 24 * den * den
    let thr := 12 * den * (cNum + sNum)
    2 * 2 ^ (t * rL) ≤ 3 * ((wordsOfLen (t * rL)).filter fun rs =>
      decide (thr ≤ blockCount P rL t rs)).length := by
  intro t thr
  let K := ((wordsOfLen rL).filter P).length
  let gap := 12 * den * 2 ^ rL
  have hcheb := chebyshev_block_tail P rL t gap
  have hbad_imp : ((wordsOfLen (t * rL)).filter fun rs =>
      !decide (thr ≤ blockCount P rL t rs)).length ≤
      ((wordsOfLen (t * rL)).filter fun rs =>
        decide (gap ≤ Int.natAbs ((blockCount P rL t rs : Int) * (2 ^ rL : Int) -
          ((t * K : Nat) : Int)))).length := by
    refine filter_length_le_of_imp _ _ _ fun rs _ hrs => ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le, decide_eq_true_eq] at hrs ⊢
    have h1 : thr * den + 12 * den * den ≤ t * cNum := by
      have hsum : cNum + sNum + 1 ≤ 2 * cNum := by omega
      calc thr * den + 12 * den * den
          = 12 * den * den * (cNum + sNum + 1) := by dsimp [thr]; ring
        _ ≤ 12 * den * den * (2 * cNum) := Nat.mul_le_mul_left _ hsum
        _ = t * cNum := by dsimp [t]; ring
    have hbc_mul : blockCount P rL t rs * (2 ^ rL * den) ≤ thr * (2 ^ rL * den) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hrs)
    have h3 : (blockCount P rL t rs * 2 ^ rL) * den + 12 * den * den * 2 ^ rL ≤
        (t * K) * den := by
      calc (blockCount P rL t rs * 2 ^ rL) * den + 12 * den * den * 2 ^ rL
          = blockCount P rL t rs * (2 ^ rL * den) + 12 * den * den * 2 ^ rL := by ring
        _ ≤ thr * (2 ^ rL * den) + 12 * den * den * 2 ^ rL := Nat.add_le_add_right hbc_mul _
        _ = (thr * den + 12 * den * den) * 2 ^ rL := by ring
        _ ≤ (t * cNum) * 2 ^ rL := Nat.mul_le_mul_right _ h1
        _ = t * (cNum * 2 ^ rL) := by ring
        _ ≤ t * (den * K) := Nat.mul_le_mul_left t hK
        _ = (t * K) * den := by ring
    have h4 : blockCount P rL t rs * 2 ^ rL + gap ≤ t * K := by
      have hmul : (blockCount P rL t rs * 2 ^ rL + gap) * den ≤ (t * K) * den := by
        calc (blockCount P rL t rs * 2 ^ rL + gap) * den
            = (blockCount P rL t rs * 2 ^ rL) * den + 12 * den * den * 2 ^ rL := by
              dsimp [gap]; ring
          _ ≤ (t * K) * den := h3
      exact Nat.le_of_mul_le_mul_right hmul hden
    let a := blockCount P rL t rs * 2 ^ rL
    let b := t * K
    have hcast : (blockCount P rL t rs : Int) * (2 ^ rL : Int) - ((t * K : Nat) : Int) =
        (a : Int) - (b : Int) := by
      dsimp [a, b]
    rw [hcast]
    change a + gap ≤ b at h4
    omega
  have h24 : 24 * ((wordsOfLen (t * rL)).filter fun rs =>
      !decide (thr ≤ blockCount P rL t rs)).length ≤ 2 ^ (t * rL) := by
    have hscale : (24 * den ^ 2 * (2 ^ rL) ^ 2) *
        (24 * ((wordsOfLen (t * rL)).filter fun rs => !decide (thr ≤ blockCount P rL t rs)).length) ≤
        (24 * den ^ 2 * (2 ^ rL) ^ 2) * 2 ^ (t * rL) := by
      calc (24 * den ^ 2 * (2 ^ rL) ^ 2) *
            (24 * ((wordsOfLen (t * rL)).filter fun rs =>
              !decide (thr ≤ blockCount P rL t rs)).length)
          = 4 * gap ^ 2 * ((wordsOfLen (t * rL)).filter fun rs =>
              !decide (thr ≤ blockCount P rL t rs)).length := by dsimp [gap]; ring
        _ ≤ 4 * gap ^ 2 * ((wordsOfLen (t * rL)).filter fun rs =>
              decide (gap ≤ Int.natAbs ((blockCount P rL t rs : Int) * (2 ^ rL : Int) -
                ((t * K : Nat) : Int)))).length := Nat.mul_le_mul_left _ hbad_imp
        _ ≤ t * (2 ^ rL) ^ (t + 2) := hcheb
        _ = (24 * den ^ 2 * (2 ^ rL) ^ 2) * 2 ^ (t * rL) := by
            dsimp [t]
            rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm rL]
            ring
    have hpos : 0 < 24 * den ^ 2 * (2 ^ rL) ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_left hscale hpos
  let Q : Word → Bool := fun rs => decide (thr ≤ blockCount P rL t rs)
  let nNeg := ((wordsOfLen (t * rL)).filter fun rs => !Q rs).length
  let nPos := ((wordsOfLen (t * rL)).filter Q).length
  have hpart : nNeg + nPos = 2 ^ (t * rL) := by
    simpa [nNeg, nPos, Q, wordsOfLen_length] using filter_neg_add_pos (wordsOfLen (t * rL)) Q
  change 24 * nNeg ≤ 2 ^ (t * rL) at h24
  change 2 * 2 ^ (t * rL) ≤ 3 * nPos
  omega

private theorem ip2Gap_cheb_sound (P : Word → Bool) (rL cNum sNum den : Nat)
    (hlt : sNum < cNum) (hden : 0 < den)
    (hK : den * ((wordsOfLen rL).filter P).length ≤ sNum * 2 ^ rL) :
    let t := 24 * den * den
    let thr := 12 * den * (cNum + sNum)
    3 * ((wordsOfLen (t * rL)).filter fun rs =>
      decide (thr ≤ blockCount P rL t rs)).length ≤ 2 ^ (t * rL) := by
  intro t thr
  let K := ((wordsOfLen rL).filter P).length
  let gap := 12 * den * 2 ^ rL
  have hcheb := chebyshev_block_tail P rL t gap
  have hbad_imp : ((wordsOfLen (t * rL)).filter fun rs =>
      decide (thr ≤ blockCount P rL t rs)).length ≤
      ((wordsOfLen (t * rL)).filter fun rs =>
        decide (gap ≤ Int.natAbs ((blockCount P rL t rs : Int) * (2 ^ rL : Int) -
          ((t * K : Nat) : Int)))).length := by
    refine filter_length_le_of_imp _ _ _ fun rs _ hrs => ?_
    simp only [decide_eq_true_eq] at hrs ⊢
    have h1 : t * sNum + 12 * den * den ≤ thr * den := by
      have hsum : 2 * sNum + 1 ≤ cNum + sNum := by omega
      calc t * sNum + 12 * den * den
          = 12 * den * den * (2 * sNum + 1) := by dsimp [t]; ring
        _ ≤ 12 * den * den * (cNum + sNum) := Nat.mul_le_mul_left _ hsum
        _ = thr * den := by dsimp [thr]; ring
    have h3 : (t * K) * den + 12 * den * den * 2 ^ rL ≤
        (blockCount P rL t rs * 2 ^ rL) * den := by
      calc (t * K) * den + 12 * den * den * 2 ^ rL
          = t * (den * K) + 12 * den * den * 2 ^ rL := by ring
        _ ≤ t * (sNum * 2 ^ rL) + 12 * den * den * 2 ^ rL := by gcongr
        _ = (t * sNum + 12 * den * den) * 2 ^ rL := by ring
        _ ≤ (thr * den) * 2 ^ rL := Nat.mul_le_mul_right _ h1
        _ = thr * (2 ^ rL * den) := by ring
        _ ≤ blockCount P rL t rs * (2 ^ rL * den) := Nat.mul_le_mul_right _ hrs
        _ = (blockCount P rL t rs * 2 ^ rL) * den := by ring
    have h4 : t * K + gap ≤ blockCount P rL t rs * 2 ^ rL := by
      have hmul : (t * K + gap) * den ≤ (blockCount P rL t rs * 2 ^ rL) * den := by
        calc (t * K + gap) * den
            = (t * K) * den + 12 * den * den * 2 ^ rL := by dsimp [gap]; ring
          _ ≤ (blockCount P rL t rs * 2 ^ rL) * den := h3
      exact Nat.le_of_mul_le_mul_right hmul hden
    let a := blockCount P rL t rs * 2 ^ rL
    let b := t * K
    have hcast : (blockCount P rL t rs : Int) * (2 ^ rL : Int) - ((t * K : Nat) : Int) =
        (a : Int) - (b : Int) := by
      dsimp [a, b]
    rw [hcast]
    change b + gap ≤ a at h4
    omega
  have h24 : 24 * ((wordsOfLen (t * rL)).filter fun rs =>
      decide (thr ≤ blockCount P rL t rs)).length ≤ 2 ^ (t * rL) := by
    have hscale : (24 * den ^ 2 * (2 ^ rL) ^ 2) *
        (24 * ((wordsOfLen (t * rL)).filter fun rs => decide (thr ≤ blockCount P rL t rs)).length) ≤
        (24 * den ^ 2 * (2 ^ rL) ^ 2) * 2 ^ (t * rL) := by
      calc (24 * den ^ 2 * (2 ^ rL) ^ 2) *
            (24 * ((wordsOfLen (t * rL)).filter fun rs =>
              decide (thr ≤ blockCount P rL t rs)).length)
          = 4 * gap ^ 2 * ((wordsOfLen (t * rL)).filter fun rs =>
              decide (thr ≤ blockCount P rL t rs)).length := by dsimp [gap]; ring
        _ ≤ 4 * gap ^ 2 * ((wordsOfLen (t * rL)).filter fun rs =>
              decide (gap ≤ Int.natAbs ((blockCount P rL t rs : Int) * (2 ^ rL : Int) -
                ((t * K : Nat) : Int)))).length := Nat.mul_le_mul_left _ hbad_imp
        _ ≤ t * (2 ^ rL) ^ (t + 2) := hcheb
        _ = (24 * den ^ 2 * (2 ^ rL) ^ 2) * 2 ^ (t * rL) := by
            dsimp [t]
            rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm rL]
            ring
    have hpos : 0 < 24 * den ^ 2 * (2 ^ rL) ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_left hscale hpos
  omega

/-- Constant-factor parallel amplification collapses any nontrivial `PrivateIP2Gap`
threshold gap (`sNum < cNum`) to standard `PrivateIP2` (`2/3` vs `1/3`). -/
theorem ip2Gap_amplify_to_ip2 {L : Word → Bool} {cNum sNum den : Nat}
    (hlt : sNum < cNum) (hden : 0 < den)
    (hGap : PrivateIP2Gap L cNum sNum den) : PrivateIP2 L := by
  rcases hGap with ⟨msgFn, V, ca, ka, cRho, kRho, cw, kw, adv, hmsg, hV, hadv, hspec⟩
  let t : Nat := 24 * den * den
  let thr : Nat := 12 * den * (cNum + sNum)
  let tFn : Word → Word := fun _ => List.replicate t true
  let thrFn : Word → Word := fun _ => List.replicate thr true
  have htFn : CorePolyTimeFn tFn := core_const _
  have hthrFn : CorePolyTimeFn thrFn := core_const _
  refine ⟨_, _, ca, ka, t * cRho, kRho, t * (4 * cw + 9), kw, adv,
    ip2_msg_wrapper_bmp msgFn hmsg cRho kRho htFn,
    ip2_verif_wrapper_bmp V hV cRho kRho cw kw htFn hthrFn, hadv, fun x => ?_⟩
  dsimp only
  let rL := cRho * (x.length + 1) ^ kRho
  let mw := cw * (x.length + 1) ^ kw
  let msgFn' : Word → Word := fun u =>
    sndWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
      (fun st k => ip2MsgFoldStep msgFn cRho kRho (pairWord (fstWord u) [])
        (List.replicate k true) st)
      (pairWord (sndWord u) []))
  let V' : Word → Word := fun u =>
    [unaryLe (thrFn (fstWord (fstWord u)))
      (fstWord ((List.range (tFn (fstWord (fstWord u))).length).foldl
        (fun st k => ip2FoldStep V cRho kRho cw kw u (List.replicate k true) st)
        (pairWord [] (sndWord u))))]
  have ht_eq : (tFn x).length = t := List.length_replicate
  have hthr_eq : (thrFn x).length = thr := List.length_replicate
  have hr_eq : (tFn x).length * rL = (t * cRho) * (x.length + 1) ^ kRho := by
    rw [ht_eq]; dsimp [rL]; ring
  have hmw : (tFn x).length * (4 * mw + 9) ≤ (t * (4 * cw + 9)) * (x.length + 1) ^ kw := by
    have h1 : 1 ≤ (x.length + 1) ^ kw := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [ht_eq]; dsimp [mw]
    calc t * (4 * (cw * (x.length + 1) ^ kw) + 9)
        ≤ t * ((4 * cw + 9) * (x.length + 1) ^ kw) := by gcongr; linarith
      _ = (t * (4 * cw + 9)) * (x.length + 1) ^ kw := by ring
  have hprob := ip2_parallel_prob_bounds msgFn V cRho kRho cw kw tFn thrFn x (adv x.length)
  dsimp only at hprob
  change (∀ P : Word → Word, (∀ m, (P m).length ≤ mw) →
      ∃ wFn' : Word → Word, (∀ m, (wFn' m).length ≤ (tFn x).length * (4 * mw + 9)) ∧
        ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
          decide ((thrFn x).length ≤ blockCount (fun r => decide (V (pairWord (pairWord x (adv x.length))
            (pairWord r (P (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
            rL (tFn x).length rs)).length ≤
        ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
          decide (V' (pairWord (pairWord x (adv x.length))
            (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true])).length) ∧
    (∀ wFn' : Word → Word,
      ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
        decide (V' (pairWord (pairWord x (adv x.length))
          (pairWord rs (wFn' (msgFn' (pairWord (pairWord x (adv x.length)) rs))))) = [true])).length ≤
      ((wordsOfLen ((tFn x).length * rL)).filter fun rs =>
        decide ((thrFn x).length ≤ blockCount (fun r => decide (V (pairWord (pairWord x (adv x.length)) (pairWord r
          (ip2BestW msgFn V x (adv x.length) rL mw (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
          rL (tFn x).length rs)).length) at hprob
  constructor
  · intro hLx
    obtain ⟨wFn, hwFn, hgood⟩ := (hspec x).1 hLx
    obtain ⟨wFn', hwFn', hle⟩ := hprob.1 wFn hwFn
    refine ⟨wFn', fun m => (hwFn' m).trans hmw, ?_⟩
    rw [← hr_eq, ht_eq]
    rw [ht_eq, hthr_eq] at hle
    have hcomp := ip2Gap_cheb_comp
      (fun r => decide (V (pairWord (pairWord x (adv x.length))
        (pairWord r (wFn (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
      rL cNum sNum den hlt hden hgood
    dsimp only at hcomp
    exact hcomp.trans (Nat.mul_le_mul_left 3 hle)
  · intro hLx wFn' _
    rw [← hr_eq, ht_eq]
    have hle := hprob.2 wFn'
    rw [ht_eq, hthr_eq] at hle
    let optW := ip2BestW msgFn V x (adv x.length) rL mw
    have hopt := (hspec x).2 hLx optW (fun m => ip2BestW_len _ _ _ _ _ _ m)
    have hsound := ip2Gap_cheb_sound
      (fun r => decide (V (pairWord (pairWord x (adv x.length))
        (pairWord r (optW (msgFn (pairWord (pairWord x (adv x.length)) r))))) = [true]))
      rL cNum sNum den hlt hden hopt
    dsimp only at hsound
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_left 3 hle).trans hsound


end GoldwasserSipserAndBT

end PNP.BogdanovTrevisanAMDerandCore
