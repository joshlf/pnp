/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedAK06OracleSPPLownessTheorem
import PNP.ClockedFL93ATISPToIPTheorem
import PNP.ClockedCF91PSpaceEquivTheorem
import PNP.ClockedBF99ProbabilisticOracleRepair
import PNP.Ko83WeakPSelectiveAndAdviceCore
import PNP.LudwigHalmanSSGSubexpAndWitnessAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clocked Complexity Class Soundness Repair — Stage 2 Unified Atlas

This atlas module (with zero direct `Mathlib` imports) unifies the additive legacy refutations,
physical clocked `BinaryMachine` repairs, countable anti-collapse separations, inhabitedness
witnesses, and re-anchored flagship theorems of the Stage 2 complexity-class families, and anchors
them to four Peano-free complexity-theoretic barriers plus one isolated `Peano`-consistency
capstone:

1. **Arvind–Kurur (*Inform. Comput.* `doi:10.1016/j.ic.2006.02.002`) and Fenner–Fortnow–Kurtz
   (*J. Comput. System Sci.* `doi:10.1016/s0022-0000(05)80024-8`):** unclocked `GapP` witness
   families collapse `SPP`, `PP`, and `PH` onto all predicates; the clocked repair places Graph
   Isomorphism in `InClockedSPP`, proves `SPP`-lowness for `SPP` and `PP`, and exhibits a language
   outside `PP`, `SPP`, `C=P`, and `⊕P`.
2. **Goldreich–Zuckerman (`doi:10.1007/978-3-642-22670-0_6`):** unclocked `BPP`, `RP`, and `MA`
   collapse; the clocked repair proves `MA ⊆ Σ₂ᵖ ∩ Π₂ᵖ`, inhabitation, and countable
   anti-collapse.
3. **Fortnow–Lund (*Theoret. Comput. Sci.* `doi:10.1016/0304-3975(93)90210-k`) and Ruzzo
   (*J. Comput. System Sci.* `doi:10.1016/0022-0000(81)90038-6`):** unclocked public-coin `IP`,
   `ATISP`, and `NC` collapse; the clocked repair proves countable anti-collapse for
   `InClockedPublicCoinIP`, `InClockedATISP`, `InClockedNC`, and `InClockedRuzzoNCk`, together with
   the compiled inclusions `NC^k ⊆ IP` for both tape and Ruzzo machines.
4. **Cai–Furst (*Int. J. Found. Comput. Sci.* `doi:10.1142/s0129054191000054`):** unclocked
   `PSPACE` and constant-width bottleneck classes collapse; the clocked repair proves
   `InClockedPSPACE = InClockedUniformPermBottleneck 5`, `TQBF ∈ InClockedPSPACE`, and
   anti-collapse.
5. **Buhrman–Fortnow (`doi:10.1007/3-540-49116-3_9`):** unclocked oracle `P` and `BPP` collapse;
   the clocked repair proves an oracle separating `BPP` from `RP ∪ coRP` and anti-collapse.
6. **Karpinski–Verbeek (*Inform. Comput.* `doi:10.1016/0890-5401(87)90057-5`):** the unguarded
   diagonal hypothesis is uninhabitable; the clocked repair exhibits a constant-space Monte Carlo
   witness language.
7. **Ko (*J. Comput. System Sci.* `doi:10.1016/0022-0000(83)90013-2`):** unconstrained selectors
   and advice evaluators make every language P-selective and in `P/poly`; the clocked repair
   (`ClockedIsPSelective`, `InClockedPPoly`) proves clocked `P-Sel ⊆ P/poly`, inhabitation, and a
   diagonal language that is not clocked P-selective.
8. **Ludwig (*Inform. Comput.* `doi:10.1006/inco.1995.1035`):** the legacy `SSGInPOpen` lets the
   instance encoder compute the answer bit, so it holds outright; the repair `ClockedSSGInPOpen`
   pins the computable encoding `encBinarySSG` and stays open.

The four Peano-free barriers (Relativization, Algebrization, Natural Proofs, and `V⁰ ⊊ VTC⁰`
bounded-arithmetic witnessing) are restated verbatim, and the single `Peano`-consistency
hypothesis is confined to `clocked_stage2_peano_grand_synthesis`.
-/

namespace PNP.ClockedClassSoundnessRepairStage2Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord encodeWordList
    encodeWordList_length_le listSearchRaw listSearchRaw_spec)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn BMPolyTimeBoolFn2 core_const core_fst core_snd core_pair core_eq core_comp core_iteBool
    core_isNil_of core_tailW_of corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_listSearch)
open PNP.ClockedAlternationCore (bmEvaluate InBM_Sigma2 InBM_Pi2)
open PNP.ClockedGZ97AndFL93InteractiveRepair
  (bmEvaluate_bool_iff_core InBM_BPP InBM_RP InBM_MA InBM_ZPPNP)
open PNP.ClockedAK06GapPAndSPPLownessRepair
  (InClockedSPP InClockedPP InClockedCEqP InClockedParityP GraphIsomorphismWord)
open PNP.ClockedAK06OracleSPPLownessTheorem (InClockedSPP_Oracle InClockedPP_Oracle)
open PNP.ClockedFL93InteractiveAndATISPRepair (InClockedATISP InClockedNC InClockedRuzzoNCk)
open PNP.ClockedFL93PublicCoinIPTheorem (InClockedPublicCoinIP InClockedPublicCoinIP_Perfect)
open PNP.FL93InteractiveAlternationTheorem (logLen)
open PNP.ClockedCF91BF99AndKV87SpaceRepair (InClockedPSPACE InClockedUniformPermBottleneck)
open PNP.ClockedBF99ProbabilisticOracleRepair (InClockedBPP InClockedRP InClockedCoRP)
open PNP.Ko83SelfReducibilityCore (PolyBound)
open PNP.Ko83WeakPSelectiveAndAdviceCore
  (PSelector IsPSelective InConcretePPoly evalDomAdvice ko83AdviceSet ko83_tournament_advice_lemma)
open PNP.CondonSSGStoppingContractionCore (SimpleStochasticGame SSGNodeKind SSGTarget)
open PNP.CondonHoffmanKarpNPCoNPTheorem (MaxStrat MinStrat valPairQ)
open PNP.LudwigHalmanSSGSubexpAndWitnessAtlas (SSGInPOpen)
open PNP.OracleTapeMachine (evalCode)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)

/-! ## Section 1: Companion Legacy Refutations (`Ko83` Advice and `SSGInPOpen`) -/

section CompanionLegacyRefutations

/-- **Unclocked Ko Collapse (`ko83_unclocked_pSel_and_pPoly_collapse_all`):**
Because `PSelector.sel` and `PolyAdviceWitness.evalAdv` are unconstrained Lean functions, every
language `A` is P-selective (via `sel x y := if A x then x else y`) and carries concrete
polynomial advice (via `evalAdv _ _ x := A x` with empty advice strings). -/
theorem ko83_unclocked_pSel_and_pPoly_collapse_all (A : Word → Bool) :
    IsPSelective A ∧ InConcretePPoly A :=
  ⟨⟨{ sel := fun x y => if A x then x else y
      choice := fun x y => by
        show (if A x then x else y) = x ∨ (if A x then x else y) = y
        by_cases hx : A x = true
        · exact Or.inl (ite_eq_left hx)
        · exact Or.inr (ite_eq_right hx)
      sound := fun x y h => by
        show A (if A x then x else y) = true
        by_cases hx : A x = true
        · rw [ite_eq_left hx]; exact hx
        · rw [ite_eq_right hx]; exact h.resolve_left hx }⟩,
   ⟨{ evalAdv := fun _ _ x => A x
      adviceBound := ⟨0, 0⟩
      advice := fun _ => []
      advice_length_le := fun _ => Nat.zero_le _
      correct := fun _ _ _ => rfl }⟩⟩

/-- Saddle-point predicate for the strategy pair `p` at the fixed initial vertex `v₀`. -/
def SSGSaddleAt {n : ℕ} (G : SimpleStochasticGame n) (β : ℚ) (v₀ : Fin n)
    (p : MaxStrat n × MinStrat n) : Prop :=
  ∀ σ τ, valPairQ G β σ p.2 v₀ ≤ valPairQ G β p.1 p.2 v₀ ∧ valPairQ G β p.1 p.2 v₀ ≤ valPairQ G β p.1 τ v₀

/-- Any two saddle points at the same vertex `v₀` have the same value. -/
theorem ssgSaddleAt_value_eq {n : ℕ} {G : SimpleStochasticGame n} {β : ℚ} {v₀ : Fin n}
    {p q : MaxStrat n × MinStrat n} (hp : SSGSaddleAt G β v₀ p) (hq : SSGSaddleAt G β v₀ q) :
    valPairQ G β p.1 p.2 v₀ = valPairQ G β q.1 q.2 v₀ :=
  le_antisymm (le_trans (hp q.1 q.2).2 (hq p.1 p.2).1) (le_trans (hq p.1 p.2).2 (hp q.1 q.2).1)

/-- Classical encoder storing the saddle-point answer bit directly in the instance word (used
only to exhibit the legacy collapse of `SSGInPOpen`). -/
noncomputable def ssgOracleEnc {n : ℕ} (G : SimpleStochasticGame n) (β : ℚ) (v₀ : Fin n) : List Bool :=
  open Classical in
  if h : ∃ p, SSGSaddleAt G β v₀ p then [decide ((1 : ℚ) / 2 ≤ valPairQ G β h.choose.1 h.choose.2 v₀)]
  else [false]

/-- **Legacy `SSGInPOpen` Holds Outright (`ludwig_halman_unclocked_ssgInPOpen_holds`):**
Since `SSGInPOpen` quantifies existentially over the instance encoder, the classical encoder
`ssgOracleEnc` writes the answer bit, and the one-state machine `[[(0, 0), (0, 0), (0, 0)]]`
reads it back in one transition. Hence the legacy predicate carries no algorithmic content. -/
theorem ludwig_halman_unclocked_ssgInPOpen_holds : SSGInPOpen := by
  refine ⟨fun G β v₀ => ssgOracleEnc G β v₀, [[(0, 0), (0, 0), (0, 0)]], 1, 0, ?_⟩
  intro n G β _ _ v₀ σStar τStar hsad
  have hsad' : SSGSaddleAt G β v₀ (σStar, τStar) := hsad
  have hex : ∃ p, SSGSaddleAt G β v₀ p := ⟨_, hsad'⟩
  have hval := ssgSaddleAt_value_eq hex.choose_spec hsad'
  have henc : ssgOracleEnc G β v₀ = [decide ((1 : ℚ) / 2 ≤ valPairQ G β σStar τStar v₀)] := by
    unfold ssgOracleEnc; rw [dite_eq_left hex, hval]
  show PNP.BinaryMachine.evaluate _ (ssgOracleEnc G β v₀) 1 = _
  rw [henc]
  cases decide ((1 : ℚ) / 2 ≤ valPairQ G β σStar τStar v₀) <;> decide

end CompanionLegacyRefutations

/-! ## Section 2: Clocked Ko Selectors and Clocked Polynomial Advice -/

section ClockedKo83

/-- **Clocked P-selectivity (`ClockedIsPSelective`):** `A` has a selector whose pick bit
`f (pairWord x y)` (choose `x` iff `true`) is computed by a total physical `BinaryMachine` program
within `ct * (|z| + 2) ^ kt` transitions, and the induced selector is sound for `A`. -/
def ClockedIsPSelective (A : Word → Bool) : Prop :=
  ∃ (prog : PNP.BinaryMachine.Program) (ct kt : ℕ) (f : Word → Bool),
    (∀ z : Word, bmEvaluate prog z (ct * (z.length + 2) ^ kt) = some (f z)) ∧
    ∀ x y : Word, (A x = true ∨ A y = true) → A (if f (pairWord x y) then x else y) = true

/-- **Clocked polynomial advice (`InClockedPPoly`):** `A` is decided by a uniform
polynomial-time `BinaryMachine` predicate `D` on `pairWord x a` whose advice `a = advice |x|` has
length at most `bound.eval |x|`. -/
def InClockedPPoly (A : Word → Bool) : Prop :=
  ∃ (D : Word → Word → Bool) (bound : PolyBound) (advice : ℕ → Word),
    BMPolyTimeBoolFn2 D ∧ (∀ n, (advice n).length ≤ bound.eval n) ∧ ∀ x, D x (advice x.length) = A x

/-- The P-selector induced by a pick bit `f` whose selector is sound for `A`. -/
def ko83PickSelector {A : Word → Bool} (f : Word → Bool)
    (hsound : ∀ x y : Word, (A x = true ∨ A y = true) → A (if f (pairWord x y) then x else y) = true) :
    PSelector A where
  sel a b := if f (pairWord a b) then a else b
  choice a b := by
    by_cases h : f (pairWord a b) = true
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  sound := hsound

/-- Dominating-set membership test induced by the pick bit `f`: accepts `x` against witness `d`
iff `x = d`, the selector picks `x` from `(x, d)`, or it picks `x` from `(d, x)`. -/
def ko83ClockedOk (f : Word → Bool) (x d : Word) : Bool :=
  if x == d then true else if f (pairWord x d) then true else if f (pairWord d x) then false else true

/-- Advice decider: searches the encoded dominating-set list `a` for a witness accepting `x`. -/
def ko83ClockedDecide (f : Word → Bool) (x a : Word) : Bool :=
  if (listSearchRaw (ko83ClockedOk f) (fun _ _ => [true]) a x).tail.isEmpty then false else true

private theorem ko83ClockedOk_eq (f : Word → Bool) (x d : Word) :
    ko83ClockedOk f x d = (decide (x = d) || decide ((if f (pairWord x d) then x else d) = x) ||
      decide ((if f (pairWord d x) then d else x) = x)) := by
  unfold ko83ClockedOk
  by_cases hxd : x = d
  · subst hxd; simp
  · have hdx : d ≠ x := fun h => hxd h.symm
    cases f (pairWord x d) <;> cases f (pairWord d x) <;> simp [hxd, hdx]

private theorem ko83ClockedDecide_spec (f : Word → Bool) (x : Word) (ws : List Word) :
    ko83ClockedDecide f x (encodeWordList ws) =
      evalDomAdvice (fun a b => if f (pairWord a b) then a else b) ws x := by
  have hany : evalDomAdvice (fun a b => if f (pairWord a b) then a else b) ws x =
      ws.any (ko83ClockedOk f x) := by
    unfold evalDomAdvice; congr 1; funext d; exact (ko83ClockedOk_eq f x d).symm
  rw [hany]
  unfold ko83ClockedDecide
  rw [listSearchRaw_spec]
  cases hfind : ws.find? (ko83ClockedOk f x) with
  | none => exact (List.any_eq_false.mpr fun d hd => List.find?_eq_none.mp hfind d hd).symm
  | some w =>
    exact (List.any_eq_true.mpr ⟨w, List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩).symm

private theorem core_ko83ClockedDecide {f : Word → Bool} (hf : CorePolyTimeFn (fun z => [f z])) :
    CorePolyTimeFn (fun z => [ko83ClockedDecide f (fstWord z) (sndWord z)]) := by
  have hxd : CorePolyTimeFn (fun z => [f (pairWord (fstWord z) (sndWord z))]) :=
    core_comp hf (core_pair core_fst core_snd)
  have hdx : CorePolyTimeFn (fun z => [f (pairWord (sndWord z) (fstWord z))]) :=
    core_comp hf (core_pair core_snd core_fst)
  have hok : CorePolyTimeFn (fun z => [ko83ClockedOk f (fstWord z) (sndWord z)]) :=
    (core_iteBool (core_eq core_fst core_snd) (core_const [true]) (core_iteBool hxd (core_const [true])
      (core_iteBool hdx (core_const [false]) (core_const [true])))).of_eq fun z => by
        unfold ko83ClockedOk; split_ifs <;> rfl
  have hsearch : CorePolyTimeFn
      (fun z => listSearchRaw (ko83ClockedOk f) (fun _ _ => [true]) (fstWord z) (sndWord z)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr
      (bmPolyTimeFn_listSearch (ok := ko83ClockedOk f) (ans := fun _ _ => [true])
        ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hok) ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true])))
  have hswap : CorePolyTimeFn
      (fun z => listSearchRaw (ko83ClockedOk f) (fun _ _ => [true]) (sndWord z) (fstWord z)) :=
    (core_comp hsearch (core_pair core_snd core_fst)).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteBool (core_isNil_of (core_tailW_of hswap)) (core_const [false]) (core_const [true])).of_eq
    fun z => by unfold ko83ClockedDecide; split_ifs <;> rfl

private theorem ko83_advice_poly_le (n : ℕ) : (n + 1) * (2 * n + 1) ≤ PolyBound.eval ⟨3, 7⟩ n := by
  show (n + 1) * (2 * n + 1) ≤ n ^ 3 + 7
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · have h3 : 4 * (n * n) ≤ n ^ 3 :=
      calc 4 * (n * n) = (n * n) * 4 := Nat.mul_comm _ _
        _ ≤ (n * n) * n := Nat.mul_le_mul_left _ h
        _ = n ^ 3 := by ring
    nlinarith [h3, h]

/-- **Clocked Ko `P-Sel ⊆ P/poly` (`clocked_ko83_pSel_in_pPoly`):** Every clocked P-selective
language has clocked polynomial advice: the advice for length `n` is the encoded Ko tournament
dominating set `encodeWordList (ko83AdviceSet p n)` (at most `n + 1` words of length `n`), and the
uniform decider `ko83ClockedDecide` is a physical polynomial-time `BinaryMachine` list search. -/
theorem clocked_ko83_pSel_in_pPoly {A : Word → Bool} (hA : ClockedIsPSelective A) : InClockedPPoly A := by
  obtain ⟨prog, ct, kt, f, hf, hsound⟩ := hA
  have hcore : CorePolyTimeFn (fun z => [f z]) := (bmEvaluate_bool_iff_core f).mp ⟨prog, ct, kt, hf⟩
  let p : PSelector A := ko83PickSelector f hsound
  refine ⟨ko83ClockedDecide f, ⟨3, 7⟩, fun n => encodeWordList (ko83AdviceSet p n),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_ko83ClockedDecide hcore), fun n => ?_, fun x => ?_⟩
  · have h := ko83_tournament_advice_lemma p n
    exact le_trans (encodeWordList_length_le n _ fun d hd => le_of_eq (h.1 d hd).1)
      (le_trans (Nat.mul_le_mul_right _ h.2.1) (ko83_advice_poly_le n))
  · show ko83ClockedDecide f x (encodeWordList (ko83AdviceSet p x.length)) = A x
    rw [ko83ClockedDecide_spec]
    exact (ko83_tournament_advice_lemma p x.length).2.2.2.1 x rfl

/-- **Clocked Ko Inhabitation (`clocked_ko83_constFalse_inhabited`):** the constant-`false`
language is clocked P-selective and has clocked polynomial advice. -/
theorem clocked_ko83_constFalse_inhabited :
    ClockedIsPSelective (fun _ => false) ∧ InClockedPPoly (fun _ => false) := by
  obtain ⟨prog, ct, kt, hp⟩ := (bmEvaluate_bool_iff_core (fun _ => false)).mpr (core_const [false])
  exact ⟨⟨prog, ct, kt, fun _ => false, hp, fun _ _ h => by simp at h⟩,
    ⟨fun _ _ => false, ⟨0, 0⟩, fun _ => [], (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [false]),
      fun _ => Nat.zero_le _, fun _ => rfl⟩⟩

/-- Diagonal pick bit of the selector code `(prog, ct, kt)` on the pair
`(0 :: 0^k, 1 :: 1^k)`. -/
def ko83DiagBit (prog : PNP.BinaryMachine.Program) (ct kt k : ℕ) : Bool :=
  decide (bmEvaluate prog (pairWord (false :: List.replicate k false) (true :: List.replicate k true))
    (ct * ((pairWord (false :: List.replicate k false) (true :: List.replicate k true)).length + 2) ^ kt) =
      some true)

/-- Diagonal language: on `b :: rest` with `rest = b^k`, it decodes the selector code `k` and
rejects exactly the word that code picks from `(0 :: 0^k, 1 :: 1^k)`. -/
def ko83DiagLang : Word → Bool
  | [] => false
  | b :: rest =>
    match Encodable.decode (α := PNP.BinaryMachine.Program × ℕ × ℕ) rest.length with
    | none => false
    | some (prog, ct, kt) =>
      (rest == List.replicate rest.length b) && (b == ko83DiagBit prog ct kt rest.length)

/-- **Clocked Ko Anti-Collapse (`clocked_ko83_pSel_anti_collapse`):** the diagonal language
`ko83DiagLang` is not clocked P-selective, refuting the legacy collapse
`ko83_unclocked_pSel_and_pPoly_collapse_all` for the clocked class. -/
theorem clocked_ko83_pSel_anti_collapse : ¬ ClockedIsPSelective ko83DiagLang := by
  rintro ⟨prog, ct, kt, f, hf, hsound⟩
  let k := Encodable.encode (prog, ct, kt)
  have hdec : Encodable.decode (α := PNP.BinaryMachine.Program × ℕ × ℕ) k = some (prog, ct, kt) :=
    Encodable.encodek _
  have hbit : ko83DiagBit prog ct kt k =
      f (pairWord (false :: List.replicate k false) (true :: List.replicate k true)) := by
    unfold ko83DiagBit; rw [hf]; cases f _ <;> rfl
  have hx0 : ko83DiagLang (false :: List.replicate k false) = !ko83DiagBit prog ct kt k := by
    simp only [ko83DiagLang, List.length_replicate, hdec, beq_self_eq_true, Bool.true_and]
    cases ko83DiagBit prog ct kt k <;> rfl
  have hy0 : ko83DiagLang (true :: List.replicate k true) = ko83DiagBit prog ct kt k := by
    simp only [ko83DiagLang, List.length_replicate, hdec, beq_self_eq_true, Bool.true_and]
    cases ko83DiagBit prog ct kt k <;> rfl
  have h := hsound (false :: List.replicate k false) (true :: List.replicate k true)
  rw [hbit] at hx0 hy0
  clear hsound hf hbit hdec
  cases hfz : f (pairWord (false :: List.replicate k false) (true :: List.replicate k true)) <;>
    simp_all

/-- **Clocked-to-Legacy Ko Bridges (`clocked_ko83_to_legacy`):** clocked P-selectivity implies
legacy P-selectivity, and clocked polynomial advice implies legacy concrete polynomial advice. -/
theorem clocked_ko83_to_legacy {A : Word → Bool} :
    (ClockedIsPSelective A → IsPSelective A) ∧ (InClockedPPoly A → InConcretePPoly A) :=
  ⟨fun ⟨_, _, _, f, _, hsound⟩ => ⟨ko83PickSelector f hsound⟩,
   fun ⟨D, bound, advice, _, hlen, hcorr⟩ =>
    ⟨{ evalAdv := fun _ a x => D x a
       adviceBound := bound
       advice := advice
       advice_length_le := hlen
       correct := fun _ x hx => by subst hx; exact hcorr x }⟩⟩

end ClockedKo83

/-! ## Section 3: Pinned Binary Encoding for Simple Stochastic Games (`ClockedSSGInPOpen`) -/

section PinnedSSGEncoding

/-- Unary encoding `1^k` of a natural number `k`. -/
def ssgUnary (k : ℕ) : Word := List.replicate k true

/-- Two-bit encoding of a vertex kind (`max ↦ 00`, `min ↦ 01`, `avg ↦ 10`). -/
def encSSGNodeKind : SSGNodeKind → Word
  | .max => [false, false]
  | .min => [false, true]
  | .avg => [true, false]

/-- Encoding of a transition target: sinks as `00` / `01` and vertex `v` as `1 :: 1^v`. -/
def encSSGTarget {n : ℕ} : SSGTarget n → Word
  | .sink0 => [false, false]
  | .sink1 => [false, true]
  | .node v => true :: ssgUnary v.val

/-- Encoding of a rational: sign bit, unary numerator magnitude, and unary denominator. -/
def encSSGRat (q : ℚ) : Word :=
  encodeWordList [[decide (q.num < 0)], ssgUnary q.num.natAbs, ssgUnary q.den]

/-- **Pinned computable instance encoding (`encBinarySSG`):** the vertex count, stopping
parameter `β`, start vertex `v₀`, and every vertex record `(kind, left, right)`, packed with
`encodeWordList`. The encoding never inspects game values. -/
def encBinarySSG {n : ℕ} (G : SimpleStochasticGame n) (β : ℚ) (v₀ : Fin n) : Word :=
  encodeWordList ([ssgUnary n, encSSGRat β, ssgUnary v₀.val] ++
    (List.finRange n).map fun v =>
      encodeWordList [encSSGNodeKind (G.kind v), encSSGTarget (G.left v), encSSGTarget (G.right v)])

/-- **Pinned-encoding repair of `SSGInPOpen` (`ClockedSSGInPOpen`):** a single physical
`BinaryMachine` program decides `1 / 2 ≤ val*(G, β, v₀)` in polynomial time on the fixed
encoding `encBinarySSG G β v₀`. Whether this holds remains open. -/
def ClockedSSGInPOpen : Prop :=
  ∃ (decP : PNP.BinaryMachine.Program) (c k : ℕ),
    ∀ {n : ℕ} (G : SimpleStochasticGame n) {β : ℚ} (_hβ0 : 0 < β) (_hβ1 : β ≤ 1)
      (v₀ : Fin n) (σStar : MaxStrat n) (τStar : MinStrat n),
      (∀ σ τ, valPairQ G β σ τStar v₀ ≤ valPairQ G β σStar τStar v₀ ∧
        valPairQ G β σStar τStar v₀ ≤ valPairQ G β σStar τ v₀) →
      let w := encBinarySSG G β v₀
      PNP.BinaryMachine.evaluate decP w (c * (w.length + 1) ^ k) =
        some (decide ((1 : ℚ) / 2 ≤ valPairQ G β σStar τStar v₀))

/-- The pinned repair `ClockedSSGInPOpen` implies the legacy `SSGInPOpen` (instantiate the
existential encoder with `encBinarySSG`). -/
theorem clockedSSGInPOpen_imp_legacy : ClockedSSGInPOpen → SSGInPOpen :=
  fun ⟨decP, c, k, h⟩ => ⟨fun G β v₀ => encBinarySSG G β v₀, decP, c, k,
    fun G _ hβ0 hβ1 v₀ σStar τStar hs => h G hβ0 hβ1 v₀ σStar τStar hs⟩

end PinnedSSGEncoding

/-! ## Section 4: Stage 2 Legacy Refutation and Clocked Repair Ledgers -/

section Ledgers

/-- Stage 2 legacy refutation ledger: every unclocked class collapses onto all languages. -/
abbrev Stage2LegacyLedger : Prop :=
  (∀ {Inst : ℕ → Type} (L : ∀ n, Inst n → Prop),
    PNP.AK06UniqueSGSTableAndSPPCore.InSPP L ∧ PNP.AK06ParityModPAndLownessTheorem.InPP L ∧
      PNP.AK06ParityModPAndLownessTheorem.InPH L) ∧
  (∀ L : Word → Bool, PNP.GZ97ErrorReductionAndUniversalHashCore.InBPP L ∧
    PNP.GZ97ErrorReductionAndUniversalHashCore.InRP L ∧ PNP.GZ97ErrorReductionAndUniversalHashCore.InMA L) ∧
  (∀ (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) (T S R : ℕ → ℕ),
    PNP.FL93PublicCoinInteractiveCore.InPublicCoinIP L T S R 1 0 ∧
      PNP.FL93PublicCoinInteractiveCore.InATISP L T S ∧
      ∀ k c : ℕ, PNP.FL93InteractiveAlternationTheorem.InNC L k c) ∧
  (∀ L : List Bool → Bool, PNP.CF91A5CommutatorAndSafeStorageCore.InPSPACE L ∧
    ∀ W : ℕ, 2 ≤ W → PNP.CF91A5CommutatorAndSafeStorageCore.InUniformBottleneck W L) ∧
  (∀ (A : PNP.BF99OneSidedTwoSidedCore.Oracle) (L : PNP.BF99OneSidedTwoSidedCore.Language),
    PNP.BF99OneSidedTwoSidedCore.InP A L ∧ PNP.BF99OneSidedTwoSidedCore.InBPP A L) ∧
  (∀ {enum : ℕ → PNP.KV87MonteCarloSpaceSeparationCore.ClockedMCProgram} {g : ℕ → ℕ},
    Monotone g → (∀ B : ℕ, ∃ N : ℕ, B ≤ g N) →
      ¬ ∃ eD : ℕ, enum eD = PNP.KV87MonteCarloSpaceSeparationCore.kvDiagProgram enum g g) ∧
  (∀ A : Word → Bool, IsPSelective A ∧ InConcretePPoly A) ∧
  SSGInPOpen

/-- **Stage 2 Legacy Refutation Ledger (`clocked_stage2_legacy_refutation_ledger`):** bundles the
additive refutations of the unclocked `AK06`, `GZ97`, `FL93`, `CF91`, `BF99`, `KV87`, Ko, and
Ludwig–Halman formalizations with zero edits to any upstream file. -/
theorem clocked_stage2_legacy_refutation_ledger : Stage2LegacyLedger :=
  ⟨fun L => ⟨(PNP.ClockedAK06GapPAndSPPLownessRepair.ak06_unclocked_all_classes_collapse L).1,
      (PNP.ClockedAK06GapPAndSPPLownessRepair.ak06_unclocked_all_classes_collapse L).2.2.2.2.2.1,
      (PNP.ClockedAK06GapPAndSPPLownessRepair.ak06_unclocked_all_classes_collapse L).2.2.2.2.2.2.2.2⟩,
   fun L => ⟨(PNP.ClockedGZ97AndFL93InteractiveRepair.gz97_unclocked_classes_collapse_all L).1,
      (PNP.ClockedGZ97AndFL93InteractiveRepair.gz97_unclocked_classes_collapse_all L).2.1,
      (PNP.ClockedGZ97AndFL93InteractiveRepair.gz97_unclocked_classes_collapse_all L).2.2.1⟩,
   fun L T S R => ⟨PNP.ClockedGZ97AndFL93InteractiveRepair.fl93_unclocked_inPublicCoinIP_collapses_all L T S R,
      PNP.ClockedGZ97AndFL93InteractiveRepair.fl93_unclocked_inATISP_collapses_all L T S,
      fun k c => PNP.ClockedGZ97AndFL93InteractiveRepair.fl93_unclocked_inNC_collapses_all L k c⟩,
   fun L => ⟨PNP.ClockedCF91BF99AndKV87SpaceRepair.cf91_unclocked_inPSPACE_collapses_all L,
      fun W hW => PNP.ClockedCF91BF99AndKV87SpaceRepair.cf91_unclocked_inUniformBottleneck_collapses_all W hW L⟩,
   fun A L => ⟨(PNP.ClockedCF91BF99AndKV87SpaceRepair.bf99_unclocked_inP_collapses_all A L).1,
      (PNP.ClockedCF91BF99AndKV87SpaceRepair.bf99_unclocked_inP_collapses_all A L).2.2.2.2.1⟩,
   fun hm hu => PNP.ClockedCF91BF99AndKV87SpaceRepair.kv87_hdiag_uninhabitable_eq hm hu,
   ko83_unclocked_pSel_and_pPoly_collapse_all,
   ludwig_halman_unclocked_ssgInPOpen_holds⟩

/-- Stage 2 clocked repair ledger: re-anchored flagships, inhabitation, and anti-collapse. -/
abbrev Stage2ClockedLedger : Prop :=
  (InClockedSPP GraphIsomorphismWord ∧
    (∀ L, InClockedSPP_Oracle GraphIsomorphismWord L → InClockedSPP L) ∧
    (∀ L, InClockedPP_Oracle GraphIsomorphismWord L → InClockedPP L) ∧
    ∃ L : Word → Bool, ¬ InClockedPP L ∧ ¬ InClockedSPP L ∧ ¬ InClockedCEqP L ∧ ¬ InClockedParityP L) ∧
  ((∀ L : Word → Bool, InBM_MA L → InBM_Sigma2 L ∧ InBM_Pi2 L) ∧
    InBM_RP (fun _ => false) ∧ InBM_BPP (fun _ => false) ∧
    ∃ L : Word → Bool, ¬ InBM_Sigma2 L ∧ ¬ InBM_Pi2 L ∧ ¬ InBM_ZPPNP L ∧ ¬ InBM_MA L ∧ ¬ InBM_BPP L) ∧
  ((∀ (T S R bM bC : ℕ → ℕ) (c s : ℚ), s < c →
      ∃ L : Word → Bool, ¬ InClockedPublicCoinIP T S R bM bC c s L) ∧
    (∀ T S : ℕ → ℕ, ∃ L : Word → Bool, ¬ InClockedATISP T S L) ∧
    (∃ L : Word → Bool, ∀ k c : ℕ, ¬ InClockedNC k c L) ∧
    (∃ L : Word → Bool, ∀ k : ℕ, 1 ≤ k → ¬ InClockedRuzzoNCk k L) ∧
    (∀ (k c : ℕ) (L : Word → Bool), InClockedNC k c L → ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM) (fun n => cC * logLen n) L) ∧
    (∀ (k : ℕ) (L : Word → Bool), 1 ≤ k → InClockedRuzzoNCk k L → ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM) (fun n => cC * logLen n) L)) ∧
  ((∀ L : List Bool → Bool, InClockedPSPACE L ↔ InClockedUniformPermBottleneck 5 L) ∧
    InClockedPSPACE PNP.SelfReduciblePSPACE.qbfWord ∧ ∃ L : List Bool → Bool, ¬ InClockedPSPACE L) ∧
  ((∃ (A : PNP.BF99OneSidedTwoSidedCore.Oracle) (L : PNP.BF99OneSidedTwoSidedCore.Language),
      InClockedBPP A L ∧ ¬ InClockedRP A L ∧ ¬ InClockedCoRP A L) ∧
    ∀ A : PNP.BF99OneSidedTwoSidedCore.Oracle, ∃ L, ¬ InClockedBPP A L) ∧
  PNP.KV87ProbSpaceAndConstructibilityCore.InMonteCarloSpace (fun _ => 0)
    PNP.KV87ProbSpaceAndConstructibilityCore.kvWitnessLang ∧
  ((∀ A : Word → Bool, ClockedIsPSelective A → InClockedPPoly A) ∧ ¬ ClockedIsPSelective ko83DiagLang ∧
    ClockedIsPSelective (fun _ => false) ∧ InClockedPPoly (fun _ => false)) ∧
  (ClockedSSGInPOpen → SSGInPOpen)

/-- **Stage 2 Clocked Repair Ledger (`clocked_stage2_clocked_repair_ledger`):** bundles the
physical clocked repairs, inhabitation witnesses, countable anti-collapse separations, and
re-anchored flagship theorems across all Stage 2 families. -/
theorem clocked_stage2_clocked_repair_ledger : Stage2ClockedLedger :=
  ⟨⟨PNP.ClockedAK06GapPAndSPPLownessRepair.clocked_ak06_gi_in_spp,
      PNP.ClockedAK06OracleSPPLownessTheorem.clocked_ak06_gi_low_for_counting_classes.2.1,
      PNP.ClockedAK06OracleSPPLownessTheorem.clocked_ak06_gi_low_for_counting_classes.2.2.2.2.2.1,
      PNP.ClockedAK06GapPAndSPPLownessRepair.clocked_gapp_anti_collapse⟩,
   ⟨fun _ h => PNP.ClockedFL93InteractiveAndATISPRepair.clocked_gz97_ma_subset_sigma2_inter_pi2 h,
      PNP.ClockedGZ97AndFL93InteractiveRepair.clocked_gz97_constFalse_inhabited.1,
      PNP.ClockedGZ97AndFL93InteractiveRepair.clocked_gz97_constFalse_inhabited.2.1,
      PNP.ClockedFL93InteractiveAndATISPRepair.clocked_gz97_anti_collapse⟩,
   ⟨fun T S R bM bC c s hcs => PNP.ClockedFL93PublicCoinIPTheorem.clocked_fl93_ip_anti_collapse T S R bM bC c s hcs,
      PNP.ClockedFL93InteractiveAndATISPRepair.clocked_fl93_atisp_anti_collapse,
      PNP.ClockedFL93InteractiveAndATISPRepair.clocked_fl93_nc_anti_collapse,
      PNP.ClockedFL93InteractiveAndATISPRepair.clocked_fl93_ruzzo_nc_anti_collapse,
      fun k c _ h => PNP.ClockedFL93ATISPToIPTheorem.clocked_fl93_nc_in_ip_poly_logspace k c h,
      fun k _ hk h => PNP.ClockedFL93ATISPToIPTheorem.clocked_fl93_ruzzo_nc_in_ip_poly_logspace k hk h⟩,
   ⟨PNP.ClockedCF91PSpaceEquivTheorem.clocked_cf91_pspace_eq_width5_perm_bottleneck,
      PNP.ClockedCF91PSpaceEquivTheorem.clocked_cf91_tqbf_in_pspace,
      PNP.ClockedCF91BF99AndKV87SpaceRepair.clocked_cf91_pspace_not_all⟩,
   ⟨PNP.ClockedBF99ProbabilisticOracleRepair.clocked_bf99_oracle_bpp_not_in_rp_cup_corp,
      fun A => (PNP.ClockedBF99ProbabilisticOracleRepair.clocked_bf99_anti_collapse A).2.2.2.2.1⟩,
   PNP.ClockedCF91BF99AndKV87SpaceRepair.clocked_kv87_pspace_tm_and_const_space_bridge.2.1,
   ⟨fun _ h => clocked_ko83_pSel_in_pPoly h, clocked_ko83_pSel_anti_collapse,
      clocked_ko83_constFalse_inhabited.1, clocked_ko83_constFalse_inhabited.2⟩,
   clockedSSGInPOpen_imp_legacy⟩

end Ledgers

/-! ## Section 5: Four Peano-Free Barrier Bridges, Unified Atlas, and Isolated Peano Capstone -/

section BarriersAndCapstone

/-- The four Peano-free complexity barriers (Relativization, Algebrization, Natural Proofs, and
`V⁰ ⊊ VTC⁰` bounded-arithmetic witnessing). -/
abbrev Stage2BarrierBridges : Prop :=
  (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
    ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
      evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
      (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
  (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
    ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
        PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
     (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
        PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
    n ≤ P.totalDeg) ∧
  (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
    PNP.NaturalProofsBarrier.PRFSecure F invDenom →
    ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
      ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
         PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
         PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
  (IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]))

/-- **Four Peano-Free Barrier Bridges (`clocked_stage2_four_peano_free_barrier_bridges`):**
1. Relativization (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`).
2. Algebrization (`PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`).
3. Razborov–Rudich Natural Proofs (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`).
4. Bounded-arithmetic witnessing
   (`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem clocked_stage2_four_peano_free_barrier_bridges : Stage2BarrierBridges :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩

/-- **Stage 2 Peano-Free Unified Atlas (`clocked_stage2_unified_atlas`):** the legacy refutation
ledger, the clocked repair ledger, and the four Peano-free barrier bridges. -/
theorem clocked_stage2_unified_atlas : Stage2LegacyLedger ∧ Stage2ClockedLedger ∧ Stage2BarrierBridges :=
  ⟨clocked_stage2_legacy_refutation_ledger, clocked_stage2_clocked_repair_ledger,
    clocked_stage2_four_peano_free_barrier_bridges⟩

/-- **Isolated Peano Grand Synthesis Capstone (`clocked_stage2_peano_grand_synthesis`):**
Under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, combines the Stage 2 clocked
repair ledger and the four Peano-free barrier bridges with Peano unprovability of wordwise oracle
extensionality from `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem clocked_stage2_peano_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Stage2ClockedLedger ∧ Stage2BarrierBridges ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨clocked_stage2_clocked_repair_ledger, clocked_stage2_four_peano_free_barrier_bridges,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end BarriersAndCapstone

end PNP.ClockedClassSoundnessRepairStage2Atlas
