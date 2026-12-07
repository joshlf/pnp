import PNP.ProofAutomatabilityCore
import PNP.EFAutomatabilityBarrier
import PNP.DAGResolutionWidthSize
import PNP.BinarySATCodecBridge

/-!
# Binary Word, Raw CNF, and Step-List Verifier Primitives for DAG Resolution

This module supplies the computable `CorePolyTimeFn` word, pair-list, raw `CNF`, canonical
formula encoding, raw `DAGResProof` step-list checker (`checkDAGStepsRawClean`), and
truth-table completeness witness (`truthTableDAGRes`) used by `PNP.DAGResolutionVerifier`.
-/

namespace PNP.DAGResolutionWordCore

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-- Right-nested self-delimiting `pairWord` list encoding for `List BWord`. -/
def encodePairList : List BWord → BWord
  | [] => []
  | x :: xs => pairWord x (encodePairList xs)

/-- Exact bit-length bound for `encodePairList`: at most `3 * (sum len) + len`. -/
theorem encodePairList_length_le (xs : List BWord) :
    (encodePairList xs).length ≤ 3 * (xs.map List.length).sum + xs.length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons x rest ih =>
      simp only [encodePairList, pairWord_length, List.map_cons, List.sum_cons, List.length_cons]
      omega

private def decodePairListAux : Nat → BWord → Option (List BWord)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, z => do
      let (h, t) ← unpairWord z
      let rest ← decodePairListAux fuel t
      some (h :: rest)

private theorem unpairWord_snd_lt {z h t : BWord} (hu : unpairWord z = some (h, t)) :
    t.length < z.length := by
  dsimp only [unpairWord] at hu
  rcases hp : parseUnary z with _ | ⟨n, rest⟩
  · simp [hp] at hu
  · simp only [hp] at hu
    split at hu
    · simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨_, rfl⟩
      have hz := parseUnary_sound hp
      have hlen : z.length = n + 1 + rest.length := by
        rw [hz]; simp [unary_length]
      have hdrop : (rest.drop n).length = rest.length - n := List.length_drop
      omega
    · simp at hu

private theorem decodePairListAux_encode (xs : List BWord) :
    ∀ fuel, (encodePairList xs).length ≤ fuel →
      decodePairListAux fuel (encodePairList xs) = some xs := by
  induction xs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons x rest ih =>
      intro fuel hf
      cases fuel with
      | zero => simp [encodePairList, pairWord_length] at hf
      | succ fuel =>
          have hsub : (encodePairList rest).length ≤ fuel := by
            simp only [encodePairList, pairWord_length] at hf; omega
          change decodePairListAux (fuel + 1) (pairWord x (encodePairList rest)) = some (x :: rest)
          have hne : pairWord x (encodePairList rest) ≠ [] := by
            intro h; have := congrArg List.length h; simp [pairWord_length] at this
          rcases hp : pairWord x (encodePairList rest) with _ | ⟨b, bs⟩
          · exact False.elim (hne hp)
          · unfold decodePairListAux
            rw [← hp, unpairWord_pairWord]
            simp [Option.bind, ih fuel hsub]

/-- Total self-delimiting `pairWord` list decoder bounded by input bit-length. -/
def decodePairList (z : BWord) : Option (List BWord) :=
  decodePairListAux z.length z

/-- Round-trip correctness of `decodePairList` on encoded `encodePairList xs` words. -/
@[simp] theorem decodePairList_encode (xs : List BWord) :
    decodePairList (encodePairList xs) = some xs :=
  decodePairListAux_encode xs _ (Nat.le_refl _)

private theorem decodePairListAux_sound {fuel : Nat} {z : BWord} {xs : List BWord}
    (h : decodePairListAux fuel z = some xs) : z = encodePairList xs := by
  induction fuel generalizing z xs with
  | zero =>
      cases z with
      | nil => simp [decodePairListAux] at h; subst h; rfl
      | cons _ _ => simp [decodePairListAux] at h
  | succ fuel ih =>
      cases z with
      | nil => simp [decodePairListAux] at h; subst h; rfl
      | cons b bs =>
          dsimp only [decodePairListAux] at h
          rcases hu : unpairWord (b :: bs) with _ | ⟨hd, tl⟩
          · simp [hu] at h
          · simp only [hu, Bind.bind, Option.bind] at h
            rcases hrec : decodePairListAux fuel tl with _ | rest
            · simp [hrec] at h
            · simp only [hrec, Option.some.injEq] at h
              subst h
              have hrest := ih hrec
              dsimp only [unpairWord] at hu
              rcases hp : parseUnary (b :: bs) with _ | ⟨n, r⟩
              · simp [hp] at hu
              · simp only [hp] at hu
                split at hu
                · rename_i hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hu
                  rcases hu with ⟨rfl, rfl⟩
                  have hps := parseUnary_sound hp
                  have hlen : (r.take n).length = n := List.length_take_of_le hle
                  simp only [encodePairList, pairWord, hlen, ← hrest]
                  rw [hps, List.append_assoc, List.take_append_drop]
                · simp at hu

/-- Round-trip soundness for `decodePairList`. -/
theorem decodePairList_sound {z : BWord} {xs : List BWord}
    (h : decodePairList z = some xs) : z = encodePairList xs :=
  decodePairListAux_sound h

/-- Encode a `Lit n` as `pairWord [l.sign] (unary l.var.val)`. -/
def encodeLitW {n : Nat} (l : Lit n) : BWord :=
  pairWord [l.sign] (unary l.var.val)

/-- Encode a `Clause n` as a `pairWord` list of `encodeLitW` words. -/
def encodeClauseW {n : Nat} (c : Clause n) : BWord :=
  encodePairList (c.map encodeLitW)

/-- Encode a `CNF n` as a `pairWord` list of `encodeClauseW` words. -/
def encodeCNFW {n : Nat} (cnf : CNF n) : BWord :=
  encodePairList (cnf.map encodeClauseW)

/-- Encode a `DAGResStep n` using tag bits and unary indices. -/
def encodeStepW {n : Nat} : DAGResStep n → BWord
  | .axiomClause c => pairWord [false] (encodeClauseW c)
  | .weaken idx c => pairWord [true, false] (pairWord (unary idx) (encodeClauseW c))
  | .resolve v iL iR c =>
      pairWord [true, true] (pairWord (unary v.val)
        (pairWord (unary iL) (pairWord (unary iR) (encodeClauseW c))))

/-- Clean `pairWord` proof codec for `DAGResProof cnf`. -/
def encodeDAGProofWordClean {n : Nat} (cnf : CNF n) (π : DAGResProof cnf) : BWord :=
  pairWord (unary n) (pairWord (encodeCNFW cnf) (encodePairList (π.steps.map encodeStepW)))

/-- Computable boolean predicate checking whether a word is a valid unary numeral `true^* ++ [false]`. -/
def isUnaryWordBool (w : BWord) : Bool :=
  match w.reverse with
  | false :: rest => rest.all id
  | _ => false

/-- Characterization of `isUnaryWordBool`: `isUnaryWordBool w = true` iff `w = unary n` for some `n`. -/
theorem isUnaryWordBool_iff (w : BWord) :
    isUnaryWordBool w = true ↔ ∃ k : Nat, w = unary k := by
  constructor
  · intro h
    dsimp only [isUnaryWordBool] at h
    rcases hr : w.reverse with _ | ⟨b, rest⟩
    · simp [hr] at h
    · cases b
      · simp only [hr] at h
        have hall : ∀ x ∈ rest, x = true := fun x hx => by
          simpa using (List.all_eq_true.mp h x hx)
        have hw : w = rest.reverse ++ [false] := by
          have := congrArg List.reverse hr
          simpa [List.reverse_cons] using this
        refine ⟨rest.length, ?_⟩
        rw [hw, unary]
        congr 1
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, fun x hx => hall x (List.mem_reverse.mp hx)⟩
      · simp [hr] at h
  · rintro ⟨k, rfl⟩
    dsimp only [isUnaryWordBool]
    have hrev : (unary k).reverse = false :: List.replicate k true := by
      simp [unary, List.reverse_append, List.reverse_replicate]
    rw [hrev]
    simp

/-- Head bit extraction (`List.headD false`) preserves polynomial-time computability. -/
theorem core_headBit_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

/-- `isUnaryWordBool` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_isUnaryWordBool : CorePolyTimeFn (fun x => [isUnaryWordBool x]) := by
  let step : Bool → BWord → BWord → BWord := fun b acc _ =>
    if acc == [true] then (if b then [true] else [false]) else [false]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_ite (core_headBit_of core_fst) (core_const [true]) (core_const [false]))
      (core_const [false])).of_eq fun p => by
      dsimp only [step]
      cases h : (fstWord p) with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hallTrue : ∀ (g : BWord → BWord), CorePolyTimeFn g →
      CorePolyTimeFn (fun x => [(g x).all id]) := by
    intro g hg
    have hfold := core_loopBits_bounded hg (core_const [true]) hstep
      (fun _ acc => acc = [true] ∨ acc = [false]) 1 0
      (fun _ => Or.inl rfl)
      (fun _ b acc h => by
        refine ⟨by rcases h with rfl | rfl <;> simp, ?_⟩
        dsimp only [step]
        rcases h with rfl | rfl <;> cases b <;> simp)
    refine hfold.of_eq fun x => ?_
    suffices hinv : ∀ (ys : BWord) (acc : Bool),
        ys.foldl (fun a b => step b a x) [acc] = [acc && ys.all id] by
      simpa using hinv (g x) true
    intro ys
    induction ys with
    | nil => intro acc; cases acc <;> simp
    | cons b bs ih =>
        intro acc
        dsimp only [List.foldl_cons]
        have hstep_val : step b [acc] x = [acc && b] := by
          dsimp only [step]; cases acc <;> cases b <;> rfl
        rw [hstep_val, ih (acc && b), List.all_cons, Bool.and_assoc]
        simp [id]
  have hrev := core_reverse_of core_id
  exact (core_ite (core_isNil_of hrev) (core_const [false])
    (core_ite (core_headBit_of hrev) (core_const [false])
      (hallTrue _ (core_tailW_of hrev)))).of_eq fun x => by
    dsimp only [isUnaryWordBool]
    cases hx : x.reverse with
    | nil => simp
    | cons b rest => cases b <;> simp

private theorem readTapePrefix_length_le (xs : List BinaryMachine.Symbol) :
    (readTapePrefix xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [readTapePrefix]
  | cons s rest ih => cases s <;> simp [readTapePrefix]; omega

private theorem binaryStep_tape_len_le {p : BinaryMachine.Program} {c c' : BinaryMachine.Config}
    (hs : BinaryMachine.step p c = some c') :
    c'.2.1.length + c'.2.2.2.length ≤ c.2.1.length + c.2.2.2.length + 1 := by
  unfold BinaryMachine.step at hs
  obtain ⟨ins, _, hif⟩ := Option.bind_eq_some_iff.mp hs
  split_ifs at hif
  obtain ⟨td', hact, rfl⟩ := Option.map_eq_some_iff.mp hif
  unfold BinaryMachine.action at hact
  rcases c with ⟨st, ⟨l, cur, r⟩⟩
  split_ifs at hact <;> cases hact <;> cases l <;> cases r <;>
    simp [BinaryMachine.left, BinaryMachine.right, BinaryMachine.write] <;> omega

private theorem boundedRun_tape_len_le_pub (p : BinaryMachine.Program) (x : BWord) (m : Nat) :
    let c := (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1
    c.2.1.length + c.2.2.2.length ≤ x.length + m := by
  induction m with
  | zero =>
      change (BinaryMachine.initial x).2.1.length +
          (BinaryMachine.initial x).2.2.2.length ≤ x.length + 0
      cases x with
      | nil => simp [BinaryMachine.initial]
      | cons _ _ => simp [BinaryMachine.initial]
  | succ m ih =>
      rw [BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1 with
      | none => exact Nat.le_succ_of_le ih
      | some c' => exact le_trans (binaryStep_tape_len_le hs) (Nat.succ_le_succ ih)

/-- Output length bound for any halting `evalTransducer` execution:
`w.length ≤ input.length + fuel + 1`. -/
theorem evalTransducer_output_length_le {p : BinaryMachine.Program} {input w : BWord}
    {fuel : Nat} (h : evalTransducer p input fuel = some w) :
    w.length ≤ input.length + fuel + 1 := by
  dsimp only [evalTransducer, haltWordOutput] at h
  split_ifs at h with hhalt
  simp only [Option.some.injEq] at h
  subst h
  have h1 := readTapePrefix_length_le
    ((BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1.2.2.1 ::
      (BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1.2.2.2)
  have h2 := boundedRun_tape_len_le_pub p input fuel
  simp only [List.length_cons] at h1
  dsimp only [tapeWord]
  omega

/-- Every `CorePolyTimeFn` admits an explicit polynomial output-length bound. -/
theorem corePolyTimeFn_output_length_bound {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    ∃ C D : Nat, ∀ x : BWord, (f x).length ≤ C * (x.length + 1) ^ D := by
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  refine ⟨w.coeff + 2, max w.deg 1, fun x => ?_⟩
  have hlen := evalTransducer_output_length_le (w.spec x)
  have h1 : 1 ≤ (x.length + 1) ^ (max w.deg 1) := Nat.pow_pos (Nat.succ_pos _)
  have hx : x.length + 1 ≤ (x.length + 1) ^ (max w.deg 1) :=
    Nat.le_self_pow (by omega) _
  have hpow : (x.length + 1) ^ w.deg ≤ (x.length + 1) ^ (max w.deg 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hmul : w.coeff * (x.length + 1) ^ w.deg ≤ w.coeff * (x.length + 1) ^ (max w.deg 1) :=
    Nat.mul_le_mul_left _ hpow
  simp only [Nat.add_mul]
  omega

/-- Strict unary length comparison `<` lifts through `CorePolyTimeFn`. -/
theorem core_unaryLT_of {f g : BWord → BWord} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [isUnaryWordBool (f x) && isUnaryWordBool (g x) &&
      decide ((f x).length < (g x).length)]) := by
  obtain ⟨C, D, hCg⟩ := corePolyTimeFn_output_length_bound hg
  let step : Bool → BWord → BWord → BWord := fun b acc _ =>
    if b then acc.tail else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of core_fst)
      (core_tailW_of (core_fst_of core_snd)) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      cases h : fstWord p with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hfold := core_loopBits_bounded hf hg hstep
    (fun x acc => acc.length ≤ (g x).length) C D
    (fun _ => Nat.le_refl _)
    (fun x b acc hle => by
      refine ⟨le_trans hle (hCg x), ?_⟩
      dsimp only [step]
      cases b
      · exact hle
      · exact le_trans (by simp) hle)
  have hrem_true := core_ite (core_isNil_of hfold) (core_const [false]) (core_headBit_of hfold)
  have huf : CorePolyTimeFn (fun x => [isUnaryWordBool (f x)]) :=
    core_comp core_isUnaryWordBool hf
  have hug : CorePolyTimeFn (fun x => [isUnaryWordBool (g x)]) :=
    core_comp core_isUnaryWordBool hg
  refine (core_ite huf (core_ite hug hrem_true (core_const [false])) (core_const [false])).of_eq fun x => ?_
  by_cases hfu : isUnaryWordBool (f x) = true
  · by_cases hgu : isUnaryWordBool (g x) = true
    · obtain ⟨a, ha⟩ := (isUnaryWordBool_iff (f x)).mp hfu
      obtain ⟨b, hb⟩ := (isUnaryWordBool_iff (g x)).mp hgu
      have hdrop : ∀ (k : Nat) (w : BWord),
          (List.replicate k true).foldl (fun acc bit => step bit acc x) w = w.drop k := by
        intro k; induction k with
        | zero => intro w; rfl
        | succ k ih =>
            intro w; simp only [List.replicate_succ, List.foldl_cons, step, ↓reduceIte, ih]
            simp [List.drop_tail]
      have hres : (unary a).foldl (fun acc bit => step bit acc x) (unary b) = (unary b).drop a := by
        simp only [unary, List.foldl_append, List.foldl_cons, List.foldl_nil, hdrop, step,
          Bool.false_eq_true, ↓reduceIte]
      have hd : (unary b).drop a =
          if a ≤ b then List.replicate (b - a) true ++ [false] else [] := by
        dsimp only [unary]
        by_cases hab : a ≤ b
        · simp [hab, List.drop_append_of_le_length]
        · have hle : (List.replicate b true ++ [false]).length ≤ a := by simp; omega
          simp [hab, List.drop_eq_nil_of_le hle]
      have huf_t : isUnaryWordBool (unary a) = true := (isUnaryWordBool_iff _).mpr ⟨a, rfl⟩
      have hug_t : isUnaryWordBool (unary b) = true := (isUnaryWordBool_iff _).mpr ⟨b, rfl⟩
      by_cases hab : a ≤ b
      · have hd' : (unary b).drop a = List.replicate (b - a) true ++ [false] := by simp [hd, hab]
        cases hb_sub : b - a with
        | zero =>
            have hba : ¬(a + 1 < b + 1) := by omega
            simp [ha, hb, hres, hd', hb_sub, huf_t, hug_t, unary_length, hba]
        | succ m =>
            have hba : a + 1 < b + 1 := by omega
            simp [ha, hb, hres, hd', hb_sub, huf_t, hug_t, unary_length, hba, List.replicate_succ]
      · have hd' : (unary b).drop a = [] := by simp [hd, hab]
        have hba : ¬(a + 1 < b + 1) := by omega
        simp [ha, hb, hres, hd', huf_t, hug_t, unary_length, hba]
    · have hgf : isUnaryWordBool (g x) = false := Bool.eq_false_iff.mpr hgu
      simp [hfu, hgf]
  · have hff : isUnaryWordBool (f x) = false := Bool.eq_false_iff.mpr hfu
    simp [hff]

private theorem unpairWord_isSome_iff_eq_pairWord (z : BWord) :
    (unpairWord z).isSome = (z == pairWord (fstWord z) (sndWord z)) := by
  rcases hu : unpairWord z with _ | ⟨a, b⟩
  · simp only [Option.isSome_none, Bool.false_eq]
    by_contra h
    have htrue : (z == pairWord (fstWord z) (sndWord z)) = true := by
      cases hq : z == pairWord (fstWord z) (sndWord z) <;> simp_all
    have heq := beq_iff_eq.mp htrue
    rw [heq, unpairWord_pairWord] at hu
    cases hu
  · have hz : z = pairWord a b := by
      dsimp only [unpairWord] at hu
      rcases hp : parseUnary z with _ | ⟨n, r⟩
      · simp [hp] at hu
      · simp only [hp] at hu
        split at hu
        · rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hlen : (r.take n).length = n := List.length_take_of_le hle
          simp only [pairWord, hlen]
          rw [parseUnary_sound hp, List.append_assoc, List.take_append_drop]
        · simp at hu
    have hf : fstWord z = a := by simp [fstWord, hu]
    have hs : sndWord z = b := by simp [sndWord, hu]
    rw [hf, hs, ← hz]
    simp

/-- Self-delimiting `unpairWord` well-formedness check lifts through `CorePolyTimeFn`. -/
theorem core_unpair_isSome_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(unpairWord (f x)).isSome]) :=
  (core_eq hf (core_pair (core_fst_of hf) (core_snd_of hf))).of_eq fun x => by
    rw [← unpairWord_isSome_iff_eq_pairWord]

/-- The number of elements in `xs` is bounded by the bit-length of `encodePairList xs`. -/
theorem length_le_encodePairList (xs : List BWord) :
    xs.length ≤ (encodePairList xs).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons x rest ih =>
      simp only [encodePairList, pairWord_length, List.length_cons]
      omega

private theorem pairList_step_foldl (itemStep : BWord → BWord → BWord → BWord) (u : BWord)
    (xs : List BWord) (init : BWord) (bits : BWord) (hbits : xs.length ≤ bits.length) :
    (bits.foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (encodePairList xs) init)) =
      pairWord [] (xs.foldl (fun st item => itemStep item st u) init) := by
  induction xs generalizing init bits with
  | nil =>
      clear hbits
      induction bits with
      | nil => rfl
      | cons _ bs ih => simpa [encodePairList] using ih
  | cons x rest ih =>
      cases bits with
      | nil => simp at hbits
      | cons b bs =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hbits
          simp only [List.foldl_cons, encodePairList, fstWord_pairWord, sndWord_pairWord]
          have hne : (pairWord x (encodePairList rest)).isEmpty = false := by
            cases hw : pairWord x (encodePairList rest) with
            | nil => have := congrArg List.length hw; simp [pairWord_length] at this
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih (itemStep x init u) bs hbits

private theorem core_pairListFoldl_bounded {xsFn initFn : BWord → BWord}
    {itemStep : BWord → BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : BWord → BWord → Prop) (cB kB : Nat)
    (hP0 : ∀ u, P u (initFn u))
    (hPstep : ∀ u item st, item.length ≤ (xsFn u).length → P u st →
      st.length ≤ cB * (u.length + 1) ^ kB ∧ P u (itemStep item st u)) :
    CorePolyTimeFn (fun u =>
      sndWord ((xsFn u).foldl (fun acc _ =>
        let rem := fstWord acc
        let st := sndWord acc
        if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
        (pairWord (xsFn u) (initFn u)))) := by
  obtain ⟨Cx, Dx, hCx⟩ := corePolyTimeFn_output_length_bound hxs
  let kM := max Dx kB
  let CM := 2 * Cx + cB + 2
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    have hnext := core_comp hstep (core_pair (core_fst_of p_rem) (core_pair p_st p_u))
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) hnext)).of_eq fun p => by
      dsimp only [loopStep]
      cases hr : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons _ _ => simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs hinit) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧ rem.length ≤ (xsFn u).length ∧ P u st)
    CM kM
    (fun u => ⟨xsFn u, initFn u, rfl, Nat.le_refl _, hP0 u⟩)
    (fun u _ acc ⟨rem, st, ha, hrem, hP⟩ => by
      subst ha
      have hitem_le : (fstWord rem).length ≤ (xsFn u).length :=
        le_trans (fstWord_length_le _) hrem
      obtain ⟨hst_len, hP'⟩ := hPstep u (fstWord rem) st hitem_le hP
      have h1 : 1 ≤ (u.length + 1) ^ kM := Nat.pow_pos (Nat.succ_pos _)
      have hrem_b : rem.length ≤ Cx * (u.length + 1) ^ kM :=
        le_trans hrem (le_trans (hCx u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
      have hst_b : st.length ≤ cB * (u.length + 1) ^ kM :=
        le_trans hst_len (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hlen_eq : (2 * Cx + cB + 2) * (u.length + 1) ^ kM =
          2 * (Cx * (u.length + 1) ^ kM) + cB * (u.length + 1) ^ kM + 2 * (u.length + 1) ^ kM := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨?_, ?_⟩
      · simp only [CM, pairWord_length, hlen_eq]
        omega
      · cases rem with
        | nil => exact ⟨[], st, rfl, Nat.zero_le _, hP⟩
        | cons b bs =>
            dsimp only [loopStep]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            exact ⟨sndWord (b :: bs), itemStep (fstWord (b :: bs)) st u, rfl,
              le_trans (sndWord_length_le _) hrem, hP'⟩)
  exact core_snd_of hfold

/-- Well-formedness check for `encodePairList` words lifts through `CorePolyTimeFn`. -/
theorem core_isPairList_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [decide (decodePairList (f x) |>.isSome)]) := by
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let ok := sndWord acc
    if rem.isEmpty then acc
    else if (unpairWord rem).isSome then pairWord (sndWord rem) ok
    else pairWord [] [false]
  have hok : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_ok := core_snd_of p_acc
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_ite (core_unpair_isSome_of p_rem)
        (core_pair (core_snd_of p_rem) p_ok)
        (core_const (pairWord [] [false])))).of_eq fun p => by
      dsimp only [loopStep]
      cases hr : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          cases hu : unpairWord (b :: bs) <;> simp [Option.isSome]
  obtain ⟨Cf, Df, hCf⟩ := corePolyTimeFn_output_length_bound hf
  have hfold := core_loopBits_bounded hf (core_pair hf (core_const [true])) hok
    (fun x acc => ∃ rem ok, acc = pairWord rem ok ∧ rem.length ≤ (f x).length ∧
      (ok = [true] ∨ ok = [false]))
    (2 * Cf + 4) Df
    (fun x => ⟨f x, [true], rfl, Nat.le_refl _, Or.inl rfl⟩)
    (fun x _ acc ⟨rem, ok, ha, hrem, hokv⟩ => by
      subst ha
      have h1 : 1 ≤ (x.length + 1) ^ Df := Nat.pow_pos (Nat.succ_pos _)
      have hok_len : ok.length = 1 := by rcases hokv with rfl | rfl <;> rfl
      have hlen_eq : (2 * Cf + 4) * (x.length + 1) ^ Df =
          2 * (Cf * (x.length + 1) ^ Df) + 4 * (x.length + 1) ^ Df := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hok_len, hlen_eq]; have := hCf x; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, rfl, Nat.zero_le _, hokv⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hu : (unpairWord (b :: bs)).isSome = true
          · simp only [hu, ↓reduceIte]
            exact ⟨sndWord (b :: bs), ok, rfl, le_trans (sndWord_length_le _) hrem, hokv⟩
          · have huf : (unpairWord (b :: bs)).isSome = false := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨[], [false], rfl, Nat.zero_le _, Or.inr rfl⟩)
  refine (core_snd_of hfold).of_eq fun x => ?_
  let fstep : BWord → Bool → BWord := fun acc _ =>
    if (fstWord acc).isEmpty then acc
    else if (unpairWord (fstWord acc)).isSome then pairWord (sndWord (fstWord acc)) (sndWord acc)
    else pairWord [] [false]
  have hstep_eq : ∀ (n : Nat) (rem bits : BWord) (ok : Bool),
      rem.length ≤ n → rem.length ≤ bits.length →
      sndWord (bits.foldl fstep (pairWord rem [ok])) =
      [ok && (decodePairListAux n rem).isSome] := by
    intro n
    induction n with
    | zero =>
        intro rem bits ok hrem _
        have hr : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hrem)
        subst hr
        have hconst : ∀ bs : BWord, sndWord (bs.foldl fstep (pairWord [] [ok])) = [ok] := by
          intro bs; induction bs with
          | nil => simp [sndWord_pairWord]
          | cons _ bs' ih' => simpa [fstep] using ih'
        simpa [decodePairListAux] using hconst bits
    | succ n ih =>
        intro rem bits ok hrem hbits
        cases rem with
        | nil =>
            have hconst : ∀ bs : BWord, sndWord (bs.foldl fstep (pairWord [] [ok])) = [ok] := by
              intro bs; induction bs with
              | nil => simp [sndWord_pairWord]
              | cons _ bs' ih' => simpa [fstep] using ih'
            simpa [decodePairListAux] using hconst bits
        | cons b bs =>
            cases bits with
            | nil => simp at hbits
            | cons bit bs' =>
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hrem hbits
                simp only [List.foldl_cons]
                rcases hu : unpairWord (b :: bs) with _ | ⟨hd, tl⟩
                · have hf0 : fstep (pairWord (b :: bs) [ok]) bit = pairWord [] [false] := by
                    simp [fstep, fstWord_pairWord, hu]
                  have hconst : ∀ zs : BWord, sndWord (zs.foldl fstep (pairWord [] [false])) = [false] := by
                    intro zs; induction zs with
                    | nil => simp [sndWord_pairWord]
                    | cons _ zs' ih' => simpa [fstep] using ih'
                  rw [hf0, hconst bs']
                  simp [decodePairListAux, hu]
                · have hlt := unpairWord_snd_lt hu
                  simp only [List.length_cons] at hlt
                  have htl_len : tl.length ≤ n := by omega
                  have htl_bits : tl.length ≤ bs'.length := by omega
                  have hsnd : sndWord (b :: bs) = tl := by simp [sndWord, hu]
                  have hf1 : fstep (pairWord (b :: bs) [ok]) bit = pairWord tl [ok] := by
                    simp [fstep, fstWord_pairWord, sndWord_pairWord, hu, hsnd]
                  rw [hf1, ih tl bs' ok htl_len htl_bits]
                  simp only [decodePairListAux, hu, Bind.bind, Option.bind]
                  cases (decodePairListAux n tl) <;> simp
  have hmain := hstep_eq (f x).length (f x) (f x) true (Nat.le_refl _) (Nat.le_refl _)
  have heq : (f x).foldl (fun a b => loopStep b a x) (pairWord (f x) [true]) =
      (f x).foldl fstep (pairWord (f x) [true]) := rfl
  rw [heq, hmain]
  simp only [decodePairList, Bool.true_and]
  by_cases h : (decodePairListAux (f x).length (f x)).isSome = true <;> simp [h]

private theorem listAllStep_eq (p : BWord → BWord → Bool) (u : BWord) (xs : List BWord)
    (init : Bool) :
    xs.foldl (fun st item => if st == [true] then [p item u] else [false]) [init] =
      [init && xs.all (fun item => p item u)] := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.all_cons]
      cases init
      · have h0 : (if ([false] == [true]) = true then [p x u] else [false]) = [false] := rfl
        rw [h0, ih false]
        rfl
      · have h1 : (if ([true] == [true]) = true then [p x u] else [false]) = [p x u] := rfl
        rw [h1, ih (p x u)]
        rfl

private theorem core_pairListAll_of {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u =>
      match decodePairList (xsFn u) with
      | none => [false]
      | some xs => [xs.all (fun item => p item u)]) := by
  let itemStep : BWord → BWord → BWord → BWord := fun item st u =>
    if st == [true] then [p item u] else [false]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_comp hp (core_pair core_fst (core_snd_of core_snd)))
      (core_const [false])).of_eq fun q => by
      dsimp only [itemStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases hq : fstWord (sndWord q) == [true] <;> simp_all
  have hfold := core_pairListFoldl_bounded hxs (core_const [true]) hstep
    (fun _ st => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inl rfl)
    (fun u item st _ h => by
      refine ⟨by rcases h with rfl | rfl <;> simp, ?_⟩
      dsimp only [itemStep]
      split_ifs <;> cases p item u <;> simp)
  have hok := core_isPairList_of hxs
  refine (core_ite hok hfold (core_const [false])).of_eq fun u => ?_
  rcases hd : decodePairList (xsFn u) with _ | xs
  · simp
  · have henc := decodePairList_sound hd
    have hge := length_le_encodePairList xs
    have hfold_eq :
        (xsFn u).foldl (fun acc _ =>
          let rem := fstWord acc
          let st := sndWord acc
          if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
          (pairWord (xsFn u) [true]) =
        pairWord [] (xs.foldl (fun st item => itemStep item st u) [true]) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl itemStep u xs [true] (encodePairList xs) hge
    simp only [Option.isSome_some, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte]
    change sndWord ((xsFn u).foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (xsFn u) [true])) = [xs.all fun item => p item u]
    rw [hfold_eq, sndWord_pairWord, listAllStep_eq p u xs true]
    rfl

private theorem listMemStep_eq (tgt : BWord) (xs : List BWord) (init : Bool) :
    xs.foldl (fun st item => if st == [true] then [true] else [item == tgt]) [init] =
      [init || xs.any (fun item => item == tgt)] := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.any_cons]
      cases init
      · have h0 : (if ([false] == [true]) = true then [true] else [x == tgt]) = [x == tgt] := rfl
        rw [h0, ih (x == tgt)]
        rfl
      · have h1 : (if ([true] == [true]) = true then [true] else [x == tgt]) = [true] := rfl
        rw [h1, ih true]
        rfl

private theorem core_pairListMem_of {tgtFn xsFn : BWord → BWord}
    (htgt : CorePolyTimeFn tgtFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u =>
      match decodePairList (xsFn u) with
      | none => [false]
      | some xs => [xs.any (fun item => item == tgtFn u)]) := by
  let itemStep : BWord → BWord → BWord → BWord := fun item st u =>
    if st == [true] then [true] else [item == tgtFn u]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_const [true])
      (core_eq core_fst (core_comp htgt (core_snd_of core_snd)))).of_eq fun q => by
      dsimp only [itemStep]
      cases hq : fstWord (sndWord q) == [true]
      · simp
      · simp
  have hfold := core_pairListFoldl_bounded hxs (core_const [false]) hstep
    (fun _ st => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun u item st _ h => by
      refine ⟨by rcases h with rfl | rfl <;> simp, ?_⟩
      dsimp only [itemStep]
      split_ifs <;> cases (item == tgtFn u) <;> simp)
  have hok := core_isPairList_of hxs
  refine (core_ite hok hfold (core_const [false])).of_eq fun u => ?_
  rcases hd : decodePairList (xsFn u) with _ | xs
  · simp
  · have henc := decodePairList_sound hd
    have hge := length_le_encodePairList xs
    have hfold_eq :
        (xsFn u).foldl (fun acc _ =>
          let rem := fstWord acc
          let st := sndWord acc
          if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
          (pairWord (xsFn u) [false]) =
        pairWord [] (xs.foldl (fun st item => itemStep item st u) [false]) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl itemStep u xs [false] (encodePairList xs) hge
    simp only [Option.isSome_some, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte]
    change sndWord ((xsFn u).foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (xsFn u) [false])) = [xs.any fun item => item == tgtFn u]
    rw [hfold_eq, sndWord_pairWord, listMemStep_eq (tgtFn u) xs false]
    rfl

private def reversePairListWord (z : BWord) : BWord :=
  match decodePairList z with
  | none => []
  | some xs => encodePairList xs.reverse

private theorem reversePairListStep_eq (xs : List BWord) (acc : List BWord) :
    xs.foldl (fun st item => pairWord item st) (encodePairList acc) =
      encodePairList (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (x :: acc)

private theorem core_reversePairList_of {xsFn : BWord → BWord} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => reversePairListWord (xsFn u)) := by
  obtain ⟨Cx, Dx, hCx⟩ := corePolyTimeFn_output_length_bound hxs
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) st)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_pair (core_fst_of p_rem) p_st))).of_eq fun p => by
      dsimp only [loopStep]
      cases hr : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons _ _ => simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs (core_const [])) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧ rem.length + st.length ≤ (xsFn u).length)
    (2 * Cx + 2) Dx
    (fun u => ⟨xsFn u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (u.length + 1) ^ Dx := Nat.pow_pos (Nat.succ_pos _)
      have hlen_eq : (2 * Cx + 2) * (u.length + 1) ^ Dx =
          2 * (Cx * (u.length + 1) ^ Dx) + 2 * (u.length + 1) ^ Dx := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have hx : (xsFn u).length ≤ Cx * (u.length + 1) ^ Dx := hCx u
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hpair : 2 * (fstWord (b :: bs)).length + 1 + (sndWord (b :: bs)).length ≤
              (b :: bs).length := by
            rcases hu : unpairWord (b :: bs) with _ | ⟨hd, tl⟩
            · simp [fstWord, sndWord, hu]
            · have hz : b :: bs = pairWord hd tl := by
                dsimp only [unpairWord] at hu
                rcases hp : parseUnary (b :: bs) with _ | ⟨n, r⟩
                · simp [hp] at hu
                · simp only [hp] at hu
                  split at hu
                  · rename_i hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hu
                    rcases hu with ⟨rfl, rfl⟩
                    have hln : (r.take n).length = n := List.length_take_of_le hle
                    simp only [pairWord, hln]
                    rw [parseUnary_sound hp, List.append_assoc, List.take_append_drop]
                  · simp at hu
              have hf : fstWord (b :: bs) = hd := by simp [fstWord, hu]
              have hs : sndWord (b :: bs) = tl := by simp [sndWord, hu]
              rw [hf, hs]
              conv_rhs => rw [hz]
              rw [pairWord_length]
              omega
          refine ⟨sndWord (b :: bs), pairWord (fstWord (b :: bs)) st, rfl, ?_⟩
          rw [pairWord_length]
          omega)
  have hok := core_isPairList_of hxs
  refine (core_ite hok (core_snd_of hfold) (core_const [])).of_eq fun u => ?_
  rcases hd : decodePairList (xsFn u) with _ | xs
  · simp [reversePairListWord, hd]
  · have henc := decodePairList_sound hd
    have hge := length_le_encodePairList xs
    have hfold_eq :
        (xsFn u).foldl (fun a b => loopStep b a u) (pairWord (xsFn u) []) =
        pairWord [] (xs.foldl (fun st item => pairWord item st) []) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl (fun item st _ => pairWord item st) u xs [] (encodePairList xs) hge
    have hrev := reversePairListStep_eq xs []
    simp only [List.append_nil, encodePairList] at hrev
    simp only [reversePairListWord, hd, Option.isSome_some, decide_true, List.head?_cons,
      beq_self_eq_true, ↓reduceIte]
    rw [hfold_eq, sndWord_pairWord, hrev]

/-- Indexed lookup into a reversed self-delimiting pair-list encoding. -/
def getRevWord (prevLen prevRev idxW : BWord) : BWord :=
  let dropW := idxW.foldl (fun acc b => if b then acc.tail else acc) prevLen.tail
  fstWord (dropW.foldl (fun acc b => if b then sndWord acc else acc) prevRev)

/-- Exact specification of `getRevWord` on a reversed `encodePairList`. -/
theorem getRevWord_eq {xs : List BWord} {idx : Nat} (hidx : idx < xs.length) :
    getRevWord (unary xs.length) (encodePairList xs.reverse) (unary idx) = xs[idx] := by
  dsimp only [getRevWord]
  have htail_len : ∀ (k : Nat) (w : BWord),
      (List.replicate k true).foldl (fun acc b => if b then acc.tail else acc) w = w.drop k := by
    intro k; induction k with
    | zero => intro w; rfl
    | succ k ih =>
        intro w; simp only [List.replicate_succ, List.foldl_cons, ↓reduceIte, ih]
        simp [List.drop_tail]
  have h1 : (unary idx).foldl (fun acc b => if b then acc.tail else acc) (unary xs.length).tail =
      unary (xs.length - 1 - idx) := by
    have hlen : ∃ m, xs.length = m + 1 := ⟨xs.length - 1, by omega⟩
    rcases hlen with ⟨m, hm⟩
    rw [hm, unary, List.replicate_succ]
    simp only [List.cons_append, List.tail_cons, unary, List.foldl_append, List.foldl_cons,
      List.foldl_nil, htail_len, Bool.false_eq_true, ↓reduceIte]
    have hle : idx ≤ m := by omega
    rw [List.drop_append_of_le_length (by simp [hle]), List.drop_replicate]
    have hsub : m - idx = xs.length - 1 - idx := by omega
    simp [hsub]
  rw [h1]
  have hsnd_drop : ∀ (k : Nat) (l : List BWord), k < l.length →
      (List.replicate k true).foldl (fun acc b => if b then sndWord acc else acc)
        (encodePairList l) = encodePairList (l.drop k) := by
    intro k; induction k with
    | zero => intro l _; rfl
    | succ k ih =>
        intro l hk
        cases l with
        | nil => simp at hk
        | cons y ys =>
            simp only [List.replicate_succ, List.foldl_cons, ↓reduceIte, encodePairList,
              sndWord_pairWord, List.drop_succ_cons]
            exact ih ys (by simp at hk; omega)
  have hdrop_k : xs.length - 1 - idx < xs.reverse.length := by simp; omega
  have h2 : (unary (xs.length - 1 - idx)).foldl (fun acc b => if b then sndWord acc else acc)
      (encodePairList xs.reverse) = encodePairList (xs.reverse.drop (xs.length - 1 - idx)) := by
    simp only [unary, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hsnd_drop _ _ hdrop_k, Bool.false_eq_true, ↓reduceIte]
  rw [h2]
  have hrev_idx : xs.reverse.drop (xs.length - 1 - idx) =
      xs[idx] :: (xs.reverse.drop (xs.length - idx)) := by
    have hlt_rev : xs.length - 1 - idx < xs.reverse.length := by simp; omega
    have hcons := List.drop_eq_getElem_cons hlt_rev
    have helem : xs.reverse[xs.length - 1 - idx] = xs[idx] := by
      rw [List.getElem_reverse]
      congr 1; omega
    rw [helem] at hcons
    have hidx_eq : xs.length - 1 - idx + 1 = xs.length - idx := by omega
    rw [hidx_eq] at hcons
    exact hcons
  rw [hrev_idx, encodePairList, fstWord_pairWord]

/-- Reversed pair-list lookup `getRevWord` lifts through `CorePolyTimeFn`. -/
theorem core_getRevWord_of {lenFn revFn idxFn : BWord → BWord}
    (hlen : CorePolyTimeFn lenFn) (hrev : CorePolyTimeFn revFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => getRevWord (lenFn u) (revFn u) (idxFn u)) := by
  obtain ⟨Cl, Dl, hCl⟩ := corePolyTimeFn_output_length_bound hlen
  obtain ⟨Cr, Dr, hCr⟩ := corePolyTimeFn_output_length_bound hrev
  let stepTail : Bool → BWord → BWord → BWord := fun b acc _ => if b then acc.tail else acc
  have hstepTail : CorePolyTimeFn
      (fun p => stepTail ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of core_fst)
      (core_tailW_of (core_fst_of core_snd)) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [stepTail]
      cases h : fstWord p with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hdropW := core_loopBits_bounded hidx (core_tailW_of hlen) hstepTail
    (fun u acc => acc.length ≤ (lenFn u).length) Cl Dl
    (fun _ => by simp)
    (fun u b acc hle => by
      refine ⟨le_trans hle (hCl u), ?_⟩
      cases b
      · exact hle
      · simp only [stepTail, ↓reduceIte]
        exact le_trans (by simp) hle)
  let stepSnd : Bool → BWord → BWord → BWord := fun b acc _ => if b then sndWord acc else acc
  have hstepSnd : CorePolyTimeFn
      (fun p => stepSnd ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of core_fst)
      (core_snd_of (core_fst_of core_snd)) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [stepSnd]
      cases h : fstWord p with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hres := core_loopBits_bounded hdropW hrev hstepSnd
    (fun u acc => acc.length ≤ (revFn u).length) Cr Dr
    (fun _ => Nat.le_refl _)
    (fun u b acc hle => by
      refine ⟨le_trans hle (hCr u), ?_⟩
      cases b <;> simp [stepSnd, hle]; exact le_trans (sndWord_length_le _) hle)
  exact core_fst_of hres

private def checkRawLitW (nW ltW : BWord) : Bool :=
  (unpairWord ltW).isSome && (fstWord ltW == [true] || fstWord ltW == [false]) &&
    (isUnaryWordBool (sndWord ltW) && isUnaryWordBool nW &&
      decide ((sndWord ltW).length < nW.length))

private theorem checkRawLitW_iff {n : Nat} {ltW : BWord} :
    checkRawLitW (unary n) ltW = true ↔ ∃ l : Lit n, ltW = encodeLitW l := by
  constructor
  · intro h
    simp only [checkRawLitW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hu, hsign⟩, ⟨hv, _⟩, hlen⟩
    obtain ⟨v, hv_eq⟩ := (isUnaryWordBool_iff _).mp hv
    have hvlt : v < n := by
      rw [hv_eq, unary_length, unary_length] at hlen
      exact Nat.succ_lt_succ_iff.mp (decide_eq_true_eq.mp hlen)
    have hlt_eq : ltW = pairWord (fstWord ltW) (sndWord ltW) := by
      have := unpairWord_isSome_iff_eq_pairWord ltW
      rw [hu] at this
      exact beq_iff_eq.mp this.symm
    rcases hsign with hpos | hneg
    · refine ⟨⟨⟨v, hvlt⟩, true⟩, ?_⟩
      rw [encodeLitW, ← hpos, ← hv_eq, ← hlt_eq]
    · refine ⟨⟨⟨v, hvlt⟩, false⟩, ?_⟩
      rw [encodeLitW, ← hneg, ← hv_eq, ← hlt_eq]
  · rintro ⟨l, rfl⟩
    simp only [checkRawLitW, encodeLitW, unpairWord_pairWord, Option.isSome_some,
      fstWord_pairWord, sndWord_pairWord, Bool.true_and, unary_length]
    have h1 : ([l.sign] == [true] || [l.sign] == [false]) = true := by
      cases l.sign <;> rfl
    have h2 : isUnaryWordBool (unary l.var.val) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    have h3 : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    simp [h2, h3, l.var.isLt]

private theorem core_checkRawLitW :
    CorePolyTimeFn (fun q => [checkRawLitW (fstWord q) (sndWord q)]) := by
  let p_n := core_fst
  let p_lt := core_snd
  have hu := core_unpair_isSome_of p_lt
  have hsign := core_ite (core_eq (core_fst_of p_lt) (core_const [true]))
    (core_const [true]) (core_eq (core_fst_of p_lt) (core_const [false]))
  have hvar := core_unaryLT_of (core_snd_of p_lt) p_n
  exact (core_ite hu (core_ite hsign hvar (core_const [false])) (core_const [false])).of_eq fun q => by
    dsimp only [checkRawLitW]
    cases hu_q : (unpairWord (sndWord q)).isSome
    · simp
    · cases hs : (fstWord (sndWord q) == [true]) <;>
      cases hf : (fstWord (sndWord q) == [false]) <;>
      simp

private def checkRawClauseW (nW cW : BWord) : Bool :=
  match decodePairList cW with
  | none => false
  | some lits => lits.all (fun ltW => checkRawLitW nW ltW)

private theorem checkRawClauseW_iff {n : Nat} {cW : BWord} :
    checkRawClauseW (unary n) cW = true ↔ ∃ c : Clause n, cW = encodeClauseW c := by
  constructor
  · intro h
    dsimp only [checkRawClauseW] at h
    rcases hd : decodePairList cW with _ | lits
    · simp [hd] at h
    · simp only [hd, List.all_eq_true] at h
      have henc := decodePairList_sound hd
      suffices hex : ∀ ws : List BWord, (∀ w ∈ ws, checkRawLitW (unary n) w = true) →
          ∃ c : Clause n, ws = c.map encodeLitW by
        obtain ⟨c, hc⟩ := hex lits h
        exact ⟨c, by rw [henc, encodeClauseW, hc]⟩
      intro ws hws
      induction ws with
      | nil => exact ⟨[], rfl⟩
      | cons w rest ih =>
          obtain ⟨l, hl⟩ := (checkRawLitW_iff).mp (hws w List.mem_cons_self)
          obtain ⟨c, hc⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          exact ⟨l :: c, by simp [hl, hc]⟩
  · rintro ⟨c, rfl⟩
    simp only [checkRawClauseW, encodeClauseW, decodePairList_encode, List.all_eq_true]
    intro lt hlt
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
    exact (checkRawLitW_iff).mpr ⟨l, rfl⟩

private theorem core_checkRawClauseW :
    CorePolyTimeFn (fun q => [checkRawClauseW (fstWord q) (sndWord q)]) := by
  have hp : CorePolyTimeFn (fun x => [checkRawLitW (fstWord (sndWord x)) (fstWord x)]) :=
    (core_comp core_checkRawLitW (core_pair (core_fst_of core_snd) core_fst)).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hall := core_pairListAll_of (xsFn := sndWord) (p := fun lt q => checkRawLitW (fstWord q) lt)
    core_snd hp
  exact hall.of_eq fun q => by
    dsimp only [checkRawClauseW]
    cases hd : decodePairList (sndWord q) with
    | none => rfl
    | some lits => rfl

/-- Computable validator for raw `encodeCNFW` binary encodings over variable bound `nW`. -/
def checkRawCNFW (nW cnfW : BWord) : Bool :=
  isUnaryWordBool nW &&
    match decodePairList cnfW with
    | none => false
    | some cs => cs.all (fun cW => checkRawClauseW nW cW)

/-- Exact characterization of `checkRawCNFW`: succeeds iff `nW = unary n` and `cnfW = encodeCNFW cnf`. -/
theorem checkRawCNFW_iff {nW cnfW : BWord} :
    checkRawCNFW nW cnfW = true ↔ ∃ (n : Nat) (cnf : CNF n), nW = unary n ∧ cnfW = encodeCNFW cnf := by
  constructor
  · intro h
    simp only [checkRawCNFW, Bool.and_eq_true] at h
    obtain ⟨hn, hc⟩ := h
    obtain ⟨n, rfl⟩ := (isUnaryWordBool_iff nW).mp hn
    rcases hd : decodePairList cnfW with _ | cs
    · simp [hd] at hc
    · simp only [hd, List.all_eq_true] at hc
      have henc := decodePairList_sound hd
      suffices hex : ∀ ws : List BWord, (∀ w ∈ ws, checkRawClauseW (unary n) w = true) →
          ∃ cnf : CNF n, ws = cnf.map encodeClauseW by
        obtain ⟨cnf, hcnf⟩ := hex cs hc
        exact ⟨n, cnf, rfl, by rw [henc, encodeCNFW, hcnf]⟩
      intro ws hws
      induction ws with
      | nil => exact ⟨[], rfl⟩
      | cons w rest ih =>
          obtain ⟨c, hc0⟩ := (checkRawClauseW_iff).mp (hws w List.mem_cons_self)
          obtain ⟨cnf, hcnf⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          exact ⟨c :: cnf, by simp [hc0, hcnf]⟩
  · rintro ⟨n, cnf, rfl, rfl⟩
    simp only [checkRawCNFW, encodeCNFW, decodePairList_encode, Bool.and_eq_true, List.all_eq_true]
    refine ⟨(isUnaryWordBool_iff _).mpr ⟨n, rfl⟩, fun cW hcW => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcW
    exact (checkRawClauseW_iff).mpr ⟨c, rfl⟩

/-- `checkRawCNFW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRawCNFW :
    CorePolyTimeFn (fun q => [checkRawCNFW (fstWord q) (sndWord q)]) := by
  have hp : CorePolyTimeFn (fun x => [checkRawClauseW (fstWord (sndWord x)) (fstWord x)]) :=
    (core_comp core_checkRawClauseW (core_pair (core_fst_of core_snd) core_fst)).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hall := core_pairListAll_of (xsFn := sndWord) (p := fun c q => checkRawClauseW (fstWord q) c)
    core_snd hp
  exact (core_ite (core_comp core_isUnaryWordBool core_fst) hall (core_const [false])).of_eq fun q => by
    dsimp only [checkRawCNFW]
    cases hu : isUnaryWordBool (fstWord q)
    · simp
    · simp only [Bool.true_and]
      cases decodePairList (sndWord q) with
      | none => rfl
      | some cs => rfl

/-- Strict length bound on `fstWord` / `sndWord` inside non-empty `pairWord` encodings. -/
theorem pairWord_decons_len_lt {b : Bool} {bs : BWord} :
    2 * (fstWord (b :: bs)).length + 1 + (sndWord (b :: bs)).length ≤ (b :: bs).length := by
  rcases hu : unpairWord (b :: bs) with _ | ⟨hd, tl⟩
  · simp [fstWord, sndWord, hu]
  · have hz : b :: bs = pairWord hd tl := by
      dsimp only [unpairWord] at hu
      rcases hp : parseUnary (b :: bs) with _ | ⟨n, r⟩
      · simp [hp] at hu
      · simp only [hp] at hu
        split at hu
        · rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hln : (r.take n).length = n := List.length_take_of_le hle
          simp only [pairWord, hln]
          rw [parseUnary_sound hp, List.append_assoc, List.take_append_drop]
        · simp at hu
    have hf : fstWord (b :: bs) = hd := by simp [fstWord, hu]
    have hs : sndWord (b :: bs) = tl := by simp [sndWord, hu]
    rw [hf, hs]
    conv_rhs => rw [hz]
    rw [pairWord_length]
    omega

/-- Length bound on `fstWord` / `sndWord` inside `pairWord` encodings. -/
theorem pairWord_decons_len_le (w : BWord) :
    2 * (fstWord w).length + 1 + (sndWord w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [fstWord, sndWord, unpairWord, parseUnary]
  | cons _ _ => exact le_trans pairWord_decons_len_lt (Nat.le_succ _)

private def encodeLitBodyW (ltW : BWord) : BWord :=
  if fstWord ltW == [true] then [true, true, true] ++ sndWord ltW
  else [false, true, true, true, true] ++ sndWord ltW

private theorem encodeLitBodyW_eq {n : Nat} (l : Lit n) :
    encodeLitBodyW (encodeLitW l) = encodeBody (PigeonholeTreeResolution.Lit.toFormula l) := by
  dsimp only [encodeLitBodyW, encodeLitW, PigeonholeTreeResolution.Lit.toFormula]
  rw [fstWord_pairWord, sndWord_pairWord]
  cases l.sign
  · rfl
  · rfl

private def encodeClauseBodyW (cW : BWord) : BWord :=
  (reversePairListWord cW).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem)
      ([false, true, true, false, false, true] ++ encodeLitBodyW (fstWord rem) ++ [false, true] ++ st))
    (pairWord (reversePairListWord cW) [false, false])

private theorem encodeClauseBodyW_eq {n : Nat} (c : Clause n) :
    sndWord (encodeClauseBodyW (encodeClauseW c)) =
      encodeBody (PigeonholeTreeResolution.Clause.toFormula c) := by
  dsimp only [encodeClauseBodyW, reversePairListWord, encodeClauseW]
  rw [decodePairList_encode]
  have hge := length_le_encodePairList (c.map encodeLitW).reverse
  let itemStep : BWord → BWord → BWord → BWord := fun ltW st _ =>
    [false, true, true, false, false, true] ++ encodeLitBodyW ltW ++ [false, true] ++ st
  have hfold := pairList_step_foldl itemStep [] (c.map encodeLitW).reverse [false, false]
    (encodePairList (c.map encodeLitW).reverse) hge
  change sndWord ((encodePairList (c.map encodeLitW).reverse).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st []))
    (pairWord (encodePairList (c.map encodeLitW).reverse) [false, false])) =
    encodeBody (PigeonholeTreeResolution.Clause.toFormula c)
  rw [hfold, sndWord_pairWord]
  suffices hrev : ∀ (l : Clause n) (acc : BWord),
      (l.map encodeLitW).reverse.foldl (fun st ltW => itemStep ltW st []) acc =
        l.foldr (fun lt s => [false, true, true, false, false, true] ++
          encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++ s) acc by
    have h0 := hrev c [false, false]
    rw [h0]
    clear h0 hrev hfold hge itemStep
    induction c with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [List.foldr_cons, PigeonholeTreeResolution.Clause.toFormula,
          PigeonholeTreeResolution.orFormula, encodeBody]
        rw [← ih]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  intro l acc
  induction l generalizing acc with
  | nil => rfl
  | cons lt ls ih =>
      simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldr_cons]
      rw [ih]
      simp only [itemStep, encodeLitBodyW_eq, List.append_assoc]

private theorem core_encodeLitBodyW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encodeLitBodyW (f x)) :=
  (core_ite (core_eq (core_fst_of hf) (core_const [true]))
    (core_append (core_const [true, true, true]) (core_snd_of hf))
    (core_append (core_const [false, true, true, true, true]) (core_snd_of hf))).of_eq fun x => by
    dsimp only [encodeLitBodyW]
    cases h : fstWord (f x) == [true] <;> simp

private theorem core_encodeClauseBodyW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => sndWord (encodeClauseBodyW (f x))) := by
  let revFn := fun x => reversePairListWord (f x)
  have hrev : CorePolyTimeFn revFn := core_reversePairList_of hf
  obtain ⟨Cr, Dr, hCr⟩ := corePolyTimeFn_output_length_bound hrev
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem)
      ([false, true, true, false, false, true] ++ encodeLitBodyW (fstWord rem) ++ [false, true] ++ st)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    let body := core_append (core_const [false, true, true, false, false, true])
      (core_append (core_encodeLitBodyW_of (core_fst_of p_rem))
        (core_append (core_const [false, true]) p_st))
    exact (core_ite (core_isNil_of p_rem) p_acc (core_pair (core_snd_of p_rem) body)).of_eq fun p => by
      dsimp only [loopStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hrev (core_pair hrev (core_const [false, false])) hloopStep
    (fun x acc => ∃ rem st, acc = pairWord rem st ∧
      16 * rem.length + st.length ≤ 16 * (revFn x).length + 16)
    (32 * Cr + 64) Dr
    (fun x => ⟨revFn x, [false, false], rfl, by simp⟩)
    (fun x _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (x.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hx := hCr x
      have hlen_eq : (32 * Cr + 64) * (x.length + 1) ^ Dr =
          32 * (Cr * (x.length + 1) ^ Dr) + 64 * (x.length + 1) ^ Dr := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hpair := @pairWord_decons_len_lt b bs
          have hlit_len : (encodeLitBodyW (fstWord (b :: bs))).length ≤
              (fstWord (b :: bs)).length + 5 := by
            dsimp only [encodeLitBodyW]
            have := sndWord_length_le (fstWord (b :: bs))
            split_ifs <;> simp <;> omega
          refine ⟨sndWord (b :: bs), _, rfl, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlit_len ⊢
          omega)
  exact core_snd_of hfold

/-- Computable binary translator mapping `(nW, encodeCNFW cnf)` to `encodeFormula cnf.toFormula`. -/
def encodeCanonicalFormulaW (nW cnfW : BWord) : BWord :=
  nW ++ sndWord ((reversePairListWord cnfW).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem)
      ([true, false] ++ sndWord (encodeClauseBodyW (fstWord rem)) ++ st))
    (pairWord (reversePairListWord cnfW) [false, true, false, false]))

/-- Exact correctness of `encodeCanonicalFormulaW` on valid `encodeCNFW cnf` inputs. -/
theorem encodeCanonicalFormulaW_eq {n : Nat} (cnf : CNF n) :
    encodeCanonicalFormulaW (unary n) (encodeCNFW cnf) = encodeFormula cnf.toFormula := by
  dsimp only [encodeCanonicalFormulaW, encodeFormula, reversePairListWord, encodeCNFW]
  rw [decodePairList_encode]
  congr 1
  have hge := length_le_encodePairList (cnf.map encodeClauseW).reverse
  let itemStep : BWord → BWord → BWord → BWord := fun cW st _ =>
    [true, false] ++ sndWord (encodeClauseBodyW cW) ++ st
  have hfold := pairList_step_foldl itemStep [] (cnf.map encodeClauseW).reverse
    [false, true, false, false] (encodePairList (cnf.map encodeClauseW).reverse) hge
  change sndWord ((encodePairList (cnf.map encodeClauseW).reverse).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st []))
    (pairWord (encodePairList (cnf.map encodeClauseW).reverse) [false, true, false, false])) =
    encodeBody cnf.toFormula
  rw [hfold, sndWord_pairWord]
  suffices hrev : ∀ (cs : CNF n) (acc : BWord),
      (cs.map encodeClauseW).reverse.foldl (fun st cW => itemStep cW st []) acc =
        cs.foldr (fun c s => [true, false] ++
          encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++ s) acc by
    have h0 := hrev cnf [false, true, false, false]
    rw [h0]
    clear h0 hrev hfold hge itemStep
    induction cnf with
    | nil => rfl
    | cons c cs ih =>
        dsimp only [List.foldr_cons, PigeonholeTreeResolution.CNF.toFormula, encodeBody]
        rw [← ih]
  intro cs acc
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldr_cons]
      rw [ih]
      simp only [itemStep, encodeClauseBodyW_eq, List.append_assoc]

/-- `encodeCanonicalFormulaW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_encodeCanonicalFormulaW :
    CorePolyTimeFn (fun q => encodeCanonicalFormulaW (fstWord q) (sndWord q)) := by
  let revFn := fun q => reversePairListWord (sndWord q)
  have hrev : CorePolyTimeFn revFn := core_reversePairList_of core_snd
  obtain ⟨Cr, Dr, hCr⟩ := corePolyTimeFn_output_length_bound hrev
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem)
      ([true, false] ++ sndWord (encodeClauseBodyW (fstWord rem)) ++ st)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    let body := core_append (core_const [true, false])
      (core_append (core_encodeClauseBodyW_of (core_fst_of p_rem)) p_st)
    exact (core_ite (core_isNil_of p_rem) p_acc (core_pair (core_snd_of p_rem) body)).of_eq fun p => by
      dsimp only [loopStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hrev (core_pair hrev (core_const [false, true, false, false]))
    hloopStep
    (fun q acc => ∃ rem st, acc = pairWord rem st ∧
      20 * rem.length + st.length ≤ 20 * (revFn q).length + 20)
    (40 * Cr + 40) Dr
    (fun q => ⟨revFn q, [false, true, false, false], rfl, by simp⟩)
    (fun q _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (q.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hq := hCr q
      have hlen_eq : (40 * Cr + 40) * (q.length + 1) ^ Dr =
          40 * (Cr * (q.length + 1) ^ Dr) + 40 * (q.length + 1) ^ Dr := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hpair := @pairWord_decons_len_lt b bs
          have hcb_len : (sndWord (encodeClauseBodyW (fstWord (b :: bs)))).length ≤
              16 * (fstWord (b :: bs)).length + 16 := by
            dsimp only [encodeClauseBodyW]
            set rv := reversePairListWord (fstWord (b :: bs))
            have hrv_len : rv.length ≤ (fstWord (b :: bs)).length := by
              dsimp only [rv, reversePairListWord]
              rcases hd' : decodePairList (fstWord (b :: bs)) with _ | ls
              · simp
              · have hs := decodePairList_sound hd'
                have hrev_len : ∀ l : List BWord,
                    (encodePairList l.reverse).length = (encodePairList l).length := by
                  intro l
                  suffices hsum : ∀ u : List BWord,
                      (encodePairList u).length = 2 * (u.map List.length).sum + u.length by
                    rw [hsum, hsum]; simp [List.map_reverse, List.sum_reverse]
                  intro u; induction u with
                  | nil => rfl
                  | cons y ys ihy =>
                      simp only [encodePairList, pairWord_length, List.map_cons, List.sum_cons,
                        List.length_cons, ihy]
                      omega
                rw [hs, hrev_len]
            have hstep_b : ∀ (bits acc : BWord),
                (∃ r s, acc = pairWord r s ∧ 16 * r.length + s.length ≤ 16 * rv.length + 16) →
                let out := bits.foldl (fun a _ =>
                  let rem1 := fstWord a; let st1 := sndWord a
                  if rem1.isEmpty then a else pairWord (sndWord rem1)
                    ([false, true, true, false, false, true] ++ encodeLitBodyW (fstWord rem1) ++
                      [false, true] ++ st1)) acc
                (sndWord out).length ≤ 16 * rv.length + 16 := by
              intro bits
              induction bits with
              | nil =>
                  rintro acc ⟨r, s, rfl, h⟩
                  simp only [List.foldl_nil, sndWord_pairWord]; omega
              | cons _ bs1 ih1 =>
                  rintro acc ⟨r, s, rfl, h⟩
                  apply ih1
                  cases r with
                  | nil => exact ⟨[], s, rfl, h⟩
                  | cons c0 cs0 =>
                      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                        Bool.false_eq_true, ↓reduceIte]
                      have hp0 := @pairWord_decons_len_lt c0 cs0
                      have hl0 : (encodeLitBodyW (fstWord (c0 :: cs0))).length ≤
                          (fstWord (c0 :: cs0)).length + 5 := by
                        dsimp only [encodeLitBodyW]
                        have := sndWord_length_le (fstWord (c0 :: cs0))
                        split_ifs <;> simp <;> omega
                      refine ⟨sndWord (c0 :: cs0), _, rfl, ?_⟩
                      simp only [List.length_append, List.length_cons, List.length_nil] at hl0 ⊢
                      omega
            exact le_trans (hstep_b rv (pairWord rv [false, false])
              ⟨rv, [false, false], rfl, by simp⟩) (by omega)
          refine ⟨sndWord (b :: bs), _, rfl, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hcb_len ⊢
          omega)
  exact core_append core_fst (core_snd_of hfold)

private def stepClauseW (stW : BWord) : BWord :=
  let tag := fstWord stW
  let body := sndWord stW
  if tag == [false] then body
  else if tag == [true, false] then sndWord body
  else sndWord (sndWord (sndWord body))

private theorem stepClauseW_length_le (stW : BWord) :
    (stepClauseW stW).length ≤ stW.length := by
  dsimp only [stepClauseW]
  split_ifs
  · exact sndWord_length_le _
  · exact le_trans (sndWord_length_le _) (sndWord_length_le _)
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (sndWord_length_le _)))

private theorem core_stepClauseW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => stepClauseW (f x)) :=
  (core_ite (core_eq (core_fst_of hf) (core_const [false]))
    (core_snd_of hf)
    (core_ite (core_eq (core_fst_of hf) (core_const [true, false]))
      (core_snd_of (core_snd_of hf))
      (core_snd_of (core_snd_of (core_snd_of (core_snd_of hf)))))).of_eq fun x => by
    dsimp only [stepClauseW]
    cases fstWord (f x) == [false] <;> cases fstWord (f x) == [true, false] <;> simp

/-- Boolean conjunction of single-bit `CorePolyTimeFn` predicates is `CorePolyTimeFn`. -/
theorem core_andW {a b : BWord → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_ite ha hb (core_const [false])).of_eq fun x => by cases a x <;> rfl

private theorem core_orW {a b : BWord → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x || b x]) :=
  (core_ite ha (core_const [true]) hb).of_eq fun x => by cases a x <;> rfl

private theorem core_pairListMemW_of {xFn xsFn : BWord → BWord}
    (hx : CorePolyTimeFn xFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u =>
      [match decodePairList (xsFn u) with
       | none => false
       | some xs => xs.any (fun item => item == xFn u)]) :=
  (core_pairListMem_of hx hxs).of_eq fun u => by cases decodePairList (xsFn u) <;> rfl

private def checkAxiomStepW (nW cnfW stW : BWord) : Bool :=
  let body := sndWord stW
  (unpairWord stW).isSome && checkRawClauseW nW body &&
    match decodePairList cnfW with
    | none => false
    | some cs => cs.any (fun item => item == body)

private theorem core_checkAxiomStepW :
    CorePolyTimeFn (fun u =>
      [checkAxiomStepW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) := by
  let p_n := core_fst
  let p_cnf := core_fst_of core_snd
  let p_st := core_snd_of core_snd
  let p_body := core_snd_of p_st
  have h1 := core_unpair_isSome_of p_st
  have h2 : CorePolyTimeFn (fun u =>
      [checkRawClauseW (fstWord u) (sndWord (sndWord (sndWord u)))]) :=
    (core_comp core_checkRawClauseW (core_pair p_n p_body)).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h3 := core_pairListMemW_of p_body p_cnf
  exact (core_andW (core_andW h1 h2) h3).of_eq fun u => by
    dsimp only [checkAxiomStepW]

private def checkWeakenStepW (nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let idxW := fstWord body
  let cW := sndWord body
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (isUnaryWordBool idxW && isUnaryWordBool prevLen && decide (idxW.length < prevLen.length)) &&
    checkRawClauseW nW cW &&
    match decodePairList (getRevWord prevLen prevRev idxW) with
    | none => false
    | some lits => lits.all (fun lt =>
        match decodePairList cW with
        | none => false
        | some cl => cl.any (fun x => x == lt))

private theorem core_checkWeakenStepW :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let plen := fstWord r1
      let r2 := sndWord r1
      let prev := fstWord r2
      let stW := sndWord r2
      [checkWeakenStepW nW plen prev stW]) := by
  let p_n := core_fst
  let p_r1 := core_snd
  let p_plen := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_prev := core_fst_of p_r2
  let p_st := core_snd_of p_r2
  let p_body := core_snd_of p_st
  let p_idx := core_fst_of p_body
  let p_cw := core_snd_of p_body
  let p_c0 := core_getRevWord_of p_plen p_prev p_idx
  have hcw : CorePolyTimeFn (fun u => [checkRawClauseW (fstWord u)
      (sndWord (sndWord (sndWord (sndWord (sndWord u)))))]) :=
    (core_comp core_checkRawClauseW (core_pair p_n p_cw)).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h_all_sub : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ls => ls.all (fun lt =>
           match decodePairList (sndWord q) with
           | none => false
           | some cl => cl.any (fun x => x == lt))]) :=
    (core_pairListAll_of (xsFn := fstWord)
      (p := fun lt q => match decodePairList (sndWord q) with
        | none => false | some cl => cl.any fun x => x == lt)
      core_fst (core_pairListMemW_of core_fst (core_snd_of core_snd))).of_eq fun q => by
      cases decodePairList (fstWord q) <;> rfl
  have hsub : CorePolyTimeFn (fun u =>
      [match decodePairList (getRevWord (fstWord (sndWord u))
          (fstWord (sndWord (sndWord u)))
          (fstWord (sndWord (sndWord (sndWord (sndWord u)))))) with
       | none => false
       | some ls => ls.all (fun lt =>
           match decodePairList (sndWord (sndWord (sndWord (sndWord (sndWord u))))) with
           | none => false | some cl => cl.any fun x => x == lt)]) :=
    (core_comp h_all_sub (core_pair p_c0 p_cw)).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact (core_andW (core_andW (core_andW (core_andW
    (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body))
    (core_unaryLT_of p_idx p_plen)) hcw) hsub).of_eq fun u => by
    dsimp only [checkWeakenStepW]

private def checkResolveStepW (nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let vW := fstWord body
  let b1 := sndWord body
  let iLW := fstWord b1
  let b2 := sndWord b1
  let iRW := fstWord b2
  let cW := sndWord b2
  let posV := pairWord [true] vW
  let negV := pairWord [false] vW
  let cL := getRevWord prevLen prevRev iLW
  let cR := getRevWord prevLen prevRev iRW
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (unpairWord b1).isSome && (unpairWord b2).isSome &&
    (isUnaryWordBool vW && isUnaryWordBool nW && decide (vW.length < nW.length)) &&
    (isUnaryWordBool iLW && isUnaryWordBool prevLen && decide (iLW.length < prevLen.length)) &&
    (isUnaryWordBool iRW && isUnaryWordBool prevLen && decide (iRW.length < prevLen.length)) &&
    checkRawClauseW nW cW &&
    (match decodePairList cL with | none => false | some ls => ls.any (fun x => x == posV)) &&
    (match decodePairList cR with | none => false | some ls => ls.any (fun x => x == negV)) &&
    (match decodePairList cL with
     | none => false
     | some ls => ls.all (fun lt => lt == posV ||
         match decodePairList cW with | none => false | some cl => cl.any (fun x => x == lt))) &&
    (match decodePairList cR with
     | none => false
     | some ls => ls.all (fun lt => lt == negV ||
         match decodePairList cW with | none => false | some cl => cl.any (fun x => x == lt)))

private theorem core_checkResolveStepW :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let plen := fstWord r1
      let r2 := sndWord r1
      let prev := fstWord r2
      let stW := sndWord r2
      [checkResolveStepW nW plen prev stW]) := by
  let p_n := core_fst
  let p_r1 := core_snd
  let p_plen := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_prev := core_fst_of p_r2
  let p_st := core_snd_of p_r2
  let p_body := core_snd_of p_st
  let p_v := core_fst_of p_body
  let p_b1 := core_snd_of p_body
  let p_iL := core_fst_of p_b1
  let p_b2 := core_snd_of p_b1
  let p_iR := core_fst_of p_b2
  let p_cw := core_snd_of p_b2
  let p_posV := core_pair (core_const [true]) p_v
  let p_negV := core_pair (core_const [false]) p_v
  let p_cL := core_getRevWord_of p_plen p_prev p_iL
  let p_cR := core_getRevWord_of p_plen p_prev p_iR
  have hcw : CorePolyTimeFn (fun u =>
      [checkRawClauseW (fstWord u)
        (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord u)))))))]) :=
    (core_comp core_checkRawClauseW (core_pair p_n p_cw)).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h_all_lit : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ls => ls.all (fun lt => lt == fstWord (sndWord q) ||
           match decodePairList (sndWord (sndWord q)) with
           | none => false | some cl => cl.any (fun x => x == lt))]) :=
    (core_pairListAll_of (xsFn := fstWord)
      (p := fun lt q => lt == fstWord (sndWord q) ||
        match decodePairList (sndWord (sndWord q)) with
        | none => false | some cl => cl.any fun x => x == lt)
      core_fst (core_orW (core_eq core_fst (core_fst_of (core_snd_of core_snd)))
        (core_pairListMemW_of core_fst (core_snd_of (core_snd_of core_snd))))).of_eq fun q => by
      cases decodePairList (fstWord q) <;> rfl
  have h_subL : CorePolyTimeFn (fun u =>
      [match decodePairList (getRevWord (fstWord (sndWord u)) (fstWord (sndWord (sndWord u)))
          (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord u))))))) with
       | none => false
       | some ls => ls.all (fun lt =>
           lt == pairWord [true] (fstWord (sndWord (sndWord (sndWord (sndWord u))))) ||
           match decodePairList
               (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord u))))))) with
           | none => false | some cl => cl.any (fun x => x == lt))]) :=
    (core_comp h_all_lit (core_pair p_cL (core_pair p_posV p_cw))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h_subR : CorePolyTimeFn (fun u =>
      [match decodePairList (getRevWord (fstWord (sndWord u)) (fstWord (sndWord (sndWord u)))
          (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord u)))))))) with
       | none => false
       | some ls => ls.all (fun lt =>
           lt == pairWord [false] (fstWord (sndWord (sndWord (sndWord (sndWord u))))) ||
           match decodePairList
               (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord u))))))) with
           | none => false | some cl => cl.any (fun x => x == lt))]) :=
    (core_comp h_all_lit (core_pair p_cR (core_pair p_negV p_cw))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h_hdr := core_andW (core_andW (core_andW (core_unpair_isSome_of p_st)
    (core_unpair_isSome_of p_body)) (core_unpair_isSome_of p_b1)) (core_unpair_isSome_of p_b2)
  have h_bounds := core_andW (core_andW (core_unaryLT_of p_v p_n)
    (core_unaryLT_of p_iL p_plen)) (core_unaryLT_of p_iR p_plen)
  have h_mems := core_andW (core_pairListMemW_of p_posV p_cL) (core_pairListMemW_of p_negV p_cR)
  have h_subs := core_andW h_subL h_subR
  exact (core_andW (core_andW (core_andW (core_andW h_hdr h_bounds) hcw) h_mems) h_subs).of_eq
    fun u => by dsimp only [checkResolveStepW]; simp only [Bool.and_assoc]

private def checkOneStepW (nW cnfW prevLen prevRev stW : BWord) : Bool :=
  let tag := fstWord stW
  if tag == [false] then checkAxiomStepW nW cnfW stW
  else if tag == [true, false] then checkWeakenStepW nW prevLen prevRev stW
  else if tag == [true, true] then checkResolveStepW nW prevLen prevRev stW
  else false

private theorem core_checkOneStepW :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let cnfW := fstWord r1
      let r2 := sndWord r1
      let prevLen := fstWord r2
      let r3 := sndWord r2
      let prevRev := fstWord r3
      let stW := sndWord r3
      [checkOneStepW nW cnfW prevLen prevRev stW]) := by
  let p_n := core_fst
  let p_r1 := core_snd
  let p_cnf := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_plen := core_fst_of p_r2
  let p_r3 := core_snd_of p_r2
  let p_prev := core_fst_of p_r3
  let p_st := core_snd_of p_r3
  let p_tag := core_fst_of p_st
  have h1 : CorePolyTimeFn (fun u =>
      [checkAxiomStepW (fstWord u) (fstWord (sndWord u))
        (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkAxiomStepW (core_pair p_n (core_pair p_cnf p_st))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h2 : CorePolyTimeFn (fun u =>
      [checkWeakenStepW (fstWord u) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u)))) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkWeakenStepW
      (core_pair p_n (core_pair p_plen (core_pair p_prev p_st)))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have h3 : CorePolyTimeFn (fun u =>
      [checkResolveStepW (fstWord u) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u)))) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkResolveStepW
      (core_pair p_n (core_pair p_plen (core_pair p_prev p_st)))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  refine (core_ite (core_eq p_tag (core_const [false])) h1
    (core_ite (core_eq p_tag (core_const [true, false])) h2
      (core_ite (core_eq p_tag (core_const [true, true])) h3 (core_const [false])))).of_eq fun u => ?_
  dsimp only [checkOneStepW]
  cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [false] <;>
  cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [true, false] <;>
  cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [true, true] <;>
  simp

private def dagStepsLoopStep (stAcc u : BWord) : BWord :=
  let rem := fstWord stAcc
  if rem.isEmpty then stAcc
  else
    let metaW := sndWord stAcc
    let flags := fstWord metaW
    let ok := fstWord flags
    let prevs := sndWord metaW
    let prevLen := fstWord prevs
    let prevRev := sndWord prevs
    let nW := fstWord u
    let cnfW := fstWord (sndWord u)
    let stW := fstWord rem
    let cW := stepClauseW stW
    let stepOk := ok == [true] && checkOneStepW nW cnfW prevLen prevRev stW
    let flags' := pairWord [stepOk] [cW.isEmpty]
    let prevs' := pairWord (true :: prevLen) (pairWord cW prevRev)
    pairWord (sndWord rem) (pairWord flags' prevs')

/-- Computable verifier checking a raw `DAGResProof` step list against `nW` and `cnfW`. -/
def checkDAGStepsRawClean (nW cnfW stepsW : BWord) : Bool :=
  !stepsW.isEmpty && (decodePairList stepsW).isSome &&
    let init := pairWord stepsW
      (pairWord (pairWord [true] [false]) (pairWord [false] []))
    let res := stepsW.foldl (fun acc _ => dagStepsLoopStep acc (pairWord nW (pairWord cnfW []))) init
    let flags := fstWord (sndWord res)
    fstWord flags == [true] && sndWord flags == [true]

/-- `checkDAGStepsRawClean` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkDAGStepsRawClean :
    CorePolyTimeFn (fun u => [checkDAGStepsRawClean (fstWord u) (fstWord (sndWord u))
      (sndWord (sndWord u))]) := by
  let p_n := core_fst
  let p_cnf := core_fst_of core_snd
  let p_steps := core_snd_of core_snd
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u => dagStepsLoopStep acc u
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_acc
    let p_meta := core_snd_of p_acc
    let p_flags := core_fst_of p_meta
    let p_ok := core_fst_of p_flags
    let p_prevs := core_snd_of p_meta
    let p_plen := core_fst_of p_prevs
    let p_prev := core_snd_of p_prevs
    let p_st := core_fst_of p_rem
    have hcw : CorePolyTimeFn (fun p => stepClauseW (fstWord (fstWord (fstWord (sndWord p))))) :=
      core_stepClauseW_of p_st
    have hstep1 : CorePolyTimeFn (fun p =>
        [checkOneStepW (fstWord (sndWord (sndWord p)))
          (fstWord (sndWord (sndWord (sndWord p))))
          (fstWord (sndWord (sndWord (fstWord (sndWord p)))))
          (sndWord (sndWord (sndWord (fstWord (sndWord p)))))
          (fstWord (fstWord (fstWord (sndWord p))))]) :=
      (core_comp core_checkOneStepW
        (core_pair (core_fst_of p_u) (core_pair (core_fst_of (core_snd_of p_u))
          (core_pair p_plen (core_pair p_prev p_st))))).of_eq fun p => by
        dsimp only
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have hstepOk : CorePolyTimeFn (fun p =>
        [(fstWord (fstWord (sndWord (fstWord (sndWord p)))) == [true]) &&
          checkOneStepW (fstWord (sndWord (sndWord p)))
            (fstWord (sndWord (sndWord (sndWord p))))
            (fstWord (sndWord (sndWord (fstWord (sndWord p)))))
            (sndWord (sndWord (sndWord (fstWord (sndWord p)))))
            (fstWord (fstWord (fstWord (sndWord p))))]) :=
      core_andW (core_eq p_ok (core_const [true])) hstep1
    have hcNil : CorePolyTimeFn (fun p =>
        [(stepClauseW (fstWord (fstWord (fstWord (sndWord p))))).isEmpty]) :=
      (core_ite (core_isNil_of hcw) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases stepClauseW (fstWord (fstWord (fstWord (sndWord p)))) <;> rfl
    let p_flags' := core_pair hstepOk hcNil
    let p_prevs' := core_pair (core_consBit_of p_plen true) (core_pair hcw p_prev)
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_pair p_flags' p_prevs'))).of_eq fun p => by
      dsimp only [loopStep, dagStepsLoopStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b bs => rfl
  let p_init := core_pair p_steps
    (core_const (pairWord (pairWord [true] [false]) (pairWord [false] [])))
  have hfold := core_loopBits_bounded p_steps p_init hloopStep
    (fun u acc => ∃ rem ok le prevLen prevRev,
      acc = pairWord rem (pairWord (pairWord [ok] [le]) (pairWord prevLen prevRev)) ∧
      rem.length + prevRev.length ≤ (sndWord (sndWord u)).length ∧
      rem.length + prevLen.length ≤ (sndWord (sndWord u)).length + 1)
    16 1
    (fun u => ⟨sndWord (sndWord u), true, false, [false], [], rfl, by simp, by simp⟩)
    (fun u _ acc ⟨rem, ok, le, prevLen, prevRev, ha, hrev_b, hlen_b⟩ => by
      subst ha
      have h1 : 1 ≤ (u.length + 1) ^ 1 := Nat.pow_pos (Nat.succ_pos _)
      have hsteps_b : (sndWord (sndWord u)).length ≤ u.length :=
        le_trans (sndWord_length_le _) (sndWord_length_le _)
      refine ⟨by
          simp only [pairWord_length, List.length_cons, List.length_nil, Nat.pow_one]
          omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], ok, le, prevLen, prevRev, rfl, hrev_b, hlen_b⟩
      | cons b bs =>
          dsimp only [loopStep, dagStepsLoopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hp := @pairWord_decons_len_lt b bs
          have hcw := stepClauseW_length_le (fstWord (b :: bs))
          refine ⟨sndWord (b :: bs), _, _, true :: prevLen,
            pairWord (stepClauseW (fstWord (b :: bs))) prevRev, rfl, ?_, ?_⟩
          · rw [pairWord_length]; omega
          · simp only [List.length_cons]; omega)
  let p_flags := core_fst_of (core_snd_of hfold)
  let p_ok_out := core_eq (core_fst_of p_flags) (core_const [true])
  let p_le_out := core_eq (core_snd_of p_flags) (core_const [true])
  have hp_res : CorePolyTimeFn (fun u =>
      [let flags := fstWord (sndWord ((sndWord (sndWord u)).foldl
          (fun acc _ => dagStepsLoopStep acc u)
          (pairWord (sndWord (sndWord u))
            (pairWord (pairWord [true] [false]) (pairWord [false] [])))));
       fstWord flags == [true] && sndWord flags == [true]]) :=
    core_andW p_ok_out p_le_out
  have hp_pl : CorePolyTimeFn (fun u => [(decodePairList (sndWord (sndWord u))).isSome]) :=
    (core_isPairList_of p_steps).of_eq fun u => by
      cases decodePairList (sndWord (sndWord u)) <;> rfl
  have hp_ne : CorePolyTimeFn (fun u => [!(sndWord (sndWord u)).isEmpty]) :=
    (core_ite (core_isNil_of p_steps) (core_const [false]) (core_const [true])).of_eq fun u => by
      cases (sndWord (sndWord u)).isEmpty <;> rfl
  exact (core_andW (core_andW hp_ne hp_pl) hp_res).of_eq fun u => by
    dsimp only [checkDAGStepsRawClean]
    have hfold_eq :
        (sndWord (sndWord u)).foldl (fun acc _ => dagStepsLoopStep acc u)
          (pairWord (sndWord (sndWord u))
            (pairWord (pairWord [true] [false]) (pairWord [false] []))) =
        (sndWord (sndWord u)).foldl
          (fun acc _ => dagStepsLoopStep acc
            (pairWord (fstWord u) (pairWord (fstWord (sndWord u)) [])))
          (pairWord (sndWord (sndWord u))
            (pairWord (pairWord [true] [false]) (pairWord [false] []))) := by
      congr 1; funext acc _; dsimp only [dagStepsLoopStep]
      simp [fstWord_pairWord, sndWord_pairWord]
    rw [hfold_eq]

private theorem unary_inj {a b : Nat} (h : unary a = unary b) : a = b := by
  have := congrArg List.length h
  simpa [unary_length] using this

private theorem pairWord_inj {a₁ b₁ a₂ b₂ : BWord}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg unpairWord h
  simpa [unpairWord_pairWord] using this

private theorem encodeClauseW_inj {n : Nat} {c₁ c₂ : Clause n}
    (h : encodeClauseW c₁ = encodeClauseW c₂) : c₁ = c₂ := by
  have h1 := congrArg decodePairList h
  simp only [encodeClauseW, decodePairList_encode, Option.some.injEq] at h1
  clear h
  induction c₁ generalizing c₂ with
  | nil =>
      cases c₂ with
      | nil => rfl
      | cons _ _ => simp at h1
  | cons l₁ r₁ ih =>
      cases c₂ with
      | nil => simp at h1
      | cons l₂ r₂ =>
          simp only [List.map_cons, List.cons.injEq] at h1
          have hl : l₁ = l₂ := by
            have he := h1.1
            dsimp only [encodeLitW] at he
            have hp := pairWord_inj he
            have hs : l₁.sign = l₂.sign := by simpa using hp.1
            have hv : l₁.var = l₂.var := Fin.ext (unary_inj hp.2)
            cases l₁; cases l₂; simp_all
          subst hl
          congr 1
          exact ih h1.2

private theorem encodeStepW_clause {n : Nat} (s : DAGResStep n) :
    stepClauseW (encodeStepW s) = encodeClauseW s.clause := by
  cases s <;> simp [encodeStepW, stepClauseW, DAGResStep.clause, fstWord_pairWord, sndWord_pairWord]

private theorem checkOneStepW_sound {n : Nat} (cnf : CNF n) (prev : List (Clause n)) (stW : BWord)
    (h : checkOneStepW (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeClauseW).reverse) stW = true) :
    ∃ st : DAGResStep n, st.isValid cnf prev = true ∧ stepClauseW stW = encodeClauseW st.clause := by
  dsimp only [checkOneStepW] at h
  split_ifs at h with h1 h2 h3
  · dsimp only [checkAxiomStepW] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨_, hcW⟩, hmem⟩
    obtain ⟨c, hc_eq⟩ := checkRawClauseW_iff.mp hcW
    rcases hmem_eq : decodePairList (encodeCNFW cnf) with _ | cs
    · simp [hmem_eq] at hmem
    · simp only [hmem_eq, List.any_eq_true, beq_iff_eq] at hmem
      obtain ⟨item, hitem_in, hitem_eq⟩ := hmem
      have hcs : cs = cnf.map encodeClauseW := by
        simpa [encodeCNFW, decodePairList_encode] using hmem_eq.symm
      rw [hcs] at hitem_in
      obtain ⟨c', hc'_mem, rfl⟩ := List.mem_map.mp hitem_in
      have hc_eq' : c = c' := encodeClauseW_inj (by rw [← hc_eq, hitem_eq])
      subst hc_eq'
      refine ⟨.axiomClause c, decide_eq_true hc'_mem, ?_⟩
      simp [stepClauseW, h1, ← hc_eq, DAGResStep.clause]
  · dsimp only [checkWeakenStepW] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, ⟨⟨hidx_u, _⟩, hidx_lt⟩⟩, hcW⟩, hsub⟩
    obtain ⟨idx, hidx_eq⟩ := (isUnaryWordBool_iff _).mp hidx_u
    rw [hidx_eq, unary_length, unary_length, Nat.succ_lt_succ_iff] at hidx_lt
    obtain ⟨c, hc_eq⟩ := checkRawClauseW_iff.mp hcW
    have hmap_len : (prev.map encodeClauseW).length = prev.length := List.length_map _
    have hrev : getRevWord (unary prev.length)
        (encodePairList (prev.map encodeClauseW).reverse) (unary idx) =
        encodeClauseW prev[idx] := by
      have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := idx)
        (by simpa [hmap_len] using hidx_lt)
      simpa [hmap_len, List.getElem_map] using h0
    rw [hidx_eq, hrev] at hsub
    rw [hc_eq] at hsub
    simp only [decodePairList_encode, encodeClauseW, List.all_eq_true, List.any_eq_true,
      beq_iff_eq] at hsub
    refine ⟨.weaken idx c, ?_, ?_⟩
    · dsimp only [DAGResStep.isValid]
      rw [List.getElem?_eq_getElem hidx_lt]
      refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
      obtain ⟨x, hx_in, hx_eq⟩ := hsub (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩)
      obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
      have hlt_eq : lt = lt' := by
        have hp := pairWord_inj (by simpa [encodeLitW] using hx_eq.symm)
        cases lt; cases lt'; simp only at hp
        exact congrArg₂ Lit.mk (Fin.ext (unary_inj hp.2)) (List.singleton_inj.mp hp.1)
      rwa [hlt_eq]
    · simp [stepClauseW, h1, h2, ← hc_eq, DAGResStep.clause]
  · dsimp only [checkResolveStepW] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨hv_u, _⟩, hv_lt⟩⟩, ⟨⟨hiL_u, _⟩, hiL_lt⟩⟩,
      ⟨⟨hiR_u, _⟩, hiR_lt⟩⟩, hcW⟩, hpos⟩, hneg⟩, hsubL⟩, hsubR⟩
    obtain ⟨v, hv_eq⟩ := (isUnaryWordBool_iff _).mp hv_u
    obtain ⟨iL, hiL_eq⟩ := (isUnaryWordBool_iff _).mp hiL_u
    obtain ⟨iR, hiR_eq⟩ := (isUnaryWordBool_iff _).mp hiR_u
    rw [hv_eq] at hv_lt hpos hneg hsubL hsubR
    rw [hiL_eq] at hiL_lt hpos hsubL
    rw [hiR_eq] at hiR_lt hneg hsubR
    simp only [unary_length, Nat.succ_lt_succ_iff] at hv_lt hiL_lt hiR_lt
    obtain ⟨c, hc_eq⟩ := checkRawClauseW_iff.mp hcW
    have hmap_len : (prev.map encodeClauseW).length = prev.length := List.length_map _
    have hrevL : getRevWord (unary prev.length)
        (encodePairList (prev.map encodeClauseW).reverse) (unary iL) =
        encodeClauseW prev[iL] := by
      have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := iL)
        (by simpa [hmap_len] using hiL_lt)
      simpa [hmap_len, List.getElem_map] using h0
    have hrevR : getRevWord (unary prev.length)
        (encodePairList (prev.map encodeClauseW).reverse) (unary iR) =
        encodeClauseW prev[iR] := by
      have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := iR)
        (by simpa [hmap_len] using hiR_lt)
      simpa [hmap_len, List.getElem_map] using h0
    rw [hrevL] at hpos hsubL
    rw [hrevR] at hneg hsubR
    simp only [encodeClauseW, decodePairList_encode] at hpos hneg hsubL hsubR
    rw [hc_eq, encodeClauseW, decodePairList_encode] at hsubL hsubR
    simp only [List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hpos hneg hsubL hsubR
    have lit_inj : ∀ {a b : Lit n}, encodeLitW a = encodeLitW b → a = b := fun {a b} he => by
      have hp := pairWord_inj (by simpa [encodeLitW] using he)
      cases a; cases b; simp only at hp
      exact congrArg₂ Lit.mk (Fin.ext (unary_inj hp.2)) (List.singleton_inj.mp hp.1)
    let vf : Fin n := ⟨v, hv_lt⟩
    refine ⟨.resolve vf iL iR c, ?_, ?_⟩
    · dsimp only [DAGResStep.isValid]
      rw [List.getElem?_eq_getElem hiL_lt, List.getElem?_eq_getElem hiR_lt]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · obtain ⟨x, hx_in, hx_eq⟩ := hpos
        obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
        have hlt_eq : lt' = ⟨vf, true⟩ := lit_inj hx_eq
        rwa [← hlt_eq]
      · obtain ⟨x, hx_in, hx_eq⟩ := hneg
        obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
        have hlt_eq : lt' = ⟨vf, false⟩ := lit_inj hx_eq
        rwa [← hlt_eq]
      · rcases hsubL (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩) with heq | ⟨x, hx_in, hx_eq⟩
        · exact Or.inl (lit_inj heq)
        · obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
          exact Or.inr (by rw [← lit_inj hx_eq]; exact hlt'_in)
      · rcases hsubR (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩) with heq | ⟨x, hx_in, hx_eq⟩
        · exact Or.inl (lit_inj heq)
        · obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
          exact Or.inr (by rw [← lit_inj hx_eq]; exact hlt'_in)
    · simp [stepClauseW, h1, h2, ← hc_eq, DAGResStep.clause]

private theorem checkOneStepW_complete {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (st : DAGResStep n) (hv : st.isValid cnf prev = true) :
    checkOneStepW (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeClauseW).reverse) (encodeStepW st) = true := by
  have hmap_len : (prev.map encodeClauseW).length = prev.length := List.length_map _
  cases st with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hcW : checkRawClauseW (unary n) (encodeClauseW c) = true :=
        checkRawClauseW_iff.mpr ⟨c, rfl⟩
      simp [checkOneStepW, checkAxiomStepW, encodeStepW, encodeCNFW, fstWord_pairWord,
        sndWord_pairWord, unpairWord_pairWord, decodePairList_encode, hcW]
      exact ⟨c, hc, rfl⟩
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        have hlt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
        have hc₀ : prev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
        have hrev : getRevWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)
            (unary idx) = encodeClauseW prev[idx] := by
          have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := idx)
            (by simpa [hmap_len] using hlt)
          simpa [hmap_len, List.getElem_map] using h0
        have hcW : checkRawClauseW (unary n) (encodeClauseW c) = true :=
          checkRawClauseW_iff.mpr ⟨c, rfl⟩
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt₀ =>
          of_decide_eq_true (List.all_eq_true.mp hv lt hlt₀)
        have h1 : (([true, false] : BWord) == [false]) = false := rfl
        simp only [checkOneStepW, encodeStepW, fstWord_pairWord, h1, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true]
        dsimp only [checkWeakenStepW]
        simp only [sndWord_pairWord, fstWord_pairWord, unpairWord_pairWord, Option.isSome_some,
          Bool.true_and, unary_length, Nat.succ_lt_succ_iff, hcW]
        have hu1 : isUnaryWordBool (unary idx) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
        have hu2 : isUnaryWordBool (unary prev.length) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
        simp only [hu1, hu2, hlt, decide_true, Bool.true_and, hrev, hc₀,
          encodeClauseW, decodePairList_encode, List.all_eq_true, List.any_eq_true, beq_iff_eq]
        intro x hx
        obtain ⟨lt, hlt_in, rfl⟩ := List.mem_map.mp hx
        exact ⟨encodeLitW lt, List.mem_map.mpr ⟨lt, hsub lt hlt_in, rfl⟩, rfl⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          rcases hv with ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩
          have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
          have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
          have hcL_eq : prev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
          have hcR_eq : prev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
          have hrevL : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeClauseW).reverse) (unary iL) =
              encodeClauseW prev[iL] := by
            have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := iL)
              (by simpa [hmap_len] using hiL_lt)
            simpa [hmap_len, List.getElem_map] using h0
          have hrevR : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeClauseW).reverse) (unary iR) =
              encodeClauseW prev[iR] := by
            have h0 := getRevWord_eq (xs := prev.map encodeClauseW) (idx := iR)
              (by simpa [hmap_len] using hiR_lt)
            simpa [hmap_len, List.getElem_map] using h0
          have hcW : checkRawClauseW (unary n) (encodeClauseW c) = true :=
            checkRawClauseW_iff.mpr ⟨c, rfl⟩
          have h1 : (([true, true] : BWord) == [false]) = false := rfl
          have h2 : (([true, true] : BWord) == [true, false]) = false := rfl
          simp only [checkOneStepW, encodeStepW, fstWord_pairWord, h1, h2,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          dsimp only [checkResolveStepW]
          simp only [sndWord_pairWord, fstWord_pairWord, unpairWord_pairWord, Option.isSome_some,
            Bool.true_and, unary_length, Nat.succ_lt_succ_iff, hcW]
          have huv : isUnaryWordBool (unary v.val) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hun : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have huL : isUnaryWordBool (unary iL) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have huR : isUnaryWordBool (unary iR) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hup : isUnaryWordBool (unary prev.length) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          simp only [huv, hun, huL, huR, hup, v.isLt, hiL_lt, hiR_lt, decide_true, Bool.true_and,
            hrevL, hrevR, hcL_eq, hcR_eq, encodeClauseW, decodePairList_encode]
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
            beq_iff_eq]
          refine ⟨⟨⟨⟨encodeLitW ⟨v, true⟩, List.mem_map.mpr ⟨_, hvL, rfl⟩, rfl⟩,
            ⟨encodeLitW ⟨v, false⟩, List.mem_map.mpr ⟨_, hvR, rfl⟩, rfl⟩⟩, ?_⟩, ?_⟩
          · intro x hx
            obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
            rcases hsubL lt hlt with rfl | hc_in
            · exact Or.inl rfl
            · exact Or.inr ⟨encodeLitW lt, List.mem_map.mpr ⟨_, hc_in, rfl⟩, rfl⟩
          · intro x hx
            obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
            rcases hsubR lt hlt with rfl | hc_in
            · exact Or.inl rfl
            · exact Or.inr ⟨encodeLitW lt, List.mem_map.mpr ⟨_, hc_in, rfl⟩, rfl⟩

private theorem dagStepsLoopStep_cons (nW cnfW stW restW plen prevRev : BWord) (ok le : Bool) :
    dagStepsLoopStep
      (pairWord (pairWord stW restW) (pairWord (pairWord [ok] [le]) (pairWord plen prevRev)))
      (pairWord nW (pairWord cnfW [])) =
      pairWord restW
        (pairWord (pairWord [ok && checkOneStepW nW cnfW plen prevRev stW] [(stepClauseW stW).isEmpty])
          (pairWord (true :: plen) (pairWord (stepClauseW stW) prevRev))) := by
  dsimp only [dagStepsLoopStep]
  have hne : pairWord stW restW ≠ [] := by
    intro h; have := congrArg List.length h; rw [pairWord_length] at this; simp at this
  have hne_e : (pairWord stW restW).isEmpty = false := by
    cases h : pairWord stW restW with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp only [fstWord_pairWord, sndWord_pairWord, hne_e, Bool.false_eq_true, ↓reduceIte]
  cases ok <;> rfl

private theorem dagStepsLoopStep_false_preserve (u rem le' plen' prev' : BWord) :
    ∃ rem'' le'' plen'' prev'',
      dagStepsLoopStep (pairWord rem (pairWord (pairWord [false] le') (pairWord plen' prev'))) u =
        pairWord rem'' (pairWord (pairWord [false] le'') (pairWord plen'' prev'')) := by
  dsimp only [dagStepsLoopStep]
  simp only [fstWord_pairWord, sndWord_pairWord]
  split_ifs
  · exact ⟨rem, le', plen', prev', rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

private theorem dagStepsLoopStep_stay (u a b : BWord) :
    dagStepsLoopStep (pairWord [] (pairWord a b)) u = pairWord [] (pairWord a b) := by
  dsimp only [dagStepsLoopStep]
  simp [fstWord_pairWord]

private theorem dagStepsLoop_sound {n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (remWs : List BWord) (prev : List (Clause n)) (ok le : Bool),
      remWs ≠ [] →
      remWs.length ≤ bits.length →
      let init := pairWord (encodePairList remWs) (pairWord (pairWord [ok] [le])
        (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)))
      let res := bits.foldl (fun acc _ =>
        dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) []))) init
      let flags := fstWord (sndWord res)
      fstWord flags = [true] → sndWord flags = [true] →
      ∃ ss : List (DAGResStep n), ss.length = remWs.length ∧
        dagStepsValid cnf prev ss = true ∧
        ∃ hne : ss ≠ [], (ss.getLast hne).clause = [] := by
  intro bits
  induction bits with
  | nil =>
      intro remWs prev ok le hne hlen init res flags hok hle
      cases remWs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      intro remWs prev ok le hne hlen init res flags hok hle
      cases remWs with
      | nil => exact absurd rfl hne
      | cons stW restW =>
          have hstep : dagStepsLoopStep init
              (pairWord (unary n) (pairWord (encodeCNFW cnf) [])) =
              pairWord (encodePairList restW)
                (pairWord
                  (pairWord [ok && checkOneStepW (unary n) (encodeCNFW cnf)
                      (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) stW]
                    [(stepClauseW stW).isEmpty])
                  (pairWord (unary (prev.length + 1))
                    (pairWord (stepClauseW stW) (encodePairList (prev.map encodeClauseW).reverse)))) := by
            dsimp only [init, encodePairList]
            rw [dagStepsLoopStep_cons]
            have hun : true :: unary prev.length = unary (prev.length + 1) := by
              simp [unary, List.replicate_succ]
            rw [hun]
          have h_ok_preserve : ∀ (xs : List Bool) (rem : BWord) (le' plen' prev' : BWord),
              fstWord (fstWord (sndWord (xs.foldl (fun acc _ =>
                dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) [])))
                (pairWord rem (pairWord (pairWord [false] le') (pairWord plen' prev')))))) = [false] := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _; simp [fstWord_pairWord, sndWord_pairWord]
            | cons _ xs' ihx =>
                intro rem le' plen' prev'
                rw [List.foldl_cons]
                obtain ⟨rem'', le'', plen'', prev'', heq⟩ :=
                  dagStepsLoopStep_false_preserve
                    (pairWord (unary n) (pairWord (encodeCNFW cnf) [])) rem le' plen' prev'
                rw [heq]
                exact ihx rem'' le'' plen'' prev''
          have hfold_res : res = bs.foldl (fun acc _ =>
              dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) [])))
              (dagStepsLoopStep init (pairWord (unary n) (pairWord (encodeCNFW cnf) []))) := rfl
          dsimp only [flags] at hok hle
          rw [hfold_res, hstep] at hok hle
          cases hok_val : ok && checkOneStepW (unary n) (encodeCNFW cnf) (unary prev.length)
              (encodePairList (prev.map encodeClauseW).reverse) stW with
          | false =>
              rw [hok_val, h_ok_preserve] at hok
              cases hok
          | true =>
              simp only [Bool.and_eq_true] at hok_val
              obtain ⟨st, hst_v, hst_c⟩ := checkOneStepW_sound cnf prev stW hok_val.2
              have hlen' : restW.length ≤ bs.length := by
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen; exact hlen
              cases restW with
              | nil =>
                  have hstay : ∀ (xs : List Bool) (a b : BWord),
                      xs.foldl (fun acc _ =>
                        dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) [])))
                        (pairWord [] (pairWord a b)) = pairWord [] (pairWord a b) := by
                    intro xs
                    induction xs with
                    | nil => intro _ _; rfl
                    | cons _ xs' ihx =>
                        intro a b
                        rw [List.foldl_cons, dagStepsLoopStep_stay, ihx]
                  dsimp only [encodePairList] at hle
                  rw [hstay] at hle
                  simp only [sndWord_pairWord, fstWord_pairWord, List.singleton_inj] at hle
                  have hc_nil : st.clause = [] := by
                    have hce : (encodeClauseW st.clause).isEmpty = true := by
                      rwa [← hst_c]
                    cases hsc : st.clause with
                    | nil => rfl
                    | cons l ls =>
                        exfalso
                        rw [hsc] at hce
                        simp only [encodeClauseW, List.map_cons, encodePairList] at hce
                        have hp := congrArg List.length (List.isEmpty_iff.mp hce)
                        rw [pairWord_length] at hp
                        simp at hp
                  refine ⟨[st], rfl, ?_, List.cons_ne_nil _ _, hc_nil⟩
                  simp [dagStepsValid, hst_v]
              | cons stW2 restW2 =>
                  have heq_prev : pairWord (stepClauseW stW)
                      (encodePairList (prev.map encodeClauseW).reverse) =
                      encodePairList ((prev ++ [st.clause]).map encodeClauseW).reverse := by
                    rw [hst_c, List.map_append, List.map_singleton, List.reverse_append,
                      List.reverse_singleton, List.singleton_append, encodePairList]
                  have heq_len : prev.length + 1 = (prev ++ [st.clause]).length := by simp
                  have h_ok_true : (ok && checkOneStepW (unary n) (encodeCNFW cnf)
                      (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) stW) =
                      true := by simp [hok_val]
                  rw [heq_prev, heq_len, h_ok_true] at hok hle
                  obtain ⟨ss', hss'_len, hss'_v, hne', hlast'⟩ :=
                    ih (stW2 :: restW2) (prev ++ [st.clause]) true
                      ((stepClauseW stW).isEmpty) (List.cons_ne_nil _ _) hlen' hok hle
                  refine ⟨st :: ss', by simp [hss'_len], ?_,
                    List.cons_ne_nil _ _, ?_⟩
                  · simp only [dagStepsValid, hst_v, hss'_v, Bool.and_self]
                  · simpa [List.getLast_cons hne'] using hlast'

/-- Soundness of `checkDAGStepsRawClean`: accepted step words decode to a valid
`DAGResProof cnf` of size `≤ stepsW.length`. -/
theorem checkDAGStepsRawClean_sound {n : Nat} (cnf : CNF n) (stepsW : BWord)
    (h : checkDAGStepsRawClean (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ π : DAGResProof cnf, π.size ≤ stepsW.length := by
  dsimp only [checkDAGStepsRawClean] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hne_sw, hpl⟩, ⟨hok, hle⟩⟩
  rcases hd : decodePairList stepsW with _ | remWs
  · rw [hd] at hpl; simp at hpl
  · have henc := decodePairList_sound hd
    have hrem_ne : remWs ≠ [] := by
      rintro rfl
      have h0 : encodePairList [] = [] := rfl
      rw [h0] at henc
      subst henc
      simp at hne_sw
    have hrem_len : remWs.length ≤ stepsW.length := by
      rw [henc]; exact length_le_encodePairList remWs
    have hfold := dagStepsLoop_sound cnf stepsW remWs [] true false hrem_ne hrem_len
    dsimp only at hfold
    rw [← henc] at hfold
    obtain ⟨ss, hss_len, hss_v, hne_ss, hlast⟩ := hfold hok hle
    refine ⟨⟨ss, hss_v, hne_ss, hlast⟩, ?_⟩
    dsimp only [DAGResProof.size]
    omega

private theorem dagStepsLoop_complete {n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (ss : List (DAGResStep n)) (prev : List (Clause n)) (le : Bool),
      ss.length ≤ bits.length →
      ss ≠ [] →
      dagStepsValid cnf prev ss = true →
      (∃ hne : ss ≠ [], (ss.getLast hne).clause = []) →
      let remWs := ss.map encodeStepW
      let init := pairWord (encodePairList remWs) (pairWord (pairWord [true] [le])
        (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)))
      let res := bits.foldl (fun acc _ =>
        dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) []))) init
      let flags := fstWord (sndWord res)
      fstWord flags = [true] ∧ sndWord flags = [true] := by
  intro bits
  induction bits with
  | nil =>
      intro ss _ _ hlen hne _ _
      cases ss with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      intro ss prev le hlen hne hv ⟨hne', hlast⟩
      cases ss with
      | nil => exact absurd rfl hne
      | cons st rest =>
          simp only [dagStepsValid, Bool.and_eq_true] at hv
          have hstep_ok := checkOneStepW_complete cnf prev st hv.1
          have hstep : dagStepsLoopStep
              (pairWord (encodePairList ((st :: rest).map encodeStepW))
                (pairWord (pairWord [true] [le])
                  (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse))))
              (pairWord (unary n) (pairWord (encodeCNFW cnf) [])) =
              pairWord (encodePairList (rest.map encodeStepW))
                (pairWord (pairWord [true] [(encodeClauseW st.clause).isEmpty])
                  (pairWord (unary (prev ++ [st.clause]).length)
                    (encodePairList ((prev ++ [st.clause]).map encodeClauseW).reverse))) := by
            rw [List.map_cons, encodePairList, dagStepsLoopStep_cons]
            have hun : true :: unary prev.length = unary (prev.length + 1) := by
              simp [unary, List.replicate_succ]
            simp only [Bool.true_and, hstep_ok, encodeStepW_clause, hun, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, encodePairList]
          dsimp only
          rw [List.foldl_cons, hstep]
          cases rest with
          | nil =>
              have hc : st.clause = [] := by simpa using hlast
              have he_c : (encodeClauseW st.clause).isEmpty = true := by
                rw [hc]; rfl
              have hstay : ∀ (xs : List Bool) (a b : BWord),
                  xs.foldl (fun acc _ =>
                    dagStepsLoopStep acc (pairWord (unary n) (pairWord (encodeCNFW cnf) [])))
                    (pairWord [] (pairWord a b)) = pairWord [] (pairWord a b) := by
                intro xs
                induction xs with
                | nil => intro _ _; rfl
                | cons _ xs' ihx =>
                    intro a b
                    rw [List.foldl_cons, dagStepsLoopStep_stay, ihx]
              have hnil : encodePairList (List.map encodeStepW ([] : List (DAGResStep n))) = [] := rfl
              rw [hnil, he_c, hstay]
              simp [fstWord_pairWord, sndWord_pairWord]
          | cons st2 rest2 =>
              have hlen' : (st2 :: rest2).length ≤ bs.length := by
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen; exact hlen
              exact ih (st2 :: rest2) (prev ++ [st.clause]) (encodeClauseW st.clause).isEmpty
                hlen' (List.cons_ne_nil _ _) hv.2
                ⟨List.cons_ne_nil _ _, by simpa [List.getLast_cons] using hlast⟩

/-- Completeness of `checkDAGStepsRawClean`: every `DAGResProof cnf` encodes to an accepted `stepsW`. -/
theorem checkDAGStepsRawClean_complete {n : Nat} (cnf : CNF n) (π : DAGResProof cnf) :
    checkDAGStepsRawClean (unary n) (encodeCNFW cnf)
      (encodePairList (π.steps.map encodeStepW)) = true := by
  have hlen : π.steps.length ≤ (encodePairList (π.steps.map encodeStepW)).length := by
    have := length_le_encodePairList (π.steps.map encodeStepW)
    simpa using this
  have hfl := dagStepsLoop_complete cnf (encodePairList (π.steps.map encodeStepW))
    π.steps [] false hlen π.nonempty π.valid ⟨π.nonempty, π.last_nil⟩
  have hne : (encodePairList (π.steps.map encodeStepW)).isEmpty = false := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons s ss =>
        rw [List.map_cons, encodePairList]
        cases hp : pairWord (encodeStepW s) (encodePairList (ss.map encodeStepW)) with
        | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
        | cons _ _ => rfl
  dsimp only [checkDAGStepsRawClean]
  have huf : (unary ([] : List (Clause n)).length) = [false] := rfl
  have hec : encodePairList (List.map encodeClauseW ([] : List (Clause n))).reverse = [] := rfl
  rw [huf, hec] at hfl
  rw [hne, decodePairList_encode]
  simp only [Bool.not_false, Option.isSome_some, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hfl.1, hfl.2⟩

/-! ### Complete Truth-Table `DAGResProof` Construction -/

private def shiftDAGStep {n : Nat} (off : Nat) : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken (idx + off) c
  | .resolve v iL iR c => .resolve v (iL + off) (iR + off) c

private theorem shiftDAGStep_clause {n : Nat} (off : Nat) (s : DAGResStep n) :
    (shiftDAGStep off s).clause = s.clause := by
  cases s <;> rfl

private theorem shiftDAGStep_valid {n : Nat} (cnf : CNF n) (pref prev : List (Clause n))
    (s : DAGResStep n) (hs : s.isValid cnf prev = true) :
    (shiftDAGStep pref.length s).isValid cnf (pref ++ prev) = true := by
  cases s with
  | axiomClause c => exact hs
  | weaken idx c =>
      dsimp only [shiftDAGStep, DAGResStep.isValid] at hs ⊢
      rwa [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
  | resolve v iL iR c =>
      dsimp only [shiftDAGStep, DAGResStep.isValid] at hs ⊢
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
        List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact hs

private theorem dagStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (s1 s2 : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev (s1 ++ s2) =
        (dagStepsValid cnf prev s1 && dagStepsValid cnf (prev ++ s1.map DAGResStep.clause) s2) := by
  intro s1
  induction s1 with
  | nil => intro s2 prev; simp [dagStepsValid]
  | cons a s1 ih =>
      intro s2 prev
      simp only [List.cons_append, dagStepsValid, ih, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append, Bool.and_assoc]

private theorem shiftSteps_valid {n : Nat} (cnf : CNF n) (pref : List (Clause n)) :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true →
      dagStepsValid cnf (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  intro ss
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨shiftDAGStep_valid cnf pref prev s hv.1, ?_⟩
      have hih := ih (prev ++ [s.clause]) hv.2
      simpa [List.append_assoc, shiftDAGStep_clause] using hih

private def assignClausePrefix {n : Nat} : (k : Nat) → k ≤ n → (Fin k → Bool) → Clause n
  | 0, _, _ => []
  | k + 1, hk, α =>
      let l : Lit n := ⟨⟨k, hk⟩, !(α ⟨k, Nat.lt_succ_self k⟩)⟩
      l :: assignClausePrefix k (Nat.le_of_lt hk) (fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem mem_assignClausePrefix_iff {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (α : Fin k → Bool) (lt : Lit n),
      lt ∈ assignClausePrefix k hk α ↔ ∃ h : lt.var.val < k, lt.sign = !(α ⟨lt.var.val, h⟩) := by
  intro k
  induction k with
  | zero =>
      intro _ _ lt
      simp [assignClausePrefix]
  | succ k ih =>
      intro hk α lt
      dsimp only [assignClausePrefix]
      rw [List.mem_cons, ih (Nat.le_of_lt hk) _ lt]
      constructor
      · rintro (rfl | ⟨hlt, hsign⟩)
        · exact ⟨Nat.lt_succ_self k, rfl⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hsign⟩
      · rintro ⟨hlt, hsign⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact Or.inr ⟨hlt', hsign⟩
        · refine Or.inl ?_
          cases lt with
          | mk v s =>
              simp only at heq hsign
              have hv : v = ⟨k, hk⟩ := Fin.ext heq
              subst hv
              congr 1

private noncomputable def truthTableRec {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    ∀ (d : Nat), d ≤ n → ∀ (α : Fin (n - d) → Bool),
      { ss : List (DAGResStep n) //
        ss ≠ [] ∧ dagStepsValid cnf [] ss = true ∧
        ∀ hne : ss ≠ [], (ss.getLast hne).clause =
          assignClausePrefix (n - d) (Nat.sub_le n d) α }
  | 0, _, α => by
      have hα_f : CNF.eval cnf (fun i => α ⟨i.val, by omega⟩) = false := hunsat _
      have hex : ∃ c ∈ cnf, Clause.eval c (fun i => α ⟨i.val, by omega⟩) = false := by
        by_contra h
        push Not at h
        have hall : CNF.eval cnf (fun i => α ⟨i.val, by omega⟩) = true := by
          dsimp only [CNF.eval]
          exact List.all_eq_true.mpr fun c hc => by
            cases hce : Clause.eval c _ <;> simp_all
        simp_all
      let c := Classical.choose hex
      have hc : c ∈ cnf ∧ Clause.eval c (fun i => α ⟨i.val, by omega⟩) = false :=
        Classical.choose_spec hex
      let targ := assignClausePrefix (n - 0) (Nat.sub_le n 0) α
      let ss : List (DAGResStep n) := [.axiomClause c, .weaken 0 targ]
      refine ⟨ss, List.cons_ne_nil _ _, ?_, fun _ => rfl⟩
      simp only [ss, dagStepsValid, DAGResStep.isValid, decide_eq_true hc.1, Bool.true_and,
        List.nil_append, List.getElem?_cons_zero, List.all_eq_true, Bool.and_true]
      intro lt hlt
      apply decide_eq_true
      rw [mem_assignClausePrefix_iff]
      have hlt_f : Lit.eval lt (fun i => α ⟨i.val, by omega⟩) = false := by
        by_contra ht
        have hct : Clause.eval c (fun i => α ⟨i.val, by omega⟩) = true := by
          dsimp only [Clause.eval]
          exact List.any_eq_true.mpr ⟨lt, hlt, by cases hle : Lit.eval lt _ <;> simp_all⟩
        exact absurd hct (by rw [hc.2]; exact Bool.false_ne_true)
      refine ⟨by have := lt.var.isLt; omega, ?_⟩
      dsimp only [Lit.eval] at hlt_f
      cases hls : lt.sign <;> simp_all
  | d + 1, hd, α => by
      let k := n - (d + 1)
      have hk1 : k + 1 = n - d := by omega
      have hkn : k < n := by omega
      let αT : Fin (n - d) → Bool := fun i =>
        if h : i.val < k then α ⟨i.val, h⟩ else true
      let αF : Fin (n - d) → Bool := fun i =>
        if h : i.val < k then α ⟨i.val, h⟩ else false
      let pL := truthTableRec cnf hunsat d (Nat.le_of_lt hd) αT
      let pR := truthTableRec cnf hunsat d (Nat.le_of_lt hd) αF
      let sL := pL.1
      let hL_ne := pL.2.1
      let hL_v := pL.2.2.1
      let hL_last := pL.2.2.2 hL_ne
      let sR := pR.1
      let hR_ne := pR.2.1
      let hR_v := pR.2.2.1
      let hR_last := pR.2.2.2 hR_ne
      let off := sL.length
      let sR' := sR.map (shiftDAGStep off)
      let targ := assignClausePrefix k (Nat.sub_le n (d + 1)) α
      let iL := off + sR.length - 1
      let iR := sL.length - 1
      let v : Fin n := ⟨k, hkn⟩
      let resStep : DAGResStep n := .resolve v iL iR targ
      let ss := sL ++ sR' ++ [resStep]
      have hpref_len : (sL.map DAGResStep.clause).length = off := List.length_map _
      have hv_L_R : dagStepsValid cnf [] (sL ++ sR') = true := by
        rw [dagStepsValid_append, hL_v, Bool.true_and, List.nil_append]
        have hs := shiftSteps_valid cnf (sL.map DAGResStep.clause) sR [] hR_v
        simpa [hpref_len, List.append_nil] using hs
      have hgetL : (sL ++ sR').map DAGResStep.clause =
          sL.map DAGResStep.clause ++ sR'.map DAGResStep.clause := List.map_append
      have hlenL_pos : 0 < sL.length := List.length_pos_of_ne_nil hL_ne
      have hlenR_pos : 0 < sR.length := List.length_pos_of_ne_nil hR_ne
      let cs := (sL ++ sR').map DAGResStep.clause
      have hiL_mem : cs[iL]? =
          some (assignClausePrefix (n - d) (Nat.sub_le n d) αF) := by
        dsimp only [cs]
        rw [hgetL, List.getElem?_append_right (by simp [iL, off]; omega)]
        have hsR'_clauses : sR'.map DAGResStep.clause = sR.map DAGResStep.clause := by
          simp [sR', List.map_map, Function.comp_def, shiftDAGStep_clause]
        rw [List.length_map, hsR'_clauses, List.getElem?_map]
        have hidx : iL - sL.length = sR.length - 1 := by dsimp only [iL, off]; omega
        rw [hidx, List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hR_ne]
        exact congrArg some hR_last
      have hiR_mem : cs[iR]? =
          some (assignClausePrefix (n - d) (Nat.sub_le n d) αT) := by
        dsimp only [cs]
        rw [hgetL, List.getElem?_append_left (by simp [iR]; omega), List.getElem?_map,
          List.getElem?_eq_getElem (by simp [iR]; omega), ← List.getLast_eq_getElem hL_ne]
        exact congrArg some hL_last
      have hres_v : resStep.isValid cnf ((sL ++ sR').map DAGResStep.clause) = true := by
        dsimp only [resStep, DAGResStep.isValid]
        rw [show (sL ++ sR').map DAGResStep.clause = cs from rfl, hiL_mem, hiR_mem]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [mem_assignClausePrefix_iff]
          refine ⟨by dsimp only [v, k]; omega, ?_⟩
          have hnot : ¬k < k := Nat.lt_irrefl k
          dsimp only [αF, v]
          simp only [hnot, ↓reduceDIte]
          rfl
        · rw [mem_assignClausePrefix_iff]
          refine ⟨by dsimp only [v, k]; omega, ?_⟩
          have hnot : ¬k < k := Nat.lt_irrefl k
          dsimp only [αT, v]
          simp only [hnot, ↓reduceDIte]
          rfl
        · intro lt hlt
          rw [mem_assignClausePrefix_iff] at hlt
          obtain ⟨hlt_k, hsign⟩ := hlt
          rcases Nat.lt_or_eq_of_le (by omega : lt.var.val ≤ k) with hlt' | heq
          · right
            rw [mem_assignClausePrefix_iff]
            refine ⟨hlt', ?_⟩
            simpa [αF, hlt'] using hsign
          · left
            cases lt with
            | mk lv ls =>
                simp only at heq hsign
                have hnot : ¬k < k := Nat.lt_irrefl k
                have haF : αF ⟨lv.val, hlt_k⟩ = false := by
                  dsimp only [αF]
                  split_ifs with hlt2
                  · exact absurd (heq ▸ hlt2) hnot
                  · rfl
                rw [haF, Bool.not_false] at hsign
                exact congrArg₂ Lit.mk (Fin.ext heq) hsign
        · intro lt hlt
          rw [mem_assignClausePrefix_iff] at hlt
          obtain ⟨hlt_k, hsign⟩ := hlt
          rcases Nat.lt_or_eq_of_le (by omega : lt.var.val ≤ k) with hlt' | heq
          · right
            rw [mem_assignClausePrefix_iff]
            refine ⟨hlt', ?_⟩
            simpa [αT, hlt'] using hsign
          · left
            cases lt with
            | mk lv ls =>
                simp only at heq hsign
                have hnot : ¬k < k := Nat.lt_irrefl k
                have haT : αT ⟨lv.val, hlt_k⟩ = true := by
                  dsimp only [αT]
                  split_ifs with hlt2
                  · exact absurd (heq ▸ hlt2) hnot
                  · rfl
                rw [haT, Bool.not_true] at hsign
                exact congrArg₂ Lit.mk (Fin.ext heq) hsign
      have hss_v : dagStepsValid cnf [] ss = true := by
        dsimp only [ss]
        rw [dagStepsValid_append, hv_L_R, Bool.true_and, List.nil_append]
        simpa [dagStepsValid] using hres_v
      have hne_ss : ss ≠ [] := by simp [ss]
      refine ⟨ss, hne_ss, hss_v, fun hne_in => ?_⟩
      have hlast_ss : ss.getLast hne_in = resStep := by
        dsimp only [ss]
        rw [List.getLast_append_right (List.cons_ne_nil _ _)]
        rfl
      rw [hlast_ss]
      rfl

/-- Completeness of general DAG Resolution: every unsatisfiable `CNF n` has a valid
`DAGResProof cnf` (constructed explicitly via truth-table binary tree resolution). -/
noncomputable def truthTableDAGRes {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    DAGResProof cnf :=
  let sub := truthTableRec cnf hunsat n (Nat.le_refl n) (fun i => False.elim (by have := i.isLt; omega))
  { steps := sub.1
    valid := sub.2.2.1
    nonempty := sub.2.1
    last_nil := by
      have hlast := sub.2.2.2 sub.2.1
      rw [hlast]
      have h0 : ∀ (k : Nat) (hk : k ≤ n) (α : Fin k → Bool), k = 0 →
          assignClausePrefix k hk α = [] := by
        rintro _ hk α rfl; rfl
      exact h0 _ _ _ (Nat.sub_self n) }

/-- Unsatisfiable `CNF`s admit valid `DAGResProof` certificates. -/
theorem unsat_cnf_exists_dagResProof {n : Nat} {cnf : CNF n} (hunsat : CNF.Unsatisfiable cnf) :
    Nonempty (DAGResProof cnf) :=
  ⟨truthTableDAGRes cnf hunsat⟩


end PNP.DAGResolutionWordCore
