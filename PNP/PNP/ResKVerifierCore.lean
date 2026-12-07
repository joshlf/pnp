/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionVerifier
import PNP.ResKCoreAndHierarchy

/-!
# Clocked Polynomial-Time `k`-DNF Resolution Proof Verifier (`resKSystemCook` & `resKVerifier`)

Constructs the concrete bit-level `CorePolyTimeFn` verifier `checkResKProofWord k` and packages
Krajíček's `k`-DNF Resolution calculus `Res(k)` (`k ≥ 1`) as a clocked `BinaryMachine`
Cook–Reckhow system (`resKSystemCook k : CookReckhowSystem`) and verifier
(`resKVerifier k : CookReckhowVerifier`) over canonical formula words `encodeFormula φ`:

- **Section 1 (`Res(k)` Term, `k`-DNF, and Step Binary Codecs & `CorePolyTimeFn` Validators):**
  Defines self-delimiting binary encodings `encodeTermW`, `encodeDNFW`, and `encodeResKStepW` for
  `ResKTerm`, `ResKDNF`, and `ResKStep`, together with `CorePolyTimeFn` raw validators
  `checkRawTermW`, `checkRawKTermW`, `checkRawKDNFW`, and `clauseToDNFW`.
- **Section 2 (`CorePolyTimeFn` Step-List Verifier `checkResKStepsRawClean`):**
  Verifies all four Krajíček inference rules (`axiomClause`, `weaken`, `andIntro`, `cut`) in
  deterministic polynomial time with size-preserving soundness (`π.symbolSize ≤ stepsW.length + 1`)
  and completeness (`checkResKStepsRawClean_complete`).
- **Section 3 (Clocked `CookReckhowSystem` & `CookReckhowVerifier` Packaging):**
  Enforces direct `Res(k)` step verification (`tag = [false]`) on canonical CNF encodings
  `encodeFormula cnf.toFormula` (blocking Tseitin bypasses) while delegating non-canonical formula
  words (`isCanonicalCNFWord x = false`, `tag = [true]`) to `checkDAGProofWord`, proving
  `resKVerifier_accepts_formula_iff`, `resKVerifier_accepts_cnf_sound`, and
  `resKVerifier_complete_cnf` with explicit quadratic bit-length bounds.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResKVerifierCore

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.ResKCoreAndHierarchy
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Binary Encodings & `CorePolyTimeFn` Validators for `Res(k)` Terms & `k`-DNFs -/

/-- Effective width parameter `max k 1`, ensuring `resKVerifier k` is a total sound and complete
Cook–Reckhow verifier for every `k : Nat` while coinciding with `k` whenever `1 ≤ k`. -/
def effResKWidth (k : Nat) : Nat :=
  max k 1

/-- `effResKWidth k` is always at least `1`. -/
theorem one_le_effResKWidth (k : Nat) : 1 ≤ effResKWidth k :=
  Nat.le_max_right k 1

/-- When `1 ≤ k`, `effResKWidth k = k`. -/
theorem effResKWidth_eq_of_ge_one {k : Nat} (hk : 1 ≤ k) : effResKWidth k = k :=
  Nat.max_eq_left hk

/-- Encode a conjunctive term `t : ResKTerm n` as a self-delimiting pair-list of literals. -/
def encodeTermW {n : Nat} (t : ResKTerm n) : BWord :=
  encodeClauseW t

/-- Encode a DNF line `F : ResKDNF n` as a self-delimiting pair-list of encoded terms. -/
def encodeDNFW {n : Nat} (F : ResKDNF n) : BWord :=
  encodePairList (F.map encodeTermW)

/-- Encode a single `ResKStep n` so `sndWord (sndWord stW) = encodeDNFW s.dnf` holds uniformly
across all four constructors (`axiomClause`, `weaken`, `andIntro`, `cut`). -/
def encodeResKStepW {n : Nat} : ResKStep n → BWord
  | .axiomClause c =>
      pairWord [false, false] (pairWord (encodeClauseW c) (encodeDNFW (clauseToDNF c)))
  | .weaken idx F =>
      pairWord [false, true] (pairWord (unary idx) (encodeDNFW F))
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      let metaW := pairWord (pairWord (unary i₁) (unary i₂))
        (pairWord (encodeTermW t₁) (pairWord (encodeTermW t₂) (encodeTermW t)))
      pairWord [true, false] (pairWord metaW (encodeDNFW F))
  | .cut i₁ i₂ t F =>
      let metaW := pairWord (pairWord (unary i₁) (unary i₂)) (encodeTermW t)
      pairWord [true, true] (pairWord metaW (encodeDNFW F))

/-- Extract the encoded DNF line `encodeDNFW s.dnf` from an encoded `ResKStep` in `O(1)` projections. -/
def stepDNFW (stW : BWord) : BWord :=
  sndWord (sndWord stW)

/-- `stepDNFW` never increases bit-length. -/
theorem stepDNFW_length_le (stW : BWord) : (stepDNFW stW).length ≤ stW.length :=
  Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)

/-- `stepDNFW` recovers `encodeDNFW s.dnf` on every `encodeResKStepW s`. -/
@[simp] theorem stepDNFW_encodeResKStepW {n : Nat} (s : ResKStep n) :
    stepDNFW (encodeResKStepW s) = encodeDNFW s.dnf := by
  cases s <;> simp [encodeResKStepW, stepDNFW, ResKStep.dnf, sndWord_pairWord]

private theorem unary_inj {a b : Nat} (h : unary a = unary b) : a = b := by
  have hlen := congrArg List.length h
  simpa [unary_length] using hlen

private theorem pairWord_inj {a₁ b₁ a₂ b₂ : BWord}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg unpairWord h
  simpa [unpairWord_pairWord] using hu

private theorem encodeLitW_inj {n : Nat} {a b : Lit n} (h : encodeLitW a = encodeLitW b) :
    a = b := by
  have hp := pairWord_inj (by simpa [encodeLitW] using h)
  cases a with
  | mk va sa =>
      cases b with
      | mk vb sb =>
          simp only at hp
          exact congrArg₂ Lit.mk (Fin.ext (unary_inj hp.2)) (List.singleton_inj.mp hp.1)

private theorem encodeTermW_inj {n : Nat} {t₁ t₂ : ResKTerm n}
    (h : encodeTermW t₁ = encodeTermW t₂) : t₁ = t₂ := by
  have h1 := congrArg decodePairList h
  simp only [encodeTermW, encodeClauseW, decodePairList_encode, Option.some.injEq] at h1
  clear h
  induction t₁ generalizing t₂ with
  | nil =>
      cases t₂ with
      | nil => rfl
      | cons _ _ => simp at h1
  | cons l₁ r₁ ih =>
      cases t₂ with
      | nil => simp at h1
      | cons l₂ r₂ =>
          simp only [List.map_cons, List.cons.injEq] at h1
          rw [encodeLitW_inj h1.1, ih h1.2]

private theorem encodeDNFW_inj {n : Nat} {F₁ F₂ : ResKDNF n}
    (h : encodeDNFW F₁ = encodeDNFW F₂) : F₁ = F₂ := by
  have h1 := congrArg decodePairList h
  simp only [encodeDNFW, decodePairList_encode, Option.some.injEq] at h1
  clear h
  induction F₁ generalizing F₂ with
  | nil =>
      cases F₂ with
      | nil => rfl
      | cons _ _ => simp at h1
  | cons t₁ r₁ ih =>
      cases F₂ with
      | nil => simp at h1
      | cons t₂ r₂ =>
          simp only [List.map_cons, List.cons.injEq] at h1
          rw [encodeTermW_inj h1.1, ih h1.2]

private theorem length_le_encodeTermW {n : Nat} (t : ResKTerm n) :
    t.length ≤ (encodeTermW t).length := by
  have h := length_le_encodePairList (t.map encodeLitW)
  simpa [encodeTermW, encodeClauseW] using h

private theorem dnfSize_le_encodeDNFW_succ {n : Nat} :
    ∀ F : ResKDNF n, dnfSize F ≤ (encodeDNFW F).length + 1
  | [] => Nat.le_refl 1
  | t :: ts => by
      have ih := dnfSize_le_encodeDNFW_succ ts
      have ht := length_le_encodeTermW t
      simp only [dnfSize, termSize, encodeDNFW, List.map_cons, encodePairList, pairWord_length] at ih ⊢
      omega

private theorem resKStepsSymbolSize_le_encodePairList {n : Nat} :
    ∀ ss : List (ResKStep n),
      resKStepsSymbolSize ss ≤ (encodePairList (ss.map encodeResKStepW)).length
  | [] => Nat.zero_le _
  | s :: ss => by
      have ih := resKStepsSymbolSize_le_encodePairList ss
      have hdnf := dnfSize_le_encodeDNFW_succ s.dnf
      have hst_len : (encodeDNFW s.dnf).length ≤ (encodeResKStepW s).length := by
        rw [← stepDNFW_encodeResKStepW s]
        exact stepDNFW_length_le _
      simp only [resKStepsSymbolSize, List.map_cons, encodePairList, pairWord_length] at ih ⊢
      omega

private theorem core_orW {a b : BWord → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x || b x]) :=
  (core_ite ha (core_const [true]) hb).of_eq fun x => by cases a x <;> rfl

private theorem core_notW {a : BWord → Bool} (ha : CorePolyTimeFn (fun x => [a x])) :
    CorePolyTimeFn (fun x => [!a x]) :=
  (core_ite ha (core_const [false]) (core_const [true])).of_eq fun x => by cases a x <;> rfl

private theorem unpairWord_isSome_iff_eq_pair (z : BWord) :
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
      rcases hp : parseUnary z with _ | ⟨m, r⟩
      · simp [hp] at hu
      · simp only [hp] at hu
        split at hu
        · rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hlen : (r.take m).length = m := List.length_take_of_le hle
          simp only [pairWord, hlen]
          rw [parseUnary_sound hp, List.append_assoc, List.take_append_drop]
        · simp at hu
    have hf : fstWord z = a := by simp [fstWord, hu]
    have hs : sndWord z = b := by simp [sndWord, hu]
    rw [hf, hs, ← hz]
    simp

private theorem pairList_step_foldl_local (itemStep : BWord → BWord → BWord → BWord) (u : BWord)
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
      | cons _ bs =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hbits
          simp only [List.foldl_cons, encodePairList, fstWord_pairWord, sndWord_pairWord]
          have hne : (pairWord x (encodePairList rest)).isEmpty = false := by
            cases hw : pairWord x (encodePairList rest) with
            | nil => have := congrArg List.length hw; simp [pairWord_length] at this
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih (itemStep x init u) bs hbits

private theorem core_pairListFoldl_local {xsFn initFn : BWord → BWord}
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
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs hinit) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧ rem.length ≤ (xsFn u).length ∧ P u st)
    CM kM
    (fun u => ⟨xsFn u, initFn u, rfl, Nat.le_refl _, hP0 u⟩)
    (fun u _ acc ⟨rem, st, ha, hrem, hP⟩ => by
      subst ha
      have hitem_le : (fstWord rem).length ≤ (xsFn u).length :=
        Nat.le_trans (fstWord_length_le _) hrem
      obtain ⟨hst_len, hP'⟩ := hPstep u (fstWord rem) st hitem_le hP
      have h1 : 1 ≤ (u.length + 1) ^ kM := Nat.pow_pos (Nat.succ_pos _)
      have hrem_b : rem.length ≤ Cx * (u.length + 1) ^ kM :=
        Nat.le_trans hrem (Nat.le_trans (hCx u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
      have hst_b : st.length ≤ cB * (u.length + 1) ^ kM :=
        Nat.le_trans hst_len (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hlen_eq : (2 * Cx + cB + 2) * (u.length + 1) ^ kM =
          2 * (Cx * (u.length + 1) ^ kM) + cB * (u.length + 1) ^ kM + 2 * (u.length + 1) ^ kM := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by simp only [CM, pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, Nat.zero_le _, hP⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨sndWord (b :: bs), itemStep (fstWord (b :: bs)) st u, rfl,
            Nat.le_trans (sndWord_length_le _) hrem, hP'⟩)
  exact core_snd_of hfold

private theorem listAllStep_local (p : BWord → BWord → Bool) (u : BWord) (xs : List BWord)
    (init : Bool) :
    xs.foldl (fun st item => if st == [true] then [p item u] else [false]) [init] =
      [init && xs.all (fun item => p item u)] := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.all_cons]
      cases init
      · exact ih false
      · exact ih (p x u)

private theorem core_pairListAllW_of {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u =>
      [match decodePairList (xsFn u) with
       | none => false
       | some xs => xs.all (fun item => p item u)]) := by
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
  have hfold := core_pairListFoldl_local hxs (core_const [true]) hstep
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
      exact pairList_step_foldl_local itemStep u xs [true] (encodePairList xs) hge
    simp only [Option.isSome_some, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte]
    change sndWord ((xsFn u).foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (xsFn u) [true])) = [xs.all fun item => p item u]
    rw [hfold_eq, sndWord_pairWord, listAllStep_local p u xs true]
    rfl

private theorem listAnyStep_local (p : BWord → BWord → Bool) (u : BWord) (xs : List BWord)
    (init : Bool) :
    xs.foldl (fun st item => if st == [true] then [true] else [p item u]) [init] =
      [init || xs.any (fun item => p item u)] := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.any_cons]
      cases init
      · exact ih (p x u)
      · exact ih true

private theorem core_pairListAnyW_of {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u =>
      [match decodePairList (xsFn u) with
       | none => false
       | some xs => xs.any (fun item => p item u)]) := by
  let itemStep : BWord → BWord → BWord → BWord := fun item st u =>
    if st == [true] then [true] else [p item u]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_const [true])
      (core_comp hp (core_pair core_fst (core_snd_of core_snd)))).of_eq fun q => by
      dsimp only [itemStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases hq : fstWord (sndWord q) == [true] <;> simp_all
  have hfold := core_pairListFoldl_local hxs (core_const [false]) hstep
    (fun _ st => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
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
          (pairWord (xsFn u) [false]) =
        pairWord [] (xs.foldl (fun st item => itemStep item st u) [false]) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl_local itemStep u xs [false] (encodePairList xs) hge
    simp only [Option.isSome_some, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte]
    change sndWord ((xsFn u).foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (xsFn u) [false])) = [xs.any fun item => p item u]
    rw [hfold_eq, sndWord_pairWord, listAnyStep_local p u xs false]
    rfl

private def pairListMemW (tgtW xsW : BWord) : Bool :=
  match decodePairList xsW with
  | none => false
  | some xs => xs.any (fun item => item == tgtW)

private theorem core_pairListMemW_of {tgtFn xsFn : BWord → BWord}
    (htgt : CorePolyTimeFn tgtFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => [pairListMemW (tgtFn u) (xsFn u)]) :=
  core_pairListAnyW_of hxs (core_eq core_fst (core_comp htgt core_snd))

/-- Computable unary element-count `unary xs.length` of a decoded pair-list `z` (`[false]` on `none`). -/
def pairListLenUnaryW (z : BWord) : BWord :=
  match decodePairList z with
  | none => [false]
  | some xs => unary xs.length

private theorem pairListLenStep_eq (xs : List BWord) (k : Nat) :
    xs.foldl (fun st _ => true :: st) (unary k) = unary (xs.length + k) := by
  induction xs generalizing k with
  | nil => simp
  | cons _ rest ih =>
      have h1 : (true :: unary k : BWord) = unary (k + 1) := by
        simp [unary, List.replicate_succ]
      rw [List.foldl_cons, h1, ih (k + 1)]
      congr 1
      simp only [List.length_cons]
      omega

private theorem core_pairListLenUnaryW_of {xsFn : BWord → BWord} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => pairListLenUnaryW (xsFn u)) := by
  obtain ⟨Cx, Dx, hCx⟩ := corePolyTimeFn_output_length_bound hxs
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (true :: st)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_consBit_of p_st true))).of_eq fun p => by
      dsimp only [loopStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs (core_const [false])) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧
      rem.length + st.length ≤ (xsFn u).length + 1)
    (2 * Cx + 4) Dx
    (fun u => ⟨xsFn u, [false], rfl, by simp⟩)
    (fun u _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (u.length + 1) ^ Dx := Nat.pow_pos (Nat.succ_pos _)
      have hx := hCx u
      have hlen_eq : (2 * Cx + 4) * (u.length + 1) ^ Dx =
          2 * (Cx * (u.length + 1) ^ Dx) + 4 * (u.length + 1) ^ Dx := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hp := @pairWord_decons_len_lt b bs
          refine ⟨sndWord (b :: bs), true :: st, rfl, ?_⟩
          simp only [List.length_cons]
          omega)
  have hok := core_isPairList_of hxs
  refine (core_ite hok (core_snd_of hfold) (core_const [false])).of_eq fun u => ?_
  rcases hd : decodePairList (xsFn u) with _ | xs
  · simp [pairListLenUnaryW, hd]
  · have henc := decodePairList_sound hd
    have hge := length_le_encodePairList xs
    have hfold_eq :
        (xsFn u).foldl (fun a b => loopStep b a u) (pairWord (xsFn u) [false]) =
        pairWord [] (xs.foldl (fun st _ => true :: st) (unary 0)) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl_local (fun _ st _ => true :: st) u xs [false]
        (encodePairList xs) hge
    simp only [pairListLenUnaryW, hd, Option.isSome_some, decide_true, List.head?_cons,
      beq_self_eq_true, ↓reduceIte]
    rw [hfold_eq, sndWord_pairWord, pairListLenStep_eq xs 0, Nat.add_zero]

private def checkRawLitWLocal (nW ltW : BWord) : Bool :=
  (unpairWord ltW).isSome && (fstWord ltW == [true] || fstWord ltW == [false]) &&
    (isUnaryWordBool (sndWord ltW) && isUnaryWordBool nW &&
      decide ((sndWord ltW).length < nW.length))

private theorem checkRawLitWLocal_iff {n : Nat} {ltW : BWord} :
    checkRawLitWLocal (unary n) ltW = true ↔ ∃ l : Lit n, ltW = encodeLitW l := by
  constructor
  · intro h
    simp only [checkRawLitWLocal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hu, hsign⟩, ⟨hv, _⟩, hlen⟩
    obtain ⟨v, hv_eq⟩ := (isUnaryWordBool_iff _).mp hv
    have hvlt : v < n := by
      rw [hv_eq, unary_length, unary_length] at hlen
      exact Nat.succ_lt_succ_iff.mp (decide_eq_true_eq.mp hlen)
    have hlt_eq : ltW = pairWord (fstWord ltW) (sndWord ltW) := by
      have h0 := unpairWord_isSome_iff_eq_pair ltW
      rw [hu] at h0
      exact beq_iff_eq.mp h0.symm
    rcases hsign with hpos | hneg
    · exact ⟨⟨⟨v, hvlt⟩, true⟩, by rw [encodeLitW, ← hpos, ← hv_eq, ← hlt_eq]⟩
    · exact ⟨⟨⟨v, hvlt⟩, false⟩, by rw [encodeLitW, ← hneg, ← hv_eq, ← hlt_eq]⟩
  · rintro ⟨l, rfl⟩
    simp only [checkRawLitWLocal, encodeLitW, unpairWord_pairWord, Option.isSome_some,
      fstWord_pairWord, sndWord_pairWord, Bool.true_and, unary_length]
    have h1 : ([l.sign] == [true] || [l.sign] == [false]) = true := by cases l.sign <;> rfl
    have h2 : isUnaryWordBool (unary l.var.val) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    have h3 : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    simp [h1, h2, h3, l.var.isLt]

private theorem core_checkRawLitWLocal :
    CorePolyTimeFn (fun q => [checkRawLitWLocal (fstWord q) (sndWord q)]) := by
  let p_n := core_fst
  let p_lt := core_snd
  have hu := core_unpair_isSome_of p_lt
  have hsign := core_orW (core_eq (core_fst_of p_lt) (core_const [true]))
    (core_eq (core_fst_of p_lt) (core_const [false]))
  have hvar := core_unaryLT_of (core_snd_of p_lt) p_n
  exact (core_andW (core_andW hu hsign) hvar).of_eq fun _ => rfl

/-- Computable validator for raw `encodeTermW` / `encodeClauseW` binary encodings over `nW`. -/
def checkRawTermW (nW tW : BWord) : Bool :=
  match decodePairList tW with
  | none => false
  | some lits => lits.all (fun ltW => checkRawLitWLocal nW ltW)

/-- Exact characterization of `checkRawTermW`: succeeds iff `tW = encodeTermW t` for some `t : ResKTerm n`. -/
theorem checkRawTermW_iff {n : Nat} {tW : BWord} :
    checkRawTermW (unary n) tW = true ↔ ∃ t : ResKTerm n, tW = encodeTermW t := by
  constructor
  · intro h
    dsimp only [checkRawTermW] at h
    rcases hd : decodePairList tW with _ | lits
    · simp [hd] at h
    · simp only [hd, List.all_eq_true] at h
      have henc := decodePairList_sound hd
      suffices hex : ∀ ws : List BWord, (∀ w ∈ ws, checkRawLitWLocal (unary n) w = true) →
          ∃ t : ResKTerm n, ws = t.map encodeLitW by
        obtain ⟨t, ht⟩ := hex lits h
        exact ⟨t, by rw [henc, encodeTermW, encodeClauseW, ht]⟩
      intro ws hws
      induction ws with
      | nil => exact ⟨[], rfl⟩
      | cons w rest ih =>
          obtain ⟨l, hl⟩ := checkRawLitWLocal_iff.mp (hws w List.mem_cons_self)
          obtain ⟨t, ht⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          exact ⟨l :: t, by simp [hl, ht]⟩
  · rintro ⟨t, rfl⟩
    simp only [checkRawTermW, encodeTermW, encodeClauseW, decodePairList_encode, List.all_eq_true]
    intro ltW hlt
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
    exact checkRawLitWLocal_iff.mpr ⟨l, rfl⟩

/-- `checkRawTermW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRawTermW :
    CorePolyTimeFn (fun q => [checkRawTermW (fstWord q) (sndWord q)]) := by
  have hp : CorePolyTimeFn (fun x => [checkRawLitWLocal (fstWord (sndWord x)) (fstWord x)]) :=
    (core_comp core_checkRawLitWLocal (core_pair (core_fst_of core_snd) core_fst)).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact core_pairListAllW_of (xsFn := sndWord) (p := fun lt q => checkRawLitWLocal (fstWord q) lt)
    core_snd hp

/-- Computable validator checking that `tW` encodes a `ResKTerm n` of width at most `k` (`kW = unary k`). -/
def checkRawKTermW (kW nW tW : BWord) : Bool :=
  checkRawTermW nW tW &&
    (isUnaryWordBool (pairListLenUnaryW tW) && isUnaryWordBool (true :: kW) &&
      decide ((pairListLenUnaryW tW).length < (true :: kW).length))

/-- Exact characterization of `checkRawKTermW` at `(unary k, unary n)`. -/
theorem checkRawKTermW_iff {k n : Nat} {tW : BWord} :
    checkRawKTermW (unary k) (unary n) tW = true ↔
      ∃ t : ResKTerm n, t.length ≤ k ∧ tW = encodeTermW t := by
  constructor
  · intro h
    simp only [checkRawKTermW, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨htW, ⟨_, _⟩, hlen⟩ := h
    obtain ⟨t, rfl⟩ := checkRawTermW_iff.mp htW
    refine ⟨t, ?_, rfl⟩
    simp only [pairListLenUnaryW, encodeTermW, encodeClauseW, decodePairList_encode,
      List.length_map, List.length_cons, unary_length] at hlen
    omega
  · rintro ⟨t, htk, rfl⟩
    have hrt : checkRawTermW (unary n) (encodeTermW t) = true := checkRawTermW_iff.mpr ⟨t, rfl⟩
    dsimp only [checkRawKTermW]
    rw [hrt, Bool.true_and]
    simp only [pairListLenUnaryW, encodeTermW, encodeClauseW, decodePairList_encode,
      List.length_map]
    have hu1 : isUnaryWordBool (unary t.length) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    have hu2 : isUnaryWordBool (true :: unary k) = true := by
      have heq : (true :: unary k : BWord) = unary (k + 1) := by simp [unary, List.replicate_succ]
      rw [heq]
      exact (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    simp only [hu1, hu2, Bool.true_and, List.length_cons, unary_length]
    exact decide_eq_true (by omega)

/-- `checkRawKTermW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRawKTermW :
    CorePolyTimeFn (fun q =>
      [checkRawKTermW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) := by
  let p_k := core_fst
  let p_n := core_fst_of core_snd
  let p_t := core_snd_of core_snd
  have hraw : CorePolyTimeFn (fun q => [checkRawTermW (fstWord (sndWord q)) (sndWord (sndWord q))]) :=
    (core_comp core_checkRawTermW (core_pair p_n p_t)).of_eq fun q => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hlen := core_unaryLT_of (core_pairListLenUnaryW_of p_t) (core_consBit_of p_k true)
  exact (core_andW hraw hlen).of_eq fun _ => rfl

/-- Computable validator checking that `fW` encodes a `ResKDNF n` satisfying `isKDNF k F = true`. -/
def checkRawKDNFW (kW nW fW : BWord) : Bool :=
  match decodePairList fW with
  | none => false
  | some ts => ts.all (fun tW => checkRawKTermW kW nW tW)

/-- Exact characterization of `checkRawKDNFW` at `(unary k, unary n)`. -/
theorem checkRawKDNFW_iff {k n : Nat} {fW : BWord} :
    checkRawKDNFW (unary k) (unary n) fW = true ↔
      ∃ F : ResKDNF n, isKDNF k F = true ∧ fW = encodeDNFW F := by
  constructor
  · intro h
    dsimp only [checkRawKDNFW] at h
    rcases hd : decodePairList fW with _ | ts
    · simp [hd] at h
    · simp only [hd, List.all_eq_true] at h
      have henc := decodePairList_sound hd
      suffices hex : ∀ ws : List BWord, (∀ w ∈ ws, checkRawKTermW (unary k) (unary n) w = true) →
          ∃ F : ResKDNF n, isKDNF k F = true ∧ ws = F.map encodeTermW by
        obtain ⟨F, hkF, hF⟩ := hex ts h
        exact ⟨F, hkF, by rw [henc, encodeDNFW, hF]⟩
      intro ws hws
      induction ws with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons w rest ih =>
          obtain ⟨t, htk, hw⟩ := checkRawKTermW_iff.mp (hws w List.mem_cons_self)
          obtain ⟨F, hkF, hF⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          refine ⟨t :: F, isKDNF_eq_true_iff.mpr fun s hs => ?_, by simp [hw, hF]⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact htk
          · exact isKDNF_eq_true_iff.mp hkF s hs'
  · rintro ⟨F, hkF, rfl⟩
    simp only [checkRawKDNFW, encodeDNFW, decodePairList_encode, List.all_eq_true]
    intro tW htW
    obtain ⟨t, htF, rfl⟩ := List.mem_map.mp htW
    exact checkRawKTermW_iff.mpr ⟨t, isKDNF_eq_true_iff.mp hkF t htF, rfl⟩

/-- `checkRawKDNFW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRawKDNFW :
    CorePolyTimeFn (fun q =>
      [checkRawKDNFW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) := by
  have hp : CorePolyTimeFn (fun x =>
      [checkRawKTermW (fstWord (sndWord x)) (fstWord (sndWord (sndWord x))) (fstWord x)]) :=
    (core_comp core_checkRawKTermW
      (core_pair (core_fst_of core_snd)
        (core_pair (core_fst_of (core_snd_of core_snd)) core_fst))).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact core_pairListAllW_of
    (xsFn := fun q => sndWord (sndWord q))
    (p := fun tW q => checkRawKTermW (fstWord q) (fstWord (sndWord q)) tW)
    (core_snd_of core_snd) hp

private theorem core_checkRawTermW_of {fn ft : BWord → BWord}
    (hn : CorePolyTimeFn fn) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => [checkRawTermW (fn u) (ft u)]) :=
  (core_comp core_checkRawTermW (core_pair hn ht)).of_eq fun _ => by
    simp [fstWord_pairWord, sndWord_pairWord]

private theorem core_checkRawKTermW_of {fk fn ft : BWord → BWord}
    (hk : CorePolyTimeFn fk) (hn : CorePolyTimeFn fn) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => [checkRawKTermW (fk u) (fn u) (ft u)]) :=
  (core_comp core_checkRawKTermW (core_pair hk (core_pair hn ht))).of_eq fun _ => by
    simp [fstWord_pairWord, sndWord_pairWord]

private theorem core_checkRawKDNFW_of {fk fn ff : BWord → BWord}
    (hk : CorePolyTimeFn fk) (hn : CorePolyTimeFn fn) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun u => [checkRawKDNFW (fk u) (fn u) (ff u)]) :=
  (core_comp core_checkRawKDNFW (core_pair hk (core_pair hn hf))).of_eq fun _ => by
    simp [fstWord_pairWord, sndWord_pairWord]

private def reversePairListLocal (z : BWord) : BWord :=
  match decodePairList z with
  | none => []
  | some xs => encodePairList xs.reverse

private theorem reversePairListLocal_step (xs : List BWord) (acc : List BWord) :
    xs.foldl (fun st item => pairWord item st) (encodePairList acc) =
      encodePairList (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (x :: acc)

private theorem core_reversePairListLocal_of {xsFn : BWord → BWord} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => reversePairListLocal (xsFn u)) := by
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
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs (core_const [])) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧ rem.length + st.length ≤ (xsFn u).length)
    (2 * Cx + 2) Dx
    (fun u => ⟨xsFn u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (u.length + 1) ^ Dx := Nat.pow_pos (Nat.succ_pos _)
      have hx := hCx u
      have hlen_eq : (2 * Cx + 2) * (u.length + 1) ^ Dx =
          2 * (Cx * (u.length + 1) ^ Dx) + 2 * (u.length + 1) ^ Dx := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hp := @pairWord_decons_len_lt b bs
          refine ⟨sndWord (b :: bs), pairWord (fstWord (b :: bs)) st, rfl, ?_⟩
          rw [pairWord_length]; omega)
  have hok := core_isPairList_of hxs
  refine (core_ite hok (core_snd_of hfold) (core_const [])).of_eq fun u => ?_
  rcases hd : decodePairList (xsFn u) with _ | xs
  · simp [reversePairListLocal, hd]
  · have henc := decodePairList_sound hd
    have hge := length_le_encodePairList xs
    have hfold_eq :
        (xsFn u).foldl (fun a b => loopStep b a u) (pairWord (xsFn u) []) =
        pairWord [] (xs.foldl (fun st item => pairWord item st) []) := by
      conv_lhs => rw [henc]
      exact pairList_step_foldl_local (fun item st _ => pairWord item st) u xs []
        (encodePairList xs) hge
    have hrev := reversePairListLocal_step xs []
    simp only [List.append_nil, encodePairList] at hrev
    simp only [reversePairListLocal, hd, Option.isSome_some, decide_true, List.head?_cons,
      beq_self_eq_true, ↓reduceIte]
    rw [hfold_eq, sndWord_pairWord, hrev]

/-- Computable binary word translator mapping `encodeClauseW c` to `encodeDNFW (clauseToDNF c)`. -/
def clauseToDNFW (cW : BWord) : BWord :=
  let revW := reversePairListLocal cW
  sndWord (revW.foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (pairWord (pairWord (fstWord rem) []) st))
    (pairWord revW []))

/-- Exact correctness of `clauseToDNFW` on `encodeClauseW c`. -/
theorem clauseToDNFW_eq {n : Nat} (c : Clause n) :
    clauseToDNFW (encodeClauseW c) = encodeDNFW (clauseToDNF c) := by
  dsimp only [clauseToDNFW, reversePairListLocal, encodeClauseW]
  rw [decodePairList_encode]
  have hge := length_le_encodePairList (c.map encodeLitW).reverse
  let itemStep : BWord → BWord → BWord → BWord := fun ltW st _ => pairWord (pairWord ltW []) st
  have hfold := pairList_step_foldl_local itemStep [] (c.map encodeLitW).reverse []
    (encodePairList (c.map encodeLitW).reverse) hge
  change sndWord ((encodePairList (c.map encodeLitW).reverse).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st []))
    (pairWord (encodePairList (c.map encodeLitW).reverse) [])) = encodeDNFW (clauseToDNF c)
  rw [hfold, sndWord_pairWord]
  suffices hrev : ∀ (ls : Clause n) (acc : ResKDNF n),
      (ls.map encodeLitW).reverse.foldl (fun st ltW => itemStep ltW st []) (encodeDNFW acc) =
        encodeDNFW (clauseToDNF ls ++ acc) by
    simpa [encodeDNFW, encodePairList] using hrev c []
  intro ls acc
  induction ls generalizing acc with
  | nil => simp [clauseToDNF]
  | cons l rest ih =>
      simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [ih acc]
      simp [itemStep, encodeDNFW, encodeTermW, encodeClauseW, encodePairList, clauseToDNF]

/-- `clauseToDNFW` lifts through `CorePolyTimeFn`. -/
theorem core_clauseToDNFW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => clauseToDNFW (f x)) := by
  let revFn := fun x => reversePairListLocal (f x)
  have hrev : CorePolyTimeFn revFn := core_reversePairListLocal_of hf
  obtain ⟨Cr, Dr, hCr⟩ := corePolyTimeFn_output_length_bound hrev
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (pairWord (pairWord (fstWord rem) []) st)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    let p_singleton := core_pair (core_fst_of p_rem) (core_const [])
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_pair p_singleton p_st))).of_eq fun p => by
      dsimp only [loopStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hrev (core_pair hrev (core_const [])) hloopStep
    (fun x acc => ∃ rem st, acc = pairWord rem st ∧
      4 * rem.length + st.length ≤ 4 * (revFn x).length)
    (8 * Cr + 4) Dr
    (fun x => ⟨revFn x, [], rfl, by simp⟩)
    (fun x _ acc ⟨rem, st, ha, hsum⟩ => by
      subst ha
      have h1 : 1 ≤ (x.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hx := hCr x
      have hlen_eq : (8 * Cr + 4) * (x.length + 1) ^ Dr =
          8 * (Cr * (x.length + 1) ^ Dr) + 4 * (x.length + 1) ^ Dr := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨by rw [pairWord_length, hlen_eq]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], st, rfl, hsum⟩
      | cons b bs =>
          dsimp only [loopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hp := @pairWord_decons_len_lt b bs
          refine ⟨sndWord (b :: bs), pairWord (pairWord (fstWord (b :: bs)) []) st, rfl, ?_⟩
          simp only [pairWord_length, List.length_nil]
          omega)
  exact core_snd_of hfold

/-! ## Section 2: `CorePolyTimeFn` Verifier for `Res(k)` Step Lists (`checkResKStepsRawClean`) -/

private def termSubW (sW tW : BWord) : Bool :=
  match decodePairList sW with
  | none => false
  | some sLits => sLits.all (fun ltW => pairListMemW ltW tW)

private theorem core_termSubW :
    CorePolyTimeFn (fun q => [termSubW (fstWord q) (sndWord q)]) :=
  core_pairListAllW_of (xsFn := fstWord) (p := fun ltW q => pairListMemW ltW (sndWord q))
    core_fst (core_pairListMemW_of core_fst (core_snd_of core_snd))

private def singletonNegLitTermW (ltW : BWord) : BWord :=
  pairWord (pairWord [!(fstWord ltW).headD false] (sndWord ltW)) []

private theorem singletonNegLitTermW_eq {n : Nat} (l : Lit n) :
    singletonNegLitTermW (encodeLitW l) = encodeTermW [negLit l] := by
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp [singletonNegLitTermW, encodeLitW, encodeTermW, encodeClauseW, encodePairList, negLit,
      fstWord_pairWord, sndWord_pairWord]

private theorem core_singletonNegLitTermW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => singletonNegLitTermW (f u)) := by
  have hneg : CorePolyTimeFn (fun u => [!(fstWord (f u)).headD false]) :=
    (core_ite (core_headBit_of (core_fst_of hf)) (core_const [false]) (core_const [true])).of_eq
      fun u => by cases fstWord (f u) with | nil => rfl | cons b _ => cases b <;> rfl
  exact core_pair (core_pair hneg (core_snd_of hf)) (core_const [])

private def checkAxiomResKStepW (kW nW cnfW stW : BWord) : Bool :=
  let body := sndWord stW
  let cW := fstWord body
  let fW := sndWord body
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (isUnaryWordBool (unary 0) && isUnaryWordBool kW && decide ((unary 0).length < kW.length)) &&
    checkRawTermW nW cW && pairListMemW cW cnfW && (fW == clauseToDNFW cW)

private theorem core_checkAxiomResKStepW_of {fk fn fc fs : BWord → BWord}
    (p_k : CorePolyTimeFn fk) (p_n : CorePolyTimeFn fn)
    (p_cnf : CorePolyTimeFn fc) (p_st : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => [checkAxiomResKStepW (fk u) (fn u) (fc u) (fs u)]) := by
  have p_body := core_snd_of p_st
  have p_c := core_fst_of p_body
  have p_f := core_snd_of p_body
  have hhdr := core_andW (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body)
  have hk1 := core_unaryLT_of (core_const (unary 0)) p_k
  have hcW := core_checkRawTermW_of p_n p_c
  have hmem := core_pairListMemW_of p_c p_cnf
  have heq_f := core_eq p_f (core_clauseToDNFW_of p_c)
  exact (core_andW (core_andW (core_andW (core_andW hhdr hk1) hcW) hmem) heq_f).of_eq fun _ => by
    dsimp only [checkAxiomResKStepW]

private def checkWeakenResKStepW (kW nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let idxW := fstWord body
  let fW := sndWord body
  let gW := getRevWord prevLen prevRev idxW
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (isUnaryWordBool idxW && isUnaryWordBool prevLen && decide (idxW.length < prevLen.length)) &&
    checkRawKDNFW kW nW fW &&
    match decodePairList gW with
    | none => false
    | some gTerms => gTerms.all (fun tW =>
        match decodePairList fW with
        | none => false
        | some fTerms => fTerms.any (fun sW => termSubW sW tW))

private theorem core_checkWeakenResKStepW_of {fk fn fpl fpr fs : BWord → BWord}
    (p_k : CorePolyTimeFn fk) (p_n : CorePolyTimeFn fn)
    (p_plen : CorePolyTimeFn fpl) (p_prev : CorePolyTimeFn fpr) (p_st : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => [checkWeakenResKStepW (fk u) (fn u) (fpl u) (fpr u) (fs u)]) := by
  have p_body := core_snd_of p_st
  have p_idx := core_fst_of p_body
  have p_f := core_snd_of p_body
  have p_g := core_getRevWord_of p_plen p_prev p_idx
  have hhdr := core_andW (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body)
  have hidx := core_unaryLT_of p_idx p_plen
  have hkdnf := core_checkRawKDNFW_of p_k p_n p_f
  have hany_sub : CorePolyTimeFn (fun q =>
      [match decodePairList (sndWord q) with
       | none => false
       | some fTerms => fTerms.any (fun sW => termSubW sW (fstWord q))]) :=
    core_pairListAnyW_of (xsFn := sndWord) (p := fun sW q => termSubW sW (fstWord q))
      core_snd
      ((core_comp core_termSubW (core_pair core_fst (core_fst_of core_snd))).of_eq fun x => by
        simp [fstWord_pairWord, sndWord_pairWord])
  have hall_sub : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some gTerms => gTerms.all (fun tW =>
           match decodePairList (sndWord q) with
           | none => false
           | some fTerms => fTerms.any (fun sW => termSubW sW tW))]) :=
    core_pairListAllW_of (xsFn := fstWord)
      (p := fun tW q => match decodePairList (sndWord q) with
        | none => false
        | some fTerms => fTerms.any (fun sW => termSubW sW tW))
      core_fst
      ((core_comp hany_sub (core_pair core_fst (core_snd_of core_snd))).of_eq fun x => by
        simp [fstWord_pairWord, sndWord_pairWord])
  have hsub_u : CorePolyTimeFn (fun u =>
      [match decodePairList (getRevWord (fpl u) (fpr u) (fstWord (sndWord (fs u)))) with
       | none => false
       | some gTerms => gTerms.all (fun tW =>
           match decodePairList (sndWord (sndWord (fs u))) with
           | none => false
           | some fTerms => fTerms.any (fun sW => termSubW sW tW))]) :=
    (core_comp hall_sub (core_pair p_g p_f)).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact (core_andW (core_andW (core_andW hhdr hidx) hkdnf) hsub_u).of_eq fun _ => by
    dsimp only [checkWeakenResKStepW]

private def checkAndIntroResKStepW (kW nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let metaW := fstWord body
  let fW := sndWord body
  let idxPair := fstWord metaW
  let i1W := fstWord idxPair
  let i2W := sndWord idxPair
  let termsPair := sndWord metaW
  let t1W := fstWord termsPair
  let t2tPair := sndWord termsPair
  let t2W := fstWord t2tPair
  let tW := sndWord t2tPair
  let g1W := getRevWord prevLen prevRev i1W
  let g2W := getRevWord prevLen prevRev i2W
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (unpairWord metaW).isSome && (unpairWord idxPair).isSome &&
    (unpairWord termsPair).isSome && (unpairWord t2tPair).isSome &&
    (isUnaryWordBool i1W && isUnaryWordBool prevLen && decide (i1W.length < prevLen.length)) &&
    (isUnaryWordBool i2W && isUnaryWordBool prevLen && decide (i2W.length < prevLen.length)) &&
    checkRawTermW nW t1W && checkRawTermW nW t2W && checkRawTermW nW tW &&
    checkRawKDNFW kW nW fW &&
    pairListMemW t1W g1W && pairListMemW t2W g2W && pairListMemW tW fW &&
    (match decodePairList tW with
     | none => false
     | some ls => ls.all (fun ltW => pairListMemW ltW t1W || pairListMemW ltW t2W)) &&
    (match decodePairList g1W with
     | none => false
     | some ts => ts.all (fun sW => sW == t1W || pairListMemW sW fW)) &&
    (match decodePairList g2W with
     | none => false
     | some ts => ts.all (fun sW => sW == t2W || pairListMemW sW fW))

private theorem core_checkAndIntroResKStepW_of {fk fn fpl fpr fs : BWord → BWord}
    (p_k : CorePolyTimeFn fk) (p_n : CorePolyTimeFn fn)
    (p_plen : CorePolyTimeFn fpl) (p_prev : CorePolyTimeFn fpr) (p_st : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => [checkAndIntroResKStepW (fk u) (fn u) (fpl u) (fpr u) (fs u)]) := by
  have p_body := core_snd_of p_st
  have p_meta := core_fst_of p_body
  have p_f := core_snd_of p_body
  have p_idxP := core_fst_of p_meta
  have p_i1 := core_fst_of p_idxP
  have p_i2 := core_snd_of p_idxP
  have p_tP := core_snd_of p_meta
  have p_t1 := core_fst_of p_tP
  have p_t2t := core_snd_of p_tP
  have p_t2 := core_fst_of p_t2t
  have p_t := core_snd_of p_t2t
  have p_g1 := core_getRevWord_of p_plen p_prev p_i1
  have p_g2 := core_getRevWord_of p_plen p_prev p_i2
  have hhdr := core_andW (core_andW (core_andW (core_andW (core_andW
    (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body))
    (core_unpair_isSome_of p_meta)) (core_unpair_isSome_of p_idxP))
    (core_unpair_isSome_of p_tP)) (core_unpair_isSome_of p_t2t)
  have hbds := core_andW (core_unaryLT_of p_i1 p_plen) (core_unaryLT_of p_i2 p_plen)
  have ht1 := core_checkRawTermW_of p_n p_t1
  have ht2 := core_checkRawTermW_of p_n p_t2
  have ht := core_checkRawTermW_of p_n p_t
  have hkdnf := core_checkRawKDNFW_of p_k p_n p_f
  have hmems := core_andW (core_andW (core_pairListMemW_of p_t1 p_g1)
    (core_pairListMemW_of p_t2 p_g2)) (core_pairListMemW_of p_t p_f)
  have hall_union : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ls => ls.all (fun ltW =>
           pairListMemW ltW (fstWord (sndWord q)) || pairListMemW ltW (sndWord (sndWord q)))]) :=
    core_pairListAllW_of (xsFn := fstWord)
      (p := fun ltW q =>
        pairListMemW ltW (fstWord (sndWord q)) || pairListMemW ltW (sndWord (sndWord q)))
      core_fst
      (core_orW (core_pairListMemW_of core_fst (core_fst_of (core_snd_of core_snd)))
        (core_pairListMemW_of core_fst (core_snd_of (core_snd_of core_snd))))
  have hunion : CorePolyTimeFn (fun u =>
      [match decodePairList (sndWord (sndWord (sndWord (fstWord (sndWord (fs u)))))) with
       | none => false
       | some ls => ls.all (fun ltW =>
           pairListMemW ltW (fstWord (sndWord (fstWord (sndWord (fs u))))) ||
             pairListMemW ltW (fstWord (sndWord (sndWord (fstWord (sndWord (fs u)))))))]) :=
    (core_comp hall_union (core_pair p_t (core_pair p_t1 p_t2))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hall_keep : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ts => ts.all (fun sW =>
           sW == fstWord (sndWord q) || pairListMemW sW (sndWord (sndWord q)))]) :=
    core_pairListAllW_of (xsFn := fstWord)
      (p := fun sW q => sW == fstWord (sndWord q) || pairListMemW sW (sndWord (sndWord q)))
      core_fst
      (core_orW (core_eq core_fst (core_fst_of (core_snd_of core_snd)))
        (core_pairListMemW_of core_fst (core_snd_of (core_snd_of core_snd))))
  have hkeep1 : CorePolyTimeFn (fun u =>
      [match decodePairList
           (getRevWord (fpl u) (fpr u) (fstWord (fstWord (fstWord (sndWord (fs u)))))) with
       | none => false
       | some ts => ts.all (fun sW =>
           sW == fstWord (sndWord (fstWord (sndWord (fs u)))) ||
             pairListMemW sW (sndWord (sndWord (fs u))))]) :=
    (core_comp hall_keep (core_pair p_g1 (core_pair p_t1 p_f))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hkeep2 : CorePolyTimeFn (fun u =>
      [match decodePairList
           (getRevWord (fpl u) (fpr u) (sndWord (fstWord (fstWord (sndWord (fs u)))))) with
       | none => false
       | some ts => ts.all (fun sW =>
           sW == fstWord (sndWord (sndWord (fstWord (sndWord (fs u))))) ||
             pairListMemW sW (sndWord (sndWord (fs u))))]) :=
    (core_comp hall_keep (core_pair p_g2 (core_pair p_t2 p_f))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW
    (core_andW hhdr hbds) ht1) ht2) ht) hkdnf) hmems) hunion) hkeep1) hkeep2).of_eq fun _ => by
    dsimp only [checkAndIntroResKStepW]; simp only [Bool.and_assoc]

private def checkCutResKStepW (kW nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let metaW := fstWord body
  let fW := sndWord body
  let idxPair := fstWord metaW
  let i1W := fstWord idxPair
  let i2W := sndWord idxPair
  let tW := sndWord metaW
  let g1W := getRevWord prevLen prevRev i1W
  let g2W := getRevWord prevLen prevRev i2W
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (unpairWord metaW).isSome && (unpairWord idxPair).isSome &&
    (isUnaryWordBool i1W && isUnaryWordBool prevLen && decide (i1W.length < prevLen.length)) &&
    (isUnaryWordBool i2W && isUnaryWordBool prevLen && decide (i2W.length < prevLen.length)) &&
    checkRawKDNFW kW nW fW && checkRawKTermW kW nW tW &&
    (match decodePairList g1W with
     | none => false
     | some ts => ts.all (fun sW => sW == tW || pairListMemW sW fW)) &&
    (match decodePairList g2W with
     | none => false
     | some ts => ts.all (fun sW =>
         (match decodePairList tW with
          | none => false
          | some ls => ls.any (fun ltW => sW == singletonNegLitTermW ltW)) ||
         pairListMemW sW fW))

private theorem core_checkCutResKStepW_of {fk fn fpl fpr fs : BWord → BWord}
    (p_k : CorePolyTimeFn fk) (p_n : CorePolyTimeFn fn)
    (p_plen : CorePolyTimeFn fpl) (p_prev : CorePolyTimeFn fpr) (p_st : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => [checkCutResKStepW (fk u) (fn u) (fpl u) (fpr u) (fs u)]) := by
  have p_body := core_snd_of p_st
  have p_meta := core_fst_of p_body
  have p_f := core_snd_of p_body
  have p_idxP := core_fst_of p_meta
  have p_i1 := core_fst_of p_idxP
  have p_i2 := core_snd_of p_idxP
  have p_t := core_snd_of p_meta
  have p_g1 := core_getRevWord_of p_plen p_prev p_i1
  have p_g2 := core_getRevWord_of p_plen p_prev p_i2
  have hhdr := core_andW (core_andW (core_andW (core_unpair_isSome_of p_st)
    (core_unpair_isSome_of p_body)) (core_unpair_isSome_of p_meta)) (core_unpair_isSome_of p_idxP)
  have hbds := core_andW (core_unaryLT_of p_i1 p_plen) (core_unaryLT_of p_i2 p_plen)
  have hkdnf := core_checkRawKDNFW_of p_k p_n p_f
  have hkterm := core_checkRawKTermW_of p_k p_n p_t
  have hall_keep : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ts => ts.all (fun sW =>
           sW == fstWord (sndWord q) || pairListMemW sW (sndWord (sndWord q)))]) :=
    core_pairListAllW_of (xsFn := fstWord)
      (p := fun sW q => sW == fstWord (sndWord q) || pairListMemW sW (sndWord (sndWord q)))
      core_fst
      (core_orW (core_eq core_fst (core_fst_of (core_snd_of core_snd)))
        (core_pairListMemW_of core_fst (core_snd_of (core_snd_of core_snd))))
  have hkeep1 : CorePolyTimeFn (fun u =>
      [match decodePairList
           (getRevWord (fpl u) (fpr u) (fstWord (fstWord (fstWord (sndWord (fs u)))))) with
       | none => false
       | some ts => ts.all (fun sW =>
           sW == sndWord (fstWord (sndWord (fs u))) ||
             pairListMemW sW (sndWord (sndWord (fs u))))]) :=
    (core_comp hall_keep (core_pair p_g1 (core_pair p_t p_f))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hany_neg : CorePolyTimeFn (fun q =>
      [match decodePairList (sndWord q) with
       | none => false
       | some ls => ls.any (fun ltW => fstWord q == singletonNegLitTermW ltW)]) :=
    core_pairListAnyW_of (xsFn := sndWord)
      (p := fun ltW q => fstWord q == singletonNegLitTermW ltW)
      core_snd (core_eq (core_fst_of core_snd) (core_singletonNegLitTermW_of core_fst))
  have hall_g2 : CorePolyTimeFn (fun q =>
      [match decodePairList (fstWord q) with
       | none => false
       | some ts => ts.all (fun sW =>
           (match decodePairList (fstWord (sndWord q)) with
            | none => false
            | some ls => ls.any (fun ltW => sW == singletonNegLitTermW ltW)) ||
           pairListMemW sW (sndWord (sndWord q)))]) :=
    core_pairListAllW_of (xsFn := fstWord)
      (p := fun sW q =>
        (match decodePairList (fstWord (sndWord q)) with
         | none => false
         | some ls => ls.any (fun ltW => sW == singletonNegLitTermW ltW)) ||
        pairListMemW sW (sndWord (sndWord q)))
      core_fst
      (core_orW
        ((core_comp hany_neg (core_pair core_fst (core_fst_of (core_snd_of core_snd)))).of_eq
          fun x => by simp [fstWord_pairWord, sndWord_pairWord])
        (core_pairListMemW_of core_fst (core_snd_of (core_snd_of core_snd))))
  have hkeep2 : CorePolyTimeFn (fun u =>
      [match decodePairList
           (getRevWord (fpl u) (fpr u) (sndWord (fstWord (fstWord (sndWord (fs u)))))) with
       | none => false
       | some ts => ts.all (fun sW =>
           (match decodePairList (sndWord (fstWord (sndWord (fs u)))) with
            | none => false
            | some ls => ls.any (fun ltW => sW == singletonNegLitTermW ltW)) ||
           pairListMemW sW (sndWord (sndWord (fs u))))]) :=
    (core_comp hall_g2 (core_pair p_g2 (core_pair p_t p_f))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact (core_andW (core_andW (core_andW (core_andW (core_andW hhdr hbds) hkdnf)
    hkterm) hkeep1) hkeep2).of_eq fun _ => by
    dsimp only [checkCutResKStepW]; simp only [Bool.and_assoc]

private def checkOneResKStepW (kW nW cnfW prevLen prevRev stW : BWord) : Bool :=
  let tag := fstWord stW
  if tag == [false, false] then checkAxiomResKStepW kW nW cnfW stW
  else if tag == [false, true] then checkWeakenResKStepW kW nW prevLen prevRev stW
  else if tag == [true, false] then checkAndIntroResKStepW kW nW prevLen prevRev stW
  else if tag == [true, true] then checkCutResKStepW kW nW prevLen prevRev stW
  else false

private theorem core_checkOneResKStepW_of {fk fn fc fpl fpr fs : BWord → BWord}
    (p_k : CorePolyTimeFn fk) (p_n : CorePolyTimeFn fn) (p_cnf : CorePolyTimeFn fc)
    (p_plen : CorePolyTimeFn fpl) (p_prev : CorePolyTimeFn fpr) (p_st : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u =>
      [checkOneResKStepW (fk u) (fn u) (fc u) (fpl u) (fpr u) (fs u)]) := by
  have p_tag := core_fst_of p_st
  have h1 := core_checkAxiomResKStepW_of p_k p_n p_cnf p_st
  have h2 := core_checkWeakenResKStepW_of p_k p_n p_plen p_prev p_st
  have h3 := core_checkAndIntroResKStepW_of p_k p_n p_plen p_prev p_st
  have h4 := core_checkCutResKStepW_of p_k p_n p_plen p_prev p_st
  refine (core_ite (core_eq p_tag (core_const [false, false])) h1
    (core_ite (core_eq p_tag (core_const [false, true])) h2
      (core_ite (core_eq p_tag (core_const [true, false])) h3
        (core_ite (core_eq p_tag (core_const [true, true])) h4 (core_const [false]))))).of_eq
    fun u => ?_
  dsimp only [checkOneResKStepW]
  cases fstWord (fs u) == [false, false] <;>
  cases fstWord (fs u) == [false, true] <;>
  cases fstWord (fs u) == [true, false] <;>
  cases fstWord (fs u) == [true, true] <;>
  simp

private def resKStepsLoopStep (stAcc u : BWord) : BWord :=
  let rem := fstWord stAcc
  if rem.isEmpty then stAcc
  else
    let metaW := sndWord stAcc
    let flags := fstWord metaW
    let ok := fstWord flags
    let prevs := sndWord metaW
    let prevLen := fstWord prevs
    let prevRev := sndWord prevs
    let kW := fstWord u
    let nW := fstWord (sndWord u)
    let cnfW := fstWord (sndWord (sndWord u))
    let stW := fstWord rem
    let fW := stepDNFW stW
    let stepOk := ok == [true] && checkOneResKStepW kW nW cnfW prevLen prevRev stW
    let flags' := pairWord [stepOk] [fW.isEmpty]
    let prevs' := pairWord (true :: prevLen) (pairWord fW prevRev)
    pairWord (sndWord rem) (pairWord flags' prevs')

/-- Computable `CorePolyTimeFn` verifier checking a raw `ResKProof k cnf` step list against
`(kW, nW, cnfW)`. -/
def checkResKStepsRawClean (kW nW cnfW stepsW : BWord) : Bool :=
  !stepsW.isEmpty && (decodePairList stepsW).isSome &&
    let init := pairWord stepsW
      (pairWord (pairWord [true] [false]) (pairWord [false] []))
    let ctx := pairWord kW (pairWord nW (pairWord cnfW []))
    let res := stepsW.foldl (fun acc _ => resKStepsLoopStep acc ctx) init
    let flags := fstWord (sndWord res)
    fstWord flags == [true] && sndWord flags == [true]

/-- `checkResKStepsRawClean` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkResKStepsRawClean :
    CorePolyTimeFn (fun u =>
      [checkResKStepsRawClean (fstWord u) (fstWord (sndWord u))
        (fstWord (sndWord (sndWord u))) (sndWord (sndWord (sndWord u)))]) := by
  have p_steps : CorePolyTimeFn (fun u => sndWord (sndWord (sndWord u))) :=
    core_snd_of (core_snd_of core_snd)
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u => resKStepsLoopStep acc u
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have p_acc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
    have p_u : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
    have p_rem : CorePolyTimeFn (fun p => fstWord (fstWord (sndWord p))) := core_fst_of p_acc
    have p_meta : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := core_snd_of p_acc
    have p_flags : CorePolyTimeFn (fun p => fstWord (sndWord (fstWord (sndWord p)))) :=
      core_fst_of p_meta
    have p_ok : CorePolyTimeFn (fun p => fstWord (fstWord (sndWord (fstWord (sndWord p))))) :=
      core_fst_of p_flags
    have p_prevs : CorePolyTimeFn (fun p => sndWord (sndWord (fstWord (sndWord p)))) :=
      core_snd_of p_meta
    have p_plen : CorePolyTimeFn (fun p => fstWord (sndWord (sndWord (fstWord (sndWord p))))) :=
      core_fst_of p_prevs
    have p_prev : CorePolyTimeFn (fun p => sndWord (sndWord (sndWord (fstWord (sndWord p))))) :=
      core_snd_of p_prevs
    have p_st : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord (sndWord p)))) :=
      core_fst_of p_rem
    have hfw : CorePolyTimeFn (fun p => stepDNFW (fstWord (fstWord (fstWord (sndWord p))))) :=
      core_snd_of (core_snd_of p_st)
    have hstep1 := core_checkOneResKStepW_of
      (core_fst_of p_u) (core_fst_of (core_snd_of p_u))
      (core_fst_of (core_snd_of (core_snd_of p_u))) p_plen p_prev p_st
    have hstepOk := core_andW (core_eq p_ok (core_const [true])) hstep1
    have hfNil : CorePolyTimeFn (fun p =>
        [(stepDNFW (fstWord (fstWord (fstWord (sndWord p))))).isEmpty]) :=
      (core_ite (core_isNil_of hfw) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases stepDNFW (fstWord (fstWord (fstWord (sndWord p)))) <;> rfl
    have p_flags' := core_pair hstepOk hfNil
    have p_prevs' := core_pair (core_consBit_of p_plen true) (core_pair hfw p_prev)
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_pair p_flags' p_prevs'))).of_eq fun p => by
      dsimp only [loopStep, resKStepsLoopStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons _ _ => rfl
  have p_init := core_pair p_steps
    (core_const (pairWord (pairWord [true] [false]) (pairWord [false] [])))
  have hfold := core_loopBits_bounded p_steps p_init hloopStep
    (fun u acc => ∃ rem ok le prevLen prevRev,
      acc = pairWord rem (pairWord (pairWord [ok] [le]) (pairWord prevLen prevRev)) ∧
      rem.length + prevRev.length ≤ (sndWord (sndWord (sndWord u))).length ∧
      rem.length + prevLen.length ≤ (sndWord (sndWord (sndWord u))).length + 1)
    16 1
    (fun u => ⟨sndWord (sndWord (sndWord u)), true, false, [false], [], rfl, by simp, by simp⟩)
    (fun u _ acc ⟨rem, ok, le, prevLen, prevRev, ha, hrev_b, hlen_b⟩ => by
      subst ha
      have h1 : 1 ≤ (u.length + 1) ^ 1 := Nat.pow_pos (Nat.succ_pos _)
      have hsteps_b : (sndWord (sndWord (sndWord u))).length ≤ u.length :=
        Nat.le_trans (sndWord_length_le _)
          (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
      refine ⟨by
          simp only [pairWord_length, List.length_cons, List.length_nil, Nat.pow_one]
          omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, le, prevLen, prevRev, rfl, hrev_b, hlen_b⟩
      | cons b bs =>
          dsimp only [loopStep, resKStepsLoopStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]
          have hp := @pairWord_decons_len_lt b bs
          have hfw := stepDNFW_length_le (fstWord (b :: bs))
          refine ⟨sndWord (b :: bs), _, _, true :: prevLen,
            pairWord (stepDNFW (fstWord (b :: bs))) prevRev, rfl, ?_, ?_⟩
          · rw [pairWord_length]; omega
          · simp only [List.length_cons]; omega)
  have p_flags := core_fst_of (core_snd_of hfold)
  have p_ok_out := core_eq (core_fst_of p_flags) (core_const [true])
  have p_le_out := core_eq (core_snd_of p_flags) (core_const [true])
  have hp_res := core_andW p_ok_out p_le_out
  have hp_pl : CorePolyTimeFn (fun u =>
      [(decodePairList (sndWord (sndWord (sndWord u)))).isSome]) :=
    (core_isPairList_of p_steps).of_eq fun u => by
      cases decodePairList (sndWord (sndWord (sndWord u))) <;> rfl
  have hp_ne : CorePolyTimeFn (fun u => [!(sndWord (sndWord (sndWord u))).isEmpty]) :=
    core_notW (core_isNil_of p_steps)
  exact (core_andW (core_andW hp_ne hp_pl) hp_res).of_eq fun u => by
    dsimp only [checkResKStepsRawClean]
    have hfold_eq :
        (sndWord (sndWord (sndWord u))).foldl (fun acc _ => resKStepsLoopStep acc u)
          (pairWord (sndWord (sndWord (sndWord u)))
            (pairWord (pairWord [true] [false]) (pairWord [false] []))) =
        (sndWord (sndWord (sndWord u))).foldl
          (fun acc _ => resKStepsLoopStep acc
            (pairWord (fstWord u) (pairWord (fstWord (sndWord u))
              (pairWord (fstWord (sndWord (sndWord u))) []))))
          (pairWord (sndWord (sndWord (sndWord u)))
            (pairWord (pairWord [true] [false]) (pairWord [false] []))) := by
      congr 1; funext acc _; dsimp only [resKStepsLoopStep]
      simp [fstWord_pairWord, sndWord_pairWord]
    rw [hfold_eq]

private theorem pairListMemW_encodeTermW_iff {n : Nat} (l : Lit n) (t : ResKTerm n) :
    pairListMemW (encodeLitW l) (encodeTermW t) = true ↔ l ∈ t := by
  simp only [pairListMemW, encodeTermW, encodeClauseW, decodePairList_encode, List.any_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨w, hw, heq⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hw
    rwa [← encodeLitW_inj heq]
  · intro hl
    exact ⟨encodeLitW l, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩

private theorem pairListMemW_encodeDNFW_iff {n : Nat} (t : ResKTerm n) (F : ResKDNF n) :
    pairListMemW (encodeTermW t) (encodeDNFW F) = true ↔ t ∈ F := by
  simp only [pairListMemW, encodeDNFW, decodePairList_encode, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨w, hw, heq⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hw
    rwa [← encodeTermW_inj heq]
  · intro ht
    exact ⟨encodeTermW t, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

private theorem termSubW_encodeTermW_eq {n : Nat} (s t : ResKTerm n) :
    termSubW (encodeTermW s) (encodeTermW t) = termSubBool s t := by
  apply Bool.eq_iff_iff.mpr
  rw [termSubBool_eq_true_iff]
  simp only [termSubW, encodeTermW, encodeClauseW, decodePairList_encode, List.all_eq_true]
  constructor
  · intro h l hl
    exact (pairListMemW_encodeTermW_iff l t).mp
      (h (encodeLitW l) (List.mem_map.mpr ⟨l, hl, rfl⟩))
  · intro h w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact (pairListMemW_encodeTermW_iff l t).mpr (h l hl)

private theorem checkOneResKStepW_sound {k n : Nat} (cnf : CNF n) (prev : List (ResKDNF n))
    (stW : BWord)
    (h : checkOneResKStepW (unary k) (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeDNFW).reverse) stW = true) :
    ∃ st : ResKStep n, st.isValid k cnf prev = true ∧ stepDNFW stW = encodeDNFW st.dnf := by
  have hmap_len : (prev.map encodeDNFW).length = prev.length := List.length_map _
  dsimp only [checkOneResKStepW] at h
  split_ifs at h with h1 h2 h3 h4
  · dsimp only [checkAxiomResKStepW] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, hk_lt⟩, hcW⟩, hmem⟩, hf_eq⟩
    simp only [unary_length] at hk_lt
    have hk1 : 1 ≤ k := by omega
    obtain ⟨c, hc_eq⟩ := checkRawTermW_iff.mp hcW
    dsimp only [encodeTermW] at hc_eq
    rw [hc_eq] at hmem hf_eq
    simp only [pairListMemW, encodeCNFW, decodePairList_encode, List.any_eq_true, beq_iff_eq] at hmem
    obtain ⟨w, hw_in, hw_eq⟩ := hmem
    obtain ⟨c', hc'_mem, rfl⟩ := List.mem_map.mp hw_in
    have hcc' : c = c' := encodeTermW_inj (by simpa [encodeTermW] using hw_eq.symm)
    subst hcc'
    refine ⟨.axiomClause c, ?_, ?_⟩
    · simp [ResKStep.isValid, hk1, hc'_mem]
    · rw [stepDNFW, hf_eq, clauseToDNFW_eq, ResKStep.dnf]
  · dsimp only [checkWeakenResKStepW] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, ⟨⟨hidx_u, _⟩, hidx_lt⟩⟩, hfW⟩, hsub⟩
    obtain ⟨idx, hidx_eq⟩ := (isUnaryWordBool_iff _).mp hidx_u
    rw [hidx_eq] at hidx_lt hsub
    simp only [unary_length, Nat.succ_lt_succ_iff] at hidx_lt
    obtain ⟨F, hkF, hf_eq⟩ := checkRawKDNFW_iff.mp hfW
    have hrev : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
        (unary idx) = encodeDNFW prev[idx] := by
      have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := idx)
        (by simpa [hmap_len] using hidx_lt)
      simpa [hmap_len, List.getElem_map] using h0
    rw [hrev, hf_eq] at hsub
    simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, List.any_eq_true] at hsub
    refine ⟨.weaken idx F, ?_, hf_eq⟩
    dsimp only [ResKStep.isValid]
    rw [List.getElem?_eq_getElem hidx_lt]
    simp only [hkF, Bool.true_and, List.all_eq_true, List.any_eq_true]
    intro t ht
    obtain ⟨sW, hsW, hst⟩ := hsub (encodeTermW t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨s, hsF, rfl⟩ := List.mem_map.mp hsW
    rw [termSubW_encodeTermW_eq] at hst
    exact ⟨s, hsF, hst⟩
  · dsimp only [checkAndIntroResKStepW] at h
    simp only [Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, _, _, _, _, _, hi1_u, _, hi1_lt, hi2_u, _, hi2_lt,
      ht1W, ht2W, htW, hfW, hm1, hm2, hmt, hunion, hk1, hk2⟩
    obtain ⟨i₁, hi1_eq⟩ := (isUnaryWordBool_iff _).mp hi1_u
    obtain ⟨i₂, hi2_eq⟩ := (isUnaryWordBool_iff _).mp hi2_u
    rw [hi1_eq] at hi1_lt hm1 hk1
    rw [hi2_eq] at hi2_lt hm2 hk2
    simp only [unary_length, Nat.succ_lt_succ_iff] at hi1_lt hi2_lt
    obtain ⟨t₁, ht1_eq⟩ := checkRawTermW_iff.mp ht1W
    obtain ⟨t₂, ht2_eq⟩ := checkRawTermW_iff.mp ht2W
    obtain ⟨t, ht_eq⟩ := checkRawTermW_iff.mp htW
    obtain ⟨F, hkF, hf_eq⟩ := checkRawKDNFW_iff.mp hfW
    have hrev1 : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
        (unary i₁) = encodeDNFW prev[i₁] := by
      have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₁)
        (by simpa [hmap_len] using hi1_lt)
      simpa [hmap_len, List.getElem_map] using h0
    have hrev2 : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
        (unary i₂) = encodeDNFW prev[i₂] := by
      have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₂)
        (by simpa [hmap_len] using hi2_lt)
      simpa [hmap_len, List.getElem_map] using h0
    rw [ht1_eq, hrev1, pairListMemW_encodeDNFW_iff] at hm1
    rw [ht2_eq, hrev2, pairListMemW_encodeDNFW_iff] at hm2
    rw [ht_eq, hf_eq, pairListMemW_encodeDNFW_iff] at hmt
    rw [ht_eq, ht1_eq, ht2_eq] at hunion
    rw [hrev1, ht1_eq, hf_eq] at hk1
    rw [hrev2, ht2_eq, hf_eq] at hk2
    refine ⟨.andIntro i₁ i₂ t₁ t₂ t F, ?_, hf_eq⟩
    dsimp only [ResKStep.isValid]
    rw [List.getElem?_eq_getElem hi1_lt, List.getElem?_eq_getElem hi2_lt]
    simp only [hkF, decide_eq_true hm1, decide_eq_true hm2, decide_eq_true hmt,
      Bool.and_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [encodeTermW, encodeClauseW, decodePairList_encode, List.all_eq_true,
        Bool.or_eq_true] at hunion
      intro l hl
      rcases hunion (encodeLitW l) (List.mem_map.mpr ⟨l, hl, rfl⟩) with hL | hR
      · exact Or.inl ((pairListMemW_encodeTermW_iff l t₁).mp hL)
      · exact Or.inr ((pairListMemW_encodeTermW_iff l t₂).mp hR)
    · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hk1
      intro s hs
      rcases hk1 (encodeTermW s) (List.mem_map.mpr ⟨s, hs, rfl⟩) with heq | hmemF
      · exact Or.inl (encodeTermW_inj heq)
      · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mp hmemF)
    · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hk2
      intro s hs
      rcases hk2 (encodeTermW s) (List.mem_map.mpr ⟨s, hs, rfl⟩) with heq | hmemF
      · exact Or.inl (encodeTermW_inj heq)
      · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mp hmemF)
  · dsimp only [checkCutResKStepW] at h
    simp only [Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, _, _, _, hi1_u, _, hi1_lt, hi2_u, _, hi2_lt, hfW, htW, hk1, hk2⟩
    obtain ⟨i₁, hi1_eq⟩ := (isUnaryWordBool_iff _).mp hi1_u
    obtain ⟨i₂, hi2_eq⟩ := (isUnaryWordBool_iff _).mp hi2_u
    rw [hi1_eq] at hi1_lt hk1
    rw [hi2_eq] at hi2_lt hk2
    simp only [unary_length, Nat.succ_lt_succ_iff] at hi1_lt hi2_lt
    obtain ⟨F, hkF, hf_eq⟩ := checkRawKDNFW_iff.mp hfW
    obtain ⟨t, htk, ht_eq⟩ := checkRawKTermW_iff.mp htW
    have hrev1 : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
        (unary i₁) = encodeDNFW prev[i₁] := by
      have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₁)
        (by simpa [hmap_len] using hi1_lt)
      simpa [hmap_len, List.getElem_map] using h0
    have hrev2 : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
        (unary i₂) = encodeDNFW prev[i₂] := by
      have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₂)
        (by simpa [hmap_len] using hi2_lt)
      simpa [hmap_len, List.getElem_map] using h0
    rw [hrev1, ht_eq, hf_eq] at hk1
    rw [hrev2, ht_eq, hf_eq] at hk2
    refine ⟨.cut i₁ i₂ t F, ?_, hf_eq⟩
    dsimp only [ResKStep.isValid]
    rw [List.getElem?_eq_getElem hi1_lt, List.getElem?_eq_getElem hi2_lt]
    simp only [hkF, decide_eq_true htk, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hk1
      intro s hs
      rcases hk1 (encodeTermW s) (List.mem_map.mpr ⟨s, hs, rfl⟩) with heq | hmemF
      · exact Or.inl (encodeTermW_inj heq)
      · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mp hmemF)
    · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true] at hk2
      intro s hs
      rcases hk2 (encodeTermW s) (List.mem_map.mpr ⟨s, hs, rfl⟩) with hneg | hmemF
      · simp only [encodeTermW, encodeClauseW, decodePairList_encode, List.any_eq_true,
          beq_iff_eq] at hneg
        obtain ⟨ltW, hltW, heq⟩ := hneg
        obtain ⟨l, hlt, rfl⟩ := List.mem_map.mp hltW
        rw [singletonNegLitTermW_eq l] at heq
        exact Or.inl ⟨l, hlt, encodeTermW_inj heq⟩
      · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mp hmemF)

private theorem checkOneResKStepW_complete {k n : Nat} (cnf : CNF n) (prev : List (ResKDNF n))
    (st : ResKStep n) (hv : st.isValid k cnf prev = true) :
    checkOneResKStepW (unary k) (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeDNFW).reverse) (encodeResKStepW st) = true := by
  have hmap_len : (prev.map encodeDNFW).length = prev.length := List.length_map _
  have hu_k : isUnaryWordBool (unary k) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
  have hu_p : isUnaryWordBool (unary prev.length) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
  cases st with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hk1, hc_mem⟩ := hv
      have hcW : checkRawTermW (unary n) (encodeClauseW c) = true :=
        checkRawTermW_iff.mpr ⟨c, rfl⟩
      have hu0 : isUnaryWordBool (unary 0) = true := (isUnaryWordBool_iff _).mpr ⟨0, rfl⟩
      have hmem : pairListMemW (encodeClauseW c) (encodeCNFW cnf) = true := by
        simp only [pairListMemW, encodeCNFW, decodePairList_encode, List.any_eq_true, beq_iff_eq]
        exact ⟨encodeClauseW c, List.mem_map.mpr ⟨c, hc_mem, rfl⟩, rfl⟩
      simp only [checkOneResKStepW, encodeResKStepW, fstWord_pairWord, beq_self_eq_true,
        ↓reduceIte, checkAxiomResKStepW, sndWord_pairWord, unpairWord_pairWord,
        Option.isSome_some, hu0, hu_k, unary_length, hcW, hmem, clauseToDNFW_eq,
        Bool.true_and, Bool.and_true]
      exact decide_eq_true (by omega)
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      rcases hg : prev[idx]? with _ | G
      · rw [hg] at hv; cases hv
      · rw [hg] at hv
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
        obtain ⟨hkF, hsub⟩ := hv
        have hlt : idx < prev.length := (List.getElem?_eq_some_iff.mp hg).1
        have hG_eq : prev[idx] = G := (List.getElem?_eq_some_iff.mp hg).2
        have hrev : getRevWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)
            (unary idx) = encodeDNFW G := by
          have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := idx)
            (by simpa [hmap_len] using hlt)
          simpa [hmap_len, List.getElem_map, hG_eq] using h0
        have hu_idx : isUnaryWordBool (unary idx) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
        have hfW : checkRawKDNFW (unary k) (unary n) (encodeDNFW F) = true :=
          checkRawKDNFW_iff.mpr ⟨F, hkF, rfl⟩
        have ht1 : (([false, true] : BWord) == [false, false]) = false := rfl
        simp only [checkOneResKStepW, encodeResKStepW, fstWord_pairWord, ht1,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, checkWeakenResKStepW,
          sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hu_idx, hu_p,
          unary_length, Nat.succ_lt_succ_iff, hlt, decide_true, hfW, hrev, Bool.true_and]
        simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, List.any_eq_true]
        intro tW htW
        obtain ⟨t, htG, rfl⟩ := List.mem_map.mp htW
        obtain ⟨s, hsF, hst⟩ := hsub t htG
        exact ⟨encodeTermW s, List.mem_map.mpr ⟨s, hsF, rfl⟩,
          (termSubW_encodeTermW_eq s t).trans hst⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      rcases h1 : prev[i₁]? with _ | G₁
      · rw [h1] at hv; cases hv
      · rcases h2 : prev[i₂]? with _ | G₂
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          rcases hv with ⟨⟨⟨⟨⟨⟨hkF, hm1⟩, hm2⟩, hmt⟩, hunion⟩, hk1⟩, hk2⟩
          have hi1_lt : i₁ < prev.length := (List.getElem?_eq_some_iff.mp h1).1
          have hi2_lt : i₂ < prev.length := (List.getElem?_eq_some_iff.mp h2).1
          have hG1 : prev[i₁] = G₁ := (List.getElem?_eq_some_iff.mp h1).2
          have hG2 : prev[i₂] = G₂ := (List.getElem?_eq_some_iff.mp h2).2
          have hrev1 : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeDNFW).reverse) (unary i₁) = encodeDNFW G₁ := by
            have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₁)
              (by simpa [hmap_len] using hi1_lt)
            simpa [hmap_len, List.getElem_map, hG1] using h0
          have hrev2 : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeDNFW).reverse) (unary i₂) = encodeDNFW G₂ := by
            have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₂)
              (by simpa [hmap_len] using hi2_lt)
            simpa [hmap_len, List.getElem_map, hG2] using h0
          have hu1 : isUnaryWordBool (unary i₁) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hu2 : isUnaryWordBool (unary i₂) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have ht1W : checkRawTermW (unary n) (encodeTermW t₁) = true :=
            checkRawTermW_iff.mpr ⟨t₁, rfl⟩
          have ht2W : checkRawTermW (unary n) (encodeTermW t₂) = true :=
            checkRawTermW_iff.mpr ⟨t₂, rfl⟩
          have htW : checkRawTermW (unary n) (encodeTermW t) = true :=
            checkRawTermW_iff.mpr ⟨t, rfl⟩
          have hfW : checkRawKDNFW (unary k) (unary n) (encodeDNFW F) = true :=
            checkRawKDNFW_iff.mpr ⟨F, hkF, rfl⟩
          have htag1 : (([true, false] : BWord) == [false, false]) = false := rfl
          have htag2 : (([true, false] : BWord) == [false, true]) = false := rfl
          have hm1W : pairListMemW (encodeTermW t₁) (encodeDNFW G₁) = true :=
            (pairListMemW_encodeDNFW_iff t₁ G₁).mpr hm1
          have hm2W : pairListMemW (encodeTermW t₂) (encodeDNFW G₂) = true :=
            (pairListMemW_encodeDNFW_iff t₂ G₂).mpr hm2
          have hmtW : pairListMemW (encodeTermW t) (encodeDNFW F) = true :=
            (pairListMemW_encodeDNFW_iff t F).mpr hmt
          simp only [checkOneResKStepW, encodeResKStepW, fstWord_pairWord, htag1, htag2,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, checkAndIntroResKStepW,
            sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hu1, hu2, hu_p,
            unary_length, Nat.succ_lt_succ_iff, hi1_lt, hi2_lt, decide_true, ht1W, ht2W, htW,
            hfW, hrev1, hrev2, hm1W, hm2W, hmtW, Bool.true_and]
          simp only [Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [encodeTermW, encodeClauseW, decodePairList_encode, List.all_eq_true,
              Bool.or_eq_true]
            intro ltW hltW
            obtain ⟨l, hlt, rfl⟩ := List.mem_map.mp hltW
            rcases hunion l hlt with hL | hR
            · exact Or.inl ((pairListMemW_encodeTermW_iff l t₁).mpr hL)
            · exact Or.inr ((pairListMemW_encodeTermW_iff l t₂).mpr hR)
          · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq]
            intro sW hsW
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsW
            rcases hk1 s hs with rfl | hsF
            · exact Or.inl rfl
            · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mpr hsF)
          · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq]
            intro sW hsW
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsW
            rcases hk2 s hs with rfl | hsF
            · exact Or.inl rfl
            · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mpr hsF)
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      rcases h1 : prev[i₁]? with _ | G₁
      · rw [h1] at hv; cases hv
      · rcases h2 : prev[i₂]? with _ | G₂
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
            List.any_eq_true] at hv
          rcases hv with ⟨⟨⟨hkF, htk⟩, hk1⟩, hk2⟩
          have hi1_lt : i₁ < prev.length := (List.getElem?_eq_some_iff.mp h1).1
          have hi2_lt : i₂ < prev.length := (List.getElem?_eq_some_iff.mp h2).1
          have hG1 : prev[i₁] = G₁ := (List.getElem?_eq_some_iff.mp h1).2
          have hG2 : prev[i₂] = G₂ := (List.getElem?_eq_some_iff.mp h2).2
          have hrev1 : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeDNFW).reverse) (unary i₁) = encodeDNFW G₁ := by
            have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₁)
              (by simpa [hmap_len] using hi1_lt)
            simpa [hmap_len, List.getElem_map, hG1] using h0
          have hrev2 : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeDNFW).reverse) (unary i₂) = encodeDNFW G₂ := by
            have h0 := getRevWord_eq (xs := prev.map encodeDNFW) (idx := i₂)
              (by simpa [hmap_len] using hi2_lt)
            simpa [hmap_len, List.getElem_map, hG2] using h0
          have hu1 : isUnaryWordBool (unary i₁) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hu2 : isUnaryWordBool (unary i₂) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hfW : checkRawKDNFW (unary k) (unary n) (encodeDNFW F) = true :=
            checkRawKDNFW_iff.mpr ⟨F, hkF, rfl⟩
          have htW : checkRawKTermW (unary k) (unary n) (encodeTermW t) = true :=
            checkRawKTermW_iff.mpr ⟨t, htk, rfl⟩
          have htag1 : (([true, true] : BWord) == [false, false]) = false := rfl
          have htag2 : (([true, true] : BWord) == [false, true]) = false := rfl
          have htag3 : (([true, true] : BWord) == [true, false]) = false := rfl
          simp only [checkOneResKStepW, encodeResKStepW, fstWord_pairWord, htag1, htag2, htag3,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, checkCutResKStepW, sndWord_pairWord,
            unpairWord_pairWord, Option.isSome_some, hu1, hu2, hu_p, unary_length,
            Nat.succ_lt_succ_iff, hi1_lt, hi2_lt, decide_true, hfW, htW, hrev1, hrev2,
            Bool.true_and, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq]
            intro sW hsW
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsW
            rcases hk1 s hs with rfl | hsF
            · exact Or.inl rfl
            · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mpr hsF)
          · simp only [encodeDNFW, decodePairList_encode, List.all_eq_true, Bool.or_eq_true]
            intro sW hsW
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsW
            rcases hk2 s hs with ⟨l, hlt, rfl⟩ | hsF
            · left
              simp only [encodeTermW, encodeClauseW, decodePairList_encode, List.any_eq_true,
                beq_iff_eq]
              exact ⟨encodeLitW l, List.mem_map.mpr ⟨l, hlt, rfl⟩,
                (singletonNegLitTermW_eq l).symm⟩
            · exact Or.inr ((pairListMemW_encodeDNFW_iff s F).mpr hsF)

private theorem resKStepsLoopStep_cons (kW nW cnfW stW restW plen prevRev : BWord)
    (ok le : Bool) :
    resKStepsLoopStep
      (pairWord (pairWord stW restW) (pairWord (pairWord [ok] [le]) (pairWord plen prevRev)))
      (pairWord kW (pairWord nW (pairWord cnfW []))) =
      pairWord restW
        (pairWord (pairWord [ok && checkOneResKStepW kW nW cnfW plen prevRev stW]
            [(stepDNFW stW).isEmpty])
          (pairWord (true :: plen) (pairWord (stepDNFW stW) prevRev))) := by
  dsimp only [resKStepsLoopStep]
  have hne_e : (pairWord stW restW).isEmpty = false := by
    cases hp : pairWord stW restW with
    | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
    | cons _ _ => rfl
  simp only [fstWord_pairWord, sndWord_pairWord, hne_e, Bool.false_eq_true, ↓reduceIte]
  cases ok <;> rfl

private theorem resKStepsLoopStep_false_preserve (u rem le' plen' prev' : BWord) :
    ∃ rem'' le'' plen'' prev'',
      resKStepsLoopStep (pairWord rem (pairWord (pairWord [false] le') (pairWord plen' prev'))) u =
        pairWord rem'' (pairWord (pairWord [false] le'') (pairWord plen'' prev'')) := by
  dsimp only [resKStepsLoopStep]
  simp only [fstWord_pairWord, sndWord_pairWord]
  split_ifs
  · exact ⟨rem, le', plen', prev', rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

private theorem resKStepsLoopStep_stay (u a b : BWord) :
    resKStepsLoopStep (pairWord [] (pairWord a b)) u = pairWord [] (pairWord a b) := by
  dsimp only [resKStepsLoopStep]
  simp [fstWord_pairWord]

/-- Loop soundness invariant for `resKStepsLoopStep` over encoded step lists. -/
theorem resKStepsLoop_sound {k n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (remWs : List BWord) (prev : List (ResKDNF n)) (ok le : Bool),
      remWs ≠ [] →
      remWs.length ≤ bits.length →
      let init := pairWord (encodePairList remWs) (pairWord (pairWord [ok] [le])
        (pairWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)))
      let ctx := pairWord (unary k) (pairWord (unary n) (pairWord (encodeCNFW cnf) []))
      let res := bits.foldl (fun acc _ => resKStepsLoopStep acc ctx) init
      let flags := fstWord (sndWord res)
      fstWord flags = [true] → sndWord flags = [true] →
      ∃ ss : List (ResKStep n), ss.length = remWs.length ∧
        resKStepsValid k cnf prev ss = true ∧
        resKStepsSymbolSize ss ≤ (encodePairList remWs).length ∧
        ∃ hne : ss ≠ [], (ss.getLast hne).dnf = [] := by
  intro bits
  induction bits with
  | nil =>
      intro remWs _ _ _ hne hlen _ _ _ _ _ _
      cases remWs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons _ bs ih =>
      intro remWs prev ok le hne hlen init ctx res flags hok hle
      cases remWs with
      | nil => exact absurd rfl hne
      | cons stW restW =>
          have hstep : resKStepsLoopStep init ctx =
              pairWord (encodePairList restW)
                (pairWord
                  (pairWord [ok && checkOneResKStepW (unary k) (unary n) (encodeCNFW cnf)
                      (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse) stW]
                    [(stepDNFW stW).isEmpty])
                  (pairWord (unary (prev.length + 1))
                    (pairWord (stepDNFW stW) (encodePairList (prev.map encodeDNFW).reverse)))) := by
            dsimp only [init, ctx, encodePairList]
            rw [resKStepsLoopStep_cons]
            have hun : (true :: unary prev.length : BWord) = unary (prev.length + 1) := by
              simp [unary, List.replicate_succ]
            rw [hun]
          have h_ok_preserve : ∀ (xs : List Bool) (rem le' plen' prev' : BWord),
              fstWord (fstWord (sndWord (xs.foldl (fun acc _ => resKStepsLoopStep acc ctx)
                (pairWord rem (pairWord (pairWord [false] le') (pairWord plen' prev')))))) =
                [false] := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _; simp [fstWord_pairWord, sndWord_pairWord]
            | cons _ xs' ihx =>
                intro rem le' plen' prev'
                rw [List.foldl_cons]
                obtain ⟨rem'', le'', plen'', prev'', heq⟩ :=
                  resKStepsLoopStep_false_preserve ctx rem le' plen' prev'
                rw [heq]
                exact ihx rem'' le'' plen'' prev''
          have hfold_res : res = bs.foldl (fun acc _ => resKStepsLoopStep acc ctx)
              (resKStepsLoopStep init ctx) := rfl
          dsimp only [flags] at hok hle
          rw [hfold_res, hstep] at hok hle
          cases hok_val : ok && checkOneResKStepW (unary k) (unary n) (encodeCNFW cnf)
              (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse) stW with
          | false =>
              rw [hok_val, h_ok_preserve] at hok
              cases hok
          | true =>
              simp only [Bool.and_eq_true] at hok_val
              obtain ⟨st, hst_v, hst_f⟩ := checkOneResKStepW_sound cnf prev stW hok_val.2
              have hst_sz : dnfSize st.dnf ≤ 2 * stW.length + 1 := by
                have h1 := dnfSize_le_encodeDNFW_succ st.dnf
                have h2 : (encodeDNFW st.dnf).length ≤ stW.length := by
                  rw [← hst_f]; exact stepDNFW_length_le stW
                omega
              have hlen' : restW.length ≤ bs.length := by
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen; exact hlen
              cases restW with
              | nil =>
                  have hstay : ∀ (xs : List Bool) (a b : BWord),
                      xs.foldl (fun acc _ => resKStepsLoopStep acc ctx)
                        (pairWord [] (pairWord a b)) = pairWord [] (pairWord a b) := by
                    intro xs
                    induction xs with
                    | nil => intro _ _; rfl
                    | cons _ xs' ihx => intro a b; rw [List.foldl_cons, resKStepsLoopStep_stay, ihx]
                  dsimp only [encodePairList] at hle
                  rw [hstay] at hle
                  simp only [sndWord_pairWord, fstWord_pairWord, List.singleton_inj] at hle
                  have hf_nil : st.dnf = [] := by
                    have hfe : (encodeDNFW st.dnf).isEmpty = true := by rwa [← hst_f]
                    cases hsf : st.dnf with
                    | nil => rfl
                    | cons t ts =>
                        exfalso
                        rw [hsf] at hfe
                        simp only [encodeDNFW, List.map_cons, encodePairList] at hfe
                        have hp := congrArg List.length (List.isEmpty_iff.mp hfe)
                        rw [pairWord_length] at hp
                        simp at hp
                  have hne_st : [st] ≠ [] := List.cons_ne_nil _ _
                  refine ⟨[st], rfl, ?_, ?_, hne_st, hf_nil⟩
                  · simp [resKStepsValid, hst_v]
                  · dsimp only [resKStepsSymbolSize, encodePairList]
                    rw [pairWord_length, List.length_nil]
                    omega
              | cons stW2 restW2 =>
                  have heq_prev : pairWord (stepDNFW stW)
                      (encodePairList (prev.map encodeDNFW).reverse) =
                      encodePairList ((prev ++ [st.dnf]).map encodeDNFW).reverse := by
                    rw [hst_f, List.map_append, List.map_singleton, List.reverse_append,
                      List.reverse_singleton, List.singleton_append, encodePairList]
                  have heq_len : prev.length + 1 = (prev ++ [st.dnf]).length := by simp
                  have h_ok_true : (ok && checkOneResKStepW (unary k) (unary n) (encodeCNFW cnf)
                      (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse) stW) =
                      true := by simp [hok_val]
                  rw [heq_prev, heq_len, h_ok_true] at hok hle
                  have hne2 : stW2 :: restW2 ≠ [] := List.cons_ne_nil _ _
                  obtain ⟨ss', hss'_len, hss'_v, hss'_sz, hne', hlast'⟩ :=
                    ih (stW2 :: restW2) (prev ++ [st.dnf]) true
                      ((stepDNFW stW).isEmpty) hne2 hlen' hok hle
                  have hne_cons : st :: ss' ≠ [] := List.cons_ne_nil _ _
                  refine ⟨st :: ss', by simp [hss'_len], ?_, ?_, hne_cons, ?_⟩
                  · simp only [resKStepsValid, hst_v, hss'_v, Bool.and_self]
                  · rw [show encodePairList (stW :: stW2 :: restW2) =
                        pairWord stW (encodePairList (stW2 :: restW2)) from rfl,
                      pairWord_length]
                    dsimp only [resKStepsSymbolSize]
                    omega
                  · simpa [List.getLast_cons hne'] using hlast'

/-- Soundness of `checkResKStepsRawClean`: accepted step words decode to a valid `ResKProof k cnf`
with `π.symbolSize ≤ stepsW.length + 1`. -/
theorem checkResKStepsRawClean_sound {k n : Nat} (cnf : CNF n) (stepsW : BWord)
    (h : checkResKStepsRawClean (unary k) (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ π : ResKProof k cnf, π.symbolSize ≤ stepsW.length + 1 := by
  dsimp only [checkResKStepsRawClean] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hne_sw, hpl⟩, ⟨hok, hle⟩⟩
  rcases hd : decodePairList stepsW with _ | remWs
  · rw [hd] at hpl; simp at hpl
  · have henc := decodePairList_sound hd
    have hrem_ne : remWs ≠ [] := by
      rintro rfl
      have h0 : encodePairList [] = [] := rfl
      rw [h0] at henc; subst henc; simp at hne_sw
    have hrem_len : remWs.length ≤ stepsW.length := by
      rw [henc]; exact length_le_encodePairList remWs
    have hfold := resKStepsLoop_sound (k := k) cnf stepsW remWs [] true false hrem_ne hrem_len
    dsimp only at hfold
    rw [← henc] at hfold
    obtain ⟨ss, _, hss_v, hss_sz, hne_ss, hlast⟩ := hfold hok hle
    exact ⟨⟨ss, hss_v, hne_ss, hlast⟩, Nat.succ_le_succ hss_sz⟩

private theorem resKStepsLoop_complete {k n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (ss : List (ResKStep n)) (prev : List (ResKDNF n)) (le : Bool),
      ss.length ≤ bits.length →
      ss ≠ [] →
      resKStepsValid k cnf prev ss = true →
      (∃ hne : ss ≠ [], (ss.getLast hne).dnf = []) →
      let remWs := ss.map encodeResKStepW
      let init := pairWord (encodePairList remWs) (pairWord (pairWord [true] [le])
        (pairWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse)))
      let ctx := pairWord (unary k) (pairWord (unary n) (pairWord (encodeCNFW cnf) []))
      let res := bits.foldl (fun acc _ => resKStepsLoopStep acc ctx) init
      let flags := fstWord (sndWord res)
      fstWord flags = [true] ∧ sndWord flags = [true] := by
  intro bits
  induction bits with
  | nil =>
      intro ss _ _ hlen hne _ _
      cases ss with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons _ bs ih =>
      intro ss prev le hlen hne hv ⟨_, hlast⟩
      cases ss with
      | nil => exact absurd rfl hne
      | cons st rest =>
          simp only [resKStepsValid, Bool.and_eq_true] at hv
          have hstep_ok := checkOneResKStepW_complete cnf prev st hv.1
          have hstep : resKStepsLoopStep
              (pairWord (encodePairList ((st :: rest).map encodeResKStepW))
                (pairWord (pairWord [true] [le])
                  (pairWord (unary prev.length) (encodePairList (prev.map encodeDNFW).reverse))))
              (pairWord (unary k) (pairWord (unary n) (pairWord (encodeCNFW cnf) []))) =
              pairWord (encodePairList (rest.map encodeResKStepW))
                (pairWord (pairWord [true] [(encodeDNFW st.dnf).isEmpty])
                  (pairWord (unary (prev ++ [st.dnf]).length)
                    (encodePairList ((prev ++ [st.dnf]).map encodeDNFW).reverse))) := by
            rw [List.map_cons, encodePairList, resKStepsLoopStep_cons]
            have hun : (true :: unary prev.length : BWord) = unary (prev.length + 1) := by
              simp [unary, List.replicate_succ]
            simp only [Bool.true_and, hstep_ok, stepDNFW_encodeResKStepW, hun, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, encodePairList]
          dsimp only
          rw [List.foldl_cons, hstep]
          cases rest with
          | nil =>
              have hf : st.dnf = [] := by simpa using hlast
              have he_f : (encodeDNFW st.dnf).isEmpty = true := by rw [hf]; rfl
              have hstay : ∀ (xs : List Bool) (a b : BWord),
                  xs.foldl (fun acc _ => resKStepsLoopStep acc
                    (pairWord (unary k) (pairWord (unary n) (pairWord (encodeCNFW cnf) []))))
                    (pairWord [] (pairWord a b)) = pairWord [] (pairWord a b) := by
                intro xs
                induction xs with
                | nil => intro _ _; rfl
                | cons _ xs' ihx => intro a b; rw [List.foldl_cons, resKStepsLoopStep_stay, ihx]
              have hnil : encodePairList (List.map encodeResKStepW ([] : List (ResKStep n))) = [] :=
                rfl
              rw [hnil, he_f, hstay]
              simp [fstWord_pairWord, sndWord_pairWord]
          | cons st2 rest2 =>
              have hlen' : (st2 :: rest2).length ≤ bs.length := by
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen; exact hlen
              exact ih (st2 :: rest2) (prev ++ [st.dnf]) (encodeDNFW st.dnf).isEmpty
                hlen' (List.cons_ne_nil _ _) hv.2
                ⟨List.cons_ne_nil _ _, by simpa [List.getLast_cons] using hlast⟩

/-- Completeness of `checkResKStepsRawClean`: every `ResKProof k cnf` encodes to an accepted `stepsW`. -/
theorem checkResKStepsRawClean_complete {k n : Nat} (cnf : CNF n) (π : ResKProof k cnf) :
    checkResKStepsRawClean (unary k) (unary n) (encodeCNFW cnf)
      (encodePairList (π.steps.map encodeResKStepW)) = true := by
  have hlen : π.steps.length ≤ (encodePairList (π.steps.map encodeResKStepW)).length := by
    have h0 := length_le_encodePairList (π.steps.map encodeResKStepW)
    simpa using h0
  have hfl := resKStepsLoop_complete cnf (encodePairList (π.steps.map encodeResKStepW))
    π.steps [] false hlen π.nonempty π.valid ⟨π.nonempty, π.last_nil⟩
  have hne : (encodePairList (π.steps.map encodeResKStepW)).isEmpty = false := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons s ss =>
        rw [List.map_cons, encodePairList]
        cases hp : pairWord (encodeResKStepW s) (encodePairList (ss.map encodeResKStepW)) with
        | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
        | cons _ _ => rfl
  dsimp only [checkResKStepsRawClean]
  have huf : (unary ([] : List (ResKDNF n)).length) = [false] := rfl
  have hec : encodePairList (List.map encodeDNFW ([] : List (ResKDNF n))).reverse = [] := rfl
  rw [huf, hec] at hfl
  rw [hne, decodePairList_encode]
  simp only [Bool.not_false, Option.isSome_some, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hfl.1, hfl.2⟩

/-! ## Section 3: Clocked `CookReckhowSystem` & `CookReckhowVerifier` Packaging (`resKVerifier k`) -/

private def dropConstLocal : Nat → BWord → BWord
  | 0, w => w
  | m + 1, w => (dropConstLocal m w).tail

private theorem core_dropConstLocal (m : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => dropConstLocal m (f x)) := by
  induction m with
  | zero => exact hf
  | succ _ ih => exact core_tailW_of ih

private def hasPrefixLocal : BWord → BWord → Bool
  | [], _ => true
  | b :: bs, w => (!w.isEmpty) && (w.headD false == b) && hasPrefixLocal bs w.tail

private theorem hasPrefixLocal_iff (p w : BWord) :
    hasPrefixLocal p w = true ↔ ∃ suf : BWord, w = p ++ suf := by
  induction p generalizing w with
  | nil => simp [hasPrefixLocal]
  | cons b bs ih =>
      dsimp only [hasPrefixLocal]
      cases w with
      | nil => simp
      | cons hd tl =>
          simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, List.tail_cons,
            Bool.true_and, Bool.and_eq_true, beq_iff_eq, ih]
          constructor
          · rintro ⟨rfl, suf, rfl⟩; exact ⟨suf, rfl⟩
          · rintro ⟨suf, h⟩; simp only [List.cons_append, List.cons.injEq] at h
            exact ⟨h.1, suf, h.2⟩

private theorem dropConstLocal_add_le_if_prefix {p w : BWord} (h : hasPrefixLocal p w = true) :
    (dropConstLocal p.length w).length + p.length ≤ w.length := by
  obtain ⟨suf, rfl⟩ := (hasPrefixLocal_iff p w).mp h
  have hiter : ∀ (m : Nat) (z : BWord), dropConstLocal m z = z.drop m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ _ ih => intro z; simp [dropConstLocal, ih]
  rw [hiter, List.drop_left]
  simp [Nat.add_comm]

private theorem core_hasPrefixLocal (p : BWord) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [hasPrefixLocal p (f x)]) := by
  induction p generalizing f with
  | nil => exact core_const [true]
  | cons b bs ih =>
      have hne := core_notW (core_isNil_of hf)
      have hhd := core_eq (core_headBit_of hf) (core_const [b])
      have htl := ih (core_tailW_of hf)
      exact (core_andW (core_andW hne hhd) htl).of_eq fun x => by
        dsimp only [hasPrefixLocal]
        cases f x with
        | nil => rfl
        | cons hd _ => cases hd <;> cases b <;> rfl

private def canonStepLocal (acc : BWord) : BWord :=
  let srem := fstWord acc
  let st := fstWord srem
  let rem := sndWord srem
  let vars := sndWord acc
  let nU := fstWord vars
  let remN := sndWord vars
  if rem.isEmpty then acc
  else if st == unary 0 then
    if rem.headD false then pairWord (pairWord (unary 0) rem.tail) (pairWord (true :: nU) remN)
    else pairWord (pairWord (unary 1) rem.tail) (pairWord nU remN)
  else if st == unary 1 then
    if rem == [false, true, false, false] then
      pairWord (pairWord (unary 4) []) (pairWord nU remN)
    else if hasPrefixLocal [true, false] rem then
      pairWord (pairWord (unary 2) (dropConstLocal 2 rem)) (pairWord nU remN)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else if st == unary 2 then
    if hasPrefixLocal [false, false] rem then
      pairWord (pairWord (unary 1) (dropConstLocal 2 rem)) (pairWord nU remN)
    else if hasPrefixLocal [false, true, true, false, false, true, true, true, true] rem then
      if nU.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) (dropConstLocal 9 rem)) (pairWord nU nU.tail)
    else if hasPrefixLocal [false, true, true, false, false, true, false, true, true, true, true]
        rem then
      if nU.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) (dropConstLocal 11 rem)) (pairWord nU nU.tail)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else if st == unary 3 then
    if rem.headD false then
      if remN.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) rem.tail) (pairWord nU remN.tail)
    else if hasPrefixLocal [false, false, true] rem then
      pairWord (pairWord (unary 2) (dropConstLocal 3 rem)) (pairWord nU remN)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else pairWord (pairWord (unary 5) []) (pairWord nU remN)

private theorem core_canonStepLocal :
    CorePolyTimeFn (fun p => canonStepLocal (fstWord (sndWord p))) := by
  let p_acc := core_fst_of core_snd
  let p_srem := core_fst_of p_acc
  let p_st := core_fst_of p_srem
  let p_rem := core_snd_of p_srem
  let p_vars := core_snd_of p_acc
  let p_nU := core_fst_of p_vars
  let p_remN := core_snd_of p_vars
  let mk {stFn remFn nUFn remNFn : BWord → BWord}
      (hst : CorePolyTimeFn stFn) (hrem : CorePolyTimeFn remFn)
      (hnU : CorePolyTimeFn nUFn) (hremN : CorePolyTimeFn remNFn) :=
    core_pair (core_pair hst hrem) (core_pair hnU hremN)
  let p_fail := mk (core_const (unary 5)) (core_const []) p_nU p_remN
  let p_st0 := core_ite (core_headBit_of p_rem)
    (mk (core_const (unary 0)) (core_tailW_of p_rem) (core_consBit_of p_nU true) p_remN)
    (mk (core_const (unary 1)) (core_tailW_of p_rem) p_nU p_remN)
  let p_st1 := core_ite (core_eq p_rem (core_const [false, true, false, false]))
    (mk (core_const (unary 4)) (core_const []) p_nU p_remN)
    (core_ite (core_hasPrefixLocal [true, false] p_rem)
      (mk (core_const (unary 2)) (core_dropConstLocal 2 p_rem) p_nU p_remN) p_fail)
  let p_enter3_9 := core_ite (core_isNil_of p_nU) p_fail
    (mk (core_const (unary 3)) (core_dropConstLocal 9 p_rem) p_nU (core_tailW_of p_nU))
  let p_enter3_11 := core_ite (core_isNil_of p_nU) p_fail
    (mk (core_const (unary 3)) (core_dropConstLocal 11 p_rem) p_nU (core_tailW_of p_nU))
  let p_st2 := core_ite (core_hasPrefixLocal [false, false] p_rem)
    (mk (core_const (unary 1)) (core_dropConstLocal 2 p_rem) p_nU p_remN)
    (core_ite (core_hasPrefixLocal [false, true, true, false, false, true, true, true, true] p_rem)
      p_enter3_9
      (core_ite (core_hasPrefixLocal
          [false, true, true, false, false, true, false, true, true, true, true] p_rem)
        p_enter3_11 p_fail))
  let p_st3 := core_ite (core_headBit_of p_rem)
    (core_ite (core_isNil_of p_remN) p_fail
      (mk (core_const (unary 3)) (core_tailW_of p_rem) p_nU (core_tailW_of p_remN)))
    (core_ite (core_hasPrefixLocal [false, false, true] p_rem)
      (mk (core_const (unary 2)) (core_dropConstLocal 3 p_rem) p_nU p_remN) p_fail)
  refine (core_ite (core_isNil_of p_rem) p_acc
    (core_ite (core_eq p_st (core_const (unary 0))) p_st0
      (core_ite (core_eq p_st (core_const (unary 1))) p_st1
        (core_ite (core_eq p_st (core_const (unary 2))) p_st2
          (core_ite (core_eq p_st (core_const (unary 3))) p_st3 p_fail))))).of_eq fun p => ?_
  dsimp only [canonStepLocal, mk, p_fail, p_st0, p_st1, p_enter3_9, p_enter3_11, p_st2, p_st3]
  cases sndWord (fstWord (fstWord (sndWord p))) with
  | nil => simp
  | cons hd _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 0 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 1 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 2 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 3 <;>
      cases hd <;>
      simp

private theorem core_isCanonicalCNFWordLocal :
    CorePolyTimeFn (fun x => [isCanonicalCNFWord x]) := by
  let p_init := core_pair (core_pair (core_const (unary 0)) core_id)
    (core_pair (core_const []) (core_const []))
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => canonStepLocal acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_canonStepLocal
  have hfold := core_loopBits_bounded core_id p_init hstep
    (fun x acc => ∃ st rem nU remN,
      acc = pairWord (pairWord st rem) (pairWord nU remN) ∧
      st.length ≤ 6 ∧ rem.length + nU.length ≤ x.length ∧ remN.length ≤ nU.length)
    48 1
    (fun x => ⟨unary 0, x, [], [], rfl, by simp [unary_length], by simp, by simp⟩)
    (fun x _ acc ⟨st, rem, nU, remN, ha, hst, hrem, hremN⟩ => by
      subst ha
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step, canonStepLocal]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with he hs0 hhd0 hs1 he1 hp1 hs2 hp2a hp2b hnu2b hp2c hnu2c hs3 hhd3 hrn3 hp3
      · exact ⟨st, rem, nU, remN, rfl, hst, hrem, hremN⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 0, tl, true :: nU, remN, rfl, by simp [unary_length],
              by simp at hrem ⊢; omega, Nat.le_succ_of_le hremN⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 1, tl, nU, remN, rfl, by simp [unary_length],
              by simp at hrem ⊢; omega, hremN⟩
      · exact ⟨unary 4, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConstLocal_add_le_if_prefix hp1
        exact ⟨unary 2, dropConstLocal 2 rem, nU, remN, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConstLocal_add_le_if_prefix hp2a
        exact ⟨unary 1, dropConstLocal 2 rem, nU, remN, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConstLocal_add_le_if_prefix hp2b
        exact ⟨unary 3, dropConstLocal 9 rem, nU, nU.tail, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, by simp⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConstLocal_add_le_if_prefix hp2c
        exact ⟨unary 3, dropConstLocal 11 rem, nU, nU.tail, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, by simp⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 3, tl, nU, remN.tail, rfl, by simp [unary_length],
              by simp at hrem ⊢; omega, Nat.le_trans (by simp) hremN⟩
      · have hd := dropConstLocal_add_le_if_prefix hp3
        exact ⟨unary 2, dropConstLocal 3 rem, nU, remN, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩)
  let p_srem := core_fst_of hfold
  exact (core_andW (core_eq (core_fst_of p_srem) (core_const (unary 4)))
    (core_isNil_of (core_snd_of p_srem))).of_eq fun _ => rfl

private theorem lit_toFormula_inj_local {n : Nat} {a b : Lit n}
    (h : PigeonholeTreeResolution.Lit.toFormula a = PigeonholeTreeResolution.Lit.toFormula b) :
    a = b := by
  cases a with
  | mk va sa =>
      cases b with
      | mk vb sb =>
          cases sa <;> cases sb <;>
            simp [PigeonholeTreeResolution.Lit.toFormula] at h <;> subst h <;> rfl

private theorem clause_toFormula_inj_local {n : Nat} :
    ∀ {c₁ c₂ : Clause n},
      PigeonholeTreeResolution.Clause.toFormula c₁ = PigeonholeTreeResolution.Clause.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | _ :: _, [] => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | l₁ :: r₁, l₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
      injection h with hneg
      injection hneg with hl hrest
      injection hl with hl'
      injection hrest with hrest'
      rw [lit_toFormula_inj_local hl', clause_toFormula_inj_local hrest']

private theorem cnf_toFormula_inj_local {n : Nat} :
    ∀ {c₁ c₂ : CNF n},
      PigeonholeTreeResolution.CNF.toFormula c₁ = PigeonholeTreeResolution.CNF.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | _ :: _, [] => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | c₁ :: r₁, c₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.CNF.toFormula] at h
      injection h with hc hr
      rw [clause_toFormula_inj_local hc, cnf_toFormula_inj_local hr]

private theorem encodeCanonical_inj_local {n : Nat} (cnf : CNF n) {nW cnfW : BWord}
    (hchk : checkRawCNFW nW cnfW = true)
    (heq : encodeCanonicalFormulaW nW cnfW =
      encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) :
    nW = unary n ∧ cnfW = encodeCNFW cnf := by
  obtain ⟨n', cnf', rfl, rfl⟩ := checkRawCNFW_iff.mp hchk
  rw [encodeCanonicalFormulaW_eq] at heq
  have hinj := SATCertificate.encodeFormula_injective heq
  injection hinj with hn_eq hf_heq
  subst hn_eq
  rw [cnf_toFormula_inj_local (eq_of_heq hf_heq)]
  exact ⟨rfl, rfl⟩

/-- Computable `CorePolyTimeFn` verifier for `Res(k)` proofs. On canonical CNF encodings
`isCanonicalCNFWord x = true`, proofs must carry tag `[false]` and directly refute the decoded CNF
in `Res(effResKWidth k)` (`checkResKStepsRawClean`); on non-canonical formula words, delegates
directly to `checkDAGProofWord x pf`. -/
def checkResKProofWord (k : Nat) (x pf : BWord) : Bool :=
  if isCanonicalCNFWord x then
    let tag := fstWord pf
    let rest := sndWord pf
    let nW := fstWord rest
    let r1 := sndWord rest
    let cnfW := fstWord r1
    let stepsW := sndWord r1
    (tag == [false]) && checkRawCNFW nW cnfW &&
      (x == encodeCanonicalFormulaW nW cnfW) &&
      checkResKStepsRawClean (unary (effResKWidth k)) nW cnfW stepsW
  else
    checkDAGProofWord x pf

/-- `checkResKProofWord k` is computable in deterministic polynomial time (`CorePolyTimeFn`) for
every fixed `k : Nat`. -/
theorem core_checkResKProofWord (k : Nat) :
    CorePolyTimeFn (fun u => [checkResKProofWord k (fstWord u) (sndWord u)]) := by
  have p_x := core_fst
  have p_pf := core_snd
  have p_tag := core_fst_of p_pf
  have p_rest := core_snd_of p_pf
  have p_n := core_fst_of p_rest
  have p_r1 := core_snd_of p_rest
  have p_cnf := core_fst_of p_r1
  have p_steps := core_snd_of p_r1
  have hcan := core_comp core_isCanonicalCNFWordLocal p_x
  have hraw : CorePolyTimeFn (fun u =>
      [checkRawCNFW (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkRawCNFW (core_pair p_n p_cnf)).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have henc_fn : CorePolyTimeFn (fun u =>
      encodeCanonicalFormulaW (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u))))) :=
    (core_comp core_encodeCanonicalFormulaW (core_pair p_n p_cnf)).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have henc := core_eq p_x henc_fn
  have hresK : CorePolyTimeFn (fun u =>
      [checkResKStepsRawClean (unary (effResKWidth k)) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u))))
        (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkResKStepsRawClean
      (core_pair (core_const (unary (effResKWidth k)))
        (core_pair p_n (core_pair p_cnf p_steps)))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hbranchC := core_andW (core_andW (core_andW
    (core_eq p_tag (core_const [false])) hraw) henc) hresK
  exact (core_ite hcan hbranchC core_checkDAGProofWord).of_eq fun u => by
    dsimp only [checkResKProofWord]
    cases isCanonicalCNFWord (fstWord u) <;> simp [Bool.and_assoc]

private noncomputable def checkResKSystemWord (k : Nat) (x pf : BWord) : Bool :=
  if isCanonicalCNFWord x then
    checkResKProofWord k x pf
  else
    dagResSystem.accepts x pf

private theorem core_checkResKSystemWord (k : Nat) :
    CorePolyTimeFn (fun u => [checkResKSystemWord k (fstWord u) (sndWord u)]) := by
  have hcan := core_comp core_isCanonicalCNFWordLocal core_fst
  have hdag : CorePolyTimeFn (fun u => [dagResSystem.accepts (fstWord u) (sndWord u)]) :=
    (core_runTotalBMProgBool dagResSystem.total (core_pairProof_of core_fst core_snd)).of_eq
      fun u => by
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, ClockedVerifierFor.accepts_eq_true_iff]
  exact (core_ite hcan (core_checkResKProofWord k) hdag).of_eq fun u => by
    dsimp only [checkResKSystemWord]
    cases isCanonicalCNFWord (fstWord u) <;> simp

private theorem checkResKSystemWord_sound {k : Nat} {x pf : BWord}
    (h : checkResKSystemWord k x pf = true) : unSatWord x = true := by
  dsimp only [checkResKSystemWord] at h
  split_ifs at h with hcan
  · dsimp only [checkResKProofWord] at h
    simp only [hcan, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, hraw⟩, hx⟩, hsteps⟩
    obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
    rw [hnW, hcnfW] at hx hsteps
    rw [encodeCanonicalFormulaW_eq] at hx
    rw [hx]
    obtain ⟨π, _⟩ := checkResKStepsRawClean_sound cnf _ hsteps
    have hunsat := resK_sound π
    rw [OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hsat_c : PigeonholeTreeResolution.CNF.eval cnf α = true :=
        (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).symm.trans hα
      have hc := hunsat α
      rw [hsat_c] at hc
      contradiction
  · exact dagResSystem.sound x pf ((ClockedVerifierFor.accepts_eq_true_iff _ _ _).mp h)

private theorem checkResKSystemWord_complete (k : Nat) {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkResKSystemWord k x pf = true := by
  rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
  · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx; contradiction
  · have hxeq : x = encodeFormula φ := SATCertificate.decodeFormula_sound hdec
    subst hxeq
    by_cases hcan : isCanonicalCNFWord (encodeFormula φ) = true
    · obtain ⟨cnf, rfl⟩ := isCanonicalCNFWord_sound hcan
      have hsat_f : FiniteSearch.sat cnf.toFormula = false := by
        have hx' := hx
        rw [OptimalProofSystems.unSatWord_encodeFormula] at hx'
        cases h : FiniteSearch.sat cnf.toFormula <;> simp_all
      have hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable cnf := fun α =>
        Bool.eq_false_iff.mpr fun hα => by
          have hs : FiniteSearch.sat cnf.toFormula = true :=
            (FiniteSearch.sat_iff_satisfiable _).mpr
              ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
          rw [hs] at hsat_f
          contradiction
      let πk := resK_embed_le (one_le_effResKWidth k) (dagRes_to_res1_exact (truthTableDAGRes cnf hunsat))
      refine ⟨pairWord [false] (pairWord (unary n)
        (pairWord (encodeCNFW cnf) (encodePairList (πk.steps.map encodeResKStepW)))), ?_⟩
      dsimp only [checkResKSystemWord, checkResKProofWord]
      simp only [hcan, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
        (encodeCanonicalFormulaW_eq cnf).symm⟩, checkResKStepsRawClean_complete cnf πk⟩
    · obtain ⟨pf, hpf⟩ := dagResSystem.complete (encodeFormula φ) hx
      refine ⟨pf, ?_⟩
      dsimp only [checkResKSystemWord]
      simp only [hcan, Bool.false_eq_true, ↓reduceIte]
      exact (ClockedVerifierFor.accepts_eq_true_iff _ _ _).mpr hpf

private theorem core_packCheckResKSystemWord (k : Nat) :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkResKSystemWord k p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp (core_checkResKSystemWord k)
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some _ => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for Krajíček's `Res(k)` (`CookReckhowSystem`), derived
directly from `core_checkResKSystemWord k` and `unpackPairProof`. -/
noncomputable def resKSystemCook (k : Nat) : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP (core_packCheckResKSystemWord k)
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      exact checkResKSystemWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkResKSystemWord_complete k hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      dsimp only at hev
      rw [hpf] at hev
      exact hev }

private theorem resKSystemCook_accepts_iff (k : Nat) (x pf : BWord) :
    (resKSystemCook k).accepts x pf = true ↔ checkResKSystemWord k x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [resKSystemCook]
  have hev := (corePolyTimeFn_bool_to_inP (core_packCheckResKSystemWord k)).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Concrete clocked `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for Krajíček's
`k`-DNF Resolution calculus `Res(k)`. -/
noncomputable def resKVerifier (k : Nat) : CookReckhowVerifier :=
  systemToVerifier (resKSystemCook k)

/-- Exact equivalence of `(resKVerifier k).accepts` with computable `checkResKProofWord k` on any
canonical `Formula n` encoding `encodeFormula φ`. -/
theorem resKVerifier_accepts_formula_iff (k : Nat) {n : Nat} (φ : Formula n) (pf : BWord) :
    (resKVerifier k).accepts (encodeFormula φ) pf = true ↔
      checkResKProofWord k (encodeFormula φ) pf = true := by
  rw [resKVerifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  rw [resKSystemCook_accepts_iff]
  dsimp only [checkResKSystemWord, checkResKProofWord]
  by_cases hcan : isCanonicalCNFWord (encodeFormula φ) = true
  · simp [hcan]
  · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
    have hdag : dagResVerifier.accepts (encodeFormula φ) pf = dagResSystem.accepts (encodeFormula φ) pf := by
      rw [dagResVerifier, OptimalProofSystems.systemToVerifier_accepts,
        SATCertificate.decodeFormula_encodeFormula]
      simp
    rw [← hdag]
    exact dagResVerifier_accepts_formula_iff φ pf

/-- **Canonical CNF Soundness of `resKVerifier k` (`1 ≤ k`):**
Every proof word `pf` accepted by `resKVerifier k` on `encodeFormula cnf.toFormula` decodes to a
genuine `π : ResKProof k cnf` with `π.symbolSize ≤ pf.length` (no Tseitin bypass possible). -/
theorem resKVerifier_accepts_cnf_sound {k n : Nat} (hk : 1 ≤ k) {cnf : CNF n} {pf : BWord}
    (h : (resKVerifier k).accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : ResKProof k cnf, π.symbolSize ≤ pf.length := by
  rw [resKVerifier_accepts_formula_iff] at h
  dsimp only [checkResKProofWord] at h
  simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    effResKWidth_eq_of_ge_one hk] at h
  rcases h with ⟨⟨⟨htag, hraw⟩, hx⟩, hsteps⟩
  obtain ⟨hnW, hcnfW⟩ := encodeCanonical_inj_local cnf hraw hx.symm
  rw [hnW, hcnfW] at hsteps
  obtain ⟨π, hsz⟩ := checkResKStepsRawClean_sound cnf _ hsteps
  refine ⟨π, Nat.le_trans hsz ?_⟩
  have hne : pf ≠ [] := by
    rintro rfl
    simp [fstWord, unpairWord, parseUnary] at htag
  rcases pf with _ | ⟨b, bs⟩
  · exact absurd rfl hne
  · have hp := @pairWord_decons_len_lt b bs
    rw [htag] at hp
    have hs1 := sndWord_length_le (sndWord (b :: bs))
    have hs2 := sndWord_length_le (sndWord (sndWord (b :: bs)))
    simp only [List.length_cons, List.length_nil] at hp ⊢
    omega

/-! ### Explicit Polynomial Bit-Length Bounds on Canonical `Res(k)` Proof Encodings -/

private theorem encodeLitW_length_le {n : Nat} (l : Lit n) :
    (encodeLitW l).length ≤ n + 4 := by
  dsimp only [encodeLitW]
  rw [pairWord_length, List.length_singleton, unary_length]
  have hv := l.var.isLt
  omega

private theorem encodeTermW_length_le {n : Nat} (t : ResKTerm n) :
    (encodeTermW t).length ≤ (2 * n + 9) * t.length := by
  induction t with
  | nil => simp [encodeTermW, encodeClauseW, encodePairList]
  | cons l ls ih =>
      have hl := encodeLitW_length_le l
      simp only [encodeTermW, encodeClauseW, List.map_cons, encodePairList, pairWord_length] at ih ⊢
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem encodeDNFW_length_le {n : Nat} :
    ∀ F : ResKDNF n, (encodeDNFW F).length ≤ (4 * n + 20) * dnfSize F
  | [] => by simp [encodeDNFW, encodePairList, dnfSize]
  | t :: ts => by
      have ih := encodeDNFW_length_le ts
      have ht := encodeTermW_length_le t
      rw [show encodeDNFW (t :: ts) = pairWord (encodeTermW t) (encodeDNFW ts) from rfl,
        pairWord_length]
      dsimp only [dnfSize, termSize]
      rw [Nat.mul_add]
      have hmul2 : 2 * ((2 * n + 9) * t.length) + 1 ≤ (4 * n + 20) * (t.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        calc 2 * ((2 * n + 9) * t.length) + 1
            = (4 * n + 18) * t.length + 1 := by ring
          _ ≤ (4 * n + 20) * t.length + (4 * n + 20) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
      omega

private theorem encodeCNFW_length_le {n : Nat} (cnf : CNF n) :
    (encodeCNFW cnf).length ≤ (4 * n + 20) * ((cnf.map List.length).sum + cnf.length) := by
  induction cnf with
  | nil => simp [encodeCNFW, encodePairList]
  | cons c cs ih =>
      have hc : (encodeClauseW c).length ≤ (2 * n + 9) * c.length := encodeTermW_length_le c
      simp only [encodeCNFW, List.map_cons, encodePairList, pairWord_length, List.sum_cons,
        List.length_cons] at ih ⊢
      have h2c : 2 * ((2 * n + 9) * c.length) ≤ (4 * n + 20) * c.length := by
        calc 2 * ((2 * n + 9) * c.length) = (4 * n + 18) * c.length := by ring
          _ ≤ (4 * n + 20) * c.length := Nat.mul_le_mul_right _ (by omega)
      calc 2 * (encodeClauseW c).length + (encodePairList (cs.map encodeClauseW)).length + 1
          ≤ (4 * n + 20) * c.length + 1 +
              (4 * n + 20) * ((cs.map List.length).sum + cs.length) := by omega
        _ ≤ (4 * n + 20) * (c.length + (cs.map List.length).sum + (cs.length + 1)) := by
            have heq : (4 * n + 20) * (c.length + (cs.map List.length).sum + (cs.length + 1)) =
                (4 * n + 20) * c.length +
                  (4 * n + 20) * ((cs.map List.length).sum + cs.length) + (4 * n + 20) := by
              ring
            omega

/-- Bit-length upper bound for a single valid `ResKStep` encoding `encodeResKStepW s`. -/
theorem encodeResKStepW_length_le_of_valid {k n : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n} (S : Nat)
    (hprev_len : prev.length ≤ S)
    (hprev_k : ∀ G ∈ prev, isKDNF k G = true)
    (hv : s.isValid k cnf prev = true)
    (hdnf_le : dnfSize s.dnf ≤ S) :
    (encodeResKStepW s).length ≤ 160 * (n + 5) * (k + 1) * (S + 1) := by
  have hf_bd : (encodeDNFW s.dnf).length ≤ (4 * n + 20) * S :=
    Nat.le_trans (encodeDNFW_length_le s.dnf) (Nat.mul_le_mul_left _ hdnf_le)
  have h_base : (4 * n + 20) * S + 2 * ((2 * n + 9) * S) + 12 * S + 36 ≤
      16 * (n + 5) * (S + 1) := by
    calc (4 * n + 20) * S + 2 * ((2 * n + 9) * S) + 12 * S + 36
        = (8 * n + 50) * S + 36 := by ring
      _ ≤ (16 * n + 80) * S + (16 * n + 80) :=
          Nat.add_le_add (Nat.mul_le_mul_right S (by omega)) (by omega)
      _ = 16 * (n + 5) * (S + 1) := by ring
  have h_base32 : 2 * (16 * (n + 5) * (S + 1)) = 32 * (n + 5) * (S + 1) := by ring
  cases s with
  | axiomClause c =>
      have hc_le : c.length ≤ S := by
        have hcd := dnfSize_clauseToDNF c
        dsimp only [ResKStep.dnf] at hdnf_le
        omega
      have hcW : (encodeClauseW c).length ≤ (2 * n + 9) * S :=
        Nat.le_trans (encodeTermW_length_le c) (Nat.mul_le_mul_left _ hc_le)
      dsimp only [encodeResKStepW]
      simp only [pairWord_length, List.length_cons, List.length_nil]
      dsimp only [ResKStep.dnf] at hf_bd
      have h1 : 2 * 2 + (2 * (encodeClauseW c).length + (encodeDNFW (clauseToDNF c)).length + 1) + 1 ≤
          16 * (n + 5) * (S + 1) := by omega
      have h2 : 16 * (n + 5) * (S + 1) = 16 * (n + 5) * 1 * (S + 1) := by ring
      have h3 : 16 * (n + 5) * 1 * (S + 1) ≤ 160 * (n + 5) * (k + 1) * (S + 1) :=
        Nat.mul_le_mul_right (S + 1)
          (Nat.mul_le_mul (Nat.mul_le_mul_right (n + 5) (by decide : 16 ≤ 160)) (by omega : 1 ≤ k + 1))
      omega
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      rcases hg : prev[idx]? with _ | G
      · rw [hg] at hv; cases hv
      · have hidx_le : idx ≤ S :=
          Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hg).1 hprev_len)
        dsimp only [encodeResKStepW]
        simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
        dsimp only [ResKStep.dnf] at hf_bd
        have h1 : 4 + (2 * (idx + 1) + (encodeDNFW F).length + 1) + 1 ≤
            16 * (n + 5) * (S + 1) := by omega
        have h2 : 16 * (n + 5) * (S + 1) = 16 * (n + 5) * 1 * (S + 1) := by ring
        have h3 : 16 * (n + 5) * 1 * (S + 1) ≤ 160 * (n + 5) * (k + 1) * (S + 1) :=
          Nat.mul_le_mul_right (S + 1)
            (Nat.mul_le_mul (Nat.mul_le_mul_right (n + 5) (by decide : 16 ≤ 160))
              (by omega : 1 ≤ k + 1))
        omega
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      rcases h1 : prev[i₁]? with _ | G₁
      · rw [h1] at hv; cases hv
      · rcases h2 : prev[i₂]? with _ | G₂
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rcases hv with ⟨⟨⟨⟨⟨⟨hkF, hm1⟩, hm2⟩, hmt⟩, _⟩, _⟩, _⟩
          have hi1_le : i₁ ≤ S :=
            Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h1).1 hprev_len)
          have hi2_le : i₂ ≤ S :=
            Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h2).1 hprev_len)
          have ht1_k : t₁.length ≤ k :=
            isKDNF_eq_true_iff.mp (hprev_k G₁ (List.mem_of_getElem? h1)) t₁ hm1
          have ht2_k : t₂.length ≤ k :=
            isKDNF_eq_true_iff.mp (hprev_k G₂ (List.mem_of_getElem? h2)) t₂ hm2
          have ht_k : t.length ≤ k := isKDNF_eq_true_iff.mp hkF t hmt
          have hb1 : (encodeTermW t₁).length ≤ (2 * n + 9) * k :=
            Nat.le_trans (encodeTermW_length_le t₁) (Nat.mul_le_mul_left _ ht1_k)
          have hb2 : (encodeTermW t₂).length ≤ (2 * n + 9) * k :=
            Nat.le_trans (encodeTermW_length_le t₂) (Nat.mul_le_mul_left _ ht2_k)
          have hb3 : (encodeTermW t).length ≤ (2 * n + 9) * k :=
            Nat.le_trans (encodeTermW_length_le t) (Nat.mul_le_mul_left _ ht_k)
          dsimp only [encodeResKStepW]
          simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
          dsimp only [ResKStep.dnf] at hf_bd
          have hidx_part : 8 * i₁ + 4 * i₂ + (encodeDNFW F).length + 32 ≤
              32 * (n + 5) * (S + 1) := by omega
          have hterm_part : 8 * (encodeTermW t₁).length + 8 * (encodeTermW t₂).length +
              4 * (encodeTermW t).length ≤ 40 * (n + 5) * (k + 1) := by
            have hk_le : (2 * n + 9) * k ≤ (2 * n + 10) * (k + 1) :=
              Nat.mul_le_mul (by omega : 2 * n + 9 ≤ 2 * n + 10) (by omega : k ≤ k + 1)
            have h210 : 20 * ((2 * n + 10) * (k + 1)) = 40 * (n + 5) * (k + 1) := by ring
            omega
          have h1_S : 40 * (n + 5) * (k + 1) ≤ 40 * ((n + 5) * (k + 1) * (S + 1)) := by
            have := Nat.le_mul_of_pos_right (40 * (n + 5) * (k + 1)) (by omega : 0 < S + 1)
            have heq : 40 * (n + 5) * (k + 1) * (S + 1) = 40 * ((n + 5) * (k + 1) * (S + 1)) := by
              ring
            omega
          have hS_k : 32 * (n + 5) * (S + 1) ≤ 32 * ((n + 5) * (k + 1) * (S + 1)) := by
            calc 32 * (n + 5) * (S + 1) = 32 * (n + 5) * 1 * (S + 1) := by ring
              _ ≤ 32 * (n + 5) * (k + 1) * (S + 1) :=
                  Nat.mul_le_mul_right (S + 1) (Nat.mul_le_mul_left _ (by omega : 1 ≤ k + 1))
              _ = 32 * ((n + 5) * (k + 1) * (S + 1)) := by ring
          have h160 : 160 * (n + 5) * (k + 1) * (S + 1) =
              160 * ((n + 5) * (k + 1) * (S + 1)) := by ring
          omega
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      rcases h1 : prev[i₁]? with _ | G₁
      · rw [h1] at hv; cases hv
      · rcases h2 : prev[i₂]? with _ | G₂
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rcases hv with ⟨⟨⟨_, htk⟩, _⟩, _⟩
          have hi1_le : i₁ ≤ S :=
            Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h1).1 hprev_len)
          have hi2_le : i₂ ≤ S :=
            Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h2).1 hprev_len)
          have hbt : (encodeTermW t).length ≤ (2 * n + 9) * k :=
            Nat.le_trans (encodeTermW_length_le t) (Nat.mul_le_mul_left _ htk)
          dsimp only [encodeResKStepW]
          simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
          dsimp only [ResKStep.dnf] at hf_bd
          have hidx_part : 8 * i₁ + 4 * i₂ + (encodeDNFW F).length + 32 ≤
              32 * (n + 5) * (S + 1) := by omega
          have hterm_part : 4 * (encodeTermW t).length ≤ 8 * (n + 5) * (k + 1) := by
            have hk_le : (2 * n + 9) * k ≤ (2 * n + 10) * (k + 1) :=
              Nat.mul_le_mul (by omega : 2 * n + 9 ≤ 2 * n + 10) (by omega : k ≤ k + 1)
            have h48 : 4 * ((2 * n + 10) * (k + 1)) = 8 * (n + 5) * (k + 1) := by ring
            omega
          have h1_S : 8 * (n + 5) * (k + 1) ≤ 8 * ((n + 5) * (k + 1) * (S + 1)) := by
            have := Nat.le_mul_of_pos_right (8 * (n + 5) * (k + 1)) (by omega : 0 < S + 1)
            have heq : 8 * (n + 5) * (k + 1) * (S + 1) = 8 * ((n + 5) * (k + 1) * (S + 1)) := by
              ring
            omega
          have hS_k : 32 * (n + 5) * (S + 1) ≤ 32 * ((n + 5) * (k + 1) * (S + 1)) := by
            calc 32 * (n + 5) * (S + 1) = 32 * (n + 5) * 1 * (S + 1) := by ring
              _ ≤ 32 * (n + 5) * (k + 1) * (S + 1) :=
                  Nat.mul_le_mul_right (S + 1) (Nat.mul_le_mul_left _ (by omega : 1 ≤ k + 1))
              _ = 32 * ((n + 5) * (k + 1) * (S + 1)) := by ring
          have h160 : 160 * (n + 5) * (k + 1) * (S + 1) =
              160 * ((n + 5) * (k + 1) * (S + 1)) := by ring
          omega

private theorem encodeStepsList_length_le_inv {k n : Nat} (cnf : CNF n) (S : Nat) :
    ∀ (ss : List (ResKStep n)) (prev : List (ResKDNF n)),
      prev.length + ss.length ≤ S →
      (∀ G ∈ prev, isKDNF k G = true) →
      (∀ s ∈ ss, dnfSize s.dnf ≤ S) →
      resKStepsValid k cnf prev ss = true →
      (encodePairList (ss.map encodeResKStepW)).length ≤
        321 * (n + 5) * (k + 1) * (S + 1) * ss.length := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _; simp [encodePairList]
  | cons s rest ih =>
      intro prev hlen hprev_k hdnf_le hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hs_len := encodeResKStepW_length_le_of_valid S
        (by simp only [List.length_cons] at hlen; omega) hprev_k hv.1
        (hdnf_le s List.mem_cons_self)
      have hlen_next : (prev ++ [s.dnf]).length + rest.length ≤ S := by
        rw [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hlen
        omega
      have hih := ih (prev ++ [s.dnf]) hlen_next
        (fun G hG => by
          rcases List.mem_append.mp hG with h1 | h2
          · exact hprev_k G h1
          · obtain rfl := List.mem_singleton.mp h2
            exact ResKStep.isKDNF_of_valid hv.1)
        (fun x hx => hdnf_le x (List.mem_cons_of_mem _ hx))
        hv.2
      let B := (n + 5) * (k + 1) * (S + 1)
      have h1 : 1 ≤ B :=
        Nat.mul_pos (Nat.mul_pos (by omega : 0 < n + 5) (by omega : 0 < k + 1)) (by omega : 0 < S + 1)
      have hs_B : (encodeResKStepW s).length ≤ 160 * B := by
        calc (encodeResKStepW s).length ≤ 160 * (n + 5) * (k + 1) * (S + 1) := hs_len
          _ = 160 * B := by dsimp only [B]; ring
      have hih_B : (encodePairList (rest.map encodeResKStepW)).length ≤ 321 * B * rest.length := by
        calc (encodePairList (rest.map encodeResKStepW)).length
            ≤ 321 * (n + 5) * (k + 1) * (S + 1) * rest.length := hih
          _ = 321 * B * rest.length := by dsimp only [B]; ring
      rw [List.map_cons,
        show encodePairList (encodeResKStepW s :: rest.map encodeResKStepW) =
          pairWord (encodeResKStepW s) (encodePairList (rest.map encodeResKStepW)) from rfl,
        pairWord_length, List.length_cons]
      calc 2 * (encodeResKStepW s).length + (encodePairList (rest.map encodeResKStepW)).length + 1
          ≤ 2 * (160 * B) + 321 * B * rest.length + B := by omega
        _ ≤ 321 * B * rest.length + 321 * B := by omega
        _ = 321 * (n + 5) * (k + 1) * (S + 1) * (rest.length + 1) := by dsimp only [B]; ring

/-- **Canonical CNF Completeness of `resKVerifier k` (`1 ≤ k`):**
Every `π : ResKProof k cnf` yields an explicit proof word `pf` accepted by `resKVerifier k` on
`encodeFormula cnf.toFormula` of bit-length at most
`4096 * (n + 5) * (k + 1) * (π.symbolSize + (cnf.map List.length).sum + cnf.length + 1) ^ 2`. -/
theorem resKVerifier_complete_cnf {k n : Nat} (hk : 1 ≤ k) (cnf : CNF n) (π : ResKProof k cnf) :
    ∃ pf : BWord,
      pf.length ≤ 4096 * (n + 5) * (k + 1) *
        (π.symbolSize + (cnf.map List.length).sum + cnf.length + 1) ^ 2 ∧
      (resKVerifier k).accepts (encodeFormula cnf.toFormula) pf = true := by
  let stepsW := encodePairList (π.steps.map encodeResKStepW)
  let pf := pairWord [false] (pairWord (unary n) (pairWord (encodeCNFW cnf) stepsW))
  refine ⟨pf, ?_, ?_⟩
  · let M := π.symbolSize + (cnf.map List.length).sum + cnf.length + 1
    have hsteps_bd : stepsW.length ≤ 321 * ((n + 5) * (k + 1) * M ^ 2) := by
      have h0 := encodeStepsList_length_le_inv cnf π.symbolSize π.steps []
        (by
          simp only [List.length_nil, Nat.zero_add]
          exact Nat.le_of_lt π.lineCount_lt_symbolSize)
        (fun _ h => by cases h)
        (fun s hs => Nat.le_trans (dnfSize_le_resKStepsSymbolSize hs) (Nat.le_succ _))
        π.valid
      have hS_M : π.symbolSize + 1 ≤ M := by dsimp only [M]; omega
      have hlen_M : π.steps.length ≤ M :=
        Nat.le_trans (Nat.le_of_lt π.lineCount_lt_symbolSize) (by dsimp only [M]; omega)
      calc stepsW.length
          ≤ 321 * (n + 5) * (k + 1) * (π.symbolSize + 1) * π.steps.length := h0
        _ ≤ 321 * (n + 5) * (k + 1) * M * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hS_M) hlen_M
        _ = 321 * ((n + 5) * (k + 1) * M ^ 2) := by ring
    have hcnf_bd : (encodeCNFW cnf).length ≤ 4 * (n + 5) * M ^ 2 := by
      have hc0 := encodeCNFW_length_le cnf
      have hcM : (cnf.map List.length).sum + cnf.length ≤ M ^ 2 := by
        calc (cnf.map List.length).sum + cnf.length ≤ M := by dsimp only [M]; omega
          _ ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      calc (encodeCNFW cnf).length
          ≤ (4 * n + 20) * ((cnf.map List.length).sum + cnf.length) := hc0
        _ = 4 * (n + 5) * ((cnf.map List.length).sum + cnf.length) := by ring
        _ ≤ 4 * (n + 5) * M ^ 2 := Nat.mul_le_mul_left _ hcM
    have hcnf_k : (encodeCNFW cnf).length ≤ 4 * ((n + 5) * (k + 1) * M ^ 2) := by
      calc (encodeCNFW cnf).length ≤ 4 * (n + 5) * M ^ 2 := hcnf_bd
        _ = 4 * (n + 5) * 1 * M ^ 2 := by ring
        _ ≤ 4 * (n + 5) * (k + 1) * M ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 1 ≤ k + 1))
        _ = 4 * ((n + 5) * (k + 1) * M ^ 2) := by ring
    have h1_bd : 1 ≤ (n + 5) * (k + 1) * M ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by omega : 0 < n + 5) (by omega : 0 < k + 1))
        (Nat.pow_pos (by dsimp only [M]; omega))
    have hn_bd : n + 32 ≤ 8 * ((n + 5) * (k + 1) * M ^ 2) := by
      calc n + 32 ≤ 8 * (n + 5) := by omega
        _ = 8 * (n + 5) * 1 * 1 := by ring
        _ ≤ 8 * (n + 5) * (k + 1) * M ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1 ≤ k + 1))
              (Nat.pow_pos (by dsimp only [M]; omega))
        _ = 8 * ((n + 5) * (k + 1) * M ^ 2) := by ring
    dsimp only [pf]
    simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
    have h4096 : 4096 * (n + 5) * (k + 1) * M ^ 2 =
        4096 * ((n + 5) * (k + 1) * M ^ 2) := by ring
    change 2 * 1 + (2 * (n + 1) + (2 * (encodeCNFW cnf).length + stepsW.length + 1) + 1) + 1 ≤
      4096 * (n + 5) * (k + 1) * M ^ 2
    omega
  · rw [resKVerifier_accepts_formula_iff]
    dsimp only [checkResKProofWord, pf]
    simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
      beq_self_eq_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq, effResKWidth_eq_of_ge_one hk]
    exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
      (encodeCanonicalFormulaW_eq cnf).symm⟩, checkResKStepsRawClean_complete cnf π⟩

end PNP.ResKVerifierCore
