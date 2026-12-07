/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResolutionAutomatabilityHardness
import PNP.RegularVsDAGResolution
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingAndSeparations
import PNP.ResKVerifierCore
import PNP.ResKGarlikFormulaAndUB
import PNP.ResKGarlikRRefLB

/-!
# Garlík (*CCC 2024*) `NP`-Hardness of Automating `Res(k)`, Feasible Disjunction, & Hierarchy Atlas

Completes the mechanization of `k`-DNF Resolution (`Res(k)`) proof complexity and automatability
hardness across Krajíček (*AML 2001*), Esteban–Galesi–Messner (*CCC 2002*),
Segerlind–Buss–Impagliazzo (*FOCS 2002* / *SICOMP 2004*), and Michal Garlík
(*CCC 2024* / `arXiv:2003.10230`) over clocked `BinaryMachine` verifiers:

- **Section 1 (`CorePolyTimeFn` Multi-Copy `(k + 1)`-XOR Relativized Reflection Compiler):**
  Constructs the deterministic polynomial-time word compiler `garlikRRefKCNFW k` producing
  `encodeCNFW (garlikRRefKCNF F w k)` directly from `(unary n, unary w, encodeCNFW F)` by
  slicing the relativized reflection prefix from `rrefCNFW`, recognizing single- vs two-index
  clauses via `refVarCount` threshold comparison, testing `refMentionIndex lt.var = a` across the
  six disjoint `RRefSym` intervals without division, and emitting the multi-copy `(k + 1)`-XOR
  relativized payload and prefix-OR totality chains.
- **Section 2 (`garlikReductionW k Cw` & `NP`-Hardness of Automating `Res(k)`):**
  Proves `core_garlikReductionW`, `garlikReductionW_spec`, uniform `k`-parameterized polynomial
  amplification bounds `garlikReductionW_universal_bounds`, and the main theorems
  `boundedAutomatable_resK_is_np_hard` and `automating_resK_is_np_hard`:
  for every `k ≥ 1`, if `resKVerifier k` is `Automatable` (or even `BoundedAutomatable`), then
  `SATCertificate.InP SATCertificate.satWord` (`P = NP`).
- **Section 3 (Feasible Disjunction & Complete `Res(k)` Hierarchy + Automatability Atlas):**
  Formalizes disjoint-variable CNF union `disjointUnionCNF F₀ F₁`, proves unconditional size-`≤ δ.size`
  feasible disjunction for `DAGRes` (`dagRes_has_feasible_disjunction`) and polynomial-size feasible
  disjunction for `Res(1)` (`res1_has_feasible_disjunction`), proves `NP`-hardness of algorithmic
  weak feasible-disjunction witnessing for `Res(k)` at every `k ≥ 1`
  (`resK_no_weak_feasible_disjunction_unless_p_eq_np`), and synthesizes the full hierarchy
  `TreeRes ⊊_p RegularRes ⊊_p DAGRes ≡_p Res(1) ⊊_p Res(2) ⊊_p ... ⊊_p Res(k) ⊊_p AC⁰-Frege`
  with `Res(k)` automatability hardness in `resK_hierarchy_and_automatability_atlas`.
  (Note on literature scope: Garlík *CCC 2024* Theorem 1 additionally proves unconditional failure
  of pure proof-size feasible disjunction for `Res(k)` at `k ≥ 2`, contrasting with our unconditional
  `res1_has_feasible_disjunction` at `k = 1` and our algorithmic witnessing barrier
  `resK_no_weak_feasible_disjunction_unless_p_eq_np` across all `k ≥ 1`.)
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ResKAutomatabilityHardness

open PNP.SATCertificate
open PNP.FiniteSearch (Formula Assignment)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore hiding liftCNF
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier hiding dagResSystem
open PNP.RRefReflectionCore
open PNP.BinarySATToCanonicalCNF
open PNP.ResolutionAutomatabilityHardness
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.ResKVerifierCore
open PNP.ResKGarlikFormulaAndUB
open PNP.ResKGarlikRRefLB
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: `CorePolyTimeFn` Multi-Copy `(k + 1)`-XOR Relativized Reflection Compiler -/

private theorem cons_true_unary (n : Nat) : true :: unary n = unary (n + 1) := by
  simp [unary, List.replicate_succ]

private theorem core_notBool_of {f : BWord → Bool}
    (hf : CorePolyTimeFn (fun x => [f x])) :
    CorePolyTimeFn (fun x => [!(f x)]) :=
  (core_ite hf (core_const [false]) (core_const [true])).of_eq fun x => by
    cases f x <;> rfl

private theorem core_orBool_of {f g : BWord → Bool}
    (hf : CorePolyTimeFn (fun x => [f x]))
    (hg : CorePolyTimeFn (fun x => [g x])) :
    CorePolyTimeFn (fun x => [f x || g x]) :=
  (core_ite hf (core_const [true]) hg).of_eq fun x => by
    cases f x <;> rfl

private theorem core_andBool_of {f g : BWord → Bool}
    (hf : CorePolyTimeFn (fun x => [f x]))
    (hg : CorePolyTimeFn (fun x => [g x])) :
    CorePolyTimeFn (fun x => [f x && g x]) :=
  (core_ite hf hg (core_const [false])).of_eq fun x => by
    cases f x <;> rfl

private theorem core_iteBool {c : BWord → Bool} {ft ff : BWord → BWord}
    (hc : CorePolyTimeFn (fun x => [c x]))
    (ht : CorePolyTimeFn ft) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun x => if c x then ft x else ff x) :=
  (core_ite hc ht hf).of_eq fun x => by
    cases c x <;> rfl

/-! ### General Polynomial-Bounded `pairList` Map, FlatMap, & Prefix-Take Combinators -/

private theorem core_pairListGeneralMapW_of {xsFn uFn : BWord → BWord}
    {f : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListMapW f (xsFn v) (uFn v)) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hf
  let Din := max Dx Du
  let Cstep := 2 * (Cf * (2 * Cx + Cu + 2) ^ Df) + 1
  let Dstep := Din * Df
  let step : BWord → BWord → BWord → BWord := fun item st v => pairWord (f item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp hf (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  let W : BWord → Nat := fun v => Cstep * (v.length + 1) ^ Dstep
  have hf_bound : ∀ v item, item.length ≤ (xsFn v).length →
      2 * (f item (uFn v)).length + 1 ≤ W v := by
    intro v item hitem
    have h1 : 1 ≤ (v.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
    have hx_b : item.length ≤ Cx * (v.length + 1) ^ Din :=
      Nat.le_trans hitem (Nat.le_trans (hCx v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))))
    have hu_b : (uFn v).length ≤ Cu * (v.length + 1) ^ Din :=
      Nat.le_trans (hCu v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)))
    have hp_len : (pairWord item (uFn v)).length + 1 ≤
        (2 * Cx + Cu + 2) * (v.length + 1) ^ Din := by
      rw [pairWord_length]
      have hdist : (2 * Cx + Cu + 2) * (v.length + 1) ^ Din =
          2 * (Cx * (v.length + 1) ^ Din) + Cu * (v.length + 1) ^ Din +
            2 * (v.length + 1) ^ Din := by ring
      omega
    have hfp := hCf (pairWord item (uFn v))
    simp only [fstWord_pairWord, sndWord_pairWord] at hfp
    have hpow := Nat.pow_le_pow_left hp_len Df
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hprod : (f item (uFn v)).length ≤
        Cf * (2 * Cx + Cu + 2) ^ Df * (v.length + 1) ^ Dstep := by
      calc (f item (uFn v)).length
          ≤ Cf * ((2 * Cx + Cu + 2) ^ Df * (v.length + 1) ^ (Din * Df)) :=
            Nat.le_trans hfp (Nat.mul_le_mul_left Cf hpow)
        _ = Cf * (2 * Cx + Cu + 2) ^ Df * (v.length + 1) ^ Dstep := by
            dsimp only [Dstep]; ring
    have h1s : 1 ≤ (v.length + 1) ^ Dstep := Nat.pow_pos (Nat.succ_pos _)
    dsimp only [W, Cstep]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]
    omega
  have hfold := core_pairListStateFoldl hxs (core_const []) hstep
    (fun v st remLen => st.length + W v * remLen ≤ W v * (xsFn v).length)
    (Cstep * Cx) (Dstep + Dx)
    (fun _ => by simp)
    (fun v st remLen _ hP => by
      have h1 : st.length ≤ W v * (xsFn v).length := by omega
      calc st.length
          ≤ (Cstep * (v.length + 1) ^ Dstep) * (Cx * (v.length + 1) ^ Dx) :=
            Nat.le_trans h1 (Nat.mul_le_mul_left (W v) (hCx v))
        _ = (Cstep * Cx) * ((v.length + 1) ^ Dstep * (v.length + 1) ^ Dx) := by ring
        _ = (Cstep * Cx) * (v.length + 1) ^ (Dstep + Dx) := by rw [← Nat.pow_add])
    (fun v item st remLen remNext hlt hrem hP => by
      have hitem_le : item.length ≤ (xsFn v).length := by omega
      have hfb := hf_bound v item hitem_le
      have hdiff1 : 1 ≤ remLen - remNext := by omega
      have hW_le : W v ≤ W v * (remLen - remNext) := Nat.le_mul_of_pos_right (W v) hdiff1
      have hsplit : W v * remLen = W v * (remLen - remNext) + W v * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      dsimp only [step]
      rw [pairWord_length]
      omega)
  refine (core_pairListReverseW_of hfold).of_eq fun v => ?_
  dsimp only [pairListMapW]
  congr 1

private theorem core_pairListGeneralFlatMapW_of {xsFn uFn : BWord → BWord}
    {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListFlatMapW g (xsFn v) (uFn v)) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cg, Dg, hCg⟩ := core_out_len_bound hg
  let Din := max Dx Du
  let Cstep := Cg * (2 * Cx + Cu + 2) ^ Dg
  let Dstep := Din * Dg
  let step : BWord → BWord → BWord → BWord := fun item st v => pairListConcatW (g item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of
      (core_comp hg (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  let W : BWord → Nat := fun v => Cstep * (v.length + 1) ^ Dstep
  have hg_bound : ∀ v item, item.length ≤ (xsFn v).length →
      (g item (uFn v)).length ≤ W v := by
    intro v item hitem
    have h1 : 1 ≤ (v.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
    have hx_b : item.length ≤ Cx * (v.length + 1) ^ Din :=
      Nat.le_trans hitem (Nat.le_trans (hCx v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))))
    have hu_b : (uFn v).length ≤ Cu * (v.length + 1) ^ Din :=
      Nat.le_trans (hCu v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)))
    have hp_len : (pairWord item (uFn v)).length + 1 ≤
        (2 * Cx + Cu + 2) * (v.length + 1) ^ Din := by
      rw [pairWord_length]
      have hdist : (2 * Cx + Cu + 2) * (v.length + 1) ^ Din =
          2 * (Cx * (v.length + 1) ^ Din) + Cu * (v.length + 1) ^ Din +
            2 * (v.length + 1) ^ Din := by ring
      omega
    have hgp := hCg (pairWord item (uFn v))
    simp only [fstWord_pairWord, sndWord_pairWord] at hgp
    have hpow := Nat.pow_le_pow_left hp_len Dg
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc (g item (uFn v)).length
        ≤ Cg * ((2 * Cx + Cu + 2) ^ Dg * (v.length + 1) ^ (Din * Dg)) :=
          Nat.le_trans hgp (Nat.mul_le_mul_left Cg hpow)
      _ = W v := by dsimp only [W, Cstep, Dstep]; ring
  have hfold := core_pairListStateFoldl (core_pairListReverseW_of hxs) (core_const []) hstep
    (fun v st remLen => st.length + W v * remLen ≤ W v * (pairListReverseW (xsFn v)).length)
    (Cstep * Cx) (Dstep + Dx)
    (fun _ => by simp)
    (fun v st remLen _ hP => by
      have hrev := pairListReverseW_length_le (xsFn v)
      have h1 : st.length ≤ W v * (xsFn v).length :=
        Nat.le_trans (by omega) (Nat.mul_le_mul_left (W v) hrev)
      calc st.length
          ≤ (Cstep * (v.length + 1) ^ Dstep) * (Cx * (v.length + 1) ^ Dx) :=
            Nat.le_trans h1 (Nat.mul_le_mul_left (W v) (hCx v))
        _ = (Cstep * Cx) * ((v.length + 1) ^ Dstep * (v.length + 1) ^ Dx) := by ring
        _ = (Cstep * Cx) * (v.length + 1) ^ (Dstep + Dx) := by rw [← Nat.pow_add])
    (fun v item st remLen remNext hlt hrem hP => by
      have hrev := pairListReverseW_length_le (xsFn v)
      have hitem_le : item.length ≤ (xsFn v).length := by omega
      have hgb := hg_bound v item hitem_le
      have hc := pairListConcatW_length_le (g item (uFn v)) st
      have hdiff1 : 1 ≤ remLen - remNext := by omega
      have hW_le : W v ≤ W v * (remLen - remNext) := Nat.le_mul_of_pos_right (W v) hdiff1
      have hsplit : W v * remLen = W v * (remLen - remNext) + W v * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      dsimp only [step]
      omega)
  refine hfold.of_eq fun v => ?_
  dsimp only [pairListFlatMapW]
  exact pairListStateFoldl_congr fun _ _ => rfl

private theorem pairListFlatMapW_encode_mem {α : Type} (g : BWord → BWord → BWord)
    (f : α → BWord) (gs : α → List BWord) (u : BWord) (xs : List α)
    (hg : ∀ x ∈ xs, g (f x) u = encodePairList (gs x)) :
    pairListFlatMapW g (encodePairList (xs.map f)) u =
      encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, ← List.map_reverse, pairListStateFoldl_encode]
  have hgen : ∀ (as : List α) (bs : List BWord),
      (∀ a ∈ as, g (f a) u = encodePairList (gs a)) →
      (as.map f).foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap gs) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs _; rfl
    | cons a rest ih =>
        intro bs hall
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [hall a List.mem_cons_self, pairListConcatW_encode]
        exact ih (gs a ++ bs) fun x hx => hall x (List.mem_cons_of_mem a hx)
  have h0 := hgen xs.reverse [] (fun a ha => hg a (List.mem_reverse.mp ha))
  rw [show ([] : BWord) = encodePairList [] from rfl]
  simpa only [List.reverse_reverse, List.append_nil] using h0

/-! ### Unary Subtraction, Constant Powers, & Pair-List Prefix Slicing -/

/-- Truncated unary subtraction `a - b` on `unary` words. -/
def unarySubW (aW bW : BWord) : BWord :=
  bW.tail.foldl (fun acc _ => unaryPredW acc) aW

/-- Exact specification of `unarySubW (unary a) (unary b)`. -/
@[simp] theorem unarySubW_eq (a b : Nat) :
    unarySubW (unary a) (unary b) = unary (a - b) := by
  dsimp only [unarySubW]
  have hiter : ∀ (bs : List Bool) (m : Nat),
      bs.foldl (fun acc _ => unaryPredW acc) (unary m) = unary (m - bs.length) := by
    intro bs
    induction bs with
    | nil => intro m; simp
    | cons _ rest ih =>
        intro m
        simp only [List.foldl_cons, unaryPredW_eq, ih, List.length_cons]
        congr 1; omega
  rw [hiter, unary_tail_length]

private theorem unaryPredW_length_le_max (w : BWord) :
    (unaryPredW w).length ≤ max w.length 1 := by
  dsimp only [unaryPredW]
  split_ifs
  · simp
  · cases w <;> simp

/-- `unarySubW` preserves `CorePolyTimeFn`. -/
theorem core_unarySub_of {fa fb : BWord → BWord}
    (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unarySubW (fa x) (fb x)) := by
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound hfa
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ => unaryPredW acc
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_unaryPred_of (core_fst_of core_snd)
  exact core_loopBits_bounded (core_tailW_of hfb) hfa hstep
    (fun u acc => acc.length ≤ (fa u).length + 1) (Ca + 1) Da
    (fun u => Nat.le_succ _)
    (fun u _ acc hle => by
      have ha := hCa u
      have h1 : 1 ≤ (u.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
      have hbd : acc.length ≤ (Ca + 1) * (u.length + 1) ^ Da := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨hbd, ?_⟩
      have hp := unaryPredW_length_le_max acc
      omega)

/-- Fixed-exponent unary power `x ^ d` on `unary` words. -/
def unaryPowConst : Nat → BWord → BWord
  | 0, _ => unary 1
  | d + 1, xW => unaryMulW (unaryPowConst d xW) xW

/-- Exact specification of `unaryPowConst d (unary a)`. -/
@[simp] theorem unaryPowConst_eq (d a : Nat) :
    unaryPowConst d (unary a) = unary (a ^ d) := by
  induction d with
  | zero => simp [unaryPowConst]
  | succ d ih => simp [unaryPowConst, ih, Nat.pow_succ]

/-- `unaryPowConst d` preserves `CorePolyTimeFn` for every constant exponent `d : Nat`. -/
theorem core_unaryPowConst_of (d : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryPowConst d (f x)) := by
  induction d with
  | zero => exact core_const (unary 1)
  | succ d ih => exact core_unaryMul_of ih hf

private def pairListTakeStep (item st _ : BWord) : BWord :=
  let remK := fstWord st
  let accRev := sndWord st
  if remK == [false] then st
  else pairWord (unaryPredW remK) (pairWord item accRev)

/-- Take the first `k` elements of an `encodePairList` word given `unary k`. -/
def pairListTakeW (kW xsW : BWord) : BWord :=
  pairListReverseW (sndWord (pairListStateFoldl pairListTakeStep xsW (pairWord kW []) []))

/-- Exact `List.take` semantics of `pairListTakeW` on `unary k` and `encodePairList xs`. -/
theorem pairListTakeW_encode (k : Nat) (xs : List BWord) :
    pairListTakeW (unary k) (encodePairList xs) = encodePairList (xs.take k) := by
  dsimp only [pairListTakeW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord) (m : Nat) (acc : List BWord),
      ys.foldl (fun st item => pairListTakeStep item st []) (pairWord (unary m) (encodePairList acc)) =
        pairWord (unary (m - ys.length)) (encodePairList ((ys.take m).reverse ++ acc)) := by
    intro ys
    induction ys with
    | nil => intro m acc; simp
    | cons y rest ih =>
        intro m acc
        cases m with
        | zero =>
            have h0 : pairListTakeStep y (pairWord (unary 0) (encodePairList acc)) [] =
                pairWord (unary 0) (encodePairList acc) := by
              dsimp only [pairListTakeStep]
              rw [fstWord_pairWord, sndWord_pairWord]
              rfl
            rw [List.foldl_cons, h0, ih 0 acc]
            simp
        | succ m' =>
            have hs : pairListTakeStep y (pairWord (unary (m' + 1)) (encodePairList acc)) [] =
                pairWord (unary m') (encodePairList (y :: acc)) := by
              dsimp only [pairListTakeStep]
              rw [fstWord_pairWord, sndWord_pairWord]
              have hne : (unary (m' + 1) == [false]) = false := by
                simp [unary, List.replicate_succ]
              rw [hne]
              simp only [Bool.false_eq_true, ↓reduceIte, unaryPredW_eq, Nat.add_sub_cancel,
                encodePairList]
            rw [List.foldl_cons, hs, ih m' (y :: acc)]
            simp only [List.length_cons, List.take_succ_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append]
            congr 2; omega
  have h0 := hgen xs k []
  change pairListReverseW
      (sndWord (xs.foldl (fun st item => pairListTakeStep item st [])
        (pairWord (unary k) (encodePairList [])))) =
    encodePairList (xs.take k)
  rw [h0, sndWord_pairWord, List.append_nil, pairListReverseW_encode, List.reverse_reverse]

/-- `pairListTakeW` preserves `CorePolyTimeFn`. -/
theorem core_pairListTakeW_of {fk fx : BWord → BWord}
    (hfk : CorePolyTimeFn fk) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => pairListTakeW (fk u) (fx u)) := by
  obtain ⟨Ck, Dk, hCk⟩ := core_out_len_bound hfk
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hfx
  let D := max Dk Dx
  let C := 2 * Ck + Cx + 6
  have hstep : CorePolyTimeFn
      (fun p => pairListTakeStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_remK := core_fst_of p_st
    let p_acc := core_snd_of p_st
    exact (core_ite (core_eq p_remK (core_const [false])) p_st
      (core_pair (core_unaryPred_of p_remK) (core_pair core_fst p_acc))).of_eq fun p => by
      dsimp only [pairListTakeStep]
      cases (fstWord (fstWord (sndWord p)) == [false]) <;> simp
  have hfold := core_pairListStateFoldl hfx (core_pair hfk (core_const [])) hstep
    (fun u st remLen => ∃ remK accRev, st = pairWord remK accRev ∧
      remK.length ≤ (fk u).length + 1 ∧ accRev.length + remLen ≤ (fx u).length)
    C D
    (fun u => ⟨fk u, [], rfl, Nat.le_succ _, by simp⟩)
    (fun u st remLen _ ⟨remK, accRev, hst, hrk, hacc⟩ => by
      subst hst
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have hk_b : (fk u).length ≤ Ck * (u.length + 1) ^ D :=
        Nat.le_trans (hCk u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)))
      have hx_b : (fx u).length ≤ Cx * (u.length + 1) ^ D :=
        Nat.le_trans (hCx u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)))
      rw [pairWord_length]
      have hdist : C * (u.length + 1) ^ D =
          2 * (Ck * (u.length + 1) ^ D) + Cx * (u.length + 1) ^ D + 6 * (u.length + 1) ^ D := by
        dsimp only [C]; ring
      omega)
    (fun u item st remLen remNext hlt _ ⟨remK, accRev, hst, hrk, hacc⟩ => by
      subst hst
      dsimp only [pairListTakeStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨remK, accRev, rfl, hrk, by omega⟩
      · refine ⟨unaryPredW remK, pairWord item accRev, rfl, ?_, ?_⟩
        · have hp := unaryPredW_length_le_max remK
          omega
        · rw [pairWord_length]
          omega)
  refine (core_pairListReverseW_of (core_snd_of hfold)).of_eq fun u => ?_
  dsimp only [pairListTakeW]
  congr 2

/-! ### Garlík Parameter Word Compilers (`CorePolyTimeFn`) -/

/-- Unary word compiler for `garlikRefW w k = 3 * w + k + 3`. -/
def garlikRefWW (k : Nat) (wW : BWord) : BWord :=
  unaryAddW (unaryMulW (unary 3) wW) (unary (k + 3))

/-- Exact specification of `garlikRefWW`. -/
@[simp] theorem garlikRefWW_eq (k w : Nat) :
    garlikRefWW k (unary w) = unary (garlikRefW w k) := by
  simp only [garlikRefWW, garlikRefW, unaryMulW_eq, unaryAddW_eq, Nat.add_assoc]

/-- `garlikRefWW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikRefWW_of (k : Nat) {fw : BWord → BWord} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikRefWW k (fw x)) :=
  core_unaryAdd_of (core_unaryMul_of (core_const (unary 3)) hw) (core_const (unary (k + 3)))

/-- Unary word compiler for `garlikR n w k = 6 * n * garlikRefW w k`. -/
def garlikRW (k : Nat) (nW wW : BWord) : BWord :=
  unaryMulW (unaryMulW (unary 6) nW) (garlikRefWW k wW)

/-- Exact specification of `garlikRW`. -/
@[simp] theorem garlikRW_eq (k n w : Nat) :
    garlikRW k (unary n) (unary w) = unary (garlikR n w k) := by
  simp [garlikRW, garlikR]

/-- `garlikRW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikRW_of (k : Nat) {fn fw : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikRW k (fn x) (fw x)) :=
  core_unaryMul_of (core_unaryMul_of (core_const (unary 6)) hn) (core_garlikRefWW_of k hw)

/-- Unary word compiler for `garlikSlotVars n m r = 2 * n + (n + 1) + (m + 1) + 2 * (r + 1)`. -/
def garlikSlotVarsW (nW mW rW : BWord) : BWord :=
  unaryAddW
    (unaryAddW
      (unaryAddW (unaryMulW (unary 2) nW) (true :: nW))
      (true :: mW))
    (unaryMulW (unary 2) (true :: rW))

/-- Exact specification of `garlikSlotVarsW`. -/
@[simp] theorem garlikSlotVarsW_eq (n m r : Nat) :
    garlikSlotVarsW (unary n) (unary m) (unary r) = unary (garlikSlotVars n m r) := by
  simp only [garlikSlotVarsW, garlikSlotVars, cons_true_unary, unaryMulW_eq, unaryAddW_eq]

/-- `garlikSlotVarsW` preserves `CorePolyTimeFn`. -/
theorem core_garlikSlotVarsW_of {fn fm fr : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => garlikSlotVarsW (fn x) (fm x) (fr x)) :=
  core_unaryAdd_of
    (core_unaryAdd_of
      (core_unaryAdd_of (core_unaryMul_of (core_const (unary 2)) hn) (core_consBit_of hn true))
      (core_consBit_of hm true))
    (core_unaryMul_of (core_const (unary 2)) (core_consBit_of hr true))

/-- Unary word compiler for `garlikPairVars n m r k`. -/
def garlikPairVarsW (k : Nat) (nW mW rW : BWord) : BWord :=
  unaryAddW (garlikSlotVarsW nW mW rW) (unary (2 * (k + 1)))

/-- Exact specification of `garlikPairVarsW`. -/
@[simp] theorem garlikPairVarsW_eq (k n m r : Nat) :
    garlikPairVarsW k (unary n) (unary m) (unary r) = unary (garlikPairVars n m r k) := by
  simp [garlikPairVarsW, garlikPairVars]

/-- `garlikPairVarsW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikPairVarsW_of (k : Nat) {fn fm fr : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => garlikPairVarsW k (fn x) (fm x) (fr x)) :=
  core_unaryAdd_of (core_garlikSlotVarsW_of hn hm hr) (core_const (unary (2 * (k + 1))))

/-- Unary word compiler for `garlikCorePatterns n m r k = (2 * k * garlikPairVars n m r k + 1) ^ k`. -/
def garlikCorePatternsW (k : Nat) (nW mW rW : BWord) : BWord :=
  unaryPowConst k (true :: unaryMulW (unary (2 * k)) (garlikPairVarsW k nW mW rW))

/-- Exact specification of `garlikCorePatternsW`. -/
@[simp] theorem garlikCorePatternsW_eq (k n m r : Nat) :
    garlikCorePatternsW k (unary n) (unary m) (unary r) = unary (garlikCorePatterns n m r k) := by
  simp only [garlikCorePatternsW, garlikCorePatterns, garlikPairVarsW_eq, unaryMulW_eq,
    cons_true_unary, unaryPowConst_eq]

/-- `garlikCorePatternsW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikCorePatternsW_of (k : Nat) {fn fm fr : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => garlikCorePatternsW k (fn x) (fm x) (fr x)) :=
  core_unaryPowConst_of k
    (core_consBit_of
      (core_unaryMul_of (core_const (unary (2 * k))) (core_garlikPairVarsW_of k hn hm hr)) true)

/-- Unary word compiler for `garlikP0 w k = 2 ^ (k + 1) * (2 * w + k + 4)`. -/
def garlikP0W (k : Nat) (wW : BWord) : BWord :=
  unaryMulW (unary (2 ^ (k + 1))) (unaryAddW (unaryMulW (unary 2) wW) (unary (k + 4)))

/-- Exact specification of `garlikP0W`. -/
@[simp] theorem garlikP0W_eq (k w : Nat) :
    garlikP0W k (unary w) = unary (garlikP0 w k) := by
  simp only [garlikP0W, garlikP0, unaryMulW_eq, unaryAddW_eq, Nat.add_assoc]

/-- `garlikP0W k` preserves `CorePolyTimeFn`. -/
theorem core_garlikP0W_of (k : Nat) {fw : BWord → BWord} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikP0W k (fw x)) :=
  core_unaryMul_of (core_const (unary (2 ^ (k + 1))))
    (core_unaryAdd_of (core_unaryMul_of (core_const (unary 2)) hw) (core_const (unary (k + 4))))

/-- Unary word compiler for `garlikPSun n w k = garlikR n w k + garlikP0 w k + 1`. -/
def garlikPSunW (k : Nat) (nW wW : BWord) : BWord :=
  true :: unaryAddW (garlikRW k nW wW) (garlikP0W k wW)

/-- Exact specification of `garlikPSunW`. -/
@[simp] theorem garlikPSunW_eq (k n w : Nat) :
    garlikPSunW k (unary n) (unary w) = unary (garlikPSun n w k) := by
  simp only [garlikPSunW, garlikPSun, garlikRW_eq, garlikP0W_eq, unaryAddW_eq, cons_true_unary]

/-- `garlikPSunW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikPSunW_of (k : Nat) {fn fw : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikPSunW k (fn x) (fw x)) :=
  core_consBit_of (core_unaryAdd_of (core_garlikRW_of k hn hw) (core_garlikP0W_of k hw)) true

/-- Unary word compiler for `garlikKernelPairs n m w k`. -/
def garlikKernelPairsW (k : Nat) (nW mW wW : BWord) : BWord :=
  let rW := garlikRW k nW wW
  let inner := unaryMulW (unaryMulW (garlikPSunW k nW wW) (garlikCorePatternsW k nW mW rW)) (unary k)
  unaryMulW (unary k) (unaryPowConst k (true :: inner))

/-- Exact specification of `garlikKernelPairsW`. -/
@[simp] theorem garlikKernelPairsW_eq (k n m w : Nat) :
    garlikKernelPairsW k (unary n) (unary m) (unary w) = unary (garlikKernelPairs n m w k) := by
  simp only [garlikKernelPairsW, garlikKernelPairs, garlikRW_eq, garlikPSunW_eq,
    garlikCorePatternsW_eq, unaryMulW_eq, cons_true_unary, unaryPowConst_eq]

/-- `garlikKernelPairsW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikKernelPairsW_of (k : Nat) {fn fm fw : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikKernelPairsW k (fn x) (fm x) (fw x)) := by
  let hr := core_garlikRW_of k hn hw
  let hinner := core_unaryMul_of
    (core_unaryMul_of (core_garlikPSunW_of k hn hw) (core_garlikCorePatternsW_of k hn hm hr))
    (core_const (unary k))
  exact core_unaryMul_of (core_const (unary k))
    (core_unaryPowConst_of k (core_consBit_of hinner true))

/-- Unary word compiler for `garlikCopyCount n m w k`. -/
def garlikCopyCountW (k : Nat) (nW mW wW : BWord) : BWord :=
  unaryMulW (unaryMulW (unary 8) (true :: garlikRW k nW wW))
    (true :: garlikKernelPairsW k nW mW wW)

/-- Exact specification of `garlikCopyCountW`. -/
@[simp] theorem garlikCopyCountW_eq (k n m w : Nat) :
    garlikCopyCountW k (unary n) (unary m) (unary w) = unary (garlikCopyCount n m w k) := by
  simp only [garlikCopyCountW, garlikCopyCount, garlikRW_eq, garlikKernelPairsW_eq,
    cons_true_unary, unaryMulW_eq]

/-- `garlikCopyCountW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikCopyCountW_of (k : Nat) {fn fm fw : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikCopyCountW k (fn x) (fm x) (fw x)) :=
  core_unaryMul_of
    (core_unaryMul_of (core_const (unary 8)) (core_consBit_of (core_garlikRW_of k hn hw) true))
    (core_consBit_of (core_garlikKernelPairsW_of k hn hm hw) true)

/-- Unary word compiler for `refVarCount n m r`. -/
def refVarCountW (nW mW rW : BWord) : BWord :=
  let rn := unaryMulW rW nW
  let rn1 := unaryMulW rW (true :: nW)
  let rm1 := unaryMulW rW (true :: mW)
  let rr1 := unaryMulW rW (true :: rW)
  unaryAddW (unaryAddW rn rn) (unaryAddW rn1 (unaryAddW rm1 (unaryAddW rr1 rr1)))

/-- Exact specification of `refVarCountW`. -/
@[simp] theorem refVarCountW_eq (n m r : Nat) :
    refVarCountW (unary n) (unary m) (unary r) = unary (refVarCount n m r) := by
  dsimp only [refVarCountW]
  simp only [cons_true_unary, unaryMulW_eq, unaryAddW_eq]
  apply congrArg unary
  dsimp only [refVarCount]
  ring

/-- `refVarCountW` preserves `CorePolyTimeFn`. -/
theorem core_refVarCountW_of {fn fm fr : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => refVarCountW (fn x) (fm x) (fr x)) := by
  let rn := core_unaryMul_of hr hn
  let rn1 := core_unaryMul_of hr (core_consBit_of hn true)
  let rm1 := core_unaryMul_of hr (core_consBit_of hm true)
  let rr1 := core_unaryMul_of hr (core_consBit_of hr true)
  exact core_unaryAdd_of (core_unaryAdd_of rn rn)
    (core_unaryAdd_of rn1 (core_unaryAdd_of rm1 (core_unaryAdd_of rr1 rr1)))

/-- Unary word compiler for `multiCopyVarCount n m r B k`. -/
def multiCopyVarCountW (k : Nat) (nW mW rW BW : BWord) : BWord :=
  unaryAddW (unaryMulW BW (refVarCountW nW mW rW))
    (unaryMulW (unary 2) (unaryMulW (unaryMulW rW BW) (unary (k + 1))))

/-- Exact specification of `multiCopyVarCountW`. -/
@[simp] theorem multiCopyVarCountW_eq (k n m r B : Nat) :
    multiCopyVarCountW k (unary n) (unary m) (unary r) (unary B) =
      unary (multiCopyVarCount n m r B k) := by
  simp only [multiCopyVarCountW, multiCopyVarCount, refVarCountW_eq, unaryMulW_eq, unaryAddW_eq]

/-- `multiCopyVarCountW k` preserves `CorePolyTimeFn`. -/
theorem core_multiCopyVarCountW_of (k : Nat) {fn fm fr fB : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm)
    (hr : CorePolyTimeFn fr) (hB : CorePolyTimeFn fB) :
    CorePolyTimeFn (fun x => multiCopyVarCountW k (fn x) (fm x) (fr x) (fB x)) :=
  core_unaryAdd_of (core_unaryMul_of hB (core_refVarCountW_of hn hm hr))
    (core_unaryMul_of (core_const (unary 2))
      (core_unaryMul_of (core_unaryMul_of hr hB) (core_const (unary (k + 1)))))

/-- Unary word compiler for `garlikVarCount n m w k`. -/
def garlikVarCountW (k : Nat) (nW mW wW : BWord) : BWord :=
  multiCopyVarCountW k nW mW (garlikRW k nW wW) (garlikCopyCountW k nW mW wW)

/-- Exact specification of `garlikVarCountW`. -/
@[simp] theorem garlikVarCountW_eq (k n m w : Nat) :
    garlikVarCountW k (unary n) (unary m) (unary w) = unary (garlikVarCount n m w k) := by
  simp [garlikVarCountW, garlikVarCount]

/-- `garlikVarCountW k` preserves `CorePolyTimeFn`. -/
theorem core_garlikVarCountW_of (k : Nat) {fn fm fw : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => garlikVarCountW k (fn x) (fm x) (fw x)) :=
  core_multiCopyVarCountW_of k hn hm (core_garlikRW_of k hn hw) (core_garlikCopyCountW_of k hn hm hw)

/-! ### `(k + 1)`-XOR Block, Cartesian Clause Product, & Suffix-Append Word Compilers -/

private theorem encodeClauseW_append_local {N : Nat} (c₁ c₂ : Clause N) :
    encodeClauseW (c₁ ++ c₂) = pairListConcatW (encodeClauseW c₁) (encodeClauseW c₂) := by
  dsimp only [encodeClauseW]
  rw [List.map_append, pairListConcatW_encode]

private theorem encodeCNFW_append_local {N : Nat} (A B : CNF N) :
    encodeCNFW (A ++ B) = pairListConcatW (encodeCNFW A) (encodeCNFW B) := by
  dsimp only [encodeCNFW]
  rw [List.map_append, pairListConcatW_encode]

private def prependLitAllW (b : Bool) (varW cnfW : BWord) : BWord :=
  pairListMapW (fun clW vW => pairWord (pairWord [b] vW) clW) cnfW varW

private theorem prependLitAllW_eq {N : Nat} (b : Bool) (v : Fin N) (A : CNF N) :
    prependLitAllW b (unary v.val) (encodeCNFW A) =
      encodeCNFW (A.map (⟨v, b⟩ :: ·)) := by
  dsimp only [prependLitAllW, encodeCNFW]
  rw [pairListMapW_encode, List.map_map, List.map_map]
  congr 1

private theorem core_prependLitAllW_of (b : Bool) {fv fc : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => prependLitAllW b (fv x) (fc x)) :=
  core_pairListGeneralMapW_of hc hv
    (core_pair (core_pair (core_const [b]) core_snd) core_fst)

/-- Word compiler emitting `encodeCNFW (xorBlockClauses zs sgn)` for `d` consecutive variables
starting at `baseW = unary base`. -/
def xorShareClausesW : Nat → BWord → Bool → BWord
  | 0, _, false => []
  | 0, _, true => pairWord [] []
  | 1, baseW, sgn => pairWord (pairWord (pairWord [sgn] baseW) []) []
  | d + 2, baseW, sgn =>
      pairListConcatW
        (prependLitAllW true baseW (xorShareClausesW (d + 1) (true :: baseW) sgn))
        (prependLitAllW false baseW (xorShareClausesW (d + 1) (true :: baseW) (!sgn)))

/-- `xorShareClausesW d` preserves `CorePolyTimeFn` for every fixed share count `d : Nat`. -/
theorem core_xorShareClausesW_of :
    ∀ (d : Nat) (sgn : Bool) {f : BWord → BWord},
      CorePolyTimeFn f → CorePolyTimeFn (fun x => xorShareClausesW d (f x) sgn)
  | 0, false, _, _ => core_const []
  | 0, true, _, _ => core_const (pairWord [] [])
  | 1, sgn, _, hf =>
      core_pair (core_pair (core_pair (core_const [sgn]) hf) (core_const [])) (core_const [])
  | d + 2, sgn, _, hf =>
      core_pairListConcatW_of
        (core_prependLitAllW_of true hf
          (core_xorShareClausesW_of (d + 1) sgn (core_consBit_of hf true)))
        (core_prependLitAllW_of false hf
          (core_xorShareClausesW_of (d + 1) (!sgn) (core_consBit_of hf true)))

private def consecFinList (N : Nat) : (d base : Nat) → base + d ≤ N → List (Fin N)
  | 0, _, _ => []
  | d + 1, base, h => ⟨base, by omega⟩ :: consecFinList N d (base + 1) (by omega)

private theorem finRange_map_add_eq_consec {N : Nat} :
    ∀ (d base : Nat) (h : base + d ≤ N),
      (List.finRange d).map (fun q : Fin d => (⟨base + q.val, by omega⟩ : Fin N)) =
        consecFinList N d base h
  | 0, _, _ => rfl
  | d + 1, base, h => by
      rw [List.finRange_succ, List.map_cons, List.map_map]
      dsimp only [consecFinList, Fin.val_zero]
      congr 1
      rw [← finRange_map_add_eq_consec d (base + 1) (by omega)]
      refine List.map_congr_left fun q _ => ?_
      apply Fin.ext; dsimp only [Function.comp_def, Fin.val_succ]; omega

private theorem xorShareClausesW_consec_eq {N : Nat} :
    ∀ (d base : Nat) (sgn : Bool) (h : base + d ≤ N),
      xorShareClausesW d (unary base) sgn =
        encodeCNFW (xorBlockClauses (consecFinList N d base h) sgn)
  | 0, _, false, _ => rfl
  | 0, _, true, _ => rfl
  | 1, base, sgn, _ => rfl
  | d + 2, base, sgn, h => by
      have hc2 : consecFinList N (d + 2) base h =
          ⟨base, by omega⟩ :: ⟨base + 1, by omega⟩ ::
            consecFinList N d (base + 2) (by omega) := rfl
      have hc1 : consecFinList N (d + 1) (base + 1) (by omega) =
          ⟨base + 1, by omega⟩ :: consecFinList N d (base + 2) (by omega) := rfl
      rw [hc2]
      dsimp only [xorShareClausesW, xorBlockClauses]
      rw [← hc1, cons_true_unary,
        xorShareClausesW_consec_eq (N := N) (d + 1) (base + 1) sgn (by omega),
        xorShareClausesW_consec_eq (N := N) (d + 1) (base + 1) (!sgn) (by omega),
        show unary base = unary (⟨base, by omega⟩ : Fin N).val from rfl,
        prependLitAllW_eq, prependLitAllW_eq, ← encodeCNFW_append_local]

private def cnfCartAppendRowW (c₁W cnfBW : BWord) : BWord :=
  pairListMapW (fun c₂W c₁ => pairListConcatW c₁ c₂W) cnfBW c₁W

/-- Word compiler for `cnfCartAppend A B`. -/
def cnfCartAppendW (cnfAW cnfBW : BWord) : BWord :=
  pairListFlatMapW cnfCartAppendRowW cnfAW cnfBW

/-- Exact specification of `cnfCartAppendW` on `encodeCNFW` inputs. -/
theorem cnfCartAppendW_eq {N : Nat} (A B : CNF N) :
    cnfCartAppendW (encodeCNFW A) (encodeCNFW B) = encodeCNFW (cnfCartAppend A B) := by
  dsimp only [cnfCartAppendW, cnfCartAppend, encodeCNFW]
  rw [pairListFlatMapW_encode_mem cnfCartAppendRowW encodeClauseW
    (fun c₁ => (B.map fun c₂ => c₁ ++ c₂).map encodeClauseW) (encodePairList (B.map encodeClauseW)) A
    (fun c₁ _ => by
      dsimp only [cnfCartAppendRowW]
      rw [pairListMapW_encode, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun c₂ _ => ?_
      dsimp only [Function.comp_def]
      exact (encodeClauseW_append_local c₁ c₂).symm)]
  rw [List.map_flatMap]

/-- `cnfCartAppendW` preserves `CorePolyTimeFn`. -/
theorem core_cnfCartAppendW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => cnfCartAppendW (fa x) (fb x)) := by
  have hrow : CorePolyTimeFn (fun p => cnfCartAppendRowW (fstWord p) (sndWord p)) :=
    core_pairListGeneralMapW_of core_snd core_fst (core_pairListConcatW_of core_snd core_fst)
  exact core_pairListGeneralFlatMapW_of ha hb hrow

private def appendSuffixAllW (gCNFW sfxClauseW : BWord) : BWord :=
  pairListMapW (fun gW sfx => pairListConcatW gW sfx) gCNFW sfxClauseW

private theorem appendSuffixAllW_eq {N : Nat} (G : CNF N) (sfx : Clause N) :
    appendSuffixAllW (encodeCNFW G) (encodeClauseW sfx) =
      encodeCNFW (G.map fun g => g ++ sfx) := by
  dsimp only [appendSuffixAllW, encodeCNFW]
  rw [pairListMapW_encode, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  dsimp only [Function.comp_def]
  exact (encodeClauseW_append_local g sfx).symm

private theorem core_appendSuffixAllW_of {fg fs : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun x => appendSuffixAllW (fg x) (fs x)) :=
  core_pairListGeneralMapW_of hg hs (core_pairListConcatW_of core_fst core_snd)

/-! ### Packed Garlík Context, 6-Slice `refMentionIndex` Recognizer, & Clause Relativizers -/

private def mkGarlikCtx (k : Nat) (nW rW BW cnfW : BWord) : BWord :=
  let mW := pairListLenW cnfW
  let rnW := unaryMulW rW nW
  let offVW := unaryAddW rnW rnW
  let offIW := unaryAddW offVW (unaryMulW rW (true :: nW))
  let offLW := unaryAddW offIW (unaryMulW rW (true :: mW))
  let offRW := unaryAddW offLW (unaryMulW rW (true :: rW))
  let mRefW := unaryAddW offRW (unaryMulW rW (true :: rW))
  let bmRefW := unaryMulW BW mRefW
  let cpBaseW := unaryAddW bmRefW (unaryMulW (unaryMulW rW BW) (unary (k + 1)))
  pairWord
    (pairWord (pairWord nW mW) (pairWord rW BW))
    (pairWord
      (pairWord (pairWord rnW offVW) (pairWord offIW offLW))
      (pairWord (pairWord offRW mRefW) (pairWord bmRefW cpBaseW)))

private def gctxN (g : BWord) : BWord := fstWord (fstWord (fstWord g))
private def gctxM (g : BWord) : BWord := sndWord (fstWord (fstWord g))
private def gctxR (g : BWord) : BWord := fstWord (sndWord (fstWord g))
private def gctxB (g : BWord) : BWord := sndWord (sndWord (fstWord g))
private def gctxRN (g : BWord) : BWord := fstWord (fstWord (fstWord (sndWord g)))
private def gctxOffV (g : BWord) : BWord := sndWord (fstWord (fstWord (sndWord g)))
private def gctxOffI (g : BWord) : BWord := fstWord (sndWord (fstWord (sndWord g)))
private def gctxOffL (g : BWord) : BWord := sndWord (sndWord (fstWord (sndWord g)))
private def gctxOffR (g : BWord) : BWord := fstWord (fstWord (sndWord (sndWord g)))
private def gctxMRef (g : BWord) : BWord := sndWord (fstWord (sndWord (sndWord g)))
private def gctxBMRef (g : BWord) : BWord := fstWord (sndWord (sndWord (sndWord g)))
private def gctxCPBase (g : BWord) : BWord := sndWord (sndWord (sndWord (sndWord g)))

private theorem core_mkGarlikCtx (k : Nat) {fn fr fB fc : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hr : CorePolyTimeFn fr)
    (hB : CorePolyTimeFn fB) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => mkGarlikCtx k (fn x) (fr x) (fB x) (fc x)) := by
  let hm := core_pairListLenW_of hc
  let hrn := core_unaryMul_of hr hn
  let hoV := core_unaryAdd_of hrn hrn
  let hoI := core_unaryAdd_of hoV (core_unaryMul_of hr (core_consBit_of hn true))
  let hoL := core_unaryAdd_of hoI (core_unaryMul_of hr (core_consBit_of hm true))
  let hoR := core_unaryAdd_of hoL (core_unaryMul_of hr (core_consBit_of hr true))
  let hmR := core_unaryAdd_of hoR (core_unaryMul_of hr (core_consBit_of hr true))
  let hbmR := core_unaryMul_of hB hmR
  let hcpB := core_unaryAdd_of hbmR
    (core_unaryMul_of (core_unaryMul_of hr hB) (core_const (unary (k + 1))))
  exact core_pair
    (core_pair (core_pair hn hm) (core_pair hr hB))
    (core_pair
      (core_pair (core_pair hrn hoV) (core_pair hoI hoL))
      (core_pair (core_pair hoR hmR) (core_pair hbmR hcpB)))

private structure GarlikCtxOK (k n m r B : Nat) (g : BWord) : Prop where
  hN : gctxN g = unary n
  hM : gctxM g = unary m
  hR : gctxR g = unary r
  hB : gctxB g = unary B
  hRN : gctxRN g = unary (r * n)
  hOffV : gctxOffV g = unary (2 * (r * n))
  hOffI : gctxOffI g = unary (2 * (r * n) + r * (n + 1))
  hOffL : gctxOffL g = unary (2 * (r * n) + r * (n + 1) + r * (m + 1))
  hOffR : gctxOffR g = unary (2 * (r * n) + r * (n + 1) + r * (m + 1) + r * (r + 1))
  hMRef : gctxMRef g = unary (refVarCount n m r)
  hBMRef : gctxBMRef g = unary (B * refVarCount n m r)
  hCPBase : gctxCPBase g = unary (B * refVarCount n m r + r * B * (k + 1))

private theorem mkGarlikCtx_ok {n : Nat} (k : Nat) (F : CNF n) (r B : Nat) :
    GarlikCtxOK k n F.length r B (mkGarlikCtx k (unary n) (unary r) (unary B) (encodeCNFW F)) := by
  let m := F.length
  let oV := 2 * (r * n)
  let oI := oV + r * (n + 1)
  let oL := oI + r * (m + 1)
  let oR := oL + r * (r + 1)
  let mR := refVarCount n m r
  let bmR := B * mR
  let cpB := bmR + r * B * (k + 1)
  have hmW : pairListLenW (encodeCNFW F) = unary m := by
    dsimp only [encodeCNFW, m]; rw [pairListLenW_encode, List.length_map]
  have hmR_eq : oR + r * (r + 1) = mR := by
    dsimp only [oR, oL, oI, oV, mR, refVarCount]; ring
  have hg_eq : mkGarlikCtx k (unary n) (unary r) (unary B) (encodeCNFW F) =
      pairWord
        (pairWord (pairWord (unary n) (unary m)) (pairWord (unary r) (unary B)))
        (pairWord
          (pairWord (pairWord (unary (r * n)) (unary oV)) (pairWord (unary oI) (unary oL)))
          (pairWord (pairWord (unary oR) (unary mR)) (pairWord (unary bmR) (unary cpB)))) := by
    dsimp only [mkGarlikCtx]
    rw [hmW]
    simp only [cons_true_unary, unaryMulW_eq, unaryAddW_eq]
    have h2rn : r * n + r * n = oV := (Nat.two_mul (r * n)).symm
    rw [h2rn]
    change pairWord _ (pairWord (pairWord (pairWord (unary (r * n)) (unary oV))
      (pairWord (unary oI) (unary oL)))
      (pairWord (pairWord (unary oR) (unary (oR + r * (r + 1))))
        (pairWord (unary (B * (oR + r * (r + 1))))
          (unary (B * (oR + r * (r + 1)) + r * B * (k + 1)))))) = _
    rw [hmR_eq]
  rw [hg_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [gctxN, gctxM, gctxR, gctxB, gctxRN, gctxOffV, gctxOffI, gctxOffL, gctxOffR,
      gctxMRef, gctxBMRef, gctxCPBase, fstWord_pairWord, sndWord_pairWord]; try rfl)

private def mcPXorW (k : Nat) (gctx uW cW : BWord) (sgn : Bool) : BWord :=
  let baseW := unaryAddW (gctxBMRef gctx)
    (unaryMulW (unaryAddW (unaryMulW uW (gctxB gctx)) cW) (unary (k + 1)))
  xorShareClausesW (k + 1) baseW sgn

private def mcCPXorW (k : Nat) (gctx uW cW : BWord) (sgn : Bool) : BWord :=
  let baseW := unaryAddW (gctxCPBase gctx)
    (unaryMulW (unaryAddW (unaryMulW uW (gctxB gctx)) cW) (unary (k + 1)))
  xorShareClausesW (k + 1) baseW sgn

private theorem core_mcPXorW_of (k : Nat) (sgn : Bool) {fg fu fc : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hu : CorePolyTimeFn fu) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => mcPXorW k (fg x) (fu x) (fc x) sgn) := by
  let pB := core_snd_of (core_snd_of (core_fst_of hg))
  let pBM := core_fst_of (core_snd_of (core_snd_of (core_snd_of hg)))
  let hbase := core_unaryAdd_of pBM
    (core_unaryMul_of (core_unaryAdd_of (core_unaryMul_of hu pB) hc) (core_const (unary (k + 1))))
  exact core_xorShareClausesW_of (k + 1) sgn hbase

private theorem core_mcCPXorW_of (k : Nat) (sgn : Bool) {fg fu fc : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hu : CorePolyTimeFn fu) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => mcCPXorW k (fg x) (fu x) (fc x) sgn) := by
  let pB := core_snd_of (core_snd_of (core_fst_of hg))
  let pCP := core_snd_of (core_snd_of (core_snd_of (core_snd_of hg)))
  let hbase := core_unaryAdd_of pCP
    (core_unaryMul_of (core_unaryAdd_of (core_unaryMul_of hu pB) hc) (core_const (unary (k + 1))))
  exact core_xorShareClausesW_of (k + 1) sgn hbase

private theorem mul_add_lt_mul_local {i A j B : Nat} (hi : i < A) (hj : j < B) :
    i * B + j < A * B := by
  calc i * B + j < i * B + B := Nat.add_lt_add_left hj _
    _ = (i + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A * B := Nat.mul_le_mul_right B hi

private theorem mcPXorW_eq {k n m r B : Nat} {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (u : Fin r) (c : Fin B) (sgn : Bool) :
    mcPXorW k gctx (unary u.val) (unary c.val) sgn =
      encodeCNFW (xorBlockClauses (mcPList n m r B k u c) sgn) := by
  dsimp only [mcPXorW]
  rw [hok.hBMRef, hok.hB]
  simp only [unaryMulW_eq, unaryAddW_eq]
  let base := B * refVarCount n m r + (u.val * B + c.val) * (k + 1)
  have huc := mul_add_lt_mul_local u.isLt c.isLt
  have hle : base + (k + 1) ≤ multiCopyVarCount n m r B k := by
    have hmul : (u.val * B + c.val + 1) * (k + 1) ≤ r * B * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) huc
    dsimp only [base, multiCopyVarCount]
    rw [Nat.add_one_mul] at hmul
    omega
  rw [xorShareClausesW_consec_eq (k + 1) base sgn hle]
  have hlist : mcPList n m r B k u c = consecFinList (multiCopyVarCount n m r B k) (k + 1) base hle := by
    rw [← finRange_map_add_eq_consec (k + 1) base hle]
    dsimp only [mcPList]
    refine List.map_congr_left fun q _ => ?_
    apply Fin.ext
    dsimp only [mcPVar, base]
    omega
  rw [hlist]

private theorem mcCPXorW_eq {k n m r B : Nat} {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (u : Fin r) (c : Fin B) (sgn : Bool) :
    mcCPXorW k gctx (unary u.val) (unary c.val) sgn =
      encodeCNFW (xorBlockClauses (mcCPList n m r B k u c) sgn) := by
  dsimp only [mcCPXorW]
  rw [hok.hCPBase, hok.hB]
  simp only [unaryMulW_eq, unaryAddW_eq]
  let base := B * refVarCount n m r + r * B * (k + 1) + (u.val * B + c.val) * (k + 1)
  have huc := mul_add_lt_mul_local u.isLt c.isLt
  have hle : base + (k + 1) ≤ multiCopyVarCount n m r B k := by
    have hmul : (u.val * B + c.val + 1) * (k + 1) ≤ r * B * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) huc
    dsimp only [base, multiCopyVarCount]
    rw [Nat.add_one_mul] at hmul
    omega
  rw [xorShareClausesW_consec_eq (k + 1) base sgn hle]
  have hlist : mcCPList n m r B k u c = consecFinList (multiCopyVarCount n m r B k) (k + 1) base hle := by
    rw [← finRange_map_add_eq_consec (k + 1) base hle]
    dsimp only [mcCPList]
    refine List.map_congr_left fun q _ => ?_
    apply Fin.ext
    dsimp only [mcCPVar, base]
    omega
  rw [hlist]

private def inSliceW (offW strideW aW xW : BWord) : Bool :=
  let loW := unaryAddW offW (unaryMulW aW strideW)
  let hiW := unaryAddW loW strideW
  unaryLeW loW xW && !(unaryLeW hiW xW)

private theorem core_inSliceW_of {fo fs fa fx : BWord → BWord}
    (ho : CorePolyTimeFn fo) (hs : CorePolyTimeFn fs)
    (ha : CorePolyTimeFn fa) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => [inSliceW (fo u) (fs u) (fa u) (fx u)]) := by
  let hlo := core_unaryAdd_of ho (core_unaryMul_of ha hs)
  let hhi := core_unaryAdd_of hlo hs
  exact (core_andW (core_unaryLeW_of hlo hx) (core_notBool_of (core_unaryLeW_of hhi hx))).of_eq
    fun _ => rfl

private theorem inSliceW_eq (off stride a x : Nat) :
    inSliceW (unary off) (unary stride) (unary a) (unary x) =
      decide (off + a * stride ≤ x ∧ x < off + (a + 1) * stride) := by
  dsimp only [inSliceW]
  simp only [unaryMulW_eq, unaryAddW_eq, unaryLeW_eq]
  have heq : off + a * stride + stride = off + (a + 1) * stride := by ring
  rw [heq]
  by_cases h1 : off + a * stride ≤ x <;> by_cases h2 : off + (a + 1) * stride ≤ x
  · simp [h1, h2]
  · have hlt : x < off + (a + 1) * stride := Nat.lt_of_not_le h2
    simp [h1, h2, hlt]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem in_slice_iff_div {off stride r a x : Nat} (ha : a < r) :
    (off + a * stride ≤ x ∧ x < off + (a + 1) * stride) ↔
      (off ≤ x ∧ x < off + r * stride ∧ (x - off) / stride = a) := by
  rcases Nat.eq_zero_or_pos stride with rfl | hpos
  · simp only [Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2, _⟩; omega
  · constructor
    · rintro ⟨hlo, hhi⟩
      have hoff : off ≤ x := Nat.le_trans (Nat.le_add_right _ _) hlo
      have hr_le : (a + 1) * stride ≤ r * stride := Nat.mul_le_mul_right stride ha
      have hlt_top : x < off + r * stride := by omega
      refine ⟨hoff, hlt_top, ?_⟩
      let rem := x - (off + a * stride)
      have hrem_lt : rem < stride := by
        rw [Nat.add_one_mul] at hhi
        dsimp only [rem]; omega
      have hcomm : stride * a = a * stride := Nat.mul_comm stride a
      have hsub_eq : x - off = stride * a + rem := by
        rw [hcomm]; dsimp only [rem]; omega
      rw [hsub_eq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    · rintro ⟨hoff, hlt_top, hdiv⟩
      have hdm := Nat.div_add_mod (x - off) stride
      have hmod := Nat.mod_lt (x - off) hpos
      rw [hdiv, Nat.mul_comm stride a] at hdm
      rw [Nat.add_one_mul]
      omega

private def isRefIndexAW (gctx aW xW : BWord) : Bool :=
  let nW := gctxN gctx
  let mW := gctxM gctx
  let rW := gctxR gctx
  inSliceW (unary 0) nW aW xW ||
  inSliceW (gctxRN gctx) nW aW xW ||
  inSliceW (gctxOffV gctx) (true :: nW) aW xW ||
  inSliceW (gctxOffI gctx) (true :: mW) aW xW ||
  inSliceW (gctxOffL gctx) (true :: rW) aW xW ||
  inSliceW (gctxOffR gctx) (true :: rW) aW xW

private theorem core_isRefIndexAW_of {fg fa fx : BWord → BWord}
    (hg : CorePolyTimeFn fg) (ha : CorePolyTimeFn fa) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => [isRefIndexAW (fg u) (fa u) (fx u)]) := by
  let pn := core_fst_of (core_fst_of (core_fst_of hg))
  let pm := core_snd_of (core_fst_of (core_fst_of hg))
  let pr := core_fst_of (core_snd_of (core_fst_of hg))
  let prn := core_fst_of (core_fst_of (core_fst_of (core_snd_of hg)))
  let poV := core_snd_of (core_fst_of (core_fst_of (core_snd_of hg)))
  let poI := core_fst_of (core_snd_of (core_fst_of (core_snd_of hg)))
  let poL := core_snd_of (core_snd_of (core_fst_of (core_snd_of hg)))
  let poR := core_fst_of (core_fst_of (core_snd_of (core_snd_of hg)))
  let s0 := core_inSliceW_of (core_const (unary 0)) pn ha hx
  let s1 := core_inSliceW_of prn pn ha hx
  let s2 := core_inSliceW_of poV (core_consBit_of pn true) ha hx
  let s3 := core_inSliceW_of poI (core_consBit_of pm true) ha hx
  let s4 := core_inSliceW_of poL (core_consBit_of pr true) ha hx
  let s5 := core_inSliceW_of poR (core_consBit_of pr true) ha hx
  exact (core_orBool_of (core_orBool_of (core_orBool_of (core_orBool_of (core_orBool_of
    s0 s1) s2) s3) s4) s5).of_eq fun _ => rfl

private theorem isRefIndexAW_eq {k n m r B : Nat} {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (a : Fin r) (x : Fin (refVarCount n m r)) :
    isRefIndexAW gctx (unary a.val) (unary x.val) = decide (refMentionIndex x = a) := by
  dsimp only [isRefIndexAW]
  rw [hok.hN, hok.hM, hok.hR, hok.hRN, hok.hOffV, hok.hOffI, hok.hOffL, hok.hOffR]
  simp only [cons_true_unary, inSliceW_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [in_slice_iff_div a.isLt, in_slice_iff_div a.isLt, in_slice_iff_div a.isLt,
    in_slice_iff_div a.isLt, in_slice_iff_div a.isLt, in_slice_iff_div a.isLt]
  have hx_lt := x.isLt
  have hrc : refVarCount n m r =
      2 * (r * n) + r * (n + 1) + r * (m + 1) + r * (r + 1) + r * (r + 1) := by
    dsimp only [refVarCount]; omega
  dsimp only [refMentionIndex, rrefMentionIndex, liftRefVar, decodeRRefSym]
  by_cases h0 : x.val < r * n
  · rw [dite_eq_left_of_eq_true (eq_true h0)]
    dsimp only [RRefSym.idx]
    rw [Fin.ext_iff]; dsimp only
    constructor
    · rintro ((((((h1 | h2) | h3) | h4) | h5) | h6))
      · simpa using h1.2.2
      · omega
      · omega
      · omega
      · omega
      · omega
    · intro hdiv
      left; left; left; left; left
      exact ⟨Nat.zero_le _, by omega, by simpa using hdiv⟩
  · rw [dite_eq_right_of_eq_false (eq_false h0)]
    by_cases h1 : x.val < 2 * (r * n)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      dsimp only [RRefSym.idx]
      rw [Fin.ext_iff]; dsimp only
      constructor
      · rintro ((((((s0 | s1) | s2) | s3) | s4) | s5))
        · omega
        · exact s1.2.2
        · omega
        · omega
        · omega
        · omega
      · intro hdiv
        left; left; left; left; right
        exact ⟨by omega, by omega, hdiv⟩
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : x.val < 2 * (r * n) + r * (n + 1)
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        dsimp only [RRefSym.idx]
        rw [Fin.ext_iff]; dsimp only
        constructor
        · rintro ((((((s0 | s1) | s2) | s3) | s4) | s5))
          · omega
          · omega
          · exact s2.2.2
          · omega
          · omega
          · omega
        · intro hdiv
          left; left; left; right
          exact ⟨by omega, by omega, hdiv⟩
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : x.val < 2 * (r * n) + r * (n + 1) + r * (m + 1)
        · rw [dite_eq_left_of_eq_true (eq_true h3)]
          dsimp only [RRefSym.idx]
          rw [Fin.ext_iff]; dsimp only
          constructor
          · rintro ((((((s0 | s1) | s2) | s3) | s4) | s5))
            · omega
            · omega
            · omega
            · exact s3.2.2
            · omega
            · omega
          · intro hdiv
            left; left; right
            exact ⟨by omega, by omega, hdiv⟩
        · rw [dite_eq_right_of_eq_false (eq_false h3)]
          by_cases h4 : x.val < 2 * (r * n) + r * (n + 1) + r * (m + 1) + r * (r + 1)
          · rw [dite_eq_left_of_eq_true (eq_true h4)]
            dsimp only [RRefSym.idx]
            rw [Fin.ext_iff]; dsimp only
            constructor
            · rintro ((((((s0 | s1) | s2) | s3) | s4) | s5))
              · omega
              · omega
              · omega
              · omega
              · exact s4.2.2
              · omega
            · intro hdiv
              left; right
              exact ⟨by omega, by omega, hdiv⟩
          · rw [dite_eq_right_of_eq_false (eq_false h4),
              dite_eq_left_of_eq_true (eq_true hx_lt)]
            dsimp only [RRefSym.idx]
            rw [Fin.ext_iff]; dsimp only
            constructor
            · rintro ((((((s0 | s1) | s2) | s3) | s4) | s5))
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact s5.2.2
            · intro hdiv
              right
              exact ⟨by omega, by omega, hdiv⟩

private def mcLiftLitSingleItemW (litW param : BWord) : BWord :=
  let mRefW := fstWord param
  let cW := sndWord param
  pairWord (fstWord litW) (unaryAddW (unaryMulW cW mRefW) (sndWord litW))

private def mcLiftClauseSingleW (gctx cW clW : BWord) : BWord :=
  pairListMapW mcLiftLitSingleItemW clW (pairWord (gctxMRef gctx) cW)

private theorem core_mcLiftClauseSingleW_of {fg fc fcl : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc) (hcl : CorePolyTimeFn fcl) :
    CorePolyTimeFn (fun u => mcLiftClauseSingleW (fg u) (fc u) (fcl u)) := by
  let pmR := core_snd_of (core_fst_of (core_snd_of (core_snd_of hg)))
  have hitem : CorePolyTimeFn (fun p => mcLiftLitSingleItemW (fstWord p) (sndWord p)) :=
    core_pair (core_fst_of core_fst)
      (core_unaryAdd_of
        (core_unaryMul_of (core_snd_of core_snd) (core_fst_of core_snd))
        (core_snd_of core_fst))
  exact core_pairListGeneralMapW_of hcl (core_pair pmR hc) hitem

private theorem mcLiftClauseSingleW_eq {k n m r B : Nat} {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (c : Fin B) (cl : Clause (refVarCount n m r)) :
    mcLiftClauseSingleW gctx (unary c.val) (encodeClauseW cl) =
      encodeClauseW (cl.map (mcLiftLitSingle (k := k) c)) := by
  dsimp only [mcLiftClauseSingleW, encodeClauseW]
  rw [hok.hMRef, pairListMapW_encode, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun lt _ => ?_
  dsimp only [Function.comp_def, mcLiftLitSingleItemW, encodeLitW, mcLiftLitSingle, mcPayloadVar]
  simp only [fstWord_pairWord, sndWord_pairWord, unaryMulW_eq, unaryAddW_eq]

private def mcLiftLitPairItemW (litW param : BWord) : BWord :=
  let gctx := fstWord param
  let rest := sndWord param
  let aW := fstWord rest
  let caW := fstWord (sndWord rest)
  let cbW := sndWord (sndWord rest)
  let cChosenW := if isRefIndexAW gctx aW (sndWord litW) then caW else cbW
  pairWord (fstWord litW) (unaryAddW (unaryMulW cChosenW (gctxMRef gctx)) (sndWord litW))

private def mcLiftClausePairW (gctx aW caW cbW clW : BWord) : BWord :=
  pairListMapW mcLiftLitPairItemW clW (pairWord gctx (pairWord aW (pairWord caW cbW)))

private theorem core_mcLiftClausePairW_of {fg fa fca fcb fcl : BWord → BWord}
    (hg : CorePolyTimeFn fg) (ha : CorePolyTimeFn fa)
    (hca : CorePolyTimeFn fca) (hcb : CorePolyTimeFn fcb) (hcl : CorePolyTimeFn fcl) :
    CorePolyTimeFn (fun u => mcLiftClausePairW (fg u) (fa u) (fca u) (fcb u) (fcl u)) := by
  let pg := core_fst_of core_snd
  let prest := core_snd_of core_snd
  let pa := core_fst_of prest
  let pca := core_fst_of (core_snd_of prest)
  let pcb := core_snd_of (core_snd_of prest)
  let pmR := core_snd_of (core_fst_of (core_snd_of (core_snd_of pg)))
  let hcChosen := core_iteBool (core_isRefIndexAW_of pg pa (core_snd_of core_fst)) pca pcb
  have hitem : CorePolyTimeFn (fun p => mcLiftLitPairItemW (fstWord p) (sndWord p)) :=
    core_pair (core_fst_of core_fst)
      (core_unaryAdd_of (core_unaryMul_of hcChosen pmR) (core_snd_of core_fst))
  exact core_pairListGeneralMapW_of hcl
    (core_pair hg (core_pair ha (core_pair hca hcb))) hitem

private theorem mcLiftClausePairW_eq {k n m r B : Nat} {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (a : Fin r) (ca cb : Fin B)
    (cl : Clause (refVarCount n m r)) :
    mcLiftClausePairW gctx (unary a.val) (unary ca.val) (unary cb.val) (encodeClauseW cl) =
      encodeClauseW (cl.map (mcLiftLitPair (k := k) a ca cb)) := by
  dsimp only [mcLiftClausePairW, encodeClauseW]
  rw [pairListMapW_encode, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun lt _ => ?_
  dsimp only [Function.comp_def, mcLiftLitPairItemW, encodeLitW, mcLiftLitPair, mcPayloadVar]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hok.hMRef, isRefIndexAW_eq hok a lt.var]
  by_cases h : refMentionIndex lt.var = a
  · simp [h]
  · simp [h]

private def mcRelSingleStepW (k : Nat) (cW param : BWord) : BWord :=
  let gctx := fstWord param
  let uW := fstWord (sndWord param)
  let clW := sndWord (sndWord param)
  appendSuffixAllW (mcPXorW k gctx uW cW false) (mcLiftClauseSingleW gctx cW clW)

private def mcRelPairStepW (k : Nat) (ccW param : BWord) : BWord :=
  let gctx := fstWord param
  let rest := sndWord param
  let aW := fstWord rest
  let bW := fstWord (sndWord rest)
  let clW := sndWord (sndWord rest)
  let caW := fstWord ccW
  let cbW := sndWord ccW
  let guardsW := cnfCartAppendW (mcPXorW k gctx aW caW false) (mcPXorW k gctx bW cbW false)
  appendSuffixAllW guardsW (mcLiftClausePairW gctx aW caW cbW clW)

private def mcRelativizeFromRRefItemW (k : Nat) (relW gctx : BWord) : BWord :=
  let mRefW := gctxMRef gctx
  let BW := gctxB gctx
  let lit0 := fstWord relW
  let rest1 := sndWord relW
  let u0W := unarySubW (sndWord lit0) mRefW
  let hasTwo := (!rest1.isEmpty) && unaryLeW mRefW (sndWord (fstWord rest1))
  if hasTwo then
    let bW := unarySubW (sndWord (fstWord rest1)) mRefW
    let clW := sndWord rest1
    pairListFlatMapW (mcRelPairStepW k) (mkPairsW BW BW)
      (pairWord gctx (pairWord u0W (pairWord bW clW)))
  else
    pairListFlatMapW (mcRelSingleStepW k) (natRangeW BW)
      (pairWord gctx (pairWord u0W rest1))

private theorem core_mcRelativizeFromRRefItemW (k : Nat) :
    CorePolyTimeFn (fun p => mcRelativizeFromRRefItemW k (fstWord p) (sndWord p)) := by
  have hs1 : CorePolyTimeFn (fun p => mcRelSingleStepW k (fstWord p) (sndWord p)) := by
    let pg := core_fst_of core_snd
    let pu := core_fst_of (core_snd_of core_snd)
    let pcl := core_snd_of (core_snd_of core_snd)
    exact core_appendSuffixAllW_of
      (core_mcPXorW_of k false pg pu core_fst)
      (core_mcLiftClauseSingleW_of pg core_fst pcl)
  have hs2 : CorePolyTimeFn (fun p => mcRelPairStepW k (fstWord p) (sndWord p)) := by
    let pg := core_fst_of core_snd
    let pr := core_snd_of core_snd
    let pa := core_fst_of pr
    let pb := core_fst_of (core_snd_of pr)
    let pcl := core_snd_of (core_snd_of pr)
    let pca := core_fst_of core_fst
    let pcb := core_snd_of core_fst
    exact core_appendSuffixAllW_of
      (core_cnfCartAppendW_of
        (core_mcPXorW_of k false pg pa pca)
        (core_mcPXorW_of k false pg pb pcb))
      (core_mcLiftClausePairW_of pg pa pca pcb pcl)
  let prel := core_fst
  let pg := core_snd
  let pmR := core_snd_of (core_fst_of (core_snd_of (core_snd_of pg)))
  let pB := core_snd_of (core_snd_of (core_fst_of pg))
  let plit0 := core_fst_of prel
  let prest1 := core_snd_of prel
  let pu0 := core_unarySub_of (core_snd_of plit0) pmR
  let pb := core_unarySub_of (core_snd_of (core_fst_of prest1)) pmR
  let pcl2 := core_snd_of prest1
  let hcond := core_andBool_of
    (core_notBool_of (core_isNil_of prest1))
    (core_unaryLeW_of pmR (core_snd_of (core_fst_of prest1)))
  let hbrTwo := core_pairListGeneralFlatMapW_of (core_mkPairsW_of pB pB)
    (core_pair pg (core_pair pu0 (core_pair pb pcl2))) hs2
  let hbrOne := core_pairListGeneralFlatMapW_of (core_natRangeW_of pB)
    (core_pair pg (core_pair pu0 prest1)) hs1
  exact core_iteBool hcond hbrTwo hbrOne

private theorem encodeClauseW_map_liftRefVar {n m r : Nat} (cl : Clause (refVarCount n m r)) :
    encodeClauseW (cl.map fun lt => (⟨liftRefVar lt.var, lt.sign⟩ : Lit (rrefVarCount n m r))) =
      encodeClauseW cl := by
  dsimp only [encodeClauseW]
  rw [List.map_map]
  rfl

private theorem mcRelativizeFromRRefItemW_eq {k n r B : Nat} (hr : 0 < r) (F : CNF n)
    {gctx : BWord} (hok : GarlikCtxOK k n F.length r B gctx)
    {cl : Clause (refVarCount n F.length r)} (hcl : cl ∈ refCNF F r) :
    mcRelativizeFromRRefItemW k (encodeClauseW (relativizeClause cl)) gctx =
      encodeCNFW (mcRelativizeRefClause (B := B) (k := k) cl) := by
  rcases refClauseIndices_mem_refCNF_cases hr hcl with ⟨u, hidx⟩ | ⟨a, b, _, hidx⟩
  · have hrel_enc : encodeClauseW (relativizeClause cl) =
        pairWord (pairWord [false] (unary (refVarCount n F.length r + u.val)))
          (encodeClauseW cl) := by
      dsimp only [relativizeClause]
      rw [hidx, List.map_cons, List.map_nil, List.singleton_append, encodeClauseW,
        List.map_cons, encodePairList, ← encodeClauseW, encodeClauseW_map_liftRefVar]
      rfl
    have hnot_two : ((!((encodeClauseW cl).isEmpty)) &&
        unaryLeW (unary (refVarCount n F.length r))
          (sndWord (fstWord (encodeClauseW cl)))) = false := by
      cases cl with
      | nil => rfl
      | cons lt₀ cl' =>
          have hcl_cons : encodeClauseW (lt₀ :: cl') =
              pairWord (pairWord [lt₀.sign] (unary lt₀.var.val)) (encodeClauseW cl') := rfl
          rw [hcl_cons, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq]
          have hlt : ¬ (refVarCount n F.length r ≤ lt₀.var.val) :=
            Nat.not_le_of_lt lt₀.var.isLt
          simp [hlt]
    dsimp only [mcRelativizeFromRRefItemW, mcRelativizeRefClause]
    rw [hidx, hrel_enc, hok.hMRef, hok.hB]
    simp only [fstWord_pairWord, sndWord_pairWord, unarySubW_eq, Nat.add_sub_cancel_left]
    rw [hnot_two]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [natRangeW_eq, ← finRange_map_val B, List.map_map,
      pairListFlatMapW_encode_mem (mcRelSingleStepW k) (unary ∘ Fin.val)
        (fun c : Fin B =>
          ((xorBlockClauses (mcPList n F.length r B k u c) false).map fun g =>
            g ++ cl.map (mcLiftLitSingle c)).map encodeClauseW)
        (pairWord gctx (pairWord (unary u.val) (encodeClauseW cl)))
        (List.finRange B)
        (fun c _ => by
          dsimp only [mcRelSingleStepW, Function.comp_def]
          simp only [fstWord_pairWord, sndWord_pairWord]
          rw [mcPXorW_eq hok u c false, mcLiftClauseSingleW_eq hok c cl, appendSuffixAllW_eq]
          rfl)]
    dsimp only [encodeCNFW]
    rw [List.map_flatMap]
  · have hrel_enc : encodeClauseW (relativizeClause cl) =
        pairWord (pairWord [false] (unary (refVarCount n F.length r + a.val)))
          (pairWord (pairWord [false] (unary (refVarCount n F.length r + b.val)))
            (encodeClauseW cl)) := by
      dsimp only [relativizeClause]
      rw [hidx]
      change encodeClauseW (⟨rrefVarP a, false⟩ :: ⟨rrefVarP b, false⟩ ::
        cl.map (fun lt => ⟨liftRefVar lt.var, lt.sign⟩)) = _
      rw [encodeClauseW, List.map_cons, List.map_cons, encodePairList, encodePairList,
        ← encodeClauseW, encodeClauseW_map_liftRefVar]
      rfl
    let rest1 := pairWord (pairWord [false] (unary (refVarCount n F.length r + b.val)))
      (encodeClauseW cl)
    have hne1 : (!rest1.isEmpty) = true := by
      have hpos : 0 < rest1.length := by dsimp only [rest1]; rw [pairWord_length]; omega
      cases hw : rest1 with
      | nil => rw [hw] at hpos; cases hpos
      | cons _ _ => rfl
    have htwo : ((!rest1.isEmpty) &&
        unaryLeW (unary (refVarCount n F.length r)) (sndWord (fstWord rest1))) = true := by
      rw [hne1, Bool.true_and]
      dsimp only [rest1]
      rw [fstWord_pairWord, sndWord_pairWord, unaryLeW_eq]
      exact decide_eq_true (Nat.le_add_right (refVarCount n F.length r) b.val)
    have hsub_a : unarySubW (unary (refVarCount n F.length r + a.val))
        (unary (refVarCount n F.length r)) = unary a.val := by
      rw [unarySubW_eq, Nat.add_sub_cancel_left]
    have hsub_b : unarySubW (unary (refVarCount n F.length r + b.val))
        (unary (refVarCount n F.length r)) = unary b.val := by
      rw [unarySubW_eq, Nat.add_sub_cancel_left]
    have hitem_eval : mcRelativizeFromRRefItemW k
        (pairWord (pairWord [false] (unary (refVarCount n F.length r + a.val))) rest1) gctx =
        pairListFlatMapW (mcRelPairStepW k) (mkPairsW (unary B) (unary B))
          (pairWord gctx (pairWord (unary a.val) (pairWord (unary b.val) (encodeClauseW cl)))) := by
      dsimp only [mcRelativizeFromRRefItemW]
      rw [hok.hMRef, hok.hB, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, hsub_a, htwo]
      simp only [↓reduceIte]
      dsimp only [rest1]
      rw [fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, hsub_b]
    rw [hrel_enc, hitem_eval]
    dsimp only [mcRelativizeRefClause]
    rw [hidx, mkPairsW_eq,
      pairListFlatMapW_encode_mem (mcRelPairStepW k)
        (fun cc : Fin B × Fin B => pairWord (unary cc.1.val) (unary cc.2.val))
        (fun cc : Fin B × Fin B =>
          ((cnfCartAppend
            (xorBlockClauses (mcPList n F.length r B k a cc.1) false)
            (xorBlockClauses (mcPList n F.length r B k b cc.2) false)).map fun g =>
            g ++ cl.map (mcLiftLitPair a cc.1 cc.2)).map encodeClauseW)
        (pairWord gctx (pairWord (unary a.val) (pairWord (unary b.val) (encodeClauseW cl))))
        (mkPairs B B)
        (fun cc _ => by
          dsimp only [mcRelPairStepW]
          simp only [fstWord_pairWord, sndWord_pairWord]
          rw [mcPXorW_eq hok a cc.1 false, mcPXorW_eq hok b cc.2 false, cnfCartAppendW_eq,
            mcLiftClausePairW_eq hok a cc.1 cc.2 cl, appendSuffixAllW_eq]
          rfl)]
    dsimp only [encodeCNFW]
    rw [List.map_flatMap]

/-! ### Prefix-OR Chain Compiler (`mcChainClausesW k`) & `garlikRRefKCNFW k` -/

private def mcChainStepW (k : Nat) (cW ugctx : BWord) : BWord :=
  let uW := fstWord ugctx
  let gctx := sndWord ugctx
  let BW := gctxB gctx
  let c1W := true :: cW
  if unaryLeW (true :: c1W) BW then
    cnfCartAppendW
      (cnfCartAppendW (mcCPXorW k gctx uW c1W false) (mcCPXorW k gctx uW cW true))
      (mcPXorW k gctx uW c1W true)
  else []

private def mcChainClausesW (k : Nat) (uW gctx : BWord) : BWord :=
  let BW := gctxB gctx
  let base0W := cnfCartAppendW
    (mcCPXorW k gctx uW (unary 0) false)
    (mcPXorW k gctx uW (unary 0) true)
  let stepsW := pairListFlatMapW (mcChainStepW k) (natRangeW BW) (pairWord uW gctx)
  let topW := mcCPXorW k gctx uW (unaryPredW BW) true
  pairListConcatW (pairListConcatW base0W stepsW) topW

private theorem core_mcChainClausesW (k : Nat) :
    CorePolyTimeFn (fun p => mcChainClausesW k (fstWord p) (sndWord p)) := by
  have hstep : CorePolyTimeFn (fun p => mcChainStepW k (fstWord p) (sndWord p)) := by
    let pc := core_fst
    let pu := core_fst_of core_snd
    let pg := core_snd_of core_snd
    let pB := core_snd_of (core_snd_of (core_fst_of pg))
    let pc1 := core_consBit_of pc true
    let hbody := core_cnfCartAppendW_of
      (core_cnfCartAppendW_of
        (core_mcCPXorW_of k false pg pu pc1)
        (core_mcCPXorW_of k true pg pu pc))
      (core_mcPXorW_of k true pg pu pc1)
    exact core_iteBool (core_unaryLeW_of (core_consBit_of pc1 true) pB) hbody (core_const [])
  let pu := core_fst
  let pg := core_snd
  let pB := core_snd_of (core_snd_of (core_fst_of pg))
  let hbase0 := core_cnfCartAppendW_of
    (core_mcCPXorW_of k false pg pu (core_const (unary 0)))
    (core_mcPXorW_of k true pg pu (core_const (unary 0)))
  let hsteps := core_pairListGeneralFlatMapW_of (core_natRangeW_of pB)
    (core_pair pu pg) hstep
  let htop := core_mcCPXorW_of k true pg pu (core_unaryPred_of pB)
  exact core_pairListConcatW_of (core_pairListConcatW_of hbase0 hsteps) htop

private theorem mcChainClausesW_eq {k n m r B : Nat} (hB : 0 < B) {gctx : BWord}
    (hok : GarlikCtxOK k n m r B gctx) (u : Fin r) :
    mcChainClausesW k (unary u.val) gctx =
      encodeCNFW (mcChainClauses n m r B k hB u) := by
  dsimp only [mcChainClausesW, mcChainClauses]
  rw [hok.hB]
  have hbase0 : cnfCartAppendW (mcCPXorW k gctx (unary u.val) (unary 0) false)
      (mcPXorW k gctx (unary u.val) (unary 0) true) =
      encodeCNFW (cnfCartAppend
        (xorBlockClauses (mcCPList n m r B k u ⟨0, hB⟩) false)
        (xorBlockClauses (mcPList n m r B k u ⟨0, hB⟩) true)) := by
    rw [show unary 0 = unary (⟨0, hB⟩ : Fin B).val from rfl,
      mcCPXorW_eq hok u ⟨0, hB⟩ false, mcPXorW_eq hok u ⟨0, hB⟩ true, cnfCartAppendW_eq]
  have htop : mcCPXorW k gctx (unary u.val) (unaryPredW (unary B)) true =
      encodeCNFW (xorBlockClauses
        (mcCPList n m r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩) true) := by
    rw [unaryPredW_eq,
      show unary (B - 1) = unary (⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩ : Fin B).val from rfl,
      mcCPXorW_eq hok u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩ true]
  have hsteps : pairListFlatMapW (mcChainStepW k) (natRangeW (unary B))
      (pairWord (unary u.val) gctx) =
      encodeCNFW ((List.finRange B).flatMap fun c =>
        if hc : c.val + 1 < B then
          cnfCartAppend
            (cnfCartAppend
              (xorBlockClauses (mcCPList n m r B k u ⟨c.val + 1, hc⟩) false)
              (xorBlockClauses (mcCPList n m r B k u c) true))
            (xorBlockClauses (mcPList n m r B k u ⟨c.val + 1, hc⟩) true)
        else []) := by
    rw [natRangeW_eq, ← finRange_map_val B, List.map_map,
      pairListFlatMapW_encode_mem (mcChainStepW k) (unary ∘ Fin.val)
        (fun c : Fin B =>
          (if hc : c.val + 1 < B then
            cnfCartAppend
              (cnfCartAppend
                (xorBlockClauses (mcCPList n m r B k u ⟨c.val + 1, hc⟩) false)
                (xorBlockClauses (mcCPList n m r B k u c) true))
              (xorBlockClauses (mcPList n m r B k u ⟨c.val + 1, hc⟩) true)
          else []).map encodeClauseW)
        (pairWord (unary u.val) gctx)
        (List.finRange B)
        (fun c _ => by
          dsimp only [mcChainStepW, Function.comp_def]
          rw [fstWord_pairWord, sndWord_pairWord, hok.hB, cons_true_unary, cons_true_unary,
            unaryLeW_eq]
          by_cases hc : c.val + 1 < B
          · have hle2 : c.val + 1 + 1 ≤ B := hc
            simp only [hle2, decide_true, ↓reduceIte, hc, ↓reduceDIte]
            rw [show unary (c.val + 1) = unary (⟨c.val + 1, hc⟩ : Fin B).val from rfl,
              mcCPXorW_eq hok u ⟨c.val + 1, hc⟩ false,
              mcCPXorW_eq hok u c true,
              mcPXorW_eq hok u ⟨c.val + 1, hc⟩ true,
              cnfCartAppendW_eq, cnfCartAppendW_eq]
            rfl
          · have hnle2 : ¬ (c.val + 1 + 1 ≤ B) := hc
            simp [hnle2, hc, encodePairList])]
    dsimp only [encodeCNFW]
    rw [List.map_flatMap]
  rw [hbase0, hsteps, htop, ← encodeCNFW_append_local, ← encodeCNFW_append_local]

private theorem mkPairs_length_local (a b : Nat) :
    (mkPairs a b).length = a * b := by
  dsimp only [mkPairs]
  have hgen : ∀ xs : List (Fin a),
      (xs.flatMap fun i => (List.finRange b).map fun j => (i, j)).length = xs.length * b := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          List.length_cons, ih, Nat.add_one_mul]
        omega
  rw [hgen (List.finRange a), List.length_finRange]

private def refRelBaseCNFW (nW rW cnfW : BWord) : BWord :=
  let fullW := rrefCNFW nW rW cnfW
  let rrW := unaryMulW rW rW
  let tailCntW := true :: unaryAddW rrW rrW
  let baseCntW := unarySubW (pairListLenW fullW) tailCntW
  pairListTakeW baseCntW fullW

private theorem core_refRelBaseCNFW {fn fr fc : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hr : CorePolyTimeFn fr) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => refRelBaseCNFW (fn x) (fr x) (fc x)) := by
  let hfull := core_rrefCNFW hn hr hc
  let hrr := core_unaryMul_of hr hr
  let htail := core_consBit_of (core_unaryAdd_of hrr hrr) true
  let hcnt := core_unarySub_of (core_pairListLenW_of hfull) htail
  exact core_pairListTakeW_of hcnt hfull

private theorem refRelBaseCNFW_eq {n r : Nat} (hr : 0 < r) (F : CNF n) :
    refRelBaseCNFW (unary n) (unary r) (encodeCNFW F) =
      encodeCNFW ((refCNF F r).map relativizeClause) := by
  dsimp only [refRelBaseCNFW]
  rw [rrefCNFW_eq F r]
  dsimp only [encodeCNFW]
  rw [pairListLenW_encode, List.length_map]
  simp only [unaryMulW_eq, unaryAddW_eq, cons_true_unary, unarySubW_eq]
  dsimp only [rrefCNF]
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  let base := (refCNF F r).map relativizeClause
  let a22 : CNF (rrefVarCount n F.length r) := (mkPairs r r).map fun uv =>
    [⟨rrefVarP uv.1, false⟩, ⟨rrefVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, ⟨rrefVarP uv.2, true⟩]
  let a23 : CNF (rrefVarCount n F.length r) := (mkPairs r r).map fun uv =>
    [⟨rrefVarP uv.1, false⟩, ⟨rrefVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, ⟨rrefVarP uv.2, true⟩]
  let a24 : CNF (rrefVarCount n F.length r) :=
    [[⟨rrefVarP ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩, true⟩]]
  change pairListTakeW (unary ((base ++ a22 ++ a23 ++ a24).length - (r * r + r * r + 1)))
      (encodePairList ((base ++ a22 ++ a23 ++ a24).map encodeClauseW)) =
    encodePairList (base.map encodeClauseW)
  have hl22 : a22.length = r * r := by
    dsimp only [a22]; rw [List.length_map, mkPairs_length_local]
  have hl23 : a23.length = r * r := by
    dsimp only [a23]; rw [List.length_map, mkPairs_length_local]
  have hl24 : a24.length = 1 := rfl
  have hsub : (base ++ a22 ++ a23 ++ a24).length - (r * r + r * r + 1) = base.length := by
    simp only [List.length_append, hl22, hl23, hl24]
    omega
  rw [hsub, pairListTakeW_encode]
  have hsplit : (base ++ a22 ++ a23 ++ a24).map encodeClauseW =
      base.map encodeClauseW ++ (a22 ++ a23 ++ a24).map encodeClauseW := by
    simp [List.append_assoc]
  rw [hsplit]
  have hbm : base.length = (base.map encodeClauseW).length := (List.length_map _).symm
  rw [hbm, List.take_left]

/-- `CorePolyTimeFn` word compiler for `multiCopyRefCNF F r B k`. -/
def multiCopyRefCNFW (k : Nat) (nW rW BW cnfW : BWord) : BWord :=
  if (rW == [false]) || (BW == [false]) then
    pairWord [] []
  else
    let gctx := mkGarlikCtx k nW rW BW cnfW
    let relBaseW := refRelBaseCNFW nW rW cnfW
    let part1W := pairListFlatMapW (mcRelativizeFromRRefItemW k) relBaseW gctx
    let part2W := pairListFlatMapW (mcChainClausesW k) (natRangeW rW) gctx
    pairListConcatW part1W part2W

/-- `multiCopyRefCNFW k` preserves `CorePolyTimeFn` for every fixed `k : Nat`. -/
theorem core_multiCopyRefCNFW (k : Nat) {fn fr fB fc : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hr : CorePolyTimeFn fr)
    (hB : CorePolyTimeFn fB) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => multiCopyRefCNFW k (fn x) (fr x) (fB x) (fc x)) := by
  let hcond := core_orBool_of
    (core_eq hr (core_const [false]))
    (core_eq hB (core_const [false]))
  let hgctx := core_mkGarlikCtx k hn hr hB hc
  let hrel := core_refRelBaseCNFW hn hr hc
  let hp1 := core_pairListGeneralFlatMapW_of hrel hgctx (core_mcRelativizeFromRRefItemW k)
  let hp2 := core_pairListGeneralFlatMapW_of (core_natRangeW_of hr) hgctx (core_mcChainClausesW k)
  exact core_iteBool hcond (core_const (pairWord [] [])) (core_pairListConcatW_of hp1 hp2)

/-- Exact specification of `multiCopyRefCNFW` against `multiCopyRefCNF`. -/
theorem multiCopyRefCNFW_eq {n : Nat} (k : Nat) (F : CNF n) (r B : Nat) :
    multiCopyRefCNFW k (unary n) (unary r) (unary B) (encodeCNFW F) =
      encodeCNFW (multiCopyRefCNF F r B k) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · dsimp only [multiCopyRefCNFW, multiCopyRefCNF]
    simp [unary, encodeCNFW, encodeClauseW, encodePairList]
  · rcases Nat.eq_zero_or_pos B with rfl | hB
    · dsimp only [multiCopyRefCNFW, multiCopyRefCNF]
      rw [dite_eq_left_of_eq_true (eq_true hr)]
      simp [unary, encodeCNFW, encodeClauseW, encodePairList]
    · have hr_neq : (unary r == [false]) = false := by
        cases r with
        | zero => cases hr
        | succ r' => simp [unary, List.replicate_succ]
      have hB_neq : (unary B == [false]) = false := by
        cases B with
        | zero => cases hB
        | succ B' => simp [unary, List.replicate_succ]
      dsimp only [multiCopyRefCNFW, multiCopyRefCNF]
      rw [hr_neq, hB_neq, dite_eq_left_of_eq_true (eq_true hr),
        dite_eq_left_of_eq_true (eq_true hB)]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hok := mkGarlikCtx_ok k F r B
      rw [refRelBaseCNFW_eq hr F]
      have hp1 : pairListFlatMapW (mcRelativizeFromRRefItemW k)
          (encodeCNFW ((refCNF F r).map relativizeClause))
          (mkGarlikCtx k (unary n) (unary r) (unary B) (encodeCNFW F)) =
          encodeCNFW ((refCNF F r).flatMap (mcRelativizeRefClause (B := B) (k := k))) := by
        dsimp only [encodeCNFW]
        rw [List.map_map,
          pairListFlatMapW_encode_mem (mcRelativizeFromRRefItemW k)
            (encodeClauseW ∘ relativizeClause)
            (fun cl => (mcRelativizeRefClause (B := B) (k := k) cl).map encodeClauseW)
            (mkGarlikCtx k (unary n) (unary r) (unary B) (encodePairList (F.map encodeClauseW)))
            (refCNF F r)
            (fun cl hcl => by
              dsimp only [Function.comp_def]
              exact mcRelativizeFromRRefItemW_eq hr F hok hcl),
          List.map_flatMap]
      have hp2 : pairListFlatMapW (mcChainClausesW k) (natRangeW (unary r))
          (mkGarlikCtx k (unary n) (unary r) (unary B) (encodeCNFW F)) =
          encodeCNFW ((List.finRange r).flatMap (mcChainClauses n F.length r B k hB)) := by
        rw [natRangeW_eq, ← finRange_map_val r, List.map_map,
          pairListFlatMapW_encode_mem (mcChainClausesW k)
            (unary ∘ Fin.val)
            (fun u : Fin r => (mcChainClauses n F.length r B k hB u).map encodeClauseW)
            (mkGarlikCtx k (unary n) (unary r) (unary B) (encodeCNFW F))
            (List.finRange r)
            (fun u _ => mcChainClausesW_eq hB hok u)]
        dsimp only [encodeCNFW]
        rw [List.map_flatMap]
      rw [hp1, hp2, ← encodeCNFW_append_local]

/-- `CorePolyTimeFn` word compiler for Garlík's `garlikRRefKCNF F w k`. -/
def garlikRRefKCNFW (k : Nat) (nW wW cnfW : BWord) : BWord :=
  let mW := pairListLenW cnfW
  let rW := garlikRW k nW wW
  let BW := garlikCopyCountW k nW mW wW
  multiCopyRefCNFW k nW rW BW cnfW

/-- `garlikRRefKCNFW k` preserves `CorePolyTimeFn` for every fixed `k : Nat`. -/
theorem core_garlikRRefKCNFW (k : Nat) {fn fw fc : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => garlikRRefKCNFW k (fn x) (fw x) (fc x)) := by
  let hm := core_pairListLenW_of hc
  exact core_multiCopyRefCNFW k hn (core_garlikRW_of k hn hw)
    (core_garlikCopyCountW_of k hn hm hw) hc

/-- Exact specification of `garlikRRefKCNFW` against `garlikRRefKCNF`. -/
theorem garlikRRefKCNFW_eq {n : Nat} (k : Nat) (F : CNF n) (w : Nat) :
    garlikRRefKCNFW k (unary n) (unary w) (encodeCNFW F) =
      encodeCNFW (garlikRRefKCNF F w k) := by
  dsimp only [garlikRRefKCNFW, garlikRRefKCNF]
  have hm : pairListLenW (encodeCNFW F) = unary F.length := by
    dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
  rw [hm, garlikRW_eq, garlikCopyCountW_eq, multiCopyRefCNFW_eq]
  rfl

/-! ## Section 2: `garlikReductionW k Cw`, Amplification Bounds, & `NP`-Hardness of Automating `Res(k)` -/

private theorem mul_twelve_sq_le_two_pow_local (n : Nat) (hn : 20 ≤ n) :
    12 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hm2 : 2 * m + 1 ≤ m * m :=
        Nat.le_trans (by omega : 2 * m + 1 ≤ 20 * m) (Nat.mul_le_mul_right m hm)
      have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      calc 12 * (m + 1) ^ 2 ≤ 12 * (2 * m ^ 2) := Nat.mul_le_mul_left 12 hsq
        _ = 2 * (12 * m ^ 2) := Nat.mul_left_comm 12 2 (m ^ 2)
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ']

/-- **Garlík (*CCC 2024*) Polynomial-Time Reduction (`garlikReductionW k Cw`):**
Maps a binary-encoded CNF word `xs` via `binWordToCNFW` to the canonical formula encoding
`encodeFormula (garlikRRefKCNF F w k).toFormula` with `w = (Cw + 1) * kLog` and
`n = n₀ + (3 * w + k + 20)`. -/
def garlikReductionW (k Cw : Nat) (xs : BWord) : BWord :=
  let bc := binWordToCNFW xs
  let n₀W := fstWord bc
  let cnfW := sndWord bc
  let wW := unaryMulW (unary (Cw + 1)) (clog2BoundW xs)
  let nW := unaryAddW n₀W (unaryAddW (unaryMulW (unary 3) wW) (unary (k + 20)))
  let mW := pairListLenW cnfW
  let vW := garlikVarCountW k nW mW wW
  encodeCanonicalFormulaW vW (garlikRRefKCNFW k nW wW cnfW)

/-- `garlikReductionW k Cw` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_garlikReductionW (k Cw : Nat) : CorePolyTimeFn (garlikReductionW k Cw) := by
  let hn₀ := core_fst_of core_binWordToCNFW
  let hcnf := core_snd_of core_binWordToCNFW
  let hw := core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  let hn := core_unaryAdd_of hn₀
    (core_unaryAdd_of (core_unaryMul_of (core_const (unary 3)) hw) (core_const (unary (k + 20))))
  let hm := core_pairListLenW_of hcnf
  let hv := core_garlikVarCountW_of k hn hm hw
  let hgc := core_garlikRRefKCNFW k hn hw hcnf
  exact (core_comp core_encodeCanonicalFormulaW (core_pair hv hgc)).of_eq fun xs => by
    simp [garlikReductionW, fstWord_pairWord, sndWord_pairWord]

/-- Exact specification of `garlikReductionW k Cw` on every input word `xs : BWord`. -/
theorem garlikReductionW_spec (k Cw : Nat) (xs : BWord) :
    ∃ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
      1 ≤ n₀ ∧ n₀ ≤ xs.length + 1 ∧ F₀.length ≤ xs.length + 2 ∧
      binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) ∧
      (satWordBin xs = true ↔ ∃ α : Fin n₀ → Bool, F₀.eval α = true) ∧
      clog2BoundW xs = unary kLog ∧ 1 ≤ kLog ∧
      kLog ≤ (xs.length + 2).log2 + 1 ∧ xs.length + 2 < 2 ^ kLog ∧
      (let w := (Cw + 1) * kLog
       let n := n₀ + (3 * w + k + 20)
       ∃ hn : n₀ ≤ n,
         let F := liftCNF n hn F₀
         1 ≤ w ∧ 1 ≤ n ∧ garlikR n w k ≤ 2 ^ n ∧
         garlikReductionW k Cw xs = encodeFormula (garlikRRefKCNF F w k).toFormula ∧
         (satWordBin xs = true ↔ ∃ β : Fin n → Bool, F.eval β = true)) := by
  obtain ⟨n₀, F₀, hn₀1, hn₀le, hF₀len, hbc, hsat₀⟩ := binWordToCNFW_spec xs
  obtain ⟨kLog, hkLogW, hkLog1, hkLog_ub, hkLog_pow⟩ := clog2BoundW_spec xs
  let w := (Cw + 1) * kLog
  let n := n₀ + (3 * w + k + 20)
  have hw1 : 1 ≤ w := Nat.mul_pos (Nat.succ_pos _) hkLog1
  have hn1 : 1 ≤ n := by omega
  have hn_le : n₀ ≤ n := by omega
  have hn20 : 20 ≤ n := by omega
  have hr2 : garlikR n w k ≤ 2 ^ n := by
    have href_le : garlikRefW w k ≤ n := by dsimp only [garlikRefW, n]; omega
    have h12 : garlikR n w k ≤ 12 * n ^ 2 := by
      calc garlikR n w k = 6 * n * garlikRefW w k := rfl
        _ ≤ 6 * n * n := Nat.mul_le_mul_left (6 * n) href_le
        _ = 6 * (n * n) := Nat.mul_assoc 6 n n
        _ ≤ 12 * (n * n) := Nat.mul_le_mul_right (n * n) (by decide : 6 ≤ 12)
        _ = 12 * n ^ 2 := by rw [Nat.pow_two]
    exact Nat.le_trans h12 (mul_twelve_sq_le_two_pow_local n hn20)
  let F := liftCNF n hn_le F₀
  have hred : garlikReductionW k Cw xs = encodeFormula (garlikRRefKCNF F w k).toFormula := by
    dsimp only [garlikReductionW]
    rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀)
        (unaryAddW (unaryMulW (unary 3) (unary w)) (unary (k + 20))) = unary n := by
      simp only [unaryMulW_eq, unaryAddW_eq]
      exact congrArg unary (by dsimp only [n]; omega)
    have hF_enc : encodeCNFW F₀ = encodeCNFW F := (encodeCNFW_liftCNF hn_le F₀).symm
    have hF_len : pairListLenW (encodeCNFW F) = unary F.length := by
      dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
    rw [hnW, hF_enc, hF_len, garlikVarCountW_eq, garlikRRefKCNFW_eq,
      encodeCanonicalFormulaW_eq (garlikRRefKCNF F w k)]
  refine ⟨n₀, F₀, kLog, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, hkLog_ub, hkLog_pow,
    hn_le, hw1, hn1, hr2, hred, ?_⟩
  exact Iff.trans hsat₀ (eval_liftCNF_iff hn_le F₀)

/-! ### Compositional Polynomial Amplification Bounds (`garlikReductionW_universal_bounds`) -/

private theorem encodeClauseW_len_ge {N : Nat} :
    ∀ c : Clause N, c.length ≤ (encodeClauseW c).length
  | [] => Nat.zero_le _
  | l :: ls => by
      have ih := encodeClauseW_len_ge ls
      change ls.length + 1 ≤ (pairWord (encodeLitW l) (encodeClauseW ls)).length
      rw [pairWord_length]
      omega

private theorem cnfSize_le_encodeCNFW_length {N : Nat} :
    ∀ cnf : CNF N, cnfSize cnf ≤ (encodeCNFW cnf).length
  | [] => by simp [cnfSize, encodeCNFW, encodePairList]
  | c :: cs => by
      have hc := encodeClauseW_len_ge c
      have ih := cnfSize_le_encodeCNFW_length cs
      dsimp only [cnfSize]
      change c.length + 1 + cnfSize cs ≤ (pairWord (encodeClauseW c) (encodeCNFW cs)).length
      rw [pairWord_length]
      omega

private theorem cnfSize_liftCNF_eq {n₀ n : Nat} (hn : n₀ ≤ n) :
    ∀ F : CNF n₀, cnfSize (liftCNF n hn F) = cnfSize F
  | [] => rfl
  | c :: cs => by
      simp only [liftCNF, List.map_cons, cnfSize, List.length_map]
      exact congrArg (c.length + 1 + ·) (cnfSize_liftCNF_eq hn cs)

private theorem sum_len_le_cnfSize_local {N : Nat} :
    ∀ cnf : CNF N, (cnf.map List.length).sum + cnf.length = cnfSize cnf
  | [] => rfl
  | c :: cs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, cnfSize]
      have ih := sum_len_le_cnfSize_local cs
      omega

private def GPoly (k C_csz D_csz : Nat) (f : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∃ C D : Nat, ∀ n m csz w P : Nat,
    1 ≤ P → n ≤ (k + 24) * P → m ≤ P → csz ≤ C_csz * P ^ D_csz → w ≤ P →
    f n m csz w ≤ C * P ^ D

private theorem gpoly_const {k C_csz D_csz : Nat} (c : Nat) :
    GPoly k C_csz D_csz (fun _ _ _ _ => c) :=
  ⟨c, 0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩

private theorem gpoly_n {k C_csz D_csz : Nat} :
    GPoly k C_csz D_csz (fun n _ _ _ => n) :=
  ⟨k + 24, 1, fun _ _ _ _ _ _ hn _ _ _ => by simpa using hn⟩

private theorem gpoly_m {k C_csz D_csz : Nat} :
    GPoly k C_csz D_csz (fun _ m _ _ => m) :=
  ⟨1, 1, fun _ _ _ _ _ _ _ hm _ _ => by simpa using hm⟩

private theorem gpoly_csz {k C_csz D_csz : Nat} :
    GPoly k C_csz D_csz (fun _ _ csz _ => csz) :=
  ⟨C_csz, D_csz, fun _ _ _ _ _ _ _ _ hcsz _ => hcsz⟩

private theorem gpoly_w {k C_csz D_csz : Nat} :
    GPoly k C_csz D_csz (fun _ _ _ w => w) :=
  ⟨1, 1, fun _ _ _ _ _ _ _ _ _ hw => by simpa using hw⟩

private theorem gpoly_add {k C_csz D_csz : Nat} {f g : Nat → Nat → Nat → Nat → Nat}
    (hf : GPoly k C_csz D_csz f) (hg : GPoly k C_csz D_csz g) :
    GPoly k C_csz D_csz (fun n m csz w => f n m csz w + g n m csz w) := by
  obtain ⟨Cf, Df, hfb⟩ := hf
  obtain ⟨Cg, Dg, hgb⟩ := hg
  refine ⟨Cf + Cg, max Df Dg, fun n m csz w P hP1 hn hm hcsz hw => ?_⟩
  have h1 := Nat.le_trans (hfb n m csz w P hP1 hn hm hcsz hw)
    (Nat.mul_le_mul_left Cf (Nat.pow_le_pow_right hP1 (Nat.le_max_left Df Dg)))
  have h2 := Nat.le_trans (hgb n m csz w P hP1 hn hm hcsz hw)
    (Nat.mul_le_mul_left Cg (Nat.pow_le_pow_right hP1 (Nat.le_max_right Df Dg)))
  calc f n m csz w + g n m csz w
      ≤ Cf * P ^ max Df Dg + Cg * P ^ max Df Dg := Nat.add_le_add h1 h2
    _ = (Cf + Cg) * P ^ max Df Dg := (Nat.add_mul Cf Cg _).symm

private theorem gpoly_mul {k C_csz D_csz : Nat} {f g : Nat → Nat → Nat → Nat → Nat}
    (hf : GPoly k C_csz D_csz f) (hg : GPoly k C_csz D_csz g) :
    GPoly k C_csz D_csz (fun n m csz w => f n m csz w * g n m csz w) := by
  obtain ⟨Cf, Df, hfb⟩ := hf
  obtain ⟨Cg, Dg, hgb⟩ := hg
  refine ⟨Cf * Cg, Df + Dg, fun n m csz w P hP1 hn hm hcsz hw => ?_⟩
  calc f n m csz w * g n m csz w
      ≤ (Cf * P ^ Df) * (Cg * P ^ Dg) :=
        Nat.mul_le_mul (hfb n m csz w P hP1 hn hm hcsz hw) (hgb n m csz w P hP1 hn hm hcsz hw)
    _ = (Cf * Cg) * (P ^ Df * P ^ Dg) := by ring
    _ = (Cf * Cg) * P ^ (Df + Dg) := by rw [← Nat.pow_add]

private theorem gpoly_pow {k C_csz D_csz : Nat} (d : Nat) {f : Nat → Nat → Nat → Nat → Nat}
    (hf : GPoly k C_csz D_csz f) :
    GPoly k C_csz D_csz (fun n m csz w => (f n m csz w) ^ d) := by
  obtain ⟨Cf, Df, hfb⟩ := hf
  refine ⟨Cf ^ d, Df * d, fun n m csz w P hP1 hn hm hcsz hw => ?_⟩
  have hp := Nat.pow_le_pow_left (hfb n m csz w P hP1 hn hm hcsz hw) d
  rwa [Nat.mul_pow, ← Nat.pow_mul] at hp

private theorem gpoly_all_garlik_params (k C_csz D_csz : Nat) :
    let rFn := fun n (_m _csz : Nat) w => garlikR n w k
    let BFn := fun n m (_csz : Nat) w => garlikCopyCount n m w k
    let NFn := fun n m (_csz : Nat) w => garlikVarCount n m w k
    let SdagFn := fun n m csz w =>
      64 * (16 ^ (k + 1)) * (rFn n m csz w + 1) ^ 2 * (BFn n m csz w + 1) ^ 2 * (n + 1) ^ 2 +
      8 * (2 ^ (k + 1)) * (rFn n m csz w + 1) * (BFn n m csz w + 1) * (m + 1)
    let ScnfFn := fun n m csz w =>
      512 * (8 ^ (k + 1)) * (rFn n m csz w + 1) ^ 4 * (BFn n m csz w + 1) ^ 2 *
        (n + csz + k + 6) ^ 3
    GPoly k C_csz D_csz NFn ∧
    GPoly k C_csz D_csz SdagFn ∧
    GPoly k C_csz D_csz ScnfFn := by
  dsimp only
  have h1 := gpoly_const (k := k) (C_csz := C_csz) (D_csz := D_csz) 1
  have hn := gpoly_n (k := k) (C_csz := C_csz) (D_csz := D_csz)
  have hm := gpoly_m (k := k) (C_csz := C_csz) (D_csz := D_csz)
  have hcsz := gpoly_csz (k := k) (C_csz := C_csz) (D_csz := D_csz)
  have hw := gpoly_w (k := k) (C_csz := C_csz) (D_csz := D_csz)
  have hrefW : GPoly k C_csz D_csz (fun _ _ _ w => garlikRefW w k) :=
    gpoly_add (gpoly_add (gpoly_mul (gpoly_const 3) hw) (gpoly_const k)) (gpoly_const 3)
  have hr : GPoly k C_csz D_csz (fun n _ _ w => garlikR n w k) :=
    gpoly_mul (gpoly_mul (gpoly_const 6) hn) hrefW
  have hslot : GPoly k C_csz D_csz (fun n m _ w => garlikSlotVars n m (garlikR n w k)) :=
    gpoly_add
      (gpoly_add
        (gpoly_add (gpoly_mul (gpoly_const 2) hn) (gpoly_add hn h1))
        (gpoly_add hm h1))
      (gpoly_mul (gpoly_const 2) (gpoly_add hr h1))
  have hpair : GPoly k C_csz D_csz (fun n m _ w => garlikPairVars n m (garlikR n w k) k) :=
    gpoly_add hslot (gpoly_const (2 * (k + 1)))
  have hpat : GPoly k C_csz D_csz (fun n m _ w => garlikCorePatterns n m (garlikR n w k) k) :=
    gpoly_pow k (gpoly_add (gpoly_mul (gpoly_const (2 * k)) hpair) h1)
  have hp0 : GPoly k C_csz D_csz (fun _ _ _ w => garlikP0 w k) :=
    gpoly_mul (gpoly_const (2 ^ (k + 1)))
      (gpoly_add (gpoly_add (gpoly_mul (gpoly_const 2) hw) (gpoly_const k)) (gpoly_const 4))
  have hpsun : GPoly k C_csz D_csz (fun n _ _ w => garlikPSun n w k) :=
    gpoly_add (gpoly_add hr hp0) h1
  have hkp : GPoly k C_csz D_csz (fun n m _ w => garlikKernelPairs n m w k) :=
    gpoly_mul (gpoly_const k)
      (gpoly_pow k (gpoly_add (gpoly_mul (gpoly_mul hpsun hpat) (gpoly_const k)) h1))
  have hB : GPoly k C_csz D_csz (fun n m _ w => garlikCopyCount n m w k) :=
    gpoly_mul (gpoly_mul (gpoly_const 8) (gpoly_add hr h1)) (gpoly_add hkp h1)
  have hMref : GPoly k C_csz D_csz (fun n m _ w => refVarCount n m (garlikR n w k)) := by
    have hrn := gpoly_mul hr hn
    have hrn1 := gpoly_mul hr (gpoly_add hn h1)
    have hrm1 := gpoly_mul hr (gpoly_add hm h1)
    have hrr1 := gpoly_mul hr (gpoly_add hr h1)
    exact gpoly_add
      (gpoly_add
        (gpoly_add (gpoly_mul (gpoly_const 2) hrn) hrn1)
        hrm1)
      (gpoly_mul (gpoly_const 2) hrr1)
  have hN : GPoly k C_csz D_csz (fun n m _ w => garlikVarCount n m w k) :=
    gpoly_add (gpoly_mul hB hMref)
      (gpoly_mul (gpoly_const 2)
        (gpoly_mul (gpoly_mul hr hB) (gpoly_const (k + 1))))
  have hr1 := gpoly_add hr h1
  have hB1 := gpoly_add hB h1
  have hn1 := gpoly_add hn h1
  have hm1 := gpoly_add hm h1
  have hSdag := gpoly_add
    (gpoly_mul
      (gpoly_mul
        (gpoly_mul (gpoly_const (64 * 16 ^ (k + 1))) (gpoly_pow 2 hr1))
        (gpoly_pow 2 hB1))
      (gpoly_pow 2 hn1))
    (gpoly_mul
      (gpoly_mul (gpoly_mul (gpoly_const (8 * 2 ^ (k + 1))) hr1) hB1)
      hm1)
  have hQ := gpoly_add (gpoly_add (gpoly_add hn hcsz) (gpoly_const k)) (gpoly_const 6)
  have hScnf := gpoly_mul
    (gpoly_mul
      (gpoly_mul (gpoly_const (512 * 8 ^ (k + 1))) (gpoly_pow 4 hr1))
      (gpoly_pow 2 hB1))
    (gpoly_pow 3 hQ)
  exact ⟨hN, hSdag, hScnf⟩

/-- **Uniform Polynomial Amplification Bounds for `garlikReductionW k` (`1 ≤ k`):**
For every fixed `k ≥ 1`, there exist constants `C_amp, D_amp` (independent of `Cw` and `xs`)
bounding both `(garlikReductionW k Cw xs).length` and the shortest `resKVerifier k` refutation
bit-length in the satisfiable case by `C_amp * ((xs.length + 2) * (w + 1)) ^ D_amp`. -/
theorem garlikReductionW_universal_bounds (k : Nat) (hk : 1 ≤ k) :
    ∃ C_amp D_amp : Nat, 1 ≤ D_amp ∧ ∀ (Cw : Nat) (xs : BWord),
      let w := (Cw + 1) * ((clog2BoundW xs).tail.length)
      let P := (xs.length + 2) * (w + 1)
      (garlikReductionW k Cw xs).length ≤ C_amp * P ^ D_amp ∧
      (satWordBin xs = true →
        ∃ pf : BWord, pf.length ≤ C_amp * P ^ D_amp ∧
          (resKVerifier k).accepts (garlikReductionW k Cw xs) pf = true) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨hN_p, hSdag_p, hScnf_p⟩ := gpoly_all_garlik_params k C_b D_b
  have h1 := gpoly_const (k := k) (C_csz := C_b) (D_csz := D_b) 1
  have hSresk_p := gpoly_add
    (gpoly_mul hSdag_p
      (gpoly_add (gpoly_add (gpoly_mul (gpoly_const 2) hScnf_p) (gpoly_mul (gpoly_const 8) hN_p))
        (gpoly_const 2)))
    h1
  have hx_p := gpoly_add
    (gpoly_add
      (gpoly_add hN_p (gpoly_mul (gpoly_add hN_p (gpoly_const 14)) hScnf_p))
      (gpoly_mul (gpoly_const 4) hScnf_p))
    (gpoly_const 5)
  have hpf_p := gpoly_mul
    (gpoly_mul
      (gpoly_mul (gpoly_const 4096) (gpoly_add hN_p (gpoly_const 5)))
      (gpoly_const (k + 1)))
    (gpoly_pow 2 (gpoly_add (gpoly_add hSresk_p hScnf_p) h1))
  obtain ⟨Cx, Dx, hCx_b⟩ := hx_p
  obtain ⟨Cpf, Dpf, hCpf_b⟩ := hpf_p
  let D_amp := max (max Dx Dpf) 1
  let C_amp := max Cx Cpf
  refine ⟨C_amp, D_amp, Nat.le_max_right _ _, fun Cw xs => ?_⟩
  obtain ⟨n₀, F₀, kLog, _, hn₀le, hF₀len, hbc, _, hkLogW, hkLog1, _, _,
    hn_le, _, _, _, hred_eq, hsat_iff⟩ := garlikReductionW_spec k Cw xs
  have htail_eq : (clog2BoundW xs).tail.length = kLog := by
    rw [hkLogW, unary_tail_length]
  dsimp only
  rw [htail_eq]
  let w := (Cw + 1) * kLog
  let n := n₀ + (3 * w + k + 20)
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hxs_le : xs.length + 1 ≤ P :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hw_le : w ≤ P :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hn_P : n ≤ (k + 24) * P := by
    have hkP : k + 20 ≤ (k + 20) * P := Nat.le_mul_of_pos_right _ hP1
    have hd : (k + 24) * P = P + 3 * P + (k + 20) * P := by ring
    dsimp only [n]; omega
  have hm_P : F.length ≤ P := by
    rw [liftCNF_length]
    exact Nat.le_trans hF₀len (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hcsz_P : cnfSize F ≤ C_b * P ^ D_b := by
    rw [cnfSize_liftCNF_eq hn_le F₀]
    have h1_enc : cnfSize F₀ ≤ (binWordToCNFW xs).length := by
      have hc := cnfSize_le_encodeCNFW_length F₀
      rw [hbc, pairWord_length]
      omega
    exact Nat.le_trans h1_enc
      (Nat.le_trans (hCb xs) (Nat.mul_le_mul_left C_b (Nat.pow_le_pow_left hxs_le D_b)))
  let cnfG := garlikRRefKCNF F w k
  let r := garlikR n w k
  let B := garlikCopyCount n F.length w k
  let N := garlikVarCount n F.length w k
  let S_cnf := 512 * (8 ^ (k + 1)) * (r + 1) ^ 4 * (B + 1) ^ 2 * (n + cnfSize F + k + 6) ^ 3
  constructor
  · rw [hred_eq]
    have hfl := encodeFormula_cnf_toFormula_le cnfG
    have hcsG : cnfSize cnfG ≤ S_cnf := multiCopyRefCNF_cnfSize_le F r B k
    have hsumG := sum_len_le_cnfSize_local cnfG
    have hsum_le : (cnfG.map List.length).sum ≤ S_cnf := by omega
    have hlen_le : cnfG.length ≤ S_cnf := by omega
    have hstep1 : (encodeFormula cnfG.toFormula).length ≤
        N + (N + 14) * S_cnf + 4 * S_cnf + 5 := by
      have hm1 : (garlikVarCount n F.length w k + 14) * (cnfG.map List.length).sum ≤
          (garlikVarCount n F.length w k + 14) * S_cnf :=
        Nat.mul_le_mul_left _ hsum_le
      dsimp only [N]
      omega
    have hstep2 := hCx_b n F.length (cnfSize F) w P hP1 hn_P hm_P hcsz_P hw_le
    have hDx_le : Dx ≤ D_amp := Nat.le_trans (Nat.le_max_left Dx Dpf) (Nat.le_max_left _ _)
    exact Nat.le_trans hstep1
      (Nat.le_trans hstep2
        (Nat.mul_le_mul (Nat.le_max_left Cx Cpf) (Nat.pow_le_pow_right hP1 hDx_le)))
  · intro hsat_w
    obtain ⟨β, hβ⟩ := hsat_iff.mp hsat_w
    obtain ⟨_, pf, hpf_len, hpf_acc⟩ := garlikRRefK_sat_poly_bound F β hβ w k hk
    have hstep2 := hCpf_b n F.length (cnfSize F) w P hP1 hn_P hm_P hcsz_P hw_le
    have hDpf_le : Dpf ≤ D_amp := Nat.le_trans (Nat.le_max_right Dx Dpf) (Nat.le_max_left _ _)
    refine ⟨pf, ?_, hred_eq ▸ hpf_acc⟩
    exact Nat.le_trans hpf_len
      (Nat.le_trans hstep2
        (Nat.mul_le_mul (Nat.le_max_right Cx Cpf) (Nat.pow_le_pow_right hP1 hDpf_le)))

private theorem garlik_exp_gt_poly_bound (C_fin D_T : Nat) :
    ∃ Cw : Nat, ∀ (xs : BWord) (kLog : Nat),
      1 ≤ kLog → xs.length + 2 < 2 ^ kLog →
      let w := (Cw + 1) * kLog
      let P := (xs.length + 2) * (w + 1)
      C_fin * P ^ D_T ≤ 2 ^ w := by
  have htwo_pow : ∀ x : Nat, x + 1 ≤ 2 ^ x := fun x => by
    induction x with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ']; omega
  let B_c := (C_fin + 1) * (4 * D_T + 5) ^ D_T
  let e₀ := B_c + 2 * D_T + 6
  let m₀ := 2 ^ e₀
  have hm₀1 : 1 ≤ m₀ := Nat.pow_pos (by decide)
  have hm₀_pow : B_c * m₀ ^ D_T < 2 ^ m₀ := by
    have he_lt : 6 * (B_c + 1) * (D_T + 1) ^ 2 < m₀ := by
      have h6 : 6 < 2 ^ 6 := by decide
      have hB := htwo_pow B_c
      have hD := htwo_pow D_T
      have hm_eq : m₀ = 2 ^ 6 * 2 ^ B_c * 2 ^ D_T * 2 ^ D_T := by
        dsimp only [m₀, e₀]; simp only [Nat.pow_add]; ring
      rw [hm_eq]
      have hmul : (B_c + 1) * (D_T + 1) ^ 2 ≤ 2 ^ B_c * (2 ^ D_T * 2 ^ D_T) := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hB (Nat.mul_le_mul hD hD)
      rw [Nat.mul_assoc 6, Nat.mul_assoc (2 ^ 6 * 2 ^ B_c), Nat.mul_assoc (2 ^ 6)]
      exact Nat.mul_lt_mul_of_lt_of_le h6 hmul
        (Nat.mul_pos (Nat.pow_pos (by decide))
          (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
    have he_le : e₀ ≤ 6 * (B_c + 1) * (D_T + 1) := by
      have h1 : 6 * (B_c + 1) * (D_T + 1) = 6 * B_c * D_T + 6 * B_c + 6 * D_T + 6 := by ring
      dsimp only [e₀]; omega
    have hsum_lt : B_c + D_T * e₀ < m₀ := by
      have hde : B_c + D_T * e₀ ≤ (D_T + 1) * e₀ := by
        have : B_c ≤ e₀ := by dsimp only [e₀]; omega
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hle : (D_T + 1) * e₀ ≤ 6 * (B_c + 1) * (D_T + 1) ^ 2 := by
        have : (D_T + 1) * e₀ ≤ (D_T + 1) * (6 * (B_c + 1) * (D_T + 1)) :=
          Nat.mul_le_mul_left _ he_le
        have hsq : (D_T + 1) * (6 * (B_c + 1) * (D_T + 1)) = 6 * (B_c + 1) * (D_T + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_left_comm (D_T + 1), Nat.mul_assoc]
        omega
      exact Nat.lt_of_le_of_lt (Nat.le_trans hde hle) he_lt
    have hp : m₀ ^ D_T = 2 ^ (D_T * e₀) := by dsimp only [m₀]; rw [← Nat.pow_mul, Nat.mul_comm]
    calc B_c * m₀ ^ D_T
        < 2 ^ B_c * m₀ ^ D_T :=
          Nat.mul_lt_mul_of_pos_right (htwo_pow B_c) (Nat.pow_pos hm₀1)
      _ = 2 ^ B_c * 2 ^ (D_T * e₀) := by rw [hp]
      _ = 2 ^ (B_c + D_T * e₀) := (Nat.pow_add 2 B_c (D_T * e₀)).symm
      _ < 2 ^ m₀ := Nat.pow_lt_pow_right (by decide) hsum_lt
  let Cw := 2 * D_T + m₀
  refine ⟨Cw, fun xs kLog hkLog1 hkLog_pow => ?_⟩
  dsimp only
  let w := (Cw + 1) * kLog
  let P := (xs.length + 2) * (w + 1)
  have hX_pow : (xs.length + 2) ^ D_T ≤ 2 ^ (D_T * kLog) := by
    have h := Nat.pow_le_pow_left (Nat.le_of_lt hkLog_pow) D_T
    rwa [← Nat.pow_mul, Nat.mul_comm] at h
  have hW_pow : (w + 1) ^ D_T ≤ (4 * D_T + 5) ^ D_T * m₀ ^ D_T * 2 ^ (D_T * kLog) := by
    have hw1_le : w + 1 ≤ ((4 * D_T + 5) * m₀) * kLog := by
      have hadd : (Cw + 1) * kLog + 1 ≤ (Cw + 2) * kLog := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have hcoeff : Cw + 2 ≤ (4 * D_T + 5) * m₀ := by
        have h1 : 2 * D_T ≤ 4 * D_T * m₀ := by
          calc 2 * D_T ≤ 4 * D_T := by omega
            _ ≤ 4 * D_T * m₀ := Nat.le_mul_of_pos_right _ hm₀1
        have h2 : m₀ + 2 ≤ 5 * m₀ := by omega
        have hdist : (4 * D_T + 5) * m₀ = 4 * D_T * m₀ + 5 * m₀ := Nat.add_mul _ _ m₀
        dsimp only [Cw]; omega
      exact Nat.le_trans hadd (Nat.mul_le_mul_right kLog hcoeff)
    have hk_2 : kLog ≤ 2 ^ kLog := Nat.le_trans (Nat.le_succ kLog) (htwo_pow kLog)
    calc (w + 1) ^ D_T
        ≤ (((4 * D_T + 5) * m₀) * 2 ^ kLog) ^ D_T :=
          Nat.pow_le_pow_left (Nat.le_trans hw1_le (Nat.mul_le_mul_left _ hk_2)) D_T
      _ = ((4 * D_T + 5) * m₀) ^ D_T * (2 ^ kLog) ^ D_T := Nat.mul_pow _ _ D_T
      _ = (4 * D_T + 5) ^ D_T * m₀ ^ D_T * 2 ^ (D_T * kLog) := by
          rw [Nat.mul_pow (4 * D_T + 5) m₀ D_T, ← Nat.pow_mul 2 kLog D_T, Nat.mul_comm kLog D_T]
  have hP_pow : P ^ D_T ≤ (4 * D_T + 5) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
    dsimp only [P]; rw [Nat.mul_pow]
    have h := Nat.mul_le_mul hX_pow hW_pow
    rwa [Nat.mul_left_comm (2 ^ (D_T * kLog)), ← Nat.pow_add, ← Nat.two_mul,
      ← Nat.mul_assoc 2 D_T kLog] at h
  have h1 : C_fin * P ^ D_T ≤ (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by
    have ha := Nat.mul_le_mul (Nat.le_succ C_fin) hP_pow
    have heq : (C_fin + 1) * ((4 * D_T + 5) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog)) =
        (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by
      dsimp only [B_c]; ring
    exact heq ▸ ha
  have h2 : (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) ≤ 2 ^ (m₀ + 2 * D_T * kLog) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hm₀_pow)
  have hexp_le : m₀ + 2 * D_T * kLog ≤ w := by
    have hm_k : m₀ ≤ m₀ * kLog := Nat.le_mul_of_pos_right m₀ hkLog1
    have hw_eq : w = 2 * D_T * kLog + m₀ * kLog + kLog := by
      dsimp only [w, Cw]; ring
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) hexp_le))

/-- **Garlík (*CCC 2024*) `NP`-Hardness of Size-Bounded Automating `Res(k)` (Binary SAT Form):**
For every `k ≥ 1`, if `resKVerifier k` is `BoundedAutomatable`, then `SATCertificate.InP satWordBin`. -/
theorem boundedAutomatable_resK_implies_satWordBin_inP (k : Nat) (hk : 1 ≤ k)
    (hBA : BoundedAutomatable (resKVerifier k)) :
    SATCertificate.InP satWordBin := by
  obtain ⟨prog, c_ba, d_ba, hba⟩ := hBA
  obtain ⟨C_amp, D_amp, _, h_amp⟩ := garlikReductionW_universal_bounds k hk
  let C_tot := c_ba * (2 * C_amp + 1) ^ d_ba + 1
  let D_T := (d_ba + 1) * D_amp
  let C_fin := 3 * C_amp + C_tot + 6
  obtain ⟨Cw, hCw_exp⟩ := garlik_exp_gt_poly_bound C_fin D_T
  let hw : BWord → BWord := fun xs => unaryMulW (unary (Cw + 1)) (clog2BoundW xs)
  let uX : BWord → BWord := fun xs => List.replicate (C_amp * ((true :: xs).length + 1) ^ D_amp) true
  let uW : BWord → BWord := fun xs => List.replicate (1 * ((hw xs).tail.length + 1) ^ D_amp) true
  let uFn : BWord → BWord := fun xs => List.replicate ((uX xs).length * (uW xs).length) true
  let bX : BWord → BWord := fun xs => List.replicate (C_tot * ((true :: xs).length + 1) ^ D_T) true
  let bW : BWord → BWord := fun xs => List.replicate (1 * ((hw xs).tail.length + 1) ^ D_T) true
  let budW : BWord → BWord := fun xs => List.replicate ((bX xs).length * (bW xs).length) true
  let inpFn : BWord → BWord := fun xs => pairProof (garlikReductionW k Cw xs) (uFn xs)
  let pfRun : BWord → BWord := fun xs =>
    (evalTransducer prog (inpFn xs) ((budW xs).length + 1)).getD []
  let D_gar : BWord → Bool := fun xs => checkResKProofWord k (garlikReductionW k Cw xs) (pfRun xs)
  have hhw : CorePolyTimeFn hw :=
    core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  have huX : CorePolyTimeFn uX :=
    core_comp (core_polyBudget C_amp D_amp) (core_consBit_of core_id true)
  have huW : CorePolyTimeFn uW :=
    core_comp (core_polyBudget 1 D_amp) (core_tailW_of hhw)
  have huFn : CorePolyTimeFn uFn := by
    simpa only [uFn, List.length_replicate] using core_unaryLenMul huX huW
  have hbX : CorePolyTimeFn bX :=
    core_comp (core_polyBudget C_tot D_T) (core_consBit_of core_id true)
  have hbW : CorePolyTimeFn bW :=
    core_comp (core_polyBudget 1 D_T) (core_tailW_of hhw)
  have hbud : CorePolyTimeFn budW := by
    simpa only [budW, List.length_replicate] using core_unaryLenMul hbX hbW
  have hinp : CorePolyTimeFn inpFn := core_pairProof_of (core_garlikReductionW k Cw) huFn
  have hpfRun : CorePolyTimeFn pfRun := core_evalTransducerBounded hbud hinp prog
  have hD_core : CorePolyTimeFn (fun xs => [D_gar xs]) :=
    (core_comp (core_checkResKProofWord k)
      (core_pair (core_garlikReductionW k Cw) hpfRun)).of_eq fun xs => by
      simp only [D_gar, fstWord_pairWord, sndWord_pairWord]
  have hD_inP : SATCertificate.InP D_gar := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_gar = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, _, _, _, _, hsat₀, hkLogW, hkLog1, _, hkLog_pow,
    hn_le, _, hn1, hr2, hred_eq, _⟩ := garlikReductionW_spec k Cw xs
  obtain ⟨hx_len, hsat_pf⟩ := h_amp Cw xs
  have htail_kLog : (clog2BoundW xs).tail.length = kLog := by
    rw [hkLogW, unary_tail_length]
  rw [htail_kLog] at hx_len hsat_pf
  let w := (Cw + 1) * kLog
  let n := n₀ + (3 * w + k + 20)
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hhw_eq : hw xs = unary w := by dsimp only [hw]; rw [hkLogW, unaryMulW_eq]
  have hu_len : (uFn xs).length = C_amp * P ^ D_amp := by
    dsimp only [uFn, uX, uW]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhw_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  have hbud_len : (budW xs).length = C_tot * P ^ D_T := by
    dsimp only [budW, bX, bW]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhw_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  by_cases hsat : satWordBin xs = true
  · rw [hsat]
    obtain ⟨pf, hpf_len, hpf_acc⟩ := hsat_pf hsat
    have hpf_u : pf.length ≤ (uFn xs).length := by rwa [hu_len]
    obtain ⟨pf_out, hpf_out_acc, hpf_out_ev⟩ := hba (garlikReductionW k Cw xs) pf (uFn xs) hpf_u hpf_acc
    have hP_amp : 1 ≤ P ^ D_amp := Nat.pow_pos hP1
    have hP_T : P ^ (D_amp * d_ba) ≤ P ^ D_T := by
      dsimp only [D_T]
      rw [Nat.mul_comm D_amp d_ba]
      exact Nat.pow_le_pow_right hP1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hsum_le : (garlikReductionW k Cw xs).length + (uFn xs).length + 1 ≤
        (2 * C_amp + 1) * P ^ D_amp := by
      rw [hu_len, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add hx_len (Nat.le_refl _)) hP_amp
    have hbud_le : c_ba * ((garlikReductionW k Cw xs).length + (uFn xs).length + 1) ^ d_ba ≤
        (budW xs).length + 1 := by
      have hp := Nat.pow_le_pow_left hsum_le d_ba
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left c_ba hp
      have hc1 : c_ba * ((2 * C_amp + 1) ^ d_ba * P ^ (D_amp * d_ba)) ≤ C_tot * P ^ D_T := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.le_succ _) hP_T
      rw [hbud_len]; omega
    have hev : evalTransducer prog (inpFn xs) ((budW xs).length + 1) = some pf_out := by
      rw [evalTransducer_spec] at hpf_out_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hpf_out_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    have hrun : pfRun xs = pf_out := by dsimp only [pfRun]; rw [hev]; rfl
    dsimp only [D_gar]
    rw [hrun, hred_eq]
    exact (resKVerifier_accepts_formula_iff k (garlikRRefKCNF F w k).toFormula pf_out).mp
      (hred_eq ▸ hpf_out_acc)
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat
    rw [hnsat]
    by_contra hD_true
    have hD_t : D_gar xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := by
      intro h; rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hunsat : CNF.Unsatisfiable F := unsat_liftCNF_of_not_sat hn_le hunsat0
    have hchk : checkResKProofWord k (encodeFormula (garlikRRefKCNF F w k).toFormula)
        (pfRun xs) = true := by
      simpa [D_gar, hred_eq] using hD_t
    have hacc := (resKVerifier_accepts_formula_iff k (garlikRRefKCNF F w k).toFormula
      (pfRun xs)).mpr hchk
    obtain ⟨π, hπ_sz⟩ := resKVerifier_accepts_cnf_sound hk hacc
    have hpf_len : (pfRun xs).length ≤ (inpFn xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [pfRun]
      cases hev : evalTransducer prog (inpFn xs) ((budW xs).length + 1) with
      | none => simp
      | some out => exact evalTransducer_output_length_le hev
    have hinp_len : (inpFn xs).length =
        2 * (garlikReductionW k Cw xs).length + (uFn xs).length + 1 := by
      dsimp only [inpFn, pairProof]
      simp only [List.length_append, unary_length]
      omega
    have hP_amp_T : P ^ D_amp ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.le_mul_of_pos_left D_amp (Nat.succ_pos _))
    have hP_T_pos : 1 ≤ P ^ D_T := Nat.pow_pos hP1
    have hpi_ub : π.symbolSize ≤ C_fin * P ^ D_T := by
      have hx_T : (garlikReductionW k Cw xs).length ≤ C_amp * P ^ D_T :=
        Nat.le_trans hx_len (Nat.mul_le_mul_left C_amp hP_amp_T)
      have hu_T : (uFn xs).length ≤ C_amp * P ^ D_T := by
        rw [hu_len]; exact Nat.mul_le_mul_left C_amp hP_amp_T
      rw [hinp_len, hbud_len] at hpf_len
      have hdist : C_fin * P ^ D_T =
          3 * (C_amp * P ^ D_T) + C_tot * P ^ D_T + 6 * P ^ D_T := by
        dsimp only [C_fin]; ring
      omega
    have hexp_ub : C_fin * P ^ D_T ≤ 2 ^ w := hCw_exp xs kLog hkLog1 hkLog_pow
    have hlb : 2 ^ w < π.symbolSize := garlikRRefK_unsat_exp_lb hn1 hk hr2 F hunsat π
    omega

/-- **Garlík (*CCC 2024*) `NP`-Hardness of Size-Bounded Automating `Res(k)`:**
For every `k ≥ 1`, `BoundedAutomatable (resKVerifier k)` implies `P = NP`
(`SATCertificate.InP SATCertificate.satWord`). -/
theorem boundedAutomatable_resK_is_np_hard (k : Nat) (hk : 1 ≤ k)
    (hBA : BoundedAutomatable (resKVerifier k)) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (boundedAutomatable_resK_implies_satWordBin_inP k hk hBA)

/-- **Garlík (*CCC 2024*) `NP`-Hardness of Automating `Res(k)` (Binary SAT Form):**
For every `k ≥ 1`, `Automatable (resKVerifier k)` implies `SATCertificate.InP satWordBin`. -/
theorem automating_resK_implies_satWordBin_inP (k : Nat) (hk : 1 ≤ k)
    (hAuto : Automatable (resKVerifier k)) :
    SATCertificate.InP satWordBin :=
  boundedAutomatable_resK_implies_satWordBin_inP k hk
    (automatable_implies_boundedAutomatable hAuto)

/-- **Garlík (*CCC 2024* / `arXiv:2003.10230`) `NP`-Hardness of Automating `Res(k)`
(`automating_resK_is_np_hard`):**
For every `k ≥ 1`, if Krajíček's `k`-DNF Resolution verifier `resKVerifier k` is `Automatable`,
then `P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem automating_resK_is_np_hard (k : Nat) (hk : 1 ≤ k)
    (hAuto : Automatable (resKVerifier k)) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (automating_resK_implies_satWordBin_inP k hk hAuto)

/-! ## Section 3: Feasible Disjunction (`DAGRes` / `Res(1)` vs `Res(k)`) & Grand `Res(k)` Atlas -/

/-- Embed a left-component literal `l : Lit n₀` into `Lit (n₀ + n₁)` (`0 .. n₀ - 1`). -/
def liftDisjLeftLit {n₀ n₁ : Nat} (l : Lit n₀) : Lit (n₀ + n₁) :=
  ⟨⟨l.var.val, Nat.lt_of_lt_of_le l.var.isLt (Nat.le_add_right n₀ n₁)⟩, l.sign⟩

/-- Embed a right-component literal `l : Lit n₁` into `Lit (n₀ + n₁)` (`n₀ .. n₀ + n₁ - 1`). -/
def liftDisjRightLit {n₀ n₁ : Nat} (l : Lit n₁) : Lit (n₀ + n₁) :=
  ⟨⟨n₀ + l.var.val, Nat.add_lt_add_left l.var.isLt n₀⟩, l.sign⟩

/-- Disjoint-variable CNF union `F₀(x) ∧ F₁(y)` over `n₀ + n₁` variables (`¬(¬F₀(x) ∨ ¬F₁(y))`). -/
def disjointUnionCNF {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁) : CNF (n₀ + n₁) :=
  F₀.map (·.map liftDisjLeftLit) ++ F₁.map (·.map liftDisjRightLit)

/-- **Exact Unsatisfiability Duality of `disjointUnionCNF` (`[propext, Quot.sound]`):**
`disjointUnionCNF F₀ F₁` is unsatisfiable iff `F₀` is unsatisfiable or `F₁` is unsatisfiable. -/
theorem disjointUnionCNF_unsat_iff {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁) :
    CNF.Unsatisfiable (disjointUnionCNF F₀ F₁) ↔
      CNF.Unsatisfiable F₀ ∨ CNF.Unsatisfiable F₁ := by
  constructor
  · intro hunsat
    cases hs0 : FiniteSearch.sat F₀.toFormula with
    | false =>
        left
        intro α₀
        apply Bool.eq_false_iff.mpr; intro hα₀
        have htrue : FiniteSearch.sat F₀.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr ⟨α₀, (CNF.eval_toFormula F₀ α₀).trans hα₀⟩
        rw [htrue] at hs0; cases hs0
    | true =>
        right
        obtain ⟨α₀, hα₀f⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hs0
        have hα₀ : F₀.eval α₀ = true := (CNF.eval_toFormula F₀ α₀).symm.trans hα₀f
        intro α₁
        apply Bool.eq_false_iff.mpr; intro hα₁
        let α : Assignment (n₀ + n₁) := fun v =>
          if hv : v.val < n₀ then α₀ ⟨v.val, hv⟩
          else α₁ ⟨v.val - n₀, by have := v.isLt; omega⟩
        have hev : (disjointUnionCNF F₀ F₁).eval α = true := by
          dsimp only [disjointUnionCNF, CNF.eval]
          rw [List.all_append, Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun C hC => ?_, List.all_eq_true.mpr fun C hC => ?_⟩
          · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hC
            have hc₀_t := List.all_eq_true.mp hα₀ c₀ hc₀
            obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hc₀_t
            refine List.any_eq_true.mpr ⟨liftDisjLeftLit l, List.mem_map_of_mem hl, ?_⟩
            dsimp only [liftDisjLeftLit, Lit.eval, α]
            rw [dite_eq_left_of_eq_true (eq_true l.var.isLt)]
            exact hle
          · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hC
            have hc₁_t := List.all_eq_true.mp hα₁ c₁ hc₁
            obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hc₁_t
            refine List.any_eq_true.mpr ⟨liftDisjRightLit l, List.mem_map_of_mem hl, ?_⟩
            dsimp only [liftDisjRightLit, Lit.eval, α]
            have hnlt : ¬ (n₀ + l.var.val < n₀) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hnlt)]
            have hsub : (⟨n₀ + l.var.val - n₀, by omega⟩ : Fin n₁) = l.var := by
              apply Fin.ext; dsimp only; omega
            rw [hsub]
            exact hle
        rw [hunsat α] at hev; cases hev
  · rintro (hu₀ | hu₁) α
    · apply Bool.eq_false_iff.mpr; intro hev
      dsimp only [disjointUnionCNF, CNF.eval] at hev
      rw [List.all_append, Bool.and_eq_true] at hev
      let α₀ : Assignment n₀ := fun v => α ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
      have hs0 : F₀.eval α₀ = true := by
        refine List.all_eq_true.mpr fun c₀ hc₀ => ?_
        have hC := List.all_eq_true.mp hev.1 _ (List.mem_map_of_mem hc₀)
        obtain ⟨l', hl', hle⟩ := List.any_eq_true.mp hC
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact List.any_eq_true.mpr ⟨l, hl, hle⟩
      rw [hu₀ α₀] at hs0; cases hs0
    · apply Bool.eq_false_iff.mpr; intro hev
      dsimp only [disjointUnionCNF, CNF.eval] at hev
      rw [List.all_append, Bool.and_eq_true] at hev
      let α₁ : Assignment n₁ := fun v => α ⟨n₀ + v.val, Nat.add_lt_add_left v.isLt n₀⟩
      have hs1 : F₁.eval α₁ = true := by
        refine List.all_eq_true.mpr fun c₁ hc₁ => ?_
        have hC := List.all_eq_true.mp hev.2 _ (List.mem_map_of_mem hc₁)
        obtain ⟨l', hl', hle⟩ := List.any_eq_true.mp hC
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact List.any_eq_true.mpr ⟨l, hl, hle⟩
      rw [hu₁ α₁] at hs1; cases hs1

/-! ### Unconditional Feasible Disjunction for `DAGRes` and `Res(1)` (`[propext, Quot.sound]`) -/

private def projDisjLeft {n₀ n₁ : Nat} : Clause (n₀ + n₁) → Clause n₀
  | [] => []
  | l :: ls =>
      if hv : l.var.val < n₀ then ⟨⟨l.var.val, hv⟩, l.sign⟩ :: projDisjLeft ls
      else projDisjLeft ls

private def projDisjRight {n₀ n₁ : Nat} : Clause (n₀ + n₁) → Clause n₁
  | [] => []
  | l :: ls =>
      if hv : l.var.val < n₀ then projDisjRight ls
      else ⟨⟨l.var.val - n₀, by have := l.var.isLt; omega⟩, l.sign⟩ :: projDisjRight ls

private theorem mem_projDisjLeft_iff {n₀ n₁ : Nat} {x : Lit n₀} :
    ∀ {C : Clause (n₀ + n₁)}, x ∈ projDisjLeft C ↔ liftDisjLeftLit x ∈ C
  | [] => by simp [projDisjLeft]
  | l :: ls => by
      dsimp only [projDisjLeft]
      by_cases hv : l.var.val < n₀
      · simp only [hv, ↓reduceDIte, List.mem_cons, mem_projDisjLeft_iff]
        constructor
        · rintro (rfl | h)
          · left; rcases l with ⟨⟨v, _⟩, s⟩; rfl
          · exact Or.inr h
        · rintro (h | h)
          · left; rcases x with ⟨⟨vx, hx⟩, sx⟩; rcases l with ⟨⟨vl, hl⟩, sl⟩
            dsimp only [liftDisjLeftLit] at h
            injection h with hv_eq hs_eq
            injection hv_eq with hval
            subst hval; subst hs_eq; rfl
          · exact Or.inr h
      · simp only [hv, ↓reduceDIte, List.mem_cons, mem_projDisjLeft_iff]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact absurd x.var.isLt hv
          · exact h

private theorem mem_projDisjRight_iff {n₀ n₁ : Nat} {y : Lit n₁} :
    ∀ {C : Clause (n₀ + n₁)}, y ∈ projDisjRight C ↔ liftDisjRightLit y ∈ C
  | [] => by simp [projDisjRight]
  | l :: ls => by
      dsimp only [projDisjRight]
      by_cases hv : l.var.val < n₀
      · simp only [hv, ↓reduceDIte, List.mem_cons, mem_projDisjRight_iff]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · dsimp only [liftDisjRightLit] at hv; omega
          · exact h
      · simp only [hv, ↓reduceDIte, List.mem_cons, mem_projDisjRight_iff]
        constructor
        · rintro (rfl | h)
          · left
            rcases l with ⟨⟨vl, hl⟩, sl⟩
            dsimp only at hv
            dsimp only [liftDisjRightLit]
            congr 1; apply Fin.ext; dsimp only; omega
          · exact Or.inr h
        · rintro (h | h)
          · left
            rcases y with ⟨⟨vy, hy⟩, sy⟩; rcases l with ⟨⟨vl, hl⟩, sl⟩
            dsimp only [liftDisjRightLit] at h
            injection h with hv_eq hs_eq
            injection hv_eq with hval
            subst hs_eq
            congr 1; apply Fin.ext; dsimp only; omega
          · exact Or.inr h

private theorem projDisjLeft_map_lift {n₀ n₁ : Nat} :
    ∀ c₀ : Clause n₀, projDisjLeft (n₁ := n₁) (c₀.map liftDisjLeftLit) = c₀
  | [] => rfl
  | l :: ls => by
      simp only [List.map_cons, projDisjLeft, liftDisjLeftLit,
        dite_eq_left_of_eq_true (eq_true l.var.isLt), projDisjLeft_map_lift ls]

private theorem projDisjRight_map_lift {n₀ n₁ : Nat} :
    ∀ c₁ : Clause n₁, projDisjRight (n₀ := n₀) (c₁.map liftDisjRightLit) = c₁
  | [] => rfl
  | l :: ls => by
      have hnlt : ¬ (n₀ + l.var.val < n₀) := by omega
      simp only [List.map_cons, projDisjRight, liftDisjRightLit,
        dite_eq_right_of_eq_false (eq_false hnlt), projDisjRight_map_lift ls]
      rcases l with ⟨⟨v, hv⟩, s⟩
      congr 1; congr 1; apply Fin.ext; dsimp only; omega

private inductive DisjSideWit (n₀ n₁ : Nat) where
  | left (idx : Nat) (D₀ : Clause n₀)
  | right (idx : Nat) (D₁ : Clause n₁)

private def DisjSideWit.holds {n₀ n₁ : Nat} (d₀ : List (DAGResStep n₀))
    (d₁ : List (DAGResStep n₁)) (C : Clause (n₀ + n₁)) : DisjSideWit n₀ n₁ → Prop
  | .left idx D₀ => HasStepClause d₀ idx D₀ ∧ ∀ x ∈ D₀, x ∈ projDisjLeft C
  | .right idx D₁ => HasStepClause d₁ idx D₁ ∧ ∀ y ∈ D₁, y ∈ projDisjRight C

private theorem disjSideWit_mono_left {n₀ n₁ : Nat} {d₀ d₀' : List (DAGResStep n₀)}
    {d₁ : List (DAGResStep n₁)} {C : Clause (n₀ + n₁)} {w : DisjSideWit n₀ n₁}
    (hmono : ∀ j cj, HasStepClause d₀ j cj → HasStepClause d₀' j cj)
    (hw : w.holds d₀ d₁ C) : w.holds d₀' d₁ C := by
  cases w with
  | left idx D₀ => exact ⟨hmono idx D₀ hw.1, hw.2⟩
  | right idx D₁ => exact hw

private theorem disjSideWit_mono_right {n₀ n₁ : Nat} {d₀ : List (DAGResStep n₀)}
    {d₁ d₁' : List (DAGResStep n₁)} {C : Clause (n₀ + n₁)} {w : DisjSideWit n₀ n₁}
    (hmono : ∀ j cj, HasStepClause d₁ j cj → HasStepClause d₁' j cj)
    (hw : w.holds d₀ d₁ C) : w.holds d₀ d₁' C := by
  cases w with
  | left idx D₀ => exact hw
  | right idx D₁ => exact ⟨hmono idx D₁ hw.1, hw.2⟩

private theorem dagStepsValid_snoc_local {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (steps : List (DAGResStep N)) (st : DAGResStep N),
      dagStepsValid cnf prev steps = true →
      st.isValid cnf (prev ++ steps.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (steps ++ [st]) = true
  | prev, [], st, _, hst => by simpa [dagStepsValid, List.append_nil] using hst
  | prev, a :: as, st, hv, hst => by
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨hv.1, dagStepsValid_snoc_local cnf (prev ++ [a.clause]) as st hv.2 ?_⟩
      simpa [List.append_assoc] using hst

private theorem dagStepsValid_take_local {N : Nat} (cnf : CNF N) :
    ∀ (k : Nat) (prev : List (Clause N)) (steps : List (DAGResStep N)),
      dagStepsValid cnf prev steps = true →
      dagStepsValid cnf prev (steps.take k) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | k + 1, prev, s :: ss, hv => by
      simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, dagStepsValid_take_local cnf k (prev ++ [s.clause]) ss hv.2⟩

private theorem emitAx_local {N : Nat} {cnf : CNF N} (d : List (DAGResStep N)) (c : Clause N)
    (hd : dagStepsValid cnf [] d = true) (hc : c ∈ cnf) :
    dagStepsValid cnf [] (d ++ [.axiomClause c]) = true ∧
    HasStepClause (d ++ [.axiomClause c]) d.length c ∧
    (∀ j cj, HasStepClause d j cj → HasStepClause (d ++ [.axiomClause c]) j cj) := by
  refine ⟨dagStepsValid_snoc_local cnf [] d (.axiomClause c) hd
      (by simp [DAGResStep.isValid, hc]),
    ⟨by simp, by simp [DAGResStep.clause]⟩,
    fun j cj ⟨hj, hcj⟩ => ⟨by simp; omega, by simpa [List.getElem_append_left hj] using hcj⟩⟩

private theorem emitRes_local {N : Nat} {cnf : CNF N} (d : List (DAGResStep N)) (v : Fin N)
    (iL iR : Nat) (cL cR : Clause N) (hd : dagStepsValid cnf [] d = true)
    (hL : HasStepClause d iL cL) (hR : HasStepClause d iR cR)
    (hpL : ⟨v, true⟩ ∈ cL) (hpR : ⟨v, false⟩ ∈ cR) :
    let resC := (cL.filter (· != ⟨v, true⟩)) ++ (cR.filter (· != ⟨v, false⟩))
    dagStepsValid cnf [] (d ++ [.resolve v iL iR resC]) = true ∧
    HasStepClause (d ++ [.resolve v iL iR resC]) d.length resC ∧
    (∀ j cj, HasStepClause d j cj → HasStepClause (d ++ [.resolve v iL iR resC]) j cj) := by
  dsimp only
  let resC := (cL.filter (· != ⟨v, true⟩)) ++ (cR.filter (· != ⟨v, false⟩))
  refine ⟨dagStepsValid_snoc_local cnf [] d (.resolve v iL iR resC) hd ?_,
    ⟨by simp, by simp [DAGResStep.clause]⟩,
    fun j cj ⟨hj, hcj⟩ => ⟨by simp; omega, by simpa [List.getElem_append_left hj] using hcj⟩⟩
  simp only [DAGResStep.isValid, List.nil_append, List.getElem?_map,
    List.getElem?_eq_getElem hL.1, List.getElem?_eq_getElem hR.1, Option.map_some,
    Bool.and_eq_true]
  rw [hL.2, hR.2]
  refine ⟨⟨⟨decide_eq_true hpL, decide_eq_true hpR⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun lt hlt => ?_
    by_cases he : lt = ⟨v, true⟩
    · simp [he]
    · rw [Bool.or_eq_true]; right; apply decide_eq_true
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, bne_iff_ne.mpr he⟩)
  · refine List.all_eq_true.mpr fun lt hlt => ?_
    by_cases he : lt = ⟨v, false⟩
    · simp [he]
    · rw [Bool.or_eq_true]; right; apply decide_eq_true
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, bne_iff_ne.mpr he⟩)

private theorem splitDisjSteps {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁) :
    ∀ (ss : List (DAGResStep (n₀ + n₁))) (prev : List (Clause (n₀ + n₁)))
      (d₀ : List (DAGResStep n₀)) (d₁ : List (DAGResStep n₁))
      (wits : List (DisjSideWit n₀ n₁)),
      dagStepsValid F₀ [] d₀ = true →
      dagStepsValid F₁ [] d₁ = true →
      wits.length = prev.length →
      d₀.length + d₁.length ≤ prev.length →
      (∀ (i : Nat) (hi : i < prev.length) (hiw : i < wits.length),
        (wits[i]'hiw).holds d₀ d₁ (prev[i]'hi)) →
      dagStepsValid (disjointUnionCNF F₀ F₁) prev ss = true →
      ∃ (d₀' : List (DAGResStep n₀)) (d₁' : List (DAGResStep n₁))
        (wits' : List (DisjSideWit n₀ n₁)),
        let allCl := prev ++ ss.map DAGResStep.clause
        dagStepsValid F₀ [] d₀' = true ∧
        dagStepsValid F₁ [] d₁' = true ∧
        wits'.length = allCl.length ∧
        d₀'.length + d₁'.length ≤ allCl.length ∧
        ∀ (i : Nat) (hi : i < allCl.length) (hiw : i < wits'.length),
          (wits'[i]'hiw).holds d₀' d₁' (allCl[i]'hi)
  | [], prev, d₀, d₁, wits, hd₀, hd₁, hlen, hsum, hinv, _ =>
      ⟨d₀, d₁, wits, hd₀, hd₁, by simpa using hlen, by simpa using hsum, by simpa using hinv⟩
  | st :: ss, prev, d₀, d₁, wits, hd₀, hd₁, hlen, hsum, hinv, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hstep : ∃ (d₀₁ : List (DAGResStep n₀)) (d₁₁ : List (DAGResStep n₁))
          (wNew : DisjSideWit n₀ n₁),
          dagStepsValid F₀ [] d₀₁ = true ∧
          dagStepsValid F₁ [] d₁₁ = true ∧
          d₀₁.length + d₁₁.length ≤ prev.length + 1 ∧
          (∀ j cj, HasStepClause d₀ j cj → HasStepClause d₀₁ j cj) ∧
          (∀ j cj, HasStepClause d₁ j cj → HasStepClause d₁₁ j cj) ∧
          wNew.holds d₀₁ d₁₁ st.clause := by
        cases st with
        | axiomClause C =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hv ⊢
            have hmem : C ∈ disjointUnionCNF F₀ F₁ := of_decide_eq_true hv.1
            rcases List.mem_append.mp hmem with hL | hR
            · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
              obtain ⟨hd₀', hcl₀, hm₀⟩ := emitAx_local d₀ c₀ hd₀ hc₀
              refine ⟨d₀ ++ [.axiomClause c₀], d₁, .left d₀.length c₀,
                hd₀', hd₁, by simp; omega, hm₀, fun _ _ h => h, hcl₀, ?_⟩
              rw [projDisjLeft_map_lift]
              exact fun _ h => h
            · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hR
              obtain ⟨hd₁', hcl₁, hm₁⟩ := emitAx_local d₁ c₁ hd₁ hc₁
              refine ⟨d₀, d₁ ++ [.axiomClause c₁], .right d₁.length c₁,
                hd₀, hd₁', by simp; omega, fun _ _ h => h, hm₁, hcl₁, ?_⟩
              rw [projDisjRight_map_lift]
              exact fun _ h => h
        | weaken idx C =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hv ⊢
            rcases hget : prev[idx]? with _ | C₀
            · rw [hget] at hv; cases hv.1
            · rw [hget] at hv
              obtain ⟨hidx, rfl⟩ := List.getElem?_eq_some_iff.mp hget
              have hsub : ∀ l ∈ prev[idx]'hidx, l ∈ C := fun l hl =>
                of_decide_eq_true (List.all_eq_true.mp hv.1 l hl)
              have hidxw : idx < wits.length := by omega
              have hw₀ := hinv idx hidx hidxw
              cases hwi : wits[idx]'hidxw with
              | left j D₀ =>
                  rw [hwi] at hw₀
                  refine ⟨d₀, d₁, .left j D₀, hd₀, hd₁, by omega,
                    fun _ _ h => h, fun _ _ h => h, hw₀.1, fun x hx => ?_⟩
                  exact mem_projDisjLeft_iff.mpr (hsub _ (mem_projDisjLeft_iff.mp (hw₀.2 x hx)))
              | right j D₁ =>
                  rw [hwi] at hw₀
                  refine ⟨d₀, d₁, .right j D₁, hd₀, hd₁, by omega,
                    fun _ _ h => h, fun _ _ h => h, hw₀.1, fun y hy => ?_⟩
                  exact mem_projDisjRight_iff.mpr (hsub _ (mem_projDisjRight_iff.mp (hw₀.2 y hy)))
        | resolve v iL iR C =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hv ⊢
            rcases hgL : prev[iL]? with _ | CL
            · rw [hgL] at hv; cases hv.1
            · rcases hgR : prev[iR]? with _ | CR
              · rw [hgL, hgR] at hv; cases hv.1
              · rw [hgL, hgR] at hv
                have hv1 := hv.1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hv1
                rcases hv1 with ⟨⟨⟨hpL, hpR⟩, hallL⟩, hallR⟩
                obtain ⟨hiL, rfl⟩ := List.getElem?_eq_some_iff.mp hgL
                obtain ⟨hiR, rfl⟩ := List.getElem?_eq_some_iff.mp hgR
                have hiLw : iL < wits.length := by omega
                have hiRw : iR < wits.length := by omega
                have hwL := hinv iL hiL hiLw
                have hwR := hinv iR hiR hiRw
                by_cases hvp : v.val < n₀
                · -- Pivot `v` belongs to the left (`F₀`) variable block
                  let v₀ : Fin n₀ := ⟨v.val, hvp⟩
                  cases hwLi : wits[iL]'hiLw with
                  | right jR₁ D₁ =>
                      rw [hwLi] at hwL
                      refine ⟨d₀, d₁, .right jR₁ D₁, hd₀, hd₁, by omega,
                        fun _ _ h => h, fun _ _ h => h, hwL.1, fun y hy => ?_⟩
                      have hinL := mem_projDisjRight_iff.mp (hwL.2 y hy)
                      rcases hallL _ hinL with hpiv | hC
                      · exfalso
                        have hveq := congrArg (fun z => z.var.val) hpiv
                        dsimp only [liftDisjRightLit] at hveq; omega
                      · exact mem_projDisjRight_iff.mpr hC
                  | left jL₀ DL =>
                      rw [hwLi] at hwL
                      cases hwRi : wits[iR]'hiRw with
                      | right jR₁ D₁ =>
                          rw [hwRi] at hwR
                          refine ⟨d₀, d₁, .right jR₁ D₁, hd₀, hd₁, by omega,
                            fun _ _ h => h, fun _ _ h => h, hwR.1, fun y hy => ?_⟩
                          have hinR := mem_projDisjRight_iff.mp (hwR.2 y hy)
                          rcases hallR _ hinR with hpiv | hC
                          · exfalso
                            have hveq := congrArg (fun z => z.var.val) hpiv
                            dsimp only [liftDisjRightLit] at hveq; omega
                          · exact mem_projDisjRight_iff.mpr hC
                      | left jR₀ DR =>
                          rw [hwRi] at hwR
                          by_cases hmL : (⟨v₀, true⟩ : Lit n₀) ∈ DL
                          · by_cases hmR : (⟨v₀, false⟩ : Lit n₀) ∈ DR
                            · obtain ⟨hd₀', hcl₀, hm₀⟩ :=
                                emitRes_local d₀ v₀ jL₀ jR₀ DL DR hd₀ hwL.1 hwR.1 hmL hmR
                              let resC :=
                                (DL.filter (· != ⟨v₀, true⟩)) ++ (DR.filter (· != ⟨v₀, false⟩))
                              refine ⟨d₀ ++ [.resolve v₀ jL₀ jR₀ resC], d₁, .left d₀.length resC,
                                hd₀', hd₁, by simp; omega, hm₀, fun _ _ h => h, hcl₀,
                                fun x hx => ?_⟩
                              rcases List.mem_append.mp hx with hxL | hxR
                              · obtain ⟨hxDL, hne⟩ := List.mem_filter.mp hxL
                                have hinL := mem_projDisjLeft_iff.mp (hwL.2 x hxDL)
                                rcases hallL _ hinL with hpiv | hC
                                · exfalso
                                  apply bne_iff_ne.mp hne
                                  rcases x with ⟨⟨vx, hxlt⟩, sx⟩
                                  dsimp only [liftDisjLeftLit] at hpiv
                                  injection hpiv with hve hsx
                                  have hval := congrArg Fin.val hve
                                  subst hsx
                                  congr 1; exact Fin.ext hval
                                · exact mem_projDisjLeft_iff.mpr hC
                              · obtain ⟨hxDR, hne⟩ := List.mem_filter.mp hxR
                                have hinR := mem_projDisjLeft_iff.mp (hwR.2 x hxDR)
                                rcases hallR _ hinR with hpiv | hC
                                · exfalso
                                  apply bne_iff_ne.mp hne
                                  rcases x with ⟨⟨vx, hxlt⟩, sx⟩
                                  dsimp only [liftDisjLeftLit] at hpiv
                                  injection hpiv with hve hsx
                                  have hval := congrArg Fin.val hve
                                  subst hsx
                                  congr 1; exact Fin.ext hval
                                · exact mem_projDisjLeft_iff.mpr hC
                            · refine ⟨d₀, d₁, .left jR₀ DR, hd₀, hd₁, by omega,
                                fun _ _ h => h, fun _ _ h => h, hwR.1, fun x hx => ?_⟩
                              have hinR := mem_projDisjLeft_iff.mp (hwR.2 x hx)
                              rcases hallR _ hinR with hpiv | hC
                              · exfalso
                                apply hmR
                                have hxeq : x = ⟨v₀, false⟩ := by
                                  rcases x with ⟨⟨vx, hxlt⟩, sx⟩
                                  dsimp only [liftDisjLeftLit] at hpiv
                                  injection hpiv with hve hsx
                                  have hval := congrArg Fin.val hve
                                  subst hsx
                                  congr 1; exact Fin.ext hval
                                rwa [← hxeq]
                              · exact mem_projDisjLeft_iff.mpr hC
                          · refine ⟨d₀, d₁, .left jL₀ DL, hd₀, hd₁, by omega,
                              fun _ _ h => h, fun _ _ h => h, hwL.1, fun x hx => ?_⟩
                            have hinL := mem_projDisjLeft_iff.mp (hwL.2 x hx)
                            rcases hallL _ hinL with hpiv | hC
                            · exfalso
                              apply hmL
                              have hxeq : x = ⟨v₀, true⟩ := by
                                rcases x with ⟨⟨vx, hxlt⟩, sx⟩
                                dsimp only [liftDisjLeftLit] at hpiv
                                injection hpiv with hve hsx
                                have hval := congrArg Fin.val hve
                                subst hsx
                                congr 1; exact Fin.ext hval
                              rwa [← hxeq]
                            · exact mem_projDisjLeft_iff.mpr hC
                · -- Pivot `v` belongs to the right (`F₁`) variable block
                  let v₁ : Fin n₁ := ⟨v.val - n₀, by have := v.isLt; omega⟩
                  cases hwLi : wits[iL]'hiLw with
                  | left jL₀ D₀ =>
                      rw [hwLi] at hwL
                      refine ⟨d₀, d₁, .left jL₀ D₀, hd₀, hd₁, by omega,
                        fun _ _ h => h, fun _ _ h => h, hwL.1, fun x hx => ?_⟩
                      have hinL := mem_projDisjLeft_iff.mp (hwL.2 x hx)
                      rcases hallL _ hinL with hpiv | hC
                      · exfalso
                        have hveq := congrArg (fun z => z.var.val) hpiv
                        dsimp only [liftDisjLeftLit] at hveq
                        exact hvp (hveq ▸ x.var.isLt)
                      · exact mem_projDisjLeft_iff.mpr hC
                  | right jL₁ DL =>
                      rw [hwLi] at hwL
                      cases hwRi : wits[iR]'hiRw with
                      | left jR₀ D₀ =>
                          rw [hwRi] at hwR
                          refine ⟨d₀, d₁, .left jR₀ D₀, hd₀, hd₁, by omega,
                            fun _ _ h => h, fun _ _ h => h, hwR.1, fun x hx => ?_⟩
                          have hinR := mem_projDisjLeft_iff.mp (hwR.2 x hx)
                          rcases hallR _ hinR with hpiv | hC
                          · exfalso
                            have hveq := congrArg (fun z => z.var.val) hpiv
                            dsimp only [liftDisjLeftLit] at hveq
                            exact hvp (hveq ▸ x.var.isLt)
                          · exact mem_projDisjLeft_iff.mpr hC
                      | right jR₁ DR =>
                          rw [hwRi] at hwR
                          by_cases hmL : (⟨v₁, true⟩ : Lit n₁) ∈ DL
                          · by_cases hmR : (⟨v₁, false⟩ : Lit n₁) ∈ DR
                            · obtain ⟨hd₁', hcl₁, hm₁⟩ :=
                                emitRes_local d₁ v₁ jL₁ jR₁ DL DR hd₁ hwL.1 hwR.1 hmL hmR
                              let resC :=
                                (DL.filter (· != ⟨v₁, true⟩)) ++ (DR.filter (· != ⟨v₁, false⟩))
                              refine ⟨d₀, d₁ ++ [.resolve v₁ jL₁ jR₁ resC], .right d₁.length resC,
                                hd₀, hd₁', by simp; omega, fun _ _ h => h, hm₁, hcl₁,
                                fun y hy => ?_⟩
                              rcases List.mem_append.mp hy with hyL | hyR
                              · obtain ⟨hyDL, hne⟩ := List.mem_filter.mp hyL
                                have hinL := mem_projDisjRight_iff.mp (hwL.2 y hyDL)
                                rcases hallL _ hinL with hpiv | hC
                                · exfalso
                                  apply bne_iff_ne.mp hne
                                  rcases y with ⟨⟨vy, hylt⟩, sy⟩
                                  dsimp only [liftDisjRightLit] at hpiv
                                  injection hpiv with hve hsy
                                  have hval := congrArg Fin.val hve
                                  dsimp only at hval
                                  subst hsy
                                  congr 1; apply Fin.ext; dsimp only [v₁]; omega
                                · exact mem_projDisjRight_iff.mpr hC
                              · obtain ⟨hyDR, hne⟩ := List.mem_filter.mp hyR
                                have hinR := mem_projDisjRight_iff.mp (hwR.2 y hyDR)
                                rcases hallR _ hinR with hpiv | hC
                                · exfalso
                                  apply bne_iff_ne.mp hne
                                  rcases y with ⟨⟨vy, hylt⟩, sy⟩
                                  dsimp only [liftDisjRightLit] at hpiv
                                  injection hpiv with hve hsy
                                  have hval := congrArg Fin.val hve
                                  dsimp only at hval
                                  subst hsy
                                  congr 1; apply Fin.ext; dsimp only [v₁]; omega
                                · exact mem_projDisjRight_iff.mpr hC
                            · refine ⟨d₀, d₁, .right jR₁ DR, hd₀, hd₁, by omega,
                                fun _ _ h => h, fun _ _ h => h, hwR.1, fun y hy => ?_⟩
                              have hinR := mem_projDisjRight_iff.mp (hwR.2 y hy)
                              rcases hallR _ hinR with hpiv | hC
                              · exfalso
                                apply hmR
                                have hyeq : y = ⟨v₁, false⟩ := by
                                  rcases y with ⟨⟨vy, hylt⟩, sy⟩
                                  dsimp only [liftDisjRightLit] at hpiv
                                  injection hpiv with hve hsy
                                  have hval := congrArg Fin.val hve
                                  dsimp only at hval
                                  subst hsy
                                  congr 1; apply Fin.ext; dsimp only [v₁]; omega
                                rwa [← hyeq]
                              · exact mem_projDisjRight_iff.mpr hC
                          · refine ⟨d₀, d₁, .right jL₁ DL, hd₀, hd₁, by omega,
                              fun _ _ h => h, fun _ _ h => h, hwL.1, fun y hy => ?_⟩
                            have hinL := mem_projDisjRight_iff.mp (hwL.2 y hy)
                            rcases hallL _ hinL with hpiv | hC
                            · exfalso
                              apply hmL
                              have hyeq : y = ⟨v₁, true⟩ := by
                                rcases y with ⟨⟨vy, hylt⟩, sy⟩
                                dsimp only [liftDisjRightLit] at hpiv
                                injection hpiv with hve hsy
                                have hval := congrArg Fin.val hve
                                dsimp only at hval
                                subst hsy
                                congr 1; apply Fin.ext; dsimp only [v₁]; omega
                              rwa [← hyeq]
                            · exact mem_projDisjRight_iff.mpr hC
      obtain ⟨d₀₁, d₁₁, wNew, hd₀₁, hd₁₁, hsum₁, hm₀, hm₁, hwNew⟩ := hstep
      let wits₁ := wits ++ [wNew]
      let prev₁ := prev ++ [st.clause]
      have hinv₁ : ∀ (i : Nat) (hi : i < prev₁.length) (hiw : i < wits₁.length),
          (wits₁[i]'hiw).holds d₀₁ d₁₁ (prev₁[i]'hi) := by
        intro i hi hiw
        dsimp only [wits₁, prev₁] at hi hiw ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · have hlt_w : i < wits.length := by omega
          rw [List.getElem_append_left hlt_w, List.getElem_append_left hlt]
          exact disjSideWit_mono_right hm₁ (disjSideWit_mono_left hm₀ (hinv i hlt hlt_w))
        · have heq : i = prev.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _),
            List.getElem_append_right (Nat.le_of_eq hlen)]
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
          exact hwNew
      have hrec := splitDisjSteps F₀ F₁ ss prev₁ d₀₁ d₁₁ wits₁
        hd₀₁ hd₁₁ (by dsimp only [wits₁, prev₁]; simp [hlen])
        (by dsimp only [prev₁]; simp; omega) hinv₁ hv.2
      dsimp only [wits₁, prev₁] at hrec
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hrec

private theorem prefixHasNilToProof {N : Nat} {cnf : CNF N} {d : List (DAGResStep N)} {idx : Nat}
    (hd : dagStepsValid cnf [] d = true) (hcl : HasStepClause d idx []) :
    ∃ δ : DAGResProof cnf, δ.size ≤ d.length := by
  obtain ⟨hidx, heq⟩ := hcl
  let steps' := d.take (idx + 1)
  have hlen' : steps'.length = idx + 1 := List.length_take_of_le (by omega)
  have hne' : steps' ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen'; omega
  have hlast' : (steps'.getLast hne').clause = [] := by
    rw [List.getLast_eq_getElem]
    have hpos : steps'.length - 1 = idx := by omega
    have hget : steps'[steps'.length - 1] = d[idx] := by
      dsimp only [steps']
      rw [List.getElem_take]
      congr 1
    rw [hget]
    exact heq
  exact ⟨⟨steps', dagStepsValid_take_local cnf (idx + 1) [] d hd, hne', hlast'⟩,
    by dsimp only [DAGResProof.size]; omega⟩

/-- **Unconditional Feasible Disjunction for General `DAGRes` (`[propext, Quot.sound]`):**
Every `δ : DAGResProof (disjointUnionCNF F₀ F₁)` yields either a `DAGResProof F₀` of size
`≤ δ.size` or a `DAGResProof F₁` of size `≤ δ.size`. -/
theorem dagRes_has_feasible_disjunction {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁)
    (δ : DAGResProof (disjointUnionCNF F₀ F₁)) :
    (∃ δ₀ : DAGResProof F₀, δ₀.size ≤ δ.size) ∨
    (∃ δ₁ : DAGResProof F₁, δ₁.size ≤ δ.size) := by
  obtain ⟨d₀, d₁, wits, hd₀, hd₁, hlen, hsum, hinv⟩ :=
    splitDisjSteps F₀ F₁ δ.steps [] [] [] [] rfl rfl rfl (Nat.zero_le _)
      (fun _ hi _ => by cases hi) δ.valid
  simp only [List.nil_append, List.length_map] at hlen hsum
  simp only [List.nil_append] at hinv
  have hpos : 0 < δ.steps.length := List.length_pos_of_ne_nil δ.nonempty
  let lastI := δ.steps.length - 1
  have hlt : lastI < δ.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
  let mapCl := δ.steps.map DAGResStep.clause
  have hlt_map : lastI < mapCl.length := by dsimp only [mapCl]; simp [hlt]
  have hlt_wits : lastI < wits.length := by omega
  have hlast_cl : mapCl[lastI]'hlt_map = [] := by
    dsimp only [mapCl]
    rw [List.getElem_map]
    simpa [lastI, List.getLast_eq_getElem] using δ.last_nil
  have hw := hinv lastI hlt_map hlt_wits
  change (wits[lastI]'hlt_wits).holds d₀ d₁ (mapCl[lastI]'hlt_map) at hw
  rw [hlast_cl] at hw
  cases hwi : wits[lastI]'hlt_wits with
  | left idx D₀ =>
      rw [hwi] at hw
      have hnil : D₀ = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        have := hw.2 x hx; cases this
      rw [hnil] at hw
      obtain ⟨δ₀, hsz₀⟩ := prefixHasNilToProof hd₀ hw.1
      exact Or.inl ⟨δ₀, Nat.le_trans hsz₀ (by dsimp only [DAGResProof.size]; omega)⟩
  | right idx D₁ =>
      rw [hwi] at hw
      have hnil : D₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
        have := hw.2 y hy; cases this
      rw [hnil] at hw
      obtain ⟨δ₁, hsz₁⟩ := prefixHasNilToProof hd₁ hw.1
      exact Or.inr ⟨δ₁, Nat.le_trans hsz₁ (by dsimp only [DAGResProof.size]; omega)⟩

/-- **Unconditional Polynomial-Size Feasible Disjunction for `Res(1)` (`[propext, Quot.sound]`):**
Every `π : ResKProof 1 (disjointUnionCNF F₀ F₁)` yields either a polynomial-size `Res(1)`
refutation of `F₀` or a polynomial-size `Res(1)` refutation of `F₁`. -/
theorem res1_has_feasible_disjunction {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁)
    (π : ResKProof 1 (disjointUnionCNF F₀ F₁)) :
    (∃ ρ₀ : ResKProof 1 F₀,
      ρ₀.symbolSize ≤ π.lineCount * (2 * cnfSize F₀ + 8 * n₀ + 2) + 1) ∨
    (∃ ρ₁ : ResKProof 1 F₁,
      ρ₁.symbolSize ≤ π.lineCount * (2 * cnfSize F₁ + 8 * n₁ + 2) + 1) := by
  obtain ⟨δ, hδ⟩ := res1_to_dagRes π
  rcases dagRes_has_feasible_disjunction F₀ F₁ δ with ⟨δ₀, hδ₀⟩ | ⟨δ₁, hδ₁⟩
  · refine Or.inl ⟨dagRes_to_res1_poly δ₀, ?_⟩
    calc (dagRes_to_res1_poly δ₀).symbolSize
        ≤ δ₀.size * (2 * cnfSize F₀ + 8 * n₀ + 2) + 1 := dagRes_to_res1_poly_symbolSize δ₀
      _ ≤ π.lineCount * (2 * cnfSize F₀ + 8 * n₀ + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans hδ₀ hδ)) 1
  · refine Or.inr ⟨dagRes_to_res1_poly δ₁, ?_⟩
    calc (dagRes_to_res1_poly δ₁).symbolSize
        ≤ δ₁.size * (2 * cnfSize F₁ + 8 * n₁ + 2) + 1 := dagRes_to_res1_poly_symbolSize δ₁
      _ ≤ π.lineCount * (2 * cnfSize F₁ + 8 * n₁ + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans hδ₁ hδ)) 1

/-! ### `NP`-Hardness of Weak Feasible-Disjunction Witnessing for `Res(k)` (`1 ≤ k`) -/

private def liftDisjLeftStep {n₀ n₁ : Nat} : DAGResStep n₀ → DAGResStep (n₀ + n₁)
  | .axiomClause c => .axiomClause (c.map liftDisjLeftLit)
  | .weaken idx c => .weaken idx (c.map liftDisjLeftLit)
  | .resolve v iL iR c =>
      .resolve ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n₀ n₁)⟩
        iL iR (c.map liftDisjLeftLit)

private theorem liftDisjLeftStep_clause {n₀ n₁ : Nat} (st : DAGResStep n₀) :
    (liftDisjLeftStep (n₁ := n₁) st).clause = st.clause.map liftDisjLeftLit := by
  cases st <;> rfl

private theorem liftDisjLeftLit_inj {n₀ n₁ : Nat} {a b : Lit n₀}
    (h : liftDisjLeftLit (n₁ := n₁) a = liftDisjLeftLit b) : a = b := by
  rcases a with ⟨⟨va, ha⟩, sa⟩
  rcases b with ⟨⟨vb, hb⟩, sb⟩
  dsimp only [liftDisjLeftLit] at h
  injection h with hv hs
  injection hv with hval
  subst hs
  congr 1; exact Fin.ext hval

private theorem liftDisjLeftSteps_valid {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁) :
    ∀ (steps : List (DAGResStep n₀)) (prev : List (Clause n₀)),
      dagStepsValid F₀ prev steps = true →
      dagStepsValid (disjointUnionCNF F₀ F₁) (prev.map (·.map liftDisjLeftLit))
        (steps.map liftDisjLeftStep) = true
  | [], _, _ => rfl
  | st :: rest, prev, hv => by
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ?_⟩
      · cases st with
        | axiomClause c =>
            dsimp only [liftDisjLeftStep, DAGResStep.isValid] at hv ⊢
            have hc : c ∈ F₀ := of_decide_eq_true hv.1
            exact decide_eq_true (List.mem_append_left _ (List.mem_map_of_mem hc))
        | weaken idx c =>
            dsimp only [liftDisjLeftStep, DAGResStep.isValid] at hv ⊢
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hv; cases hv.1
            · rw [hget] at hv
              obtain ⟨hidx, rfl⟩ := List.getElem?_eq_some_iff.mp hget
              rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some]
              refine List.all_eq_true.mpr fun l' hl' => ?_
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
              have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv.1 l hl)
              exact decide_eq_true (List.mem_map_of_mem hlc)
        | resolve v iL iR c =>
            dsimp only [liftDisjLeftStep, DAGResStep.isValid] at hv ⊢
            rcases hgL : prev[iL]? with _ | cL
            · rw [hgL] at hv; cases hv.1
            · rcases hgR : prev[iR]? with _ | cR
              · rw [hgL, hgR] at hv; cases hv.1
              · rw [hgL, hgR] at hv
                have hv1 := hv.1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hv1
                rcases hv1 with ⟨⟨⟨hpL, hpR⟩, hallL⟩, hallR⟩
                obtain ⟨hiL, rfl⟩ := List.getElem?_eq_some_iff.mp hgL
                obtain ⟨hiR, rfl⟩ := List.getElem?_eq_some_iff.mp hgR
                rw [List.getElem?_map, List.getElem?_eq_getElem hiL,
                  List.getElem?_map, List.getElem?_eq_getElem hiR, Option.map_some,
                  Option.map_some]
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true]
                refine ⟨⟨⟨List.mem_map_of_mem hpL, List.mem_map_of_mem hpR⟩,
                  fun l' hl' => ?_⟩, fun l' hl' => ?_⟩
                · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                  rcases hallL l hl with rfl | hlc
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map_of_mem hlc)
                · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                  rcases hallR l hl with rfl | hlc
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map_of_mem hlc)
      · have ih := liftDisjLeftSteps_valid F₀ F₁ rest (prev ++ [st.clause]) hv.2
        simpa only [List.map_append, List.map_cons, List.map_nil, liftDisjLeftStep_clause] using ih

private def liftLeftDAGRes {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁)
    (δ : DAGResProof F₀) : DAGResProof (disjointUnionCNF F₀ F₁) where
  steps := δ.steps.map liftDisjLeftStep
  valid := liftDisjLeftSteps_valid F₀ F₁ δ.steps [] δ.valid
  nonempty := fun h => δ.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_eq_getElem, List.getElem_map]
    simp only [List.length_map]
    rw [← List.getLast_eq_getElem δ.nonempty, liftDisjLeftStep_clause, δ.last_nil, List.map_nil]

private theorem cnfSize_append_local {N : Nat} :
    ∀ A B : CNF N, cnfSize (A ++ B) = cnfSize A + cnfSize B
  | [], _ => by simp [cnfSize]
  | c :: cs, B => by
      simp only [List.cons_append, cnfSize, cnfSize_append_local cs B]
      omega

private theorem cnfSize_map_clauseMap {n₀ N : Nat} (f : Lit n₀ → Lit N) :
    ∀ F : CNF n₀, cnfSize (F.map (·.map f)) = cnfSize F
  | [] => rfl
  | c :: cs => by
      simp only [List.map_cons, cnfSize, List.length_map, cnfSize_map_clauseMap f cs]

private theorem cnfSize_disjointUnionCNF {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁) :
    cnfSize (disjointUnionCNF F₀ F₁) = cnfSize F₀ + cnfSize F₁ := by
  dsimp only [disjointUnionCNF]
  rw [cnfSize_append_local, cnfSize_map_clauseMap, cnfSize_map_clauseMap]

/-- **Algorithmic Weak Feasible-Disjunction Witnessing (`WeakFeasibleDisjunctionWitness V`):**
Given `pairWord (encodeFormula Φ₀.toFormula) (encodeFormula Φ₁.toFormula)` whenever the disjoint
union `disjointUnionCNF Φ₀ Φ₁` admits a `V`-refutation `pfU`, a clocked `BinaryMachine` transducer
`prog` produces within `c * (|inp| + |pfU| + 1) ^ d` steps a selector bit `sel` and a valid
`V`-refutation of `Φ₁` (if `sel = true`) or `Φ₀` (if `sel = false`). -/
def WeakFeasibleDisjunctionWitness (V : CookReckhowVerifier) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c d : Nat),
    ∀ {n₀ n₁ : Nat} (Φ₀ : CNF n₀) (Φ₁ : CNF n₁) (pfU : BWord),
      V.accepts (encodeFormula (disjointUnionCNF Φ₀ Φ₁).toFormula) pfU = true →
      let inp := pairWord (encodeFormula Φ₀.toFormula) (encodeFormula Φ₁.toFormula)
      ∃ out : BWord,
        evalTransducer prog inp (c * (inp.length + pfU.length + 1) ^ d) = some out ∧
        let target := if (fstWord out).headD false then
          encodeFormula Φ₁.toFormula
        else
          encodeFormula Φ₀.toFormula
        V.accepts target (sndWord out) = true

private theorem garlik_union_universal_bounds (k : Nat) (hk : 1 ≤ k) :
    ∃ C_u D_u : Nat, 1 ≤ D_u ∧ ∀ (Cw : Nat) (xs : BWord),
      let w := (Cw + 1) * ((clog2BoundW xs).tail.length)
      let P := (xs.length + 2) * (w + 1)
      (pairWord (garlikReductionW k Cw xs) (garlikReductionW k Cw xs)).length ≤ C_u * P ^ D_u ∧
      (satWordBin xs = true →
        ∃ (n₀ : Nat) (F₀ : CNF n₀),
          ∃ hn : n₀ ≤ n₀ + (3 * w + k + 20),
            let F := liftCNF (n₀ + (3 * w + k + 20)) hn F₀
            let Φ := garlikRRefKCNF F w k
            garlikReductionW k Cw xs = encodeFormula Φ.toFormula ∧
            ∃ pfU : BWord, pfU.length ≤ C_u * P ^ D_u ∧
              (resKVerifier k).accepts (encodeFormula (disjointUnionCNF Φ Φ).toFormula) pfU =
                true) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨hN_p, hSdag_p, hScnf_p⟩ := gpoly_all_garlik_params k C_b D_b
  have h1 := gpoly_const (k := k) (C_csz := C_b) (D_csz := D_b) 1
  have h2N := gpoly_add hN_p hN_p
  have h2Scnf := gpoly_mul (gpoly_const 2) hScnf_p
  have hSreskU := gpoly_add
    (gpoly_mul hSdag_p
      (gpoly_add (gpoly_add (gpoly_mul (gpoly_const 2) h2Scnf) (gpoly_mul (gpoly_const 8) h2N))
        (gpoly_const 2)))
    h1
  have hpfU_p := gpoly_mul
    (gpoly_mul
      (gpoly_mul (gpoly_const 4096) (gpoly_add h2N (gpoly_const 5)))
      (gpoly_const (k + 1)))
    (gpoly_pow 2 (gpoly_add (gpoly_add hSreskU h2Scnf) h1))
  obtain ⟨C_amp, D_amp, _, h_amp⟩ := garlikReductionW_universal_bounds k hk
  obtain ⟨CpfU, DpfU, hCpfU_b⟩ := hpfU_p
  let D_u := max (max D_amp DpfU) 1
  let C_u := max (3 * C_amp + 2) CpfU
  refine ⟨C_u, D_u, Nat.le_max_right _ _, fun Cw xs => ?_⟩
  obtain ⟨n₀, F₀, kLog, _, hn₀le, hF₀len, hbc, _, hkLogW, _, _, _,
    hn_le, _, _, _, hred_eq, hsat_iff⟩ := garlikReductionW_spec k Cw xs
  have htail_eq : (clog2BoundW xs).tail.length = kLog := by
    rw [hkLogW, unary_tail_length]
  dsimp only
  rw [htail_eq]
  let w := (Cw + 1) * kLog
  let n := n₀ + (3 * w + k + 20)
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨hx_len, _⟩ := h_amp Cw xs
  rw [htail_eq] at hx_len
  constructor
  · rw [pairWord_length]
    have hDa : D_amp ≤ D_u := Nat.le_trans (Nat.le_max_left D_amp DpfU) (Nat.le_max_left _ _)
    have hx_u : (garlikReductionW k Cw xs).length ≤ C_amp * P ^ D_u :=
      Nat.le_trans hx_len (Nat.mul_le_mul_left C_amp (Nat.pow_le_pow_right hP1 hDa))
    have h1_u : 1 ≤ P ^ D_u := Nat.pow_pos hP1
    have h3 : 3 * (garlikReductionW k Cw xs).length + 1 ≤ (3 * C_amp + 2) * P ^ D_u := by
      have hd : (3 * C_amp + 2) * P ^ D_u = 3 * (C_amp * P ^ D_u) + 2 * P ^ D_u := by ring
      omega
    exact Nat.le_trans (by omega)
      (Nat.le_trans h3 (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
  · intro hsat_w
    obtain ⟨β, hβ⟩ := hsat_iff.mp hsat_w
    let r := garlikR n w k
    let B := garlikCopyCount n F.length w k
    let N := garlikVarCount n F.length w k
    let Φ := garlikRRefKCNF F w k
    obtain ⟨δ₀, hδ₀⟩ := multiCopyRef_sat_dagRes F β hβ r B k
    let δ : DAGResProof Φ := δ₀
    let δU : DAGResProof (disjointUnionCNF Φ Φ) := liftLeftDAGRes Φ Φ δ
    have hδU_sz : δU.size = δ₀.size := List.length_map _
    let piU : ResKProof k (disjointUnionCNF Φ Φ) :=
      resK_embed_le hk (dagRes_to_res1_poly δU)
    obtain ⟨pfU, hpfU_len, hpfU_acc⟩ :=
      resKVerifier_complete_cnf hk (disjointUnionCNF Φ Φ) piU
    refine ⟨n₀, F₀, hn_le, hred_eq, pfU, ?_, hpfU_acc⟩
    have hxs_le : xs.length + 1 ≤ P :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hw_le : w ≤ P :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hn_P : n ≤ (k + 24) * P := by
      have hkP : k + 20 ≤ (k + 20) * P := Nat.le_mul_of_pos_right _ hP1
      have hd : (k + 24) * P = P + 3 * P + (k + 20) * P := by ring
      dsimp only [n]; omega
    have hm_P : F.length ≤ P := by
      rw [liftCNF_length]
      exact Nat.le_trans hF₀len (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hcsz_P : cnfSize F ≤ C_b * P ^ D_b := by
      rw [cnfSize_liftCNF_eq hn_le F₀]
      have h1_enc : cnfSize F₀ ≤ (binWordToCNFW xs).length := by
        have hc := cnfSize_le_encodeCNFW_length F₀
        rw [hbc, pairWord_length]
        omega
      exact Nat.le_trans h1_enc
        (Nat.le_trans (hCb xs) (Nat.mul_le_mul_left C_b (Nat.pow_le_pow_left hxs_le D_b)))
    let S_dag := 64 * (16 ^ (k + 1)) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
      8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1)
    let S_cnf := 512 * (8 ^ (k + 1)) * (r + 1) ^ 4 * (B + 1) ^ 2 * (n + cnfSize F + k + 6) ^ 3
    have hcsΦ : cnfSize Φ ≤ S_cnf := multiCopyRefCNF_cnfSize_le F r B k
    have hcsU : cnfSize (disjointUnionCNF Φ Φ) ≤ 2 * S_cnf := by
      rw [cnfSize_disjointUnionCNF]; omega
    have hpiU_sz : piU.symbolSize ≤ S_dag * (2 * (2 * S_cnf) + 8 * (N + N) + 2) + 1 := by
      dsimp only [piU]
      rw [(resK_embed_le_size hk (dagRes_to_res1_poly δU)).2]
      calc (dagRes_to_res1_poly δU).symbolSize
          ≤ δU.size * (2 * cnfSize (disjointUnionCNF Φ Φ) + 8 * (N + N) + 2) + 1 :=
            dagRes_to_res1_poly_symbolSize δU
        _ ≤ S_dag * (2 * (2 * S_cnf) + 8 * (N + N) + 2) + 1 := by
            rw [hδU_sz]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul hδ₀ (Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcsU) _) _)) 1
    rw [Nat.add_assoc piU.symbolSize, sum_len_le_cnfSize_local] at hpfU_len
    have hM_le : piU.symbolSize + cnfSize (disjointUnionCNF Φ Φ) + 1 ≤
        (S_dag * (2 * (2 * S_cnf) + 8 * (N + N) + 2) + 1) + 2 * S_cnf + 1 := by omega
    have hstep1 : pfU.length ≤
        4096 * (N + N + 5) * (k + 1) *
          ((S_dag * (2 * (2 * S_cnf) + 8 * (N + N) + 2) + 1) + 2 * S_cnf + 1) ^ 2 :=
      Nat.le_trans hpfU_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le 2))
    have hstep2 := hCpfU_b n F.length (cnfSize F) w P hP1 hn_P hm_P hcsz_P hw_le
    have hDu : DpfU ≤ D_u := Nat.le_trans (Nat.le_max_right D_amp DpfU) (Nat.le_max_left _ _)
    exact Nat.le_trans hstep1
      (Nat.le_trans hstep2
        (Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.pow_le_pow_right hP1 hDu)))

/-- **`NP`-Hardness of Weak Feasible-Disjunction Witnessing for `Res(k)` (Binary SAT Form):**
For every `k ≥ 1`, `WeakFeasibleDisjunctionWitness (resKVerifier k)` implies
`SATCertificate.InP satWordBin`. -/
theorem weakFeasibleDisjunction_resK_implies_satWordBin_inP (k : Nat) (hk : 1 ≤ k)
    (hFD : WeakFeasibleDisjunctionWitness (resKVerifier k)) :
    SATCertificate.InP satWordBin := by
  obtain ⟨prog, c_fd, d_fd, hfd⟩ := hFD
  obtain ⟨C_u, D_u, _, h_u⟩ := garlik_union_universal_bounds k hk
  let C_tot := c_fd * (2 * C_u + 1) ^ d_fd + 1
  let D_T := (d_fd + 1) * D_u
  let C_fin := C_u + C_tot + 4
  obtain ⟨Cw, hCw_exp⟩ := garlik_exp_gt_poly_bound C_fin D_T
  let hw : BWord → BWord := fun xs => unaryMulW (unary (Cw + 1)) (clog2BoundW xs)
  let bX : BWord → BWord := fun xs => List.replicate (C_tot * ((true :: xs).length + 1) ^ D_T) true
  let bW : BWord → BWord := fun xs => List.replicate (1 * ((hw xs).tail.length + 1) ^ D_T) true
  let budW : BWord → BWord := fun xs => List.replicate ((bX xs).length * (bW xs).length) true
  let inpFn : BWord → BWord := fun xs =>
    pairWord (garlikReductionW k Cw xs) (garlikReductionW k Cw xs)
  let outRun : BWord → BWord := fun xs =>
    (evalTransducer prog (inpFn xs) ((budW xs).length + 1)).getD []
  let D_fd : BWord → Bool := fun xs =>
    checkResKProofWord k (garlikReductionW k Cw xs) (sndWord (outRun xs))
  have hhw : CorePolyTimeFn hw :=
    core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  have hbX : CorePolyTimeFn bX :=
    core_comp (core_polyBudget C_tot D_T) (core_consBit_of core_id true)
  have hbW : CorePolyTimeFn bW :=
    core_comp (core_polyBudget 1 D_T) (core_tailW_of hhw)
  have hbud : CorePolyTimeFn budW := by
    simpa only [budW, List.length_replicate] using core_unaryLenMul hbX hbW
  have hinp : CorePolyTimeFn inpFn :=
    core_pair (core_garlikReductionW k Cw) (core_garlikReductionW k Cw)
  have hout : CorePolyTimeFn outRun := core_evalTransducerBounded hbud hinp prog
  have hD_core : CorePolyTimeFn (fun xs => [D_fd xs]) :=
    (core_comp (core_checkResKProofWord k)
      (core_pair (core_garlikReductionW k Cw) (core_snd_of hout))).of_eq fun xs => by
      simp only [D_fd, fstWord_pairWord, sndWord_pairWord]
  have hD_inP : SATCertificate.InP D_fd := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_fd = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, _, _, _, _, hsat₀, hkLogW, hkLog1, _, hkLog_pow,
    hn_le, _, hn1, hr2, hred_eq, _⟩ := garlikReductionW_spec k Cw xs
  obtain ⟨hinp_len, hsat_u⟩ := h_u Cw xs
  have htail_kLog : (clog2BoundW xs).tail.length = kLog := by
    rw [hkLogW, unary_tail_length]
  rw [htail_kLog] at hinp_len hsat_u
  let w := (Cw + 1) * kLog
  let n := n₀ + (3 * w + k + 20)
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hhw_eq : hw xs = unary w := by dsimp only [hw]; rw [hkLogW, unaryMulW_eq]
  have hbud_len : (budW xs).length = C_tot * P ^ D_T := by
    dsimp only [budW, bX, bW]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhw_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  by_cases hsat : satWordBin xs = true
  · rw [hsat]
    obtain ⟨n₀', F₀', hn', hred', pfU, hpfU_len, hpfU_acc⟩ := hsat_u hsat
    let Φ' := garlikRRefKCNF (liftCNF (n₀' + (3 * w + k + 20)) hn' F₀') w k
    obtain ⟨out, hout_ev, hout_acc⟩ := hfd Φ' Φ' pfU hpfU_acc
    have hinp_eq : pairWord (encodeFormula Φ'.toFormula) (encodeFormula Φ'.toFormula) = inpFn xs := by
      dsimp only [inpFn]; rw [hred']
    rw [hinp_eq] at hout_ev
    have hP_u : 1 ≤ P ^ D_u := Nat.pow_pos hP1
    have hP_T : P ^ (D_u * d_fd) ≤ P ^ D_T := by
      dsimp only [D_T]
      rw [Nat.mul_comm D_u d_fd]
      exact Nat.pow_le_pow_right hP1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hsum_le : (inpFn xs).length + pfU.length + 1 ≤ (2 * C_u + 1) * P ^ D_u := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add hinp_len hpfU_len) hP_u
    have hbud_le : c_fd * ((inpFn xs).length + pfU.length + 1) ^ d_fd ≤ (budW xs).length + 1 := by
      have hp := Nat.pow_le_pow_left hsum_le d_fd
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left c_fd hp
      have hc1 : c_fd * ((2 * C_u + 1) ^ d_fd * P ^ (D_u * d_fd)) ≤ C_tot * P ^ D_T := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.le_succ _) hP_T
      rw [hbud_len]; omega
    have hev : evalTransducer prog (inpFn xs) ((budW xs).length + 1) = some out := by
      rw [evalTransducer_spec] at hout_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hout_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    have hrun : outRun xs = out := by dsimp only [outRun]; rw [hev]; rfl
    have htarget : (if (fstWord out).headD false then
        encodeFormula Φ'.toFormula else encodeFormula Φ'.toFormula) =
        encodeFormula Φ'.toFormula := by
      cases (fstWord out).headD false <;> rfl
    rw [htarget] at hout_acc
    dsimp only [D_fd]
    rw [hrun, hred']
    exact (resKVerifier_accepts_formula_iff k Φ'.toFormula (sndWord out)).mp hout_acc
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat
    rw [hnsat]
    by_contra hD_true
    have hD_t : D_fd xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := by
      intro h; rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hunsat : CNF.Unsatisfiable F := unsat_liftCNF_of_not_sat hn_le hunsat0
    have hchk : checkResKProofWord k (encodeFormula (garlikRRefKCNF F w k).toFormula)
        (sndWord (outRun xs)) = true := by
      simpa [D_fd, hred_eq] using hD_t
    have hacc := (resKVerifier_accepts_formula_iff k (garlikRRefKCNF F w k).toFormula
      (sndWord (outRun xs))).mpr hchk
    obtain ⟨π, hπ_sz⟩ := resKVerifier_accepts_cnf_sound hk hacc
    have hout_len : (outRun xs).length ≤ (inpFn xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [outRun]
      cases hev : evalTransducer prog (inpFn xs) ((budW xs).length + 1) with
      | none => simp
      | some out => exact evalTransducer_output_length_le hev
    have hsnd_len : (sndWord (outRun xs)).length ≤ (outRun xs).length := sndWord_length_le _
    have hP_u_T : P ^ D_u ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.le_mul_of_pos_left D_u (Nat.succ_pos _))
    have hP_T_pos : 1 ≤ P ^ D_T := Nat.pow_pos hP1
    have hpi_ub : π.symbolSize ≤ C_fin * P ^ D_T := by
      have hi_T : (inpFn xs).length ≤ C_u * P ^ D_T :=
        Nat.le_trans hinp_len (Nat.mul_le_mul_left C_u hP_u_T)
      rw [hbud_len] at hout_len
      have hdist : C_fin * P ^ D_T =
          C_u * P ^ D_T + C_tot * P ^ D_T + 4 * P ^ D_T := by
        dsimp only [C_fin]; ring
      omega
    have hexp_ub : C_fin * P ^ D_T ≤ 2 ^ w := hCw_exp xs kLog hkLog1 hkLog_pow
    have hlb : 2 ^ w < π.symbolSize := garlikRRefK_unsat_exp_lb hn1 hk hr2 F hunsat π
    omega

/-- **Garlík Feasible-Disjunction Witnessing Barrier for `Res(k)`
(`resK_no_weak_feasible_disjunction_unless_p_eq_np`):**
For every `k ≥ 1`, algorithmic weak feasible-disjunction witnessing for `resKVerifier k` implies
`P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem resK_no_weak_feasible_disjunction_unless_p_eq_np (k : Nat) (hk : 1 ≤ k)
    (hFD : WeakFeasibleDisjunctionWitness (resKVerifier k)) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp
    (weakFeasibleDisjunction_resK_implies_satWordBin_inP k hk hFD)

/-- **Canonical Disjoint `NP`-Pair & Feasible Interpolation Bridge for `resKVerifier k`:**
Instantiates Pudlák (2003) and Krajíček–Pudlák (1998) at `resKVerifier k`: weak automatability
of `Res(k)` is equivalent to polynomial-time separability of `CanonPair(Res(k))` and yields
polynomial-size monotone/circuit interpolants on `splitTwinCNF`. -/
theorem resK_weaklyAutomatable_canonPair_and_interpolation (k : Nat) :
    (WeaklyAutomatable (resKVerifier k) ↔ PolyDistinguishesCanonPair (resKVerifier k)) ∧
    (WeaklyAutomatable (resKVerifier k) →
      ∃ cI kI, ∀ {nA nB nZ : Nat}
        (split : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ) (s : Nat),
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ y, split.evalB y z = true) →
          ∃ pf, (resKVerifier k).accepts (encodeFormula (splitTwinCNF split z).toFormula) pf =
              true ∧ pf.length ≤ s) →
        ∃ I : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit nZ, I.WellFormed ∧
          I.size ≤ cI * ((encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length +
            s + 1) ^ kI ∧
          (∀ z, (∃ x, split.evalA x z = true) → I.eval z = false) ∧
          (∀ z, (∃ y, split.evalB y z = true) → I.eval z = true)) :=
  ⟨weaklyAutomatable_iff_poly_distinguisher_sat_ref (resKVerifier k),
   fun hW => weaklyAutomatable_splitTwin_interpolant hW⟩

/-- **Grand `Res(k)` Hierarchy, Feasible Disjunction, & Automatability Hardness Atlas
(`resK_hierarchy_and_automatability_atlas`):**
Unites the entire Resolution-to-Frege refinement tower with the Garlík automatability barriers:
1. **Sub-Resolution Refinements (`TreeRes ⊊_p RegularRes ⊊_p DAGRes`):** unconditional exponential
   separations on `GT_n` and `AJPU GT'_k`.
2. **Exact Base Equivalence (`DAGRes ≡_p Res(1)`):** mutual `p`-simulation between `Res(1)` and
   general `DAGRes`.
3. **Segerlind–Buss–Impagliazzo Infinite `k`-DNF Hierarchy (`Res(k) ⊊_p Res(k + 1)`):** strict
   exponential separation at every width `k ≥ 1` via `(k + 1)`-XOR lifted `E3`-ordering principles,
   plus exponential `PHP_n` lower bounds (`resK_php_exp_lower_bound`).
4. **Bounded-Depth & Unrestricted Frege Separations (`Res(k) ⊊_p AC⁰-Frege_d ⊊_p TC⁰-Frege_d`,
   `Res(k) ⊊_p Frege`):** strict domination over `Res(k)` for every `k ≥ 1` and depth `d ≥ 1`.
5. **Unconditional `DAGRes` / `Res(1)` Feasible Disjunction (`res1_has_feasible_disjunction`):**
   every `Res(1)` refutation of `disjointUnionCNF F₀ F₁` projects to a polynomial-size `Res(1)`
   refutation of `F₀` or `F₁`.
6. **Garlík `NP`-Hardness of Automating `Res(k)` (`automating_resK_is_np_hard` &
   `boundedAutomatable_resK_is_np_hard`):** for every `k ≥ 1`, automating (or boundedly automating)
   `resKVerifier k` implies `P = NP` (`SATCertificate.InP SATCertificate.satWord`).
7. **Feasible-Disjunction Witnessing Barrier (`resK_no_weak_feasible_disjunction_unless_p_eq_np`):**
   for every `k ≥ 1`, algorithmic weak feasible-disjunction witnessing for `resKVerifier k`
   implies `P = NP`. -/
theorem resK_hierarchy_and_automatability_atlas :
    -- (1) TreeRes ⊊_p RegularRes and RegularRes ⊊_p DAGRes
    ((∀ {n : Nat} {cnf : CNF n} (t : PNP.PigeonholeTreeResolution.TreeResProof cnf),
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
      (∀ c d : Nat, ∃ n : Nat, 2 ≤ n ∧
        (PNP.OrderingPrincipleSeparation.gtCNF n).Unsatisfiable ∧
        (∃ π : PNP.RegularResAndROBP.RegularResProof (PNP.OrderingPrincipleSeparation.gtCNF n),
          π.size ≤ 3 * n ^ 3 + n) ∧
        (∀ t : PNP.PigeonholeTreeResolution.TreeResProof (PNP.OrderingPrincipleSeparation.gtCNF n),
          c * (3 * n ^ 3 + n + 1) ^ d < t.tree.size))) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : PNP.RegularResAndROBP.RegularResProof cnf),
        ∃ δ : DAGResProof cnf, δ.size = π.size) ∧
      (∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
        (PNP.RegularVsDAGResolution.ajpuGtCNF k).Unsatisfiable ∧
        (∃ δ : DAGResProof (PNP.RegularVsDAGResolution.ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
        (∀ π : PNP.RegularResAndROBP.RegularResProof (PNP.RegularVsDAGResolution.ajpuGtCNF k),
          c * (300000 * k ^ 3 + 1) ^ d < π.size))) ∧
    -- (2) DAGRes ≡_p Res(1)
    (PSimulates (resKSystem 1) PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
      PSimulates PNP.BoundedDepthFregeAndInterpolation.dagResSystem (resKSystem 1)) ∧
    -- (3) Strict infinite hierarchy: ∀ k ≥ 1, Res(k) ⊊_p Res(k + 1)
    (∀ k : Nat, 1 ≤ k →
      PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
    -- (4) Strict upper separations: Res(k) ⊊_p AC⁰-Frege_d, TC⁰-Frege_d, Frege
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d →
      (PSimulates (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)) ∧
      (PSimulates (PNP.TC0Frege.tc0PKFregeSystem d) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (PNP.TC0Frege.tc0PKFregeSystem d)) ∧
      (PSimulates pkFregeSystem (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) pkFregeSystem)) ∧
    -- (5) Unconditional feasible disjunction at k = 1
    (∀ {n₀ n₁ : Nat} (F₀ : CNF n₀) (F₁ : CNF n₁)
      (π : ResKProof 1 (disjointUnionCNF F₀ F₁)),
      (∃ ρ₀ : ResKProof 1 F₀,
        ρ₀.symbolSize ≤ π.lineCount * (2 * cnfSize F₀ + 8 * n₀ + 2) + 1) ∨
      (∃ ρ₁ : ResKProof 1 F₁,
        ρ₁.symbolSize ≤ π.lineCount * (2 * cnfSize F₁ + 8 * n₁ + 2) + 1)) ∧
    -- (6) Garlík NP-hardness of automating & boundedly automating Res(k) for all k ≥ 1
    (∀ k : Nat, 1 ≤ k →
      (Automatable (resKVerifier k) → SATCertificate.InP SATCertificate.satWord) ∧
      (BoundedAutomatable (resKVerifier k) → SATCertificate.InP SATCertificate.satWord)) ∧
    -- (7) NP-hardness of weak feasible-disjunction witnessing for Res(k) for all k ≥ 1
    (∀ k : Nat, 1 ≤ k →
      WeakFeasibleDisjunctionWitness (resKVerifier k) →
      SATCertificate.InP SATCertificate.satWord) := by
  have hHier := PNP.RegularVsDAGResolution.complete_resolution_refinement_hierarchy
  refine ⟨?_, ?_, res1_p_equiv_dagRes, resK_strictly_p_dominated_by_succ,
    fun k d hk hd => ⟨resK_strictly_p_dominated_by_ac0Frege k d hk hd,
      resK_strictly_p_dominated_by_tc0Frege k d hk hd,
      resK_strictly_p_dominated_by_frege k hk⟩,
    fun F₀ F₁ π => res1_has_feasible_disjunction F₀ F₁ π,
    fun k hk => ⟨automating_resK_is_np_hard k hk, boundedAutomatable_resK_is_np_hard k hk⟩,
    resK_no_weak_feasible_disjunction_unless_p_eq_np⟩
  · refine ⟨hHier.2.1.1, fun c d => ?_⟩
    obtain ⟨n, hn2, hunsat, _, hex, hlb⟩ := hHier.2.1.2 c d
    exact ⟨n, hn2, hunsat, hex, hlb⟩
  · refine ⟨hHier.2.2.1.1, fun c d => ?_⟩
    obtain ⟨k, hk1, hunsat, _, hex, hlb⟩ := hHier.2.2.1.2 c d
    exact ⟨k, hk1, hunsat, hex, hlb⟩

end PNP.ResKAutomatabilityHardness
