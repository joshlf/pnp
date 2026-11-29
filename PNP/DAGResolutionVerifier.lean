import PNP.ProofAutomatabilityCore
import PNP.EFAutomatabilityBarrier
import PNP.DAGResolutionWidthSize
import PNP.BinarySATCodecBridge
import PNP.DAGResolutionWordCore

/-!
# Polynomial-Time General DAG Resolution Proof System (`dagResSystem` & `dagResVerifier`)

Constructs the computable `CorePolyTimeFn` proof verifier `checkDAGProofWord`, canonical CNF
formula recognizer `isCanonicalCNFWord`, linear-size RPN Tseitin verifier `checkTseitinRecsW`,
and concrete `CookReckhowSystem` / `CookReckhowVerifier` (`dagResSystem`, `dagResVerifier`) with
size-preserving canonical soundness (`dagResVerifier_accepts_cnf_sound`) and canonical completeness
(`dagResVerifier_complete_cnf`).
-/

namespace PNP.DAGResolutionVerifier

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ### Canonical CNF Word Recognizer (`CorePolyTimeFn`) -/

private def dropConst : Nat → BWord → BWord
  | 0, w => w
  | k + 1, w => (dropConst k w).tail

private theorem dropConst_length_le (k : Nat) (w : BWord) : (dropConst k w).length ≤ w.length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      dsimp only [dropConst]
      exact le_trans (by cases dropConst k w <;> simp) ih

private theorem core_dropConst (k : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => dropConst k (f x)) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact core_tailW_of ih

private def hasPrefixW : BWord → BWord → Bool
  | [], _ => true
  | b :: bs, w => (!w.isEmpty) && (w.headD false == b) && hasPrefixW bs w.tail

private theorem hasPrefixW_iff (p w : BWord) :
    hasPrefixW p w = true ↔ ∃ suf : BWord, w = p ++ suf := by
  induction p generalizing w with
  | nil => simp [hasPrefixW]
  | cons b bs ih =>
      dsimp only [hasPrefixW]
      cases w with
      | nil => simp
      | cons hd tl =>
          simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, List.tail_cons,
            Bool.true_and, Bool.and_eq_true, beq_iff_eq, ih]
          constructor
          · rintro ⟨rfl, suf, rfl⟩; exact ⟨suf, rfl⟩
          · rintro ⟨suf, h⟩; simp only [List.cons_append, List.cons.injEq] at h
            exact ⟨h.1, suf, h.2⟩

private theorem dropConst_append (p suf : BWord) :
    dropConst p.length (p ++ suf) = suf := by
  have hiter : ∀ (k : Nat) (w : BWord), dropConst k w = w.drop k := by
    intro k; induction k with
    | zero => intro w; rfl
    | succ k ih => intro w; simp [dropConst, ih]
  rw [hiter, List.drop_left]

private theorem dropConst_add_le_if_prefix {p w : BWord} (h : hasPrefixW p w = true) :
    (dropConst p.length w).length + p.length ≤ w.length := by
  obtain ⟨suf, rfl⟩ := (hasPrefixW_iff p w).mp h
  rw [dropConst_append]
  simp [Nat.add_comm]

private theorem core_hasPrefixW (p : BWord) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [hasPrefixW p (f x)]) := by
  induction p generalizing f with
  | nil => exact core_const [true]
  | cons b bs ih =>
      have hne : CorePolyTimeFn (fun x => [!(f x).isEmpty]) :=
        (core_ite (core_isNil_of hf) (core_const [false]) (core_const [true])).of_eq fun x => by
          cases (f x).isEmpty <;> rfl
      have hhd := core_eq (core_headBit_of hf) (core_const [b])
      have htl := ih (core_tailW_of hf)
      exact (core_andW (core_andW hne hhd) htl).of_eq fun x => by
        dsimp only [hasPrefixW]
        cases f x with
        | nil => rfl
        | cons hd tl => cases hd <;> cases b <;> rfl

private def canonStep (acc : BWord) : BWord :=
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
    else if hasPrefixW [true, false] rem then
      pairWord (pairWord (unary 2) (dropConst 2 rem)) (pairWord nU remN)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else if st == unary 2 then
    if hasPrefixW [false, false] rem then
      pairWord (pairWord (unary 1) (dropConst 2 rem)) (pairWord nU remN)
    else if hasPrefixW [false, true, true, false, false, true, true, true, true] rem then
      if nU.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) (dropConst 9 rem)) (pairWord nU nU.tail)
    else if hasPrefixW [false, true, true, false, false, true, false, true, true, true, true] rem then
      if nU.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) (dropConst 11 rem)) (pairWord nU nU.tail)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else if st == unary 3 then
    if rem.headD false then
      if remN.isEmpty then pairWord (pairWord (unary 5) []) (pairWord nU remN)
      else pairWord (pairWord (unary 3) rem.tail) (pairWord nU remN.tail)
    else if hasPrefixW [false, false, true] rem then
      pairWord (pairWord (unary 2) (dropConst 3 rem)) (pairWord nU remN)
    else pairWord (pairWord (unary 5) []) (pairWord nU remN)
  else pairWord (pairWord (unary 5) []) (pairWord nU remN)

/-- Computable `CorePolyTimeFn` recognizer accepting canonical CNF encodings
`encodeFormula (CNF.toFormula cnf)` and rejecting non-canonical formula words. -/
def isCanonicalCNFWord (x : BWord) : Bool :=
  let init := pairWord (pairWord (unary 0) x) (pairWord [] [])
  let res := x.foldl (fun acc _ => canonStep acc) init
  let srem := fstWord res
  fstWord srem == unary 4 && (sndWord srem).isEmpty

private theorem core_canonStep :
    CorePolyTimeFn (fun p => canonStep (fstWord (sndWord p))) := by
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
    (core_ite (core_hasPrefixW [true, false] p_rem)
      (mk (core_const (unary 2)) (core_dropConst 2 p_rem) p_nU p_remN) p_fail)
  let p_enter3_9 := core_ite (core_isNil_of p_nU) p_fail
    (mk (core_const (unary 3)) (core_dropConst 9 p_rem) p_nU (core_tailW_of p_nU))
  let p_enter3_11 := core_ite (core_isNil_of p_nU) p_fail
    (mk (core_const (unary 3)) (core_dropConst 11 p_rem) p_nU (core_tailW_of p_nU))
  let p_st2 := core_ite (core_hasPrefixW [false, false] p_rem)
    (mk (core_const (unary 1)) (core_dropConst 2 p_rem) p_nU p_remN)
    (core_ite (core_hasPrefixW [false, true, true, false, false, true, true, true, true] p_rem)
      p_enter3_9
      (core_ite (core_hasPrefixW [false, true, true, false, false, true, false, true, true, true, true] p_rem)
        p_enter3_11 p_fail))
  let p_st3 := core_ite (core_headBit_of p_rem)
    (core_ite (core_isNil_of p_remN) p_fail
      (mk (core_const (unary 3)) (core_tailW_of p_rem) p_nU (core_tailW_of p_remN)))
    (core_ite (core_hasPrefixW [false, false, true] p_rem)
      (mk (core_const (unary 2)) (core_dropConst 3 p_rem) p_nU p_remN) p_fail)
  refine (core_ite (core_isNil_of p_rem) p_acc
    (core_ite (core_eq p_st (core_const (unary 0))) p_st0
      (core_ite (core_eq p_st (core_const (unary 1))) p_st1
        (core_ite (core_eq p_st (core_const (unary 2))) p_st2
          (core_ite (core_eq p_st (core_const (unary 3))) p_st3 p_fail))))).of_eq fun p => ?_
  dsimp only [canonStep, mk, p_fail, p_st0, p_st1, p_enter3_9, p_enter3_11, p_st2, p_st3]
  cases sndWord (fstWord (fstWord (sndWord p))) with
  | nil => simp
  | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 0 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 1 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 2 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 3 <;>
      cases hd <;>
      simp

private theorem core_isCanonicalCNFWord :
    CorePolyTimeFn (fun x => [isCanonicalCNFWord x]) := by
  let p_init := core_pair (core_pair (core_const (unary 0)) core_id) (core_pair (core_const []) (core_const []))
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => canonStep acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_canonStep
  have hfold := core_loopBits_bounded core_id p_init hstep
    (fun x acc => ∃ st rem nU remN,
      acc = pairWord (pairWord st rem) (pairWord nU remN) ∧
      st.length ≤ 6 ∧ rem.length + nU.length ≤ x.length ∧ remN.length ≤ nU.length)
    48 1
    (fun x => ⟨unary 0, x, [], [], rfl, by simp [unary_length], by simp, by simp⟩)
    (fun x _ acc ⟨st, rem, nU, remN, ha, hst, hrem, hremN⟩ => by
      subst ha
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step, canonStep]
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
        | cons _ tl => exact ⟨unary 1, tl, nU, remN, rfl, by simp [unary_length], by simp at hrem ⊢; omega, hremN⟩
      · exact ⟨unary 4, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConst_add_le_if_prefix hp1
        exact ⟨unary 2, dropConst 2 rem, nU, remN, rfl, by simp [unary_length], by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConst_add_le_if_prefix hp2a
        exact ⟨unary 1, dropConst 2 rem, nU, remN, rfl, by simp [unary_length], by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConst_add_le_if_prefix hp2b
        exact ⟨unary 3, dropConst 9 rem, nU, nU.tail, rfl, by simp [unary_length], by simp at hd hrem ⊢; omega, by simp⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · have hd := dropConst_add_le_if_prefix hp2c
        exact ⟨unary 3, dropConst 11 rem, nU, nU.tail, rfl, by simp [unary_length],
          by simp at hd hrem ⊢; omega, by simp⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 3, tl, nU, remN.tail, rfl, by simp [unary_length],
              by simp at hrem ⊢; omega, le_trans (by simp) hremN⟩
      · have hd := dropConst_add_le_if_prefix hp3
        exact ⟨unary 2, dropConst 3 rem, nU, remN, rfl, by simp [unary_length], by simp at hd hrem ⊢; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩
      · exact ⟨unary 5, [], nU, remN, rfl, by simp [unary_length], by simp; omega, hremN⟩)
  let p_srem := core_fst_of hfold
  exact (core_andW (core_eq (core_fst_of p_srem) (core_const (unary 4)))
    (core_isNil_of (core_snd_of p_srem))).of_eq fun x => by
    dsimp only [isCanonicalCNFWord]

private theorem canonStep_stay (st nU remN : BWord) :
    canonStep (pairWord (pairWord st []) (pairWord nU remN)) =
      pairWord (pairWord st []) (pairWord nU remN) := by
  dsimp only [canonStep]
  simp [fstWord_pairWord, sndWord_pairWord]

private theorem canonStep_foldl_stay (bits : BWord) (st nU remN : BWord) :
    bits.foldl (fun acc _ => canonStep acc) (pairWord (pairWord st []) (pairWord nU remN)) =
      pairWord (pairWord st []) (pairWord nU remN) := by
  induction bits with
  | nil => rfl
  | cons _ bs ih => rw [List.foldl_cons, canonStep_stay, ih]

private theorem canonStep_unary_prefix (suf remN : BWord) :
    ∀ (k : Nat) (accNU : BWord) (bits : BWord),
      k + 1 ≤ bits.length →
      bits.foldl (fun acc _ => canonStep acc)
        (pairWord (pairWord (unary 0) (unary k ++ suf)) (pairWord accNU remN)) =
        (bits.drop (k + 1)).foldl (fun acc _ => canonStep acc)
          (pairWord (pairWord (unary 1) suf) (pairWord (List.replicate k true ++ accNU) remN)) := by
  intro k
  induction k with
  | zero =>
      intro accNU bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hs : canonStep (pairWord (pairWord (unary 0) (unary 0 ++ suf)) (pairWord accNU remN)) =
              pairWord (pairWord (unary 1) suf) (pairWord accNU remN) := by
            dsimp only [canonStep, unary]
            simp [fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, hs]
          rfl
  | succ k ih =>
      intro accNU bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne : (unary (k + 1) ++ suf).isEmpty = false := by simp [unary, List.replicate_succ]
          have hhd : (unary (k + 1) ++ suf).headD false = true := by simp [unary, List.replicate_succ]
          have hs : canonStep (pairWord (pairWord (unary 0) (unary (k + 1) ++ suf)) (pairWord accNU remN)) =
              pairWord (pairWord (unary 0) (unary k ++ suf)) (pairWord (true :: accNU) remN) := by
            dsimp only [canonStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, hhd]
            simp [unary, List.replicate_succ]
          rw [List.foldl_cons, hs, ih (true :: accNU) bs (by simp at hlen ⊢; omega)]
          have hrep : List.replicate k true ++ true :: accNU = List.replicate (k + 1) true ++ accNU := by
            simp [List.replicate_succ', List.append_assoc]
          rw [hrep]
          rfl

private theorem canonStep_unary_lt (suf nU : BWord) :
    ∀ (v : Nat) (remN : BWord) (_hv : v ≤ remN.length) (bits : BWord),
      v + 1 ≤ bits.length →
      bits.foldl (fun acc _ => canonStep acc)
        (pairWord (pairWord (unary 3) (unary v ++ [false, true] ++ suf)) (pairWord nU remN)) =
        (bits.drop (v + 1)).foldl (fun acc _ => canonStep acc)
          (pairWord (pairWord (unary 2) suf) (pairWord nU (remN.drop v))) := by
  intro v
  induction v with
  | zero =>
      intro remN _ bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne : (unary 0 ++ [false, true] ++ suf).isEmpty = false := by simp [unary]
          have hhd : (unary 0 ++ [false, true] ++ suf).headD false = false := by simp [unary]
          have h01 : ((unary 3 == unary 0) = false) ∧ ((unary 3 == unary 1) = false) ∧
              ((unary 3 == unary 2) = false) := by decide
          have hp : hasPrefixW [false, false, true] (unary 0 ++ [false, true] ++ suf) = true :=
            (hasPrefixW_iff _ _).mpr ⟨suf, by simp [unary]⟩
          have hd : dropConst 3 (unary 0 ++ [false, true] ++ suf) = suf := by
            simpa [unary] using dropConst_append [false, false, true] suf
          have hs : canonStep (pairWord (pairWord (unary 3) (unary 0 ++ [false, true] ++ suf))
              (pairWord nU remN)) =
              pairWord (pairWord (unary 2) suf) (pairWord nU remN) := by
            dsimp only [canonStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2.1, h01.2.2, beq_self_eq_true, hhd, hp, hd]
          rw [List.foldl_cons, hs]
          rfl
  | succ v ih =>
      intro remN hv bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne_rn : remN.isEmpty = false := by
            cases remN with | nil => simp at hv | cons _ _ => rfl
          have hne : (unary (v + 1) ++ [false, true] ++ suf).isEmpty = false := by
            simp [unary, List.replicate_succ]
          have hhd : (unary (v + 1) ++ [false, true] ++ suf).headD false = true := by
            simp [unary, List.replicate_succ]
          have h01 : ((unary 3 == unary 0) = false) ∧ ((unary 3 == unary 1) = false) ∧
              ((unary 3 == unary 2) = false) := by decide
          have hs : canonStep (pairWord (pairWord (unary 3) (unary (v + 1) ++ [false, true] ++ suf))
              (pairWord nU remN)) =
              pairWord (pairWord (unary 3) (unary v ++ [false, true] ++ suf))
                (pairWord nU remN.tail) := by
            dsimp only [canonStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2.1, h01.2.2, beq_self_eq_true, hhd, hne_rn]
            simp [unary, List.replicate_succ]
          rw [List.foldl_cons, hs]
          have hih := ih remN.tail (by cases remN with | nil => simp at hv | cons _ _ => simp at hv ⊢; omega)
            bs (by simp at hlen ⊢; omega)
          rw [hih, List.drop_tail]
          rfl

private theorem canonStep_clause_body {n : Nat} (nU : BWord) (hnU : nU.length = n)
    (c : Clause n) (suf remN : BWord) (bits : BWord)
    (hlen : (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ bits.length) :
    ∃ (bits' remN' : BWord),
      bits.length - (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ bits'.length ∧
      bits.foldl (fun acc _ => canonStep acc)
        (pairWord (pairWord (unary 2) (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++ suf))
          (pairWord nU remN)) =
        bits'.foldl (fun acc _ => canonStep acc)
          (pairWord (pairWord (unary 1) suf) (pairWord nU remN')) := by
  induction c generalizing remN bits with
  | nil =>
      cases bits with
      | nil => simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hcb : encodeBody (PigeonholeTreeResolution.Clause.toFormula ([] : Clause n)) = [false, false] := rfl
          have hne : ([false, false] ++ suf).isEmpty = false := by simp
          have h01 : ((unary 2 == unary 0) = false) ∧ ((unary 2 == unary 1) = false) := by decide
          have hp : hasPrefixW [false, false] ([false, false] ++ suf) = true :=
            (hasPrefixW_iff _ _).mpr ⟨suf, rfl⟩
          have hd : dropConst 2 ([false, false] ++ suf) = suf := dropConst_append [false, false] suf
          have hs : canonStep (pairWord (pairWord (unary 2) ([false, false] ++ suf)) (pairWord nU remN)) =
              pairWord (pairWord (unary 1) suf) (pairWord nU remN) := by
            dsimp only [canonStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2, beq_self_eq_true, hp, hd]
          refine ⟨bs, remN, by rw [hcb]; simp, ?_⟩
          rw [hcb, List.foldl_cons, hs]
  | cons lt ls ih =>
      have hcb_eq : encodeBody (PigeonholeTreeResolution.Clause.toFormula (lt :: ls)) =
          [false, true, true, false, false, true] ++ encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++
            [false, true] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) := by
        simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
          encodeBody, List.append_assoc]
      rw [hcb_eq] at hlen ⊢
      have hne_nU : nU.isEmpty = false := by
        have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) lt.var.isLt
        cases nU with | nil => simp at hnU; omega | cons _ _ => rfl
      have h01 : ((unary 2 == unary 0) = false) ∧ ((unary 2 == unary 1) = false) := by decide
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          let pref := if lt.sign then [false, true, true, false, false, true, true, true, true]
            else [false, true, true, false, false, true, false, true, true, true, true]
          have hlit_full : [false, true, true, false, false, true] ++
              encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) = pref ++ unary lt.var.val := by
            cases hsign : lt.sign <;>
              simp [pref, hsign, PigeonholeTreeResolution.Lit.toFormula, encodeBody]
          have hlit_len : (encodeBody (PigeonholeTreeResolution.Lit.toFormula lt)).length =
              (if lt.sign then 3 else 5) + (lt.var.val + 1) := by
            cases hsign : lt.sign <;>
              (simp [PigeonholeTreeResolution.Lit.toFormula, hsign, encodeBody, unary_length]; try omega)
          let tailSuf := [false, true] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf
          have hstep_full : [false, true, true, false, false, true] ++
              encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
              encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf =
              pref ++ (unary lt.var.val ++ tailSuf) := by
            simp only [tailSuf, List.append_assoc]
            rw [← List.append_assoc [false, true, true, false, false, true]
              (encodeBody (PigeonholeTreeResolution.Lit.toFormula lt)), hlit_full, List.append_assoc]
          have hs : canonStep (pairWord (pairWord (unary 2)
              ([false, true, true, false, false, true] ++
                encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
                encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf))
              (pairWord nU remN)) =
              pairWord (pairWord (unary 3) (unary lt.var.val ++ tailSuf)) (pairWord nU nU.tail) := by
            rw [hstep_full]
            cases hsign : lt.sign
            · have hne : (pref ++ (unary lt.var.val ++ tailSuf)).isEmpty = false := by
                simp [pref, hsign]
              have hf : hasPrefixW [false, false] (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixW]
              have h9 : hasPrefixW [false, true, true, false, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixW]
              have h11 : hasPrefixW [false, true, true, false, false, true, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = true :=
                (hasPrefixW_iff _ _).mpr ⟨unary lt.var.val ++ tailSuf, by simp [pref, hsign]⟩
              have hd11 : dropConst 11 (pref ++ (unary lt.var.val ++ tailSuf)) =
                  unary lt.var.val ++ tailSuf := by
                simpa [pref, hsign] using dropConst_append
                  [false, true, true, false, false, true, false, true, true, true, true]
                  (unary lt.var.val ++ tailSuf)
              dsimp only [canonStep]
              simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
                h01.1, h01.2, beq_self_eq_true, hf, h9, h11, hne_nU, hd11]
            · have hne : (pref ++ (unary lt.var.val ++ tailSuf)).isEmpty = false := by
                simp [pref, hsign]
              have hf : hasPrefixW [false, false] (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixW]
              have h9 : hasPrefixW [false, true, true, false, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = true :=
                (hasPrefixW_iff _ _).mpr ⟨unary lt.var.val ++ tailSuf, by simp [pref, hsign]⟩
              have hd9 : dropConst 9 (pref ++ (unary lt.var.val ++ tailSuf)) =
                  unary lt.var.val ++ tailSuf := by
                simpa [pref, hsign] using dropConst_append
                  [false, true, true, false, false, true, true, true, true]
                  (unary lt.var.val ++ tailSuf)
              dsimp only [canonStep]
              simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
                h01.1, h01.2, beq_self_eq_true, hf, h9, hne_nU, hd9]
          have hlen_rem : lt.var.val + 1 ≤ bs.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len] at hlen
            cases lt.sign <;> simp at hlen <;> omega
          have hvar := canonStep_unary_lt
            (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf) nU
            lt.var.val nU.tail (by simp [hnU]; have := lt.var.isLt; omega) bs hlen_rem
          have hlen_tail : (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls)).length ≤
              (bs.drop (lt.var.val + 1)).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len,
              List.length_drop] at hlen ⊢
            cases lt.sign <;> simp at hlen <;> omega
          obtain ⟨bits', remN', hlen', hres⟩ :=
            ih (nU.tail.drop lt.var.val) (bs.drop (lt.var.val + 1)) hlen_tail
          have hlen_bound : (b_hd :: bs).length -
              ([false, true, true, false, false, true] ++
                encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
                encodeBody (PigeonholeTreeResolution.Clause.toFormula ls)).length ≤ bits'.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len,
              List.length_drop] at hlen hlen' ⊢
            cases lt.sign <;> simp at hlen ⊢ <;> omega
          refine ⟨bits', remN', hlen_bound, ?_⟩
          simp only [tailSuf, List.append_assoc] at hres hs hvar ⊢
          rw [List.foldl_cons, hs, hvar, hres]

private theorem canonStep_cnf_body {n : Nat} (nU : BWord) (hnU : nU.length = n)
    (cnf : CNF n) (remN : BWord) (bits : BWord)
    (hlen : (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤ bits.length) :
    ∃ (bits' remN' : BWord), bits.foldl (fun acc _ => canonStep acc)
        (pairWord (pairWord (unary 1) (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)))
          (pairWord nU remN)) =
        bits'.foldl (fun acc _ => canonStep acc)
          (pairWord (pairWord (unary 4) []) (pairWord nU remN')) := by
  induction cnf generalizing remN bits with
  | nil =>
      cases bits with
      | nil => simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hcf : encodeBody (PigeonholeTreeResolution.CNF.toFormula ([] : CNF n)) =
              [false, true, false, false] := rfl
          have h0 : (unary 1 == unary 0) = false := by decide
          have hs : canonStep (pairWord (pairWord (unary 1) [false, true, false, false]) (pairWord nU remN)) =
              pairWord (pairWord (unary 4) []) (pairWord nU remN) := by
            dsimp only [canonStep]
            simp [fstWord_pairWord, sndWord_pairWord, h0]
          refine ⟨bs, remN, ?_⟩
          rw [hcf, List.foldl_cons, hs]
  | cons c cs ih =>
      have hce : encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)) =
          [true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
            encodeBody (PigeonholeTreeResolution.CNF.toFormula cs) := by
        simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody]
      cases bits with
      | nil => rw [hce] at hlen; simp at hlen
      | cons _ bs =>
          have hne : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))).isEmpty = false := by
            rw [hce]; simp
          have h0 : (unary 1 == unary 0) = false := by decide
          have he4 : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)) ==
              [false, true, false, false]) = false := by
            rw [hce]; simp
          have hp : hasPrefixW [true, false]
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))) = true :=
            (hasPrefixW_iff _ _).mpr ⟨_, by rw [hce, List.append_assoc]⟩
          have hd : dropConst 2 (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))) =
              encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
                encodeBody (PigeonholeTreeResolution.CNF.toFormula cs) := by
            rw [hce, List.append_assoc]
            exact dropConst_append [true, false] _
          have hs : canonStep (pairWord (pairWord (unary 1)
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)))) (pairWord nU remN)) =
              pairWord (pairWord (unary 2) (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
                encodeBody (PigeonholeTreeResolution.CNF.toFormula cs))) (pairWord nU remN) := by
            dsimp only [canonStep]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h0, beq_self_eq_true, he4, hp, hd]
          have hlen_c : (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ bs.length := by
            rw [hce] at hlen; simp at hlen; omega
          obtain ⟨bits1, remN1, hlen1, hres1⟩ :=
            canonStep_clause_body nU hnU c (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs))
              remN bs hlen_c
          have hlen_cs : (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length ≤ bits1.length := by
            rw [hce] at hlen; simp at hlen; omega
          obtain ⟨bits2, remN2, hres2⟩ := ih remN1 bits1 hlen_cs
          refine ⟨bits2, remN2, ?_⟩
          rw [List.foldl_cons, hs, hres1, hres2]

/-- Every canonical CNF encoding `encodeFormula (CNF.toFormula cnf)` is recognized by `isCanonicalCNFWord`. -/
theorem isCanonicalCNFWord_encodeCanonical {n : Nat} (cnf : CNF n) :
    isCanonicalCNFWord (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) = true := by
  dsimp only [isCanonicalCNFWord, encodeFormula]
  have h1 : n + 1 ≤ (unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length := by
    simp [unary_length]
  have hp := canonStep_unary_prefix (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf))
    [] n [] (unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)) h1
  simp only [List.append_nil] at hp
  have hlen_body : (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤
      ((unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).drop (n + 1)).length := by
    simp [unary_length]
  obtain ⟨bits', remN', hcb⟩ := canonStep_cnf_body (List.replicate n true)
    (List.length_replicate) cnf []
    ((unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).drop (n + 1)) hlen_body
  rw [hp, hcb, canonStep_foldl_stay]
  simp [fstWord_pairWord, sndWord_pairWord]

/-! ### Formula Injectivity and Computable Non-Canonical Tseitin Verifier -/

private theorem lit_toFormula_inj {n : Nat} {a b : Lit n}
    (h : PigeonholeTreeResolution.Lit.toFormula a = PigeonholeTreeResolution.Lit.toFormula b) :
    a = b := by
  cases a with | mk va sa => cases b with | mk vb sb =>
    cases sa <;> cases sb <;>
      simp [PigeonholeTreeResolution.Lit.toFormula] at h <;> subst h <;> rfl

private theorem clause_toFormula_inj {n : Nat} :
    ∀ {c₁ c₂ : Clause n},
      PigeonholeTreeResolution.Clause.toFormula c₁ = PigeonholeTreeResolution.Clause.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], l :: _ => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | l :: _, [] => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | l₁ :: r₁, l₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
      injection h with hneg
      injection hneg with hl hrest
      injection hl with hl'
      have hli := lit_toFormula_inj hl'
      injection hrest with hrest'
      have hri := clause_toFormula_inj hrest'
      subst hli; rw [hri]

private theorem cnf_toFormula_inj {n : Nat} :
    ∀ {c₁ c₂ : CNF n},
      PigeonholeTreeResolution.CNF.toFormula c₁ = PigeonholeTreeResolution.CNF.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | _ :: _, [] => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | c₁ :: r₁, c₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.CNF.toFormula] at h
      injection h with hc hr
      rw [clause_toFormula_inj hc, cnf_toFormula_inj hr]

private theorem encodeCanonical_inj {n : Nat} (cnf : CNF n) {nW cnfW : BWord}
    (hchk : checkRawCNFW nW cnfW = true)
    (heq : encodeCanonicalFormulaW nW cnfW =
      encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) :
    nW = unary n ∧ cnfW = encodeCNFW cnf := by
  obtain ⟨n', cnf', rfl, rfl⟩ := checkRawCNFW_iff.mp hchk
  rw [encodeCanonicalFormulaW_eq] at heq
  have hinj := SATCertificate.encodeFormula_injective heq
  injection hinj with hn_eq hf_heq
  subst hn_eq
  rw [cnf_toFormula_inj (eq_of_heq hf_heq)]
  exact ⟨rfl, rfl⟩

private def checkTseitinOneStep (nW prevLen prevRev rW : BWord) : Bool :=
  let bk := fstWord rW
  let ir := sndWord rW
  let bodyW := fstWord bk
  let kindW := sndWord bk
  let iLW := fstWord ir
  let iRW := sndWord ir
  let recL := getRevWord prevLen prevRev iLW
  let recR := getRevWord prevLen prevRev iRW
  (unpairWord rW).isSome && (unpairWord bk).isSome && (unpairWord ir).isSome &&
    if kindW == [false, false] then bodyW == [false, false]
    else if kindW == [true, true] then
      isUnaryWordBool iLW && isUnaryWordBool nW && decide (iLW.length < nW.length) &&
        (bodyW == [true, true, true] ++ iLW)
    else if kindW == [false, true] then
      isUnaryWordBool iLW && isUnaryWordBool prevLen && decide (iLW.length < prevLen.length) &&
        (bodyW == [false, true] ++ fstWord recL)
    else if kindW == [true, false] then
      (isUnaryWordBool iLW && isUnaryWordBool prevLen && decide (iLW.length < prevLen.length)) &&
        (isUnaryWordBool iRW && isUnaryWordBool prevLen && decide (iRW.length < prevLen.length)) &&
        (bodyW == [true, false] ++ fstWord recL ++ fstWord recR)
    else false

private theorem core_checkTseitinOneStep :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let plen := fstWord r1
      let r2 := sndWord r1
      let prev := fstWord r2
      let rW := sndWord r2
      [checkTseitinOneStep nW plen prev rW]) := by
  let p_n := core_fst
  let p_r1 := core_snd
  let p_plen := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_prev := core_fst_of p_r2
  let p_rW := core_snd_of p_r2
  let p_bk := core_fst_of p_rW
  let p_ir := core_snd_of p_rW
  let p_body := core_fst_of p_bk
  let p_kind := core_snd_of p_bk
  let p_iL := core_fst_of p_ir
  let p_iR := core_snd_of p_ir
  let p_recL := core_getRevWord_of p_plen p_prev p_iL
  let p_recR := core_getRevWord_of p_plen p_prev p_iR
  have h_hdr := core_andW (core_andW (core_unpair_isSome_of p_rW)
    (core_unpair_isSome_of p_bk)) (core_unpair_isSome_of p_ir)
  have h_f := core_eq p_body (core_const [false, false])
  have h_v := core_andW (core_unaryLT_of p_iL p_n)
    (core_eq p_body (core_append (core_const [true, true, true]) p_iL))
  have h_neg := core_andW (core_unaryLT_of p_iL p_plen)
    (core_eq p_body (core_append (core_const [false, true]) (core_fst_of p_recL)))
  have h_conj := core_andW (core_andW (core_unaryLT_of p_iL p_plen) (core_unaryLT_of p_iR p_plen))
    (core_eq p_body (core_append (core_append (core_const [true, false]) (core_fst_of p_recL))
      (core_fst_of p_recR)))
  have h_br : CorePolyTimeFn (fun u =>
      [let rW := sndWord (sndWord (sndWord u))
       let bk := fstWord rW
       let ir := sndWord rW
       let bodyW := fstWord bk
       let kindW := sndWord bk
       let iLW := fstWord ir
       let iRW := sndWord ir
       let nW := fstWord u
       let plen := fstWord (sndWord u)
       let prev := fstWord (sndWord (sndWord u))
       let recL := getRevWord plen prev iLW
       let recR := getRevWord plen prev iRW
       if kindW == [false, false] then bodyW == [false, false]
       else if kindW == [true, true] then
         isUnaryWordBool iLW && isUnaryWordBool nW && decide (iLW.length < nW.length) &&
           (bodyW == [true, true, true] ++ iLW)
       else if kindW == [false, true] then
         isUnaryWordBool iLW && isUnaryWordBool plen && decide (iLW.length < plen.length) &&
           (bodyW == [false, true] ++ fstWord recL)
       else if kindW == [true, false] then
         (isUnaryWordBool iLW && isUnaryWordBool plen && decide (iLW.length < plen.length)) &&
           (isUnaryWordBool iRW && isUnaryWordBool plen && decide (iRW.length < plen.length)) &&
           (bodyW == [true, false] ++ fstWord recL ++ fstWord recR)
       else false]) :=
    (core_ite (core_eq p_kind (core_const [false, false])) h_f
      (core_ite (core_eq p_kind (core_const [true, true])) h_v
        (core_ite (core_eq p_kind (core_const [false, true])) h_neg
          (core_ite (core_eq p_kind (core_const [true, false])) h_conj (core_const [false]))))).of_eq
      fun u => by
        dsimp only
        cases sndWord (fstWord (sndWord (sndWord (sndWord u)))) == [false, false] <;>
        cases sndWord (fstWord (sndWord (sndWord (sndWord u)))) == [true, true] <;>
        cases sndWord (fstWord (sndWord (sndWord (sndWord u)))) == [false, true] <;>
        cases sndWord (fstWord (sndWord (sndWord (sndWord u)))) == [true, false] <;>
        simp
  exact (core_andW h_hdr h_br).of_eq fun u => by
    dsimp only [checkTseitinOneStep]

private def tseitinEmitClauses (prevLen prevRev vCur rW clsRev : BWord) : BWord :=
  let kindW := sndWord (fstWord rW)
  let ir := sndWord rW
  let iLW := fstWord ir
  let vL := sndWord (getRevWord prevLen prevRev iLW)
  let vR := sndWord (getRevWord prevLen prevRev (sndWord ir))
  if kindW == [false, false] then
    pairWord (pairWord (pairWord [false] vCur) []) clsRev
  else if kindW == [true, true] then
    let c1 := pairWord (pairWord [false] vCur) (pairWord (pairWord [true] iLW) [])
    let c2 := pairWord (pairWord [true] vCur) (pairWord (pairWord [false] iLW) [])
    pairWord c2 (pairWord c1 clsRev)
  else if kindW == [false, true] then
    let c1 := pairWord (pairWord [false] vCur) (pairWord (pairWord [false] vL) [])
    let c2 := pairWord (pairWord [true] vCur) (pairWord (pairWord [true] vL) [])
    pairWord c2 (pairWord c1 clsRev)
  else if kindW == [true, false] then
    let c1 := pairWord (pairWord [false] vCur) (pairWord (pairWord [true] vL) [])
    let c2 := pairWord (pairWord [false] vCur) (pairWord (pairWord [true] vR) [])
    let c3 := pairWord (pairWord [true] vCur) (pairWord (pairWord [false] vL)
      (pairWord (pairWord [false] vR) []))
    pairWord c3 (pairWord c2 (pairWord c1 clsRev))
  else clsRev

private theorem core_tseitinEmitClauses :
    CorePolyTimeFn (fun u =>
      let plen := fstWord u
      let r1 := sndWord u
      let prev := fstWord r1
      let r2 := sndWord r1
      let vCur := fstWord r2
      let r3 := sndWord r2
      let rW := fstWord r3
      let clsRev := sndWord r3
      tseitinEmitClauses plen prev vCur rW clsRev) := by
  let p_plen := core_fst
  let p_r1 := core_snd
  let p_prev := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_v := core_fst_of p_r2
  let p_r3 := core_snd_of p_r2
  let p_rW := core_fst_of p_r3
  let p_cls := core_snd_of p_r3
  let p_kind := core_snd_of (core_fst_of p_rW)
  let p_ir := core_snd_of p_rW
  let p_iL := core_fst_of p_ir
  let p_vL := core_snd_of (core_getRevWord_of p_plen p_prev p_iL)
  let p_vR := core_snd_of (core_getRevWord_of p_plen p_prev (core_snd_of p_ir))
  let mkL (b : Bool) {f : BWord → BWord} (hf : CorePolyTimeFn f) := core_pair (core_const [b]) hf
  have h_f := core_pair (core_pair (mkL false p_v) (core_const [])) p_cls
  have h_v := core_pair (core_pair (mkL true p_v) (core_pair (mkL false p_iL) (core_const [])))
    (core_pair (core_pair (mkL false p_v) (core_pair (mkL true p_iL) (core_const []))) p_cls)
  have h_neg := core_pair (core_pair (mkL true p_v) (core_pair (mkL true p_vL) (core_const [])))
    (core_pair (core_pair (mkL false p_v) (core_pair (mkL false p_vL) (core_const []))) p_cls)
  have h_conj := core_pair (core_pair (mkL true p_v) (core_pair (mkL false p_vL)
      (core_pair (mkL false p_vR) (core_const []))))
    (core_pair (core_pair (mkL false p_v) (core_pair (mkL true p_vR) (core_const [])))
      (core_pair (core_pair (mkL false p_v) (core_pair (mkL true p_vL) (core_const []))) p_cls))
  refine (core_ite (core_eq p_kind (core_const [false, false])) h_f
    (core_ite (core_eq p_kind (core_const [true, true])) h_v
      (core_ite (core_eq p_kind (core_const [false, true])) h_neg
        (core_ite (core_eq p_kind (core_const [true, false])) h_conj p_cls)))).of_eq fun u => ?_
  dsimp only [tseitinEmitClauses, mkL]
  cases sndWord (fstWord (fstWord (sndWord (sndWord (sndWord u))))) == [false, false] <;>
  cases sndWord (fstWord (fstWord (sndWord (sndWord (sndWord u))))) == [true, true] <;>
  cases sndWord (fstWord (fstWord (sndWord (sndWord (sndWord u))))) == [false, true] <;>
  cases sndWord (fstWord (fstWord (sndWord (sndWord (sndWord u))))) == [true, false] <;>
  simp

private def tseitinLoopStep (acc nW : BWord) : BWord :=
  let g1 := fstWord acc
  let rem := fstWord g1
  if rem.isEmpty then acc
  else
    let okLen := sndWord g1
    let ok := fstWord okLen
    let plen := sndWord okLen
    let g2 := sndWord acc
    let vp := fstWord g2
    let vCur := fstWord vp
    let prev := sndWord vp
    let cls := sndWord (sndWord g2)
    let rW := fstWord rem
    let ok' := [ok == [true] && checkTseitinOneStep nW plen prev rW]
    let prev' := pairWord (pairWord (fstWord (fstWord rW)) vCur) prev
    let cls' := tseitinEmitClauses plen prev vCur rW cls
    pairWord (pairWord (sndWord rem) (pairWord ok' (true :: plen)))
      (pairWord (pairWord (true :: vCur) prev') (pairWord (fstWord (fstWord rW)) cls'))

private theorem getRevWord_length_le (plen prev idxW : BWord) :
    (getRevWord plen prev idxW).length ≤ prev.length := by
  dsimp only [getRevWord]
  refine le_trans (fstWord_length_le _) ?_
  have hf : ∀ (xs : List Bool) (a : BWord),
      (xs.foldl (fun acc b => if b then sndWord acc else acc) a).length ≤ a.length := by
    intro xs; induction xs with
    | nil => intro _; exact Nat.le_refl _
    | cons b bs ih =>
        intro a; rw [List.foldl_cons]
        cases b
        · exact ih a
        · exact le_trans (ih _) (sndWord_length_le _)
  exact hf _ _

private theorem tseitinEmitClauses_len_le (prevLen prevRev vCur rW clsRev : BWord) :
    (tseitinEmitClauses prevLen prevRev vCur rW clsRev).length ≤
      clsRev.length + 12 * vCur.length + 16 * prevRev.length + 12 * rW.length + 130 := by
  have hvL : (sndWord (getRevWord prevLen prevRev (fstWord (sndWord rW)))).length ≤ prevRev.length :=
    le_trans (sndWord_length_le _) (getRevWord_length_le _ _ _)
  have hvR : (sndWord (getRevWord prevLen prevRev (sndWord (sndWord rW)))).length ≤ prevRev.length :=
    le_trans (sndWord_length_le _) (getRevWord_length_le _ _ _)
  have hiL : (fstWord (sndWord rW)).length ≤ rW.length :=
    le_trans (fstWord_length_le _) (sndWord_length_le _)
  dsimp only [tseitinEmitClauses]
  split_ifs <;> try simp only [pairWord_length, List.length_cons, List.length_nil]
  all_goals omega

private theorem tseitinLoopStep_cons (nW st_rem_hd st_rem_tl okW plen vCur prev lastB clsRev : BWord) :
    tseitinLoopStep
      (pairWord (pairWord (pairWord st_rem_hd st_rem_tl) (pairWord okW plen))
        (pairWord (pairWord vCur prev) (pairWord lastB clsRev))) nW =
      pairWord (pairWord st_rem_tl
          (pairWord [okW == [true] && checkTseitinOneStep nW plen prev st_rem_hd]
            (true :: plen)))
        (pairWord (pairWord (true :: vCur) (pairWord (pairWord (fstWord (fstWord st_rem_hd)) vCur) prev))
          (pairWord (fstWord (fstWord st_rem_hd)) (tseitinEmitClauses plen prev vCur st_rem_hd clsRev))) := by
  dsimp only [tseitinLoopStep]
  have hne : (pairWord st_rem_hd st_rem_tl).isEmpty = false := by
    cases h : pairWord st_rem_hd st_rem_tl with
    | nil => have := congrArg List.length h; rw [pairWord_length] at this; simp at this
    | cons _ _ => rfl
  simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]

private theorem tseitinLoopStep_stay (nW okW plen vCur prev lastB clsRev : BWord) :
    tseitinLoopStep (pairWord (pairWord [] (pairWord okW plen))
      (pairWord (pairWord vCur prev) (pairWord lastB clsRev))) nW =
      pairWord (pairWord [] (pairWord okW plen))
        (pairWord (pairWord vCur prev) (pairWord lastB clsRev)) := by
  dsimp only [tseitinLoopStep]
  simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]

private def checkTseitinRecsW (x nW recListW stepsW : BWord) : Bool :=
  !recListW.isEmpty && (decodePairList recListW).isSome && isUnaryWordBool nW &&
    let init := pairWord (pairWord recListW (pairWord [true] [false]))
      (pairWord (pairWord nW []) (pairWord [] []))
    let res := recListW.foldl (fun acc _ => tseitinLoopStep acc nW) init
    let g1 := fstWord res
    let ok := fstWord (sndWord g1)
    let g2 := sndWord res
    let vCur := fstWord (fstWord g2)
    let prev := sndWord (fstWord g2)
    let lc := sndWord g2
    let lastBody := fstWord lc
    let clsRev := sndWord lc
    let topV := sndWord (fstWord prev)
    let cnfW := pairWord (pairWord (pairWord [true] topV) []) clsRev
    (ok == [true]) && (x == nW ++ lastBody) && checkDAGStepsRawClean vCur cnfW stepsW

private theorem core_checkTseitinRecsW :
    CorePolyTimeFn (fun u =>
      let x := fstWord u
      let r1 := sndWord u
      let nW := fstWord r1
      let r2 := sndWord r1
      let recListW := fstWord r2
      let stepsW := sndWord r2
      [checkTseitinRecsW x nW recListW stepsW]) := by
  let p_x := core_fst
  let p_r1 := core_snd
  let p_n := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_recs := core_fst_of p_r2
  let p_steps := core_snd_of p_r2
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u => tseitinLoopStep acc (fstWord (sndWord u))
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_nu := core_fst_of (core_snd_of p_u)
    let p_g1 := core_fst_of p_acc
    let p_rem := core_fst_of p_g1
    let p_okLen := core_snd_of p_g1
    let p_ok := core_fst_of p_okLen
    let p_plen := core_snd_of p_okLen
    let p_g2 := core_snd_of p_acc
    let p_vp := core_fst_of p_g2
    let p_vCur := core_fst_of p_vp
    let p_prev := core_snd_of p_vp
    let p_cls := core_snd_of (core_snd_of p_g2)
    let p_rW := core_fst_of p_rem
    have hchk : CorePolyTimeFn (fun p =>
        [checkTseitinOneStep (fstWord (sndWord (sndWord (sndWord p))))
          (sndWord (sndWord (fstWord (fstWord (sndWord p)))))
          (sndWord (fstWord (sndWord (fstWord (sndWord p)))))
          (fstWord (fstWord (fstWord (fstWord (sndWord p)))))]) :=
      (core_comp core_checkTseitinOneStep
        (core_pair p_nu (core_pair p_plen (core_pair p_prev p_rW)))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have hok' := core_andW (core_eq p_ok (core_const [true])) hchk
    have hcls' : CorePolyTimeFn (fun p =>
        tseitinEmitClauses (sndWord (sndWord (fstWord (fstWord (sndWord p)))))
          (sndWord (fstWord (sndWord (fstWord (sndWord p)))))
          (fstWord (fstWord (sndWord (fstWord (sndWord p)))))
          (fstWord (fstWord (fstWord (fstWord (sndWord p)))))
          (sndWord (sndWord (sndWord (fstWord (sndWord p)))))) :=
      (core_comp core_tseitinEmitClauses
        (core_pair p_plen (core_pair p_prev (core_pair p_vCur (core_pair p_rW p_cls))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord]
    let p_body := core_fst_of (core_fst_of p_rW)
    let p_next := core_pair
      (core_pair (core_snd_of p_rem) (core_pair hok' (core_consBit_of p_plen true)))
      (core_pair (core_pair (core_consBit_of p_vCur true) (core_pair (core_pair p_body p_vCur) p_prev))
        (core_pair p_body hcls'))
    exact (core_ite (core_isNil_of p_rem) p_acc p_next).of_eq fun p => by
      dsimp only [loopStep, tseitinLoopStep, p_next]
      cases fstWord (fstWord (fstWord (sndWord p))) <;> simp
  let p_init := core_pair (core_pair p_recs (core_pair (core_const [true]) (core_const [false])))
    (core_pair (core_pair p_n (core_const [])) (core_pair (core_const []) (core_const [])))
  have hfold := core_loopBits_bounded p_recs p_init hloopStep
    (fun u acc =>
      let nW := fstWord (sndWord u)
      let recsW := fstWord (sndWord (sndWord u))
      let M := nW.length + recsW.length + 20
      ∃ rem ok plen vCur prev lastB clsRev,
        acc = pairWord (pairWord rem (pairWord ok plen))
          (pairWord (pairWord vCur prev) (pairWord lastB clsRev)) ∧
        ok.length ≤ 1 ∧ rem.length ≤ recsW.length ∧
        prev.length + 4 * rem.length * M ≤ 4 * recsW.length * M ∧
        rem.length + plen.length ≤ recsW.length + 1 ∧
        rem.length + vCur.length ≤ nW.length + recsW.length ∧
        lastB.length ≤ recsW.length ∧
        clsRev.length + 96 * rem.length * (recsW.length + 1) * M ≤
          96 * recsW.length * (recsW.length + 1) * M)
    8192 3
    (fun u => ⟨fstWord (sndWord (sndWord u)), [true], [false], fstWord (sndWord u), [], [], [], rfl,
      by simp, by omega, by simp, by simp, by simp [Nat.add_comm], by simp, by simp⟩)
    (fun u _ acc ⟨rem, ok, plen, vCur, prev, lastB, clsRev, ha, hok, hrem_le, hpr, hpl, hvc, hlb, hcl⟩ => by
      subst ha
      have hu_n : (fstWord (sndWord u)).length ≤ u.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le _)
      have hu_r : (fstWord (sndWord (sndWord u))).length ≤ u.length :=
        le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
      set nW := fstWord (sndWord u)
      set recsW := fstWord (sndWord (sndWord u))
      set M := nW.length + recsW.length + 20
      have h1 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      have h_u1_3 : u.length + 1 ≤ (u.length + 1) ^ 3 := by
        calc u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (u.length + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hpr_u : prev.length ≤ 4 * recsW.length * M := Nat.le_trans (Nat.le_add_right _ _) hpr
      have hcl_u : clsRev.length ≤ 96 * recsW.length * (recsW.length + 1) * M :=
        Nat.le_trans (Nat.le_add_right _ _) hcl
      have h_p_b : 4 * recsW.length * M ≤ 80 * (u.length + 1) ^ 3 := by
        have hrm : recsW.length ≤ u.length + 1 := by omega
        have hM2 : M ≤ 20 * (u.length + 1) := by dsimp only [M]; omega
        calc 4 * recsW.length * M ≤ 4 * (u.length + 1) * (20 * (u.length + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hrm) hM2
          _ = 80 * (u.length + 1) ^ 2 := by ring
          _ ≤ 80 * (u.length + 1) ^ 3 := by
              exact Nat.mul_le_mul_left 80 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      have h_c_b : 96 * recsW.length * (recsW.length + 1) * M ≤ 1920 * (u.length + 1) ^ 3 := by
        have hrm : recsW.length ≤ u.length + 1 := by omega
        have hM2 : M ≤ 20 * (u.length + 1) := by dsimp only [M]; omega
        calc 96 * recsW.length * (recsW.length + 1) * M
              ≤ 96 * (u.length + 1) * (u.length + 1) * (20 * (u.length + 1)) := by
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 96 hrm) (by omega)) hM2
          _ = 1920 * (u.length + 1) ^ 3 := by ring
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length]
        omega
      · cases rem with
        | nil =>
            refine ⟨[], ok, plen, vCur, prev, lastB, clsRev, ?_, hok, hrem_le, hpr, hpl, hvc, hlb, hcl⟩
            dsimp only [loopStep]; exact tseitinLoopStep_stay _ _ _ _ _ _ _
        | cons b bs =>
            dsimp only [loopStep, tseitinLoopStep]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            have hp := @pairWord_decons_len_lt b bs
            have hf1 := pairWord_decons_len_le (fstWord (b :: bs))
            have hf2 := pairWord_decons_len_le (fstWord (fstWord (b :: bs)))
            have hrW_le : (fstWord (b :: bs)).length ≤ (b :: bs).length := fstWord_length_le _
            have hstep_drop : (sndWord (b :: bs)).length + 1 ≤ (b :: bs).length := by omega
            have hpr_step :
                (pairWord (pairWord (fstWord (fstWord (fstWord (b :: bs)))) vCur) prev).length ≤
                  prev.length + 4 * M := by
              simp only [pairWord_length]; dsimp only [M] at *; omega
            have hmul_pr : 4 * (sndWord (b :: bs)).length * M + 4 * M ≤ 4 * (b :: bs).length * M := by
              calc 4 * (sndWord (b :: bs)).length * M + 4 * M
                  = 4 * ((sndWord (b :: bs)).length + 1) * M := by ring
                _ ≤ 4 * (b :: bs).length * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hstep_drop)
            have hemit := tseitinEmitClauses_len_le plen prev vCur (fstWord (b :: bs)) clsRev
            have h_emit_b : 12 * vCur.length + 16 * prev.length + 12 * (fstWord (b :: bs)).length + 130 ≤
                96 * (recsW.length + 1) * M := by
              have hv_m : vCur.length ≤ M := by dsimp only [M] at *; omega
              have hr_m : (fstWord (b :: bs)).length ≤ M := by dsimp only [M] at *; omega
              have hM_20 : 20 ≤ M := by dsimp only [M]; omega
              have h_p16 : 16 * prev.length ≤ 64 * recsW.length * M := by
                calc 16 * prev.length ≤ 16 * (4 * recsW.length * M) := Nat.mul_le_mul_left 16 hpr_u
                  _ = 64 * recsW.length * M := by ring
              have h_head : 12 * vCur.length + 12 * (fstWord (b :: bs)).length + 130 ≤ 31 * M := by omega
              have h_rM : 64 * recsW.length * M ≤ 96 * recsW.length * M :=
                Nat.mul_le_mul_right M (Nat.mul_le_mul_right recsW.length (by decide))
              have h_31 : 31 * M ≤ 96 * M := Nat.mul_le_mul_right M (by decide)
              calc 12 * vCur.length + 16 * prev.length + 12 * (fstWord (b :: bs)).length + 130
                  = 16 * prev.length + (12 * vCur.length + 12 * (fstWord (b :: bs)).length + 130) := by ring
                _ ≤ 64 * recsW.length * M + 31 * M := Nat.add_le_add h_p16 h_head
                _ ≤ 96 * recsW.length * M + 96 * M := Nat.add_le_add h_rM h_31
                _ = 96 * (recsW.length + 1) * M := by ring
            have hmul_cl : 96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M +
                96 * (recsW.length + 1) * M ≤ 96 * (b :: bs).length * (recsW.length + 1) * M := by
              calc 96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M + 96 * (recsW.length + 1) * M
                  = 96 * ((sndWord (b :: bs)).length + 1) * ((recsW.length + 1) * M) := by ring
                _ ≤ 96 * (b :: bs).length * ((recsW.length + 1) * M) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 96 hstep_drop)
                _ = 96 * (b :: bs).length * (recsW.length + 1) * M := by ring
            refine ⟨sndWord (b :: bs), _, true :: plen, true :: vCur, _, _, _, rfl,
              by simp, by omega,
              by calc (pairWord (pairWord (fstWord (fstWord (fstWord (b :: bs)))) vCur) prev).length +
                        4 * (sndWord (b :: bs)).length * M
                    ≤ prev.length + 4 * M + 4 * (sndWord (b :: bs)).length * M :=
                        Nat.add_le_add_right hpr_step _
                  _ = prev.length + (4 * (sndWord (b :: bs)).length * M + 4 * M) := by ring
                  _ ≤ prev.length + 4 * (b :: bs).length * M := Nat.add_le_add_left hmul_pr _
                  _ ≤ 4 * recsW.length * M := hpr,
              by simp only [List.length_cons]; omega,
              by simp only [List.length_cons]; omega,
              by exact le_trans (fstWord_length_le _) (le_trans (fstWord_length_le _) (le_trans hrW_le hrem_le)),
              by calc (tseitinEmitClauses plen prev vCur (fstWord (b :: bs)) clsRev).length +
                        96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M
                    ≤ (clsRev.length + (12 * vCur.length + 16 * prev.length +
                        12 * (fstWord (b :: bs)).length + 130)) +
                        96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M := by
                        have := hemit; omega
                  _ ≤ (clsRev.length + 96 * (recsW.length + 1) * M) +
                        96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M :=
                        Nat.add_le_add_right (Nat.add_le_add_left h_emit_b _) _
                  _ = clsRev.length + (96 * (sndWord (b :: bs)).length * (recsW.length + 1) * M +
                        96 * (recsW.length + 1) * M) := by ring
                  _ ≤ clsRev.length + 96 * (b :: bs).length * (recsW.length + 1) * M :=
                        Nat.add_le_add_left hmul_cl _
                  _ ≤ 96 * recsW.length * (recsW.length + 1) * M := hcl⟩)
  let p_g1 := core_fst_of hfold
  let p_ok := core_fst_of (core_snd_of p_g1)
  let p_g2 := core_snd_of hfold
  let p_vCur := core_fst_of (core_fst_of p_g2)
  let p_prev := core_snd_of (core_fst_of p_g2)
  let p_lc := core_snd_of p_g2
  let p_topV := core_snd_of (core_fst_of p_prev)
  let p_cnfW := core_pair (core_pair (core_pair (core_const [true]) p_topV) (core_const []))
    (core_snd_of p_lc)
  have hne : CorePolyTimeFn (fun u => [!(fstWord (sndWord (sndWord u))).isEmpty]) :=
    (core_ite (core_isNil_of p_recs) (core_const [false]) (core_const [true])).of_eq fun u => by
      cases (fstWord (sndWord (sndWord u))).isEmpty <;> rfl
  have hpl : CorePolyTimeFn (fun u => [(decodePairList (fstWord (sndWord (sndWord u)))).isSome]) :=
    (core_isPairList_of p_recs).of_eq fun u => by
      cases decodePairList (fstWord (sndWord (sndWord u))) <;> rfl
  have hun : CorePolyTimeFn (fun u => [isUnaryWordBool (fstWord (sndWord u))]) :=
    core_comp core_isUnaryWordBool p_n
  let hdag := core_comp core_checkDAGStepsRawClean (core_pair p_vCur (core_pair p_cnfW p_steps))
  exact (core_andW (core_andW (core_andW (core_andW (core_andW hne hpl)
    hun) (core_eq p_ok (core_const [true])))
    (core_eq p_x (core_append p_n (core_fst_of p_lc)))) hdag).of_eq fun u => by
    dsimp only [checkTseitinRecsW, loopStep]
    simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_assoc]

/-! ### Soundness & Completeness of `checkTseitinRecsW` & `dagResVerifier` -/

private theorem unary_append_inj : ∀ {a b : Nat} {u v : BWord},
    unary a ++ u = unary b ++ v → a = b ∧ u = v
  | 0, 0, u, v, h => ⟨rfl, by simpa [unary] using h⟩
  | 0, b + 1, _, _, h => by simp [unary, List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [unary, List.replicate_succ] at h
  | a + 1, b + 1, u, v, h => by
      simp only [unary, List.replicate_succ, List.cons_append] at h
      obtain ⟨ha, hu⟩ := unary_append_inj (List.cons.inj h).2
      exact ⟨congrArg Nat.succ ha, hu⟩

private theorem encodeBody_append_inj {n : Nat} : ∀ (φ₁ : Formula n) {φ₂ : Formula n} {u₁ u₂ : BWord},
    encodeBody φ₁ ++ u₁ = encodeBody φ₂ ++ u₂ → φ₁ = φ₂ ∧ u₁ = u₂
  | .var v₁, .var v₂, u₁, u₂, h => by
      have hu := unary_append_inj (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
      exact ⟨congrArg Formula.var (Fin.ext hu.1), hu.2⟩
  | .falsum, .falsum, u₁, u₂, h => by simpa [encodeBody] using h
  | .neg a₁, .neg a₂, u₁, u₂, h => by
      simp only [encodeBody, List.cons_append, List.nil_append] at h
      obtain ⟨ha, hu⟩ := encodeBody_append_inj a₁ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg Formula.neg ha, hu⟩
  | .conj a₁ b₁, .conj a₂ b₂, u₁, u₂, h => by
      simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc] at h
      obtain ⟨ha, hrest⟩ := encodeBody_append_inj a₁ (List.cons.inj (List.cons.inj h).2).2
      obtain ⟨hb, hu⟩ := encodeBody_append_inj b₁ hrest
      exact ⟨congrArg₂ Formula.conj ha hb, hu⟩
  | .var _, .falsum, _, _, h | .var _, .neg _, _, _, h | .var _, .conj _ _, _, _, h
  | .falsum, .var _, _, _, h | .falsum, .neg _, _, _, h | .falsum, .conj _ _, _, _, h
  | .neg _, .var _, _, _, h | .neg _, .falsum, _, _, h | .neg _, .conj _ _, _, _, h
  | .conj _ _, .var _, _, _, h | .conj _ _, .falsum, _, _, h | .conj _ _, .neg _, _, _, h => by
      simp [encodeBody] at h

private def liftLitSucc {m : Nat} (l : Lit m) : Lit (m + 1) :=
  ⟨⟨l.var.val, Nat.lt_succ_of_lt l.var.isLt⟩, l.sign⟩

private def liftCNFSucc {m : Nat} (cnf : CNF m) : CNF (m + 1) :=
  cnf.map (List.map liftLitSucc)

private theorem encodeCNFW_liftCNFSucc {m : Nat} (cnf : CNF m) :
    encodeCNFW (liftCNFSucc cnf) = encodeCNFW cnf := by
  dsimp only [encodeCNFW, liftCNFSucc]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  dsimp only [Function.comp_def, encodeClauseW]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun l _ => rfl

private theorem evalCNF_liftCNFSucc {m : Nat} (ρ : Fin (m + 1) → Bool) (cnf : CNF m) :
    PigeonholeTreeResolution.CNF.eval (liftCNFSucc cnf) ρ =
      PigeonholeTreeResolution.CNF.eval cnf (fun i => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  simp only [liftCNFSucc, PigeonholeTreeResolution.CNF.eval, List.all_map]
  congr 1; funext c
  simp only [Function.comp_def, PigeonholeTreeResolution.Clause.eval, List.any_map]
  rfl

private def tseitinPrevList (n : Nat) : List (Formula n) → List BWord
  | [] => []
  | φ :: rest => pairWord (encodeBody φ) (unary (n + rest.length)) :: tseitinPrevList n rest

private theorem tseitinPrevList_length (n : Nat) (revF : List (Formula n)) :
    (tseitinPrevList n revF).length = revF.length := by
  induction revF with
  | nil => rfl
  | cons _ _ ih => simp [tseitinPrevList, ih]

private theorem tseitinPrevList_reverse_getElem {n : Nat} :
    ∀ (revF : List (Formula n)) (j : Nat) (hj : j < revF.length),
      (tseitinPrevList n revF).reverse[j]'(by rw [List.length_reverse, tseitinPrevList_length]; exact hj) =
        pairWord (encodeBody (revF[revF.length - 1 - j]'(by omega))) (unary (n + j))
  | [], _, hj => False.elim (by simp at hj)
  | φ :: rest, j, hj => by
      have hlen_rev : (tseitinPrevList n rest).reverse.length = rest.length := by
        simp [tseitinPrevList_length]
      by_cases hlt : j < rest.length
      · simp only [tseitinPrevList, List.reverse_cons]
        rw [List.getElem_append_left (by rw [hlen_rev]; exact hlt),
          tseitinPrevList_reverse_getElem rest j hlt]
        have hsub : (φ :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ]
      · have hjeq : j = rest.length := by simp at hj; omega
        subst hjeq
        simp only [tseitinPrevList, List.reverse_cons]
        rw [List.getElem_append_right (by rw [hlen_rev])]
        simp [hlen_rev]

private def tseitinExt {n : Nat} (α : Fin n → Bool) (revF : List (Formula n)) :
    Fin (n + revF.length) → Bool := fun i =>
  if h : i.val < n then α ⟨i.val, h⟩
  else Formula.eval (revF[revF.length - 1 - (i.val - n)]'(by omega)) α

private theorem tseitinExt_orig {n : Nat} (α : Fin n → Bool) (revF : List (Formula n))
    (i : Fin n) : tseitinExt α revF ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n _)⟩ = α i := by
  simp [tseitinExt, i.isLt]

private theorem tseitinExt_sub {n : Nat} (α : Fin n → Bool) (revF : List (Formula n))
    {j : Nat} (hj : j < revF.length) :
    tseitinExt α revF ⟨n + j, by omega⟩ =
      Formula.eval (revF[revF.length - 1 - j]'(by omega)) α := by
  have hnot : ¬n + j < n := by omega
  simp [tseitinExt, hnot]

private theorem tseitinExt_cons_lt {n : Nat} (α : Fin n → Bool) (φ : Formula n)
    (revF : List (Formula n)) (i : Fin (n + revF.length)) :
    tseitinExt α (φ :: revF) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = tseitinExt α revF i := by
  by_cases hlt : i.val < n
  · simp [tseitinExt, hlt]
  · simp only [tseitinExt, hlt, ↓reduceDIte]
    have hsub : (φ :: revF).length - 1 - (i.val - n) = (revF.length - 1 - (i.val - n)) + 1 := by
      have := i.isLt; simp; omega
    simp_rw [hsub]
    rfl

private theorem tseitinExt_cons_last {n : Nat} (α : Fin n → Bool) (φ : Formula n)
    (revF : List (Formula n)) :
    tseitinExt α (φ :: revF) ⟨n + revF.length, by simp⟩ = Formula.eval φ α := by
  have hnot : ¬n + revF.length < n := by omega
  simp [tseitinExt, hnot]

private theorem tseitin_step_sound {n : Nat} (revF : List (Formula n)) (cls : CNF (n + revF.length))
    (rW : BWord)
    (hsat : ∀ α : Fin n → Bool, PigeonholeTreeResolution.CNF.eval cls (tseitinExt α revF) = true)
    (hfor : ∀ (ρ : Fin (n + revF.length) → Bool), PigeonholeTreeResolution.CNF.eval cls ρ = true →
      ∀ j (hj : j < revF.length), ρ ⟨n + j, by omega⟩ =
        Formula.eval (revF[revF.length - 1 - j]'(by omega)) (fun i => ρ ⟨i.val, by omega⟩))
    (hchk : checkTseitinOneStep (unary n) (unary revF.length)
      (encodePairList (tseitinPrevList n revF)) rW = true) :
    ∃ (φ : Formula n) (cls' : CNF (n + (φ :: revF).length)),
      fstWord (fstWord rW) = encodeBody φ ∧
      tseitinEmitClauses (unary revF.length) (encodePairList (tseitinPrevList n revF))
        (unary (n + revF.length)) rW (encodeCNFW cls) = encodeCNFW cls' ∧
      (∀ α, PigeonholeTreeResolution.CNF.eval cls' (tseitinExt α (φ :: revF)) = true) ∧
      (∀ (ρ : Fin (n + (φ :: revF).length) → Bool), PigeonholeTreeResolution.CNF.eval cls' ρ = true →
        ∀ j (hj : j < (φ :: revF).length), ρ ⟨n + j, by omega⟩ =
          Formula.eval ((φ :: revF).get ⟨(φ :: revF).length - 1 - j,
            by simp only [List.length_cons] at hj ⊢; omega⟩)
            (fun i => ρ ⟨i.val, by omega⟩)) := by
  dsimp only [checkTseitinOneStep] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨_, _⟩, _⟩, hbr⟩
  let v : Fin (n + revF.length + 1) := ⟨n + revF.length, Nat.lt_succ_self _⟩
  let base : CNF (n + revF.length + 1) := liftCNFSucc cls
  have hbase_enc : encodeCNFW base = encodeCNFW cls := encodeCNFW_liftCNFSucc cls
  have hbase_sat : ∀ (α : Fin n → Bool) (φ0 : Formula n),
      PigeonholeTreeResolution.CNF.eval base (tseitinExt α (φ0 :: revF)) = true := fun α φ0 => by
    rw [evalCNF_liftCNFSucc]
    have heq : (fun i : Fin (n + revF.length) =>
        tseitinExt α (φ0 :: revF) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = tseitinExt α revF := by
      funext i; exact tseitinExt_cons_lt α φ0 revF i
    simpa [heq] using hsat α
  have evalCNF_cons : ∀ {m : Nat} (c : Clause m) (cs : CNF m) (ρ : Fin m → Bool),
      PigeonholeTreeResolution.CNF.eval (c :: cs) ρ =
        (PigeonholeTreeResolution.Clause.eval c ρ && PigeonholeTreeResolution.CNF.eval cs ρ) :=
    fun _ _ _ => rfl
  have encodeCNFW_cons : ∀ {m : Nat} (c : Clause m) (cs : CNF m),
      encodeCNFW (c :: cs) = pairWord (encodeClauseW c) (encodeCNFW cs) :=
    fun _ _ => rfl
  split_ifs at hbr with hkF hkV hkN hkC
  · simp only [beq_iff_eq] at hbr
    refine ⟨Formula.falsum, [⟨v, false⟩] :: base, hbr, ?_, ?_, ?_⟩
    · rw [encodeCNFW_cons, hbase_enc]
      simp only [tseitinEmitClauses, hkF, beq_self_eq_true, ↓reduceIte,
        encodeClauseW, encodeLitW, encodePairList, List.map_cons, List.map_nil, v]
    · intro α
      rw [evalCNF_cons, Bool.and_eq_true]
      refine ⟨?_, hbase_sat α Formula.falsum⟩
      simp only [PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        PigeonholeTreeResolution.Lit.eval]
      simpa [v, Formula.eval] using congrArg Bool.not (tseitinExt_cons_last α Formula.falsum revF)
    · intro ρ hρ j hj
      rw [evalCNF_cons, Bool.and_eq_true] at hρ
      have hρ_base : PigeonholeTreeResolution.CNF.eval
          cls (fun i => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := by
        rw [← evalCNF_liftCNFSucc]; exact hρ.2
      by_cases hlt : j < revF.length
      · have hi := hfor _ hρ_base j hlt
        have hsub : (Formula.falsum :: revF).length - 1 - j = (revF.length - 1 - j) + 1 := by
          simp; omega
        simp only [List.get_eq_getElem]; simp_rw [hsub]; exact hi
      · have hjeq : j = revF.length := by simp at hj; omega
        subst hjeq
        have hv_f : ρ v = false := by
          have := hρ.1
          simp only [PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            PigeonholeTreeResolution.Lit.eval] at this
          cases hvv : ρ v <;> simp_all
        simp only [List.get_eq_getElem, List.length_cons, Nat.add_sub_cancel, Nat.sub_self,
          List.getElem_cons_zero, Formula.eval]
        exact hv_f
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbr
    rcases hbr with ⟨⟨⟨hiL_u, _⟩, hlt⟩, hbody⟩
    obtain ⟨iL, hiL_w⟩ := (isUnaryWordBool_iff _).mp hiL_u
    have hiL_n : iL < n := by rw [hiL_w, unary_length, unary_length] at hlt; omega
    let xL : Fin (n + revF.length + 1) := ⟨iL, by omega⟩
    let c1 : Clause (n + revF.length + 1) := [⟨v, false⟩, ⟨xL, true⟩]
    let c2 : Clause (n + revF.length + 1) := [⟨v, true⟩, ⟨xL, false⟩]
    refine ⟨Formula.var ⟨iL, hiL_n⟩, c2 :: c1 :: base, by rw [hbody, hiL_w]; rfl, ?_, ?_, ?_⟩
    · rw [encodeCNFW_cons, encodeCNFW_cons, hbase_enc]
      have hf1 : (sndWord (fstWord rW) == [false, false]) = false := beq_false_of_ne hkF
      have hf2 : (sndWord (fstWord rW) == [true, true]) = true := beq_iff_eq.mpr hkV
      simp only [tseitinEmitClauses, hf1, hf2, ↓reduceIte, Bool.false_eq_true, hiL_w,
        encodeClauseW, encodeLitW, encodePairList, List.map_cons, List.map_nil, c1, c2, v, xL]
    · intro α
      have hv_e : tseitinExt α (Formula.var ⟨iL, hiL_n⟩ :: revF) v = α ⟨iL, hiL_n⟩ :=
        tseitinExt_cons_last α (Formula.var ⟨iL, hiL_n⟩) revF
      have hx_e : tseitinExt α (Formula.var ⟨iL, hiL_n⟩ :: revF) xL = α ⟨iL, hiL_n⟩ := by
        simpa [xL] using tseitinExt_orig α (Formula.var ⟨iL, hiL_n⟩ :: revF) ⟨iL, hiL_n⟩
      simp only [evalCNF_cons, Bool.and_eq_true]
      refine ⟨?_, ?_, hbase_sat α (Formula.var ⟨iL, hiL_n⟩)⟩
      · simp only [c2, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hx_e]
        cases α ⟨iL, hiL_n⟩ <;> simp
      · simp only [c1, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hx_e]
        cases α ⟨iL, hiL_n⟩ <;> simp
    · intro ρ hρ j hj
      simp only [evalCNF_cons, Bool.and_eq_true] at hρ
      have hρ_base : PigeonholeTreeResolution.CNF.eval
          cls (fun i => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := by
        rw [← evalCNF_liftCNFSucc]; exact hρ.2.2
      by_cases hltj : j < revF.length
      · have hi := hfor _ hρ_base j hltj
        have hsub : (Formula.var ⟨iL, hiL_n⟩ :: revF).length - 1 - j = (revF.length - 1 - j) + 1 := by
          simp; omega
        simp only [List.get_eq_getElem]; simp_rw [hsub]; exact hi
      · have hjeq : j = revF.length := by simp at hj; omega
        subst hjeq
        simp only [List.get_eq_getElem, List.length_cons, Nat.add_sub_cancel, Nat.sub_self,
          List.getElem_cons_zero, Formula.eval]
        have hc2 := hρ.1
        have hc1 := hρ.2.1
        simp only [c1, c2, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval] at hc1 hc2
        cases h1 : ρ v <;> cases h2 : ρ xL <;> simp_all [v, xL]
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbr
    rcases hbr with ⟨⟨⟨hiL_u, _⟩, hlt⟩, hbody⟩
    obtain ⟨iL, hiL_w⟩ := (isUnaryWordBool_iff _).mp hiL_u
    have hiL_k : iL < revF.length := by rw [hiL_w, unary_length, unary_length] at hlt; omega
    have hget_rw : getRevWord (unary revF.length) (encodePairList (tseitinPrevList n revF))
        (fstWord (sndWord rW)) =
        pairWord (encodeBody (revF[revF.length - 1 - iL]'(by omega))) (unary (n + iL)) := by
      have hlen_r : (tseitinPrevList n revF).reverse.length = revF.length := by
        simp [tseitinPrevList_length]
      have hgr := getRevWord_eq (xs := (tseitinPrevList n revF).reverse) (idx := iL)
        (by rw [hlen_r]; exact hiL_k)
      simp only [List.reverse_reverse, hlen_r] at hgr
      rw [hiL_w, hgr, tseitinPrevList_reverse_getElem revF iL hiL_k]
    rw [hget_rw, fstWord_pairWord] at hbody
    let φL := revF[revF.length - 1 - iL]'(by omega)
    let xL : Fin (n + revF.length + 1) := ⟨n + iL, by omega⟩
    let c1 : Clause (n + revF.length + 1) := [⟨v, false⟩, ⟨xL, false⟩]
    let c2 : Clause (n + revF.length + 1) := [⟨v, true⟩, ⟨xL, true⟩]
    refine ⟨Formula.neg φL, c2 :: c1 :: base, ?_, ?_, ?_, ?_⟩
    · rw [hbody]; rfl
    · rw [encodeCNFW_cons, encodeCNFW_cons, hbase_enc]
      have hf1 : (sndWord (fstWord rW) == [false, false]) = false := beq_false_of_ne hkF
      have hf2 : (sndWord (fstWord rW) == [true, true]) = false := beq_false_of_ne hkV
      have hf3 : (sndWord (fstWord rW) == [false, true]) = true := beq_iff_eq.mpr hkN
      simp only [tseitinEmitClauses, hf1, hf2, hf3, ↓reduceIte, Bool.false_eq_true, hget_rw,
        sndWord_pairWord, encodeClauseW, encodeLitW, encodePairList, List.map_cons, List.map_nil,
        c1, c2, v, xL]
    · intro α
      have hv_e : tseitinExt α (Formula.neg φL :: revF) v = !(Formula.eval φL α) := by
        simpa [v, Formula.eval] using tseitinExt_cons_last α (Formula.neg φL) revF
      have hx_e : tseitinExt α (Formula.neg φL :: revF) xL = Formula.eval φL α := by
        have h1 := tseitinExt_cons_lt α (Formula.neg φL) revF ⟨n + iL, by omega⟩
        have h2 := tseitinExt_sub α revF hiL_k
        simpa [xL, φL] using h1.trans h2
      simp only [evalCNF_cons, Bool.and_eq_true]
      refine ⟨?_, ?_, hbase_sat α (Formula.neg φL)⟩
      · simp only [c2, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hx_e]
        cases Formula.eval φL α <;> simp
      · simp only [c1, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hx_e]
        cases Formula.eval φL α <;> simp
    · intro ρ hρ j hj
      simp only [evalCNF_cons, Bool.and_eq_true] at hρ
      have hρ_base : PigeonholeTreeResolution.CNF.eval
          cls (fun i => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := by
        rw [← evalCNF_liftCNFSucc]; exact hρ.2.2
      by_cases hltj : j < revF.length
      · have hi := hfor _ hρ_base j hltj
        have hsub : (Formula.neg φL :: revF).length - 1 - j = (revF.length - 1 - j) + 1 := by
          simp; omega
        simp only [List.get_eq_getElem]; simp_rw [hsub]; exact hi
      · have hjeq : j = revF.length := by simp at hj; omega
        subst hjeq
        have hxL_eq : ρ xL = Formula.eval φL (fun i => ρ ⟨i.val, by omega⟩) := by
          simpa [xL, φL] using hfor _ hρ_base iL hiL_k
        simp only [List.get_eq_getElem, List.length_cons, Nat.add_sub_cancel, Nat.sub_self,
          List.getElem_cons_zero, Formula.eval, ← hxL_eq]
        have hc2 := hρ.1
        have hc1 := hρ.2.1
        simp only [c1, c2, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval] at hc1 hc2
        cases h1 : ρ v <;> cases h2 : ρ xL <;> simp_all [v, xL]
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbr
    rcases hbr with ⟨⟨⟨⟨hiL_u, _⟩, hltL⟩, ⟨⟨hiR_u, _⟩, hltR⟩⟩, hbody⟩
    obtain ⟨iL, hiL_w⟩ := (isUnaryWordBool_iff _).mp hiL_u
    obtain ⟨iR, hiR_w⟩ := (isUnaryWordBool_iff _).mp hiR_u
    have hiL_k : iL < revF.length := by rw [hiL_w, unary_length, unary_length] at hltL; omega
    have hiR_k : iR < revF.length := by rw [hiR_w, unary_length, unary_length] at hltR; omega
    have hgetL_rw : getRevWord (unary revF.length) (encodePairList (tseitinPrevList n revF))
        (fstWord (sndWord rW)) =
        pairWord (encodeBody (revF[revF.length - 1 - iL]'(by omega))) (unary (n + iL)) := by
      have hlen_r : (tseitinPrevList n revF).reverse.length = revF.length := by
        simp [tseitinPrevList_length]
      have hgr := getRevWord_eq (xs := (tseitinPrevList n revF).reverse) (idx := iL)
        (by rw [hlen_r]; exact hiL_k)
      simp only [List.reverse_reverse, hlen_r] at hgr
      rw [hiL_w, hgr, tseitinPrevList_reverse_getElem revF iL hiL_k]
    have hgetR_rw : getRevWord (unary revF.length) (encodePairList (tseitinPrevList n revF))
        (sndWord (sndWord rW)) =
        pairWord (encodeBody (revF[revF.length - 1 - iR]'(by omega))) (unary (n + iR)) := by
      have hlen_r : (tseitinPrevList n revF).reverse.length = revF.length := by
        simp [tseitinPrevList_length]
      have hgr := getRevWord_eq (xs := (tseitinPrevList n revF).reverse) (idx := iR)
        (by rw [hlen_r]; exact hiR_k)
      simp only [List.reverse_reverse, hlen_r] at hgr
      rw [hiR_w, hgr, tseitinPrevList_reverse_getElem revF iR hiR_k]
    rw [hgetL_rw, hgetR_rw, fstWord_pairWord, fstWord_pairWord] at hbody
    let φL := revF[revF.length - 1 - iL]'(by omega)
    let φR := revF[revF.length - 1 - iR]'(by omega)
    let xL : Fin (n + revF.length + 1) := ⟨n + iL, by omega⟩
    let xR : Fin (n + revF.length + 1) := ⟨n + iR, by omega⟩
    let c1 : Clause (n + revF.length + 1) := [⟨v, false⟩, ⟨xL, true⟩]
    let c2 : Clause (n + revF.length + 1) := [⟨v, false⟩, ⟨xR, true⟩]
    let c3 : Clause (n + revF.length + 1) := [⟨v, true⟩, ⟨xL, false⟩, ⟨xR, false⟩]
    refine ⟨Formula.conj φL φR, c3 :: c2 :: c1 :: base, ?_, ?_, ?_, ?_⟩
    · rw [hbody]; rfl
    · rw [encodeCNFW_cons, encodeCNFW_cons, encodeCNFW_cons, hbase_enc]
      have hf1 : (sndWord (fstWord rW) == [false, false]) = false := beq_false_of_ne hkF
      have hf2 : (sndWord (fstWord rW) == [true, true]) = false := beq_false_of_ne hkV
      have hf3 : (sndWord (fstWord rW) == [false, true]) = false := beq_false_of_ne hkN
      have hf4 : (sndWord (fstWord rW) == [true, false]) = true := beq_iff_eq.mpr hkC
      simp only [tseitinEmitClauses, hf1, hf2, hf3, hf4, ↓reduceIte, Bool.false_eq_true,
        hgetL_rw, hgetR_rw, sndWord_pairWord, encodeClauseW, encodeLitW, encodePairList,
        List.map_cons, List.map_nil, c1, c2, c3, v, xL, xR]
    · intro α
      have hv_e : tseitinExt α (Formula.conj φL φR :: revF) v =
          (Formula.eval φL α && Formula.eval φR α) := by
        simpa [v, Formula.eval] using tseitinExt_cons_last α (Formula.conj φL φR) revF
      have hxL_e : tseitinExt α (Formula.conj φL φR :: revF) xL = Formula.eval φL α := by
        have h1 := tseitinExt_cons_lt α (Formula.conj φL φR) revF ⟨n + iL, by omega⟩
        have h2 := tseitinExt_sub α revF hiL_k
        simpa [xL, φL] using h1.trans h2
      have hxR_e : tseitinExt α (Formula.conj φL φR :: revF) xR = Formula.eval φR α := by
        have h1 := tseitinExt_cons_lt α (Formula.conj φL φR) revF ⟨n + iR, by omega⟩
        have h2 := tseitinExt_sub α revF hiR_k
        simpa [xR, φR] using h1.trans h2
      simp only [evalCNF_cons, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_, hbase_sat α (Formula.conj φL φR)⟩
      · simp only [c3, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hxL_e, hxR_e]
        cases Formula.eval φL α <;> cases Formula.eval φR α <;> simp
      · simp only [c2, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hxR_e]
        cases Formula.eval φL α <;> cases Formula.eval φR α <;> simp
      · simp only [c1, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval, hv_e, hxL_e]
        cases Formula.eval φL α <;> cases Formula.eval φR α <;> simp
    · intro ρ hρ j hj
      simp only [evalCNF_cons, Bool.and_eq_true] at hρ
      have hρ_base : PigeonholeTreeResolution.CNF.eval
          cls (fun i => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := by
        rw [← evalCNF_liftCNFSucc]; exact hρ.2.2.2
      by_cases hltj : j < revF.length
      · have hi := hfor _ hρ_base j hltj
        have hsub : (Formula.conj φL φR :: revF).length - 1 - j = (revF.length - 1 - j) + 1 := by
          simp; omega
        simp only [List.get_eq_getElem]; simp_rw [hsub]; exact hi
      · have hjeq : j = revF.length := by simp at hj; omega
        subst hjeq
        have hxL_eq : ρ xL = Formula.eval φL (fun i => ρ ⟨i.val, by omega⟩) := by
          simpa [xL, φL] using hfor _ hρ_base iL hiL_k
        have hxR_eq : ρ xR = Formula.eval φR (fun i => ρ ⟨i.val, by omega⟩) := by
          simpa [xR, φR] using hfor _ hρ_base iR hiR_k
        simp only [List.get_eq_getElem, List.length_cons, Nat.add_sub_cancel, Nat.sub_self,
          List.getElem_cons_zero, Formula.eval, ← hxL_eq, ← hxR_eq]
        have hc3 := hρ.1
        have hc2 := hρ.2.1
        have hc1 := hρ.2.2.1
        simp only [c1, c2, c3, PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil,
          Bool.or_false, PigeonholeTreeResolution.Lit.eval] at hc1 hc2 hc3
        cases h1 : ρ v <;> cases h2 : ρ xL <;> cases h3 : ρ xR <;> simp_all [v, xL, xR]

private theorem tseitinLoop_false_preserve (nW : BWord) :
    ∀ (bits rem plen vCur prev lastB clsRev : BWord),
      fstWord (sndWord (fstWord (bits.foldl (fun acc _ => tseitinLoopStep acc nW)
        (pairWord (pairWord rem (pairWord [false] plen))
          (pairWord (pairWord vCur prev) (pairWord lastB clsRev)))))) = [false]
  | [], rem, plen, vCur, prev, lastB, clsRev => by
      simp [fstWord_pairWord, sndWord_pairWord]
  | _ :: bs, [], plen, vCur, prev, lastB, clsRev => by
      rw [List.foldl_cons, tseitinLoopStep_stay]
      exact tseitinLoop_false_preserve nW bs [] plen vCur prev lastB clsRev
  | _ :: bs, b :: rem, plen, vCur, prev, lastB, clsRev => by
      have hne : (b :: rem).isEmpty = false := rfl
      have hstep : tseitinLoopStep
          (pairWord (pairWord (b :: rem) (pairWord [false] plen))
            (pairWord (pairWord vCur prev) (pairWord lastB clsRev))) nW =
          pairWord (pairWord (sndWord (b :: rem)) (pairWord [false] (true :: plen)))
            (pairWord (pairWord (true :: vCur)
              (pairWord (pairWord (fstWord (fstWord (fstWord (b :: rem)))) vCur) prev))
              (pairWord (fstWord (fstWord (fstWord (b :: rem))))
                (tseitinEmitClauses plen prev vCur (fstWord (b :: rem)) clsRev))) := by
        dsimp only [tseitinLoopStep]
        simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]
        have hf : ([false] == [true]) = false := rfl
        simp [hf]
      rw [List.foldl_cons, hstep]
      exact tseitinLoop_false_preserve nW bs (sndWord (b :: rem)) (true :: plen) _ _ _ _

private theorem tseitinLoopStep_cons_raw (rW remW ok plen vCur prev lastB clsRev nW : BWord)
    (hne : (pairWord rW remW).isEmpty = false) :
    tseitinLoopStep (pairWord (pairWord (pairWord rW remW) (pairWord ok plen))
      (pairWord (pairWord vCur prev) (pairWord lastB clsRev))) nW =
      pairWord (pairWord remW (pairWord [ok == [true] && checkTseitinOneStep nW plen prev rW] (true :: plen)))
        (pairWord (pairWord (true :: vCur) (pairWord (pairWord (fstWord (fstWord rW)) vCur) prev))
          (pairWord (fstWord (fstWord rW)) (tseitinEmitClauses plen prev vCur rW clsRev))) := by
  dsimp only [tseitinLoopStep]
  simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]

private theorem tseitinLoop_sound {n : Nat} :
    ∀ (bits : BWord) (remWs : List BWord) (revF : List (Formula n))
      (cls : CNF (n + revF.length)),
      remWs.length ≤ bits.length →
      remWs ≠ [] →
      (∀ α, PigeonholeTreeResolution.CNF.eval cls (tseitinExt α revF) = true) →
      (∀ (ρ : Fin (n + revF.length) → Bool), PigeonholeTreeResolution.CNF.eval cls ρ = true →
        ∀ j (hj : j < revF.length), ρ ⟨n + j, by omega⟩ =
          Formula.eval (revF[revF.length - 1 - j]'(by omega)) (fun i => ρ ⟨i.val, by omega⟩)) →
      fstWord (sndWord (fstWord (bits.foldl (fun acc _ => tseitinLoopStep acc (unary n))
        (pairWord (pairWord (encodePairList remWs) (pairWord [true] (unary revF.length)))
          (pairWord (pairWord (unary (n + revF.length)) (encodePairList (tseitinPrevList n revF)))
            (pairWord (revF.head?.elim [] encodeBody) (encodeCNFW cls))))))) = [true] →
      ∃ (φ_top : Formula n) (revTail : List (Formula n))
        (cls' : CNF (n + (φ_top :: revTail).length)),
        bits.foldl (fun acc _ => tseitinLoopStep acc (unary n))
          (pairWord (pairWord (encodePairList remWs) (pairWord [true] (unary revF.length)))
            (pairWord (pairWord (unary (n + revF.length)) (encodePairList (tseitinPrevList n revF)))
              (pairWord (revF.head?.elim [] encodeBody) (encodeCNFW cls)))) =
          pairWord (pairWord [] (pairWord [true] (unary (φ_top :: revTail).length)))
            (pairWord (pairWord (unary (n + (φ_top :: revTail).length))
                (encodePairList (tseitinPrevList n (φ_top :: revTail))))
              (pairWord (encodeBody φ_top) (encodeCNFW cls'))) ∧
        (∀ α, PigeonholeTreeResolution.CNF.eval cls' (tseitinExt α (φ_top :: revTail)) = true) ∧
        (∀ (ρ : Fin (n + (φ_top :: revTail).length) → Bool),
          PigeonholeTreeResolution.CNF.eval cls' ρ = true →
          ∀ j (hj : j < (φ_top :: revTail).length), ρ ⟨n + j, by omega⟩ =
            Formula.eval ((φ_top :: revTail).get ⟨(φ_top :: revTail).length - 1 - j,
              by simp only [List.length_cons] at hj ⊢; omega⟩)
              (fun i => ρ ⟨i.val, by omega⟩)) := by
  intro bits
  induction bits with
  | nil =>
      intro remWs _ _ hlen hne
      cases remWs with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | cons _ bs ih =>
      intro remWs revF cls hlen hne hsat hfor hres_ok
      cases remWs with
      | nil => exact absurd rfl hne
      | cons rW remTail =>
          have hne_pw : (pairWord rW (encodePairList remTail)).isEmpty = false := by
            cases hp : pairWord rW (encodePairList remTail) with
            | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
            | cons _ _ => rfl
          rw [List.foldl_cons,
            show encodePairList (rW :: remTail) = pairWord rW (encodePairList remTail) from rfl,
            tseitinLoopStep_cons_raw _ _ _ _ _ _ _ _ _ hne_pw] at hres_ok ⊢
          by_cases hchk : checkTseitinOneStep (unary n) (unary revF.length)
              (encodePairList (tseitinPrevList n revF)) rW = true
          · obtain ⟨φ, cls', hbody, hemit, hsat', hfor'⟩ :=
              tseitin_step_sound revF cls rW hsat hfor hchk
            have hok_t : ([([true] == [true] && checkTseitinOneStep (unary n) (unary revF.length)
                (encodePairList (tseitinPrevList n revF)) rW)] : BWord) = [true] := by
              simp [hchk]
            rw [hok_t, hbody, hemit] at hres_ok ⊢
            have h1 : true :: unary revF.length = unary (φ :: revF).length := rfl
            have h2 : true :: unary (n + revF.length) = unary (n + (φ :: revF).length) := rfl
            have h3 : pairWord (pairWord (encodeBody φ) (unary (n + revF.length)))
                (encodePairList (tseitinPrevList n revF)) =
                encodePairList (tseitinPrevList n (φ :: revF)) := rfl
            have h4 : encodeBody φ = (φ :: revF).head?.elim [] encodeBody := rfl
            rw [h1, h2, h3, h4] at hres_ok ⊢
            cases remTail with
            | nil =>
                have hstay : ∀ (bs' : BWord),
                    bs'.foldl (fun acc _ => tseitinLoopStep acc (unary n))
                      (pairWord (pairWord [] (pairWord [true] (unary (φ :: revF).length)))
                        (pairWord (pairWord (unary (n + (φ :: revF).length))
                            (encodePairList (tseitinPrevList n (φ :: revF))))
                          (pairWord ((φ :: revF).head?.elim [] encodeBody) (encodeCNFW cls')))) =
                      pairWord (pairWord [] (pairWord [true] (unary (φ :: revF).length)))
                        (pairWord (pairWord (unary (n + (φ :: revF).length))
                            (encodePairList (tseitinPrevList n (φ :: revF))))
                          (pairWord ((φ :: revF).head?.elim [] encodeBody) (encodeCNFW cls'))) := by
                  intro bs'; induction bs' with
                  | nil => rfl
                  | cons _ bs'' ih'' => rw [List.foldl_cons, tseitinLoopStep_stay]; exact ih''
                have he0 : encodePairList [] = [] := rfl
                rw [he0, hstay]
                exact ⟨φ, revF, cls', rfl, hsat',
                  fun ρ hρ j hj => by simpa [List.get_eq_getElem] using hfor' ρ hρ j hj⟩
            | cons r2 rs2 =>
                exact ih (r2 :: rs2) (φ :: revF) cls'
                  (by simp only [List.length_cons] at hlen ⊢; omega)
                  (List.cons_ne_nil _ _) hsat'
                  (fun ρ hρ j hj => by simpa [List.get_eq_getElem] using hfor' ρ hρ j hj) hres_ok
          · have hchk_f : checkTseitinOneStep (unary n) (unary revF.length)
                (encodePairList (tseitinPrevList n revF)) rW = false :=
              Bool.eq_false_iff.mpr hchk
            have hok_f : ([([true] == [true] && checkTseitinOneStep (unary n) (unary revF.length)
                (encodePairList (tseitinPrevList n revF)) rW)] : BWord) = [false] := by
              simp [hchk_f]
            rw [hok_f] at hres_ok
            have hf := tseitinLoop_false_preserve (unary n) bs (encodePairList remTail)
              (true :: unary revF.length) (true :: unary (n + revF.length))
              (pairWord (pairWord (fstWord (fstWord rW)) (unary (n + revF.length)))
                (encodePairList (tseitinPrevList n revF)))
              (fstWord (fstWord rW))
              (tseitinEmitClauses (unary revF.length) (encodePairList (tseitinPrevList n revF))
                (unary (n + revF.length)) rW (encodeCNFW cls))
            rw [hf] at hres_ok
            contradiction

/-- Soundness of `checkTseitinRecsW`: an accepted Tseitin + DAG Resolution certificate proves `unSatWord x = true`. -/
theorem checkTseitinRecsW_sound (x nW recListW stepsW : BWord)
    (hchk : checkTseitinRecsW x nW recListW stepsW = true) :
    unSatWord x = true := by
  dsimp only [checkTseitinRecsW] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hne, hpl⟩, hun⟩, ⟨⟨hok, hx_eq⟩, hdag⟩⟩
  rw [isUnaryWordBool_iff] at hun
  obtain ⟨n, rfl⟩ := hun
  rcases hd : decodePairList recListW with _ | recs
  · rw [hd] at hpl; simp at hpl
  · have henc := decodePairList_sound hd
    have hrem_ne : recs ≠ [] := by
      rintro rfl
      have h0 : encodePairList [] = [] := rfl
      rw [h0] at henc; rw [henc] at hne; contradiction
    have hlen : recs.length ≤ recListW.length := by
      rw [henc]; exact length_le_encodePairList recs
    have hloop := tseitinLoop_sound (n := n) recListW recs [] ([] : CNF (n + 0)) hlen hrem_ne
      (fun _ => rfl) (fun _ _ j hj => False.elim (by simp at hj))
    have henc_nil : encodePairList (tseitinPrevList n ([] : List (Formula n))) = [] := rfl
    have henc_cnf : encodeCNFW ([] : CNF (n + 0)) = [] := rfl
    have hu0 : unary ([] : List (Formula n)).length = [false] := rfl
    have hlen0 : n + ([] : List (Formula n)).length = n := rfl
    have hres_eq :
        (pairWord (pairWord recListW (pairWord [true] [false]))
          (pairWord (pairWord (unary n) []) (pairWord [] []))) =
        (pairWord (pairWord (encodePairList recs) (pairWord [true] (unary ([] : List (Formula n)).length)))
          (pairWord (pairWord (unary (n + ([] : List (Formula n)).length))
              (encodePairList (tseitinPrevList n [])))
            (pairWord (([] : List (Formula n)).head?.elim [] encodeBody)
              (encodeCNFW ([] : CNF (n + 0)))))) := by
      rw [← henc, henc_nil, henc_cnf, hu0, hlen0]; rfl
    rw [← hres_eq] at hloop
    obtain ⟨φ_top, revTail, cls', hres_r, hsat', _⟩ := hloop hok
    rw [hres_r] at hx_eq hdag
    simp only [fstWord_pairWord, sndWord_pairWord, tseitinPrevList, encodePairList, List.length_cons] at hx_eq hdag
    have hx_fml : x = encodeFormula φ_top := by simpa [encodeFormula] using hx_eq
    let topV : Fin (n + (revTail.length + 1)) := ⟨n + revTail.length, by omega⟩
    let cnf_full : CNF (n + (revTail.length + 1)) := [⟨topV, true⟩] :: cls'
    have hcnf_enc :
        pairWord (pairWord (pairWord [true] (unary (n + revTail.length))) []) (encodeCNFW cls') =
          encodeCNFW cnf_full := by
      simp [cnf_full, encodeCNFW, encodeClauseW, encodeLitW, encodePairList, topV]
    rw [hcnf_enc] at hdag
    obtain ⟨π, _⟩ := checkDAGStepsRawClean_sound cnf_full stepsW hdag
    have hunsat_full : PigeonholeTreeResolution.CNF.Unsatisfiable cnf_full := dagRes_sound π
    rw [hx_fml, OptimalProofSystems.unSatWord_encodeFormula]
    simp only [Bool.not_eq_true']
    by_contra hsat_fml
    have hsat_t : FiniteSearch.sat φ_top = true := Bool.eq_true_of_not_eq_false hsat_fml
    obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable φ_top).mp hsat_t
    have hunit : PigeonholeTreeResolution.Clause.eval [⟨topV, true⟩] (tseitinExt α (φ_top :: revTail)) = true := by
      have htop : tseitinExt α (φ_top :: revTail) topV = Formula.eval φ_top α :=
        tseitinExt_cons_last α φ_top revTail
      simp [PigeonholeTreeResolution.Clause.eval, PigeonholeTreeResolution.Lit.eval, htop, hα]
    have hfull_sat : PigeonholeTreeResolution.CNF.eval cnf_full (tseitinExt α (φ_top :: revTail)) = true := by
      simpa [cnf_full, PigeonholeTreeResolution.CNF.eval, hunit] using hsat' α
    have hcontra := hunsat_full (tseitinExt α (φ_top :: revTail))
    rw [hfull_sat] at hcontra
    contradiction

private def mkFalseRecW : BWord :=
  pairWord (pairWord [false, false] [false, false]) (pairWord [] [])

private def mkVarRecW (v : Nat) : BWord :=
  pairWord (pairWord ([true, true, true] ++ unary v) [true, true]) (pairWord (unary v) [])

private def mkNegRecW (bodyL : BWord) (idxL : Nat) : BWord :=
  pairWord (pairWord ([false, true] ++ bodyL) [false, true]) (pairWord (unary idxL) [])

private def mkConjRecW (bodyL bodyR : BWord) (idxL idxR : Nat) : BWord :=
  pairWord (pairWord ([true, false] ++ bodyL ++ bodyR) [true, false])
    (pairWord (unary idxL) (unary idxR))

private def tseitinCompile {n : Nat} : Formula n → List (Formula n) → List BWord × List (Formula n)
  | .falsum, revF => ([mkFalseRecW], .falsum :: revF)
  | .var v, revF => ([mkVarRecW v.val], .var v :: revF)
  | .neg ψ, revF =>
      let rL := tseitinCompile ψ revF
      (rL.1 ++ [mkNegRecW (encodeBody ψ) (rL.2.length - 1)], .neg ψ :: rL.2)
  | .conj ψ₁ ψ₂, revF =>
      let r1 := tseitinCompile ψ₁ revF
      let r2 := tseitinCompile ψ₂ r1.2
      (r1.1 ++ r2.1 ++ [mkConjRecW (encodeBody ψ₁) (encodeBody ψ₂) (r1.2.length - 1) (r2.2.length - 1)],
        .conj ψ₁ ψ₂ :: r2.2)

private theorem isUnaryWordBool_unary (m : Nat) : isUnaryWordBool (unary m) = true :=
  (isUnaryWordBool_iff _).mpr ⟨m, rfl⟩

private theorem tseitinCompile_step_ok {n : Nat} (revF : List (Formula n)) (cls : CNF (n + revF.length))
    (rW : BWord)
    (hsat : ∀ α, PigeonholeTreeResolution.CNF.eval cls (tseitinExt α revF) = true)
    (hfor : ∀ (ρ : Fin (n + revF.length) → Bool), PigeonholeTreeResolution.CNF.eval cls ρ = true →
      ∀ j (hj : j < revF.length), ρ ⟨n + j, by omega⟩ =
        Formula.eval (revF[revF.length - 1 - j]'(by omega)) (fun i => ρ ⟨i.val, by omega⟩))
    (hchk : checkTseitinOneStep (unary n) (unary revF.length)
      (encodePairList (tseitinPrevList n revF)) rW = true) :
    ∃ (φ : Formula n) (cls' : CNF (n + (φ :: revF).length)),
      fstWord (fstWord rW) = encodeBody φ ∧
      (∀ α, PigeonholeTreeResolution.CNF.eval cls' (tseitinExt α (φ :: revF)) = true) ∧
      (∀ (ρ : Fin (n + (φ :: revF).length) → Bool), PigeonholeTreeResolution.CNF.eval cls' ρ = true →
        ∀ j (hj : j < (φ :: revF).length), ρ ⟨n + j, by omega⟩ =
          Formula.eval ((φ :: revF).get ⟨(φ :: revF).length - 1 - j,
            by simp only [List.length_cons] at hj ⊢; omega⟩)
            (fun i => ρ ⟨i.val, by omega⟩)) ∧
      (∀ (tail : List BWord) (bits : BWord), 1 + tail.length ≤ bits.length →
        bits.foldl (fun acc _ => tseitinLoopStep acc (unary n))
          (pairWord (pairWord (encodePairList (rW :: tail)) (pairWord [true] (unary revF.length)))
            (pairWord (pairWord (unary (n + revF.length)) (encodePairList (tseitinPrevList n revF)))
              (pairWord (revF.head?.elim [] encodeBody) (encodeCNFW cls)))) =
        (bits.drop 1).foldl (fun acc _ => tseitinLoopStep acc (unary n))
          (pairWord (pairWord (encodePairList tail) (pairWord [true] (unary (φ :: revF).length)))
            (pairWord (pairWord (unary (n + (φ :: revF).length))
                (encodePairList (tseitinPrevList n (φ :: revF))))
              (pairWord ((φ :: revF).head?.elim [] encodeBody) (encodeCNFW cls'))))) := by
  obtain ⟨φ, cls', hbody, hemit, hsat', hfor'⟩ := tseitin_step_sound revF cls rW hsat hfor hchk
  refine ⟨φ, cls', hbody, hsat',
    fun ρ hρ j hj => by simpa [List.get_eq_getElem] using hfor' ρ hρ j hj, ?_⟩
  intro tail bits hlen
  cases bits with
  | nil => simp at hlen
  | cons b bs =>
      have hne_pw : (pairWord rW (encodePairList tail)).isEmpty = false := by
        cases hp : pairWord rW (encodePairList tail) with
        | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
        | cons _ _ => rfl
      rw [List.foldl_cons,
        show encodePairList (rW :: tail) = pairWord rW (encodePairList tail) from rfl,
        tseitinLoopStep_cons_raw _ _ _ _ _ _ _ _ _ hne_pw]
      have hok_t : ([([true] == [true] && checkTseitinOneStep (unary n) (unary revF.length)
          (encodePairList (tseitinPrevList n revF)) rW)] : BWord) = [true] := by simp [hchk]
      rw [hok_t, hbody, hemit]
      have h1 : true :: unary revF.length = unary (φ :: revF).length := rfl
      have h2 : true :: unary (n + revF.length) = unary (n + (φ :: revF).length) := rfl
      have h3 : pairWord (pairWord (encodeBody φ) (unary (n + revF.length)))
          (encodePairList (tseitinPrevList n revF)) = encodePairList (tseitinPrevList n (φ :: revF)) := rfl
      have h4 : encodeBody φ = (φ :: revF).head?.elim [] encodeBody := rfl
      rw [h1, h2, h3, h4]
      rfl

private theorem getRevWord_tseitinPrev {n : Nat} (revF : List (Formula n)) {idx : Nat}
    (hidx : idx < revF.length) :
    getRevWord (unary revF.length) (encodePairList (tseitinPrevList n revF)) (unary idx) =
      pairWord (encodeBody (revF[revF.length - 1 - idx]'(by omega))) (unary (n + idx)) := by
  have hlen_r : (tseitinPrevList n revF).reverse.length = revF.length := by
    simp [tseitinPrevList_length]
  have hgr := getRevWord_eq (xs := (tseitinPrevList n revF).reverse) (idx := idx)
    (by rw [hlen_r]; exact hidx)
  simp only [List.reverse_reverse, hlen_r] at hgr
  rw [hgr, tseitinPrevList_reverse_getElem revF idx hidx]

private theorem getElem_eq_of_eq_cons {α : Type*} {xs ys : List α} {x : α}
    (h : xs = x :: ys) {i : Nat} {hi : i < xs.length} (hi0 : i = 0) :
    xs[i]'hi = x := by
  subst h; subst hi0; rfl

private theorem getElem_eq_of_eq_cons_append {α : Type*} {xs rest zs : List α} {x y : α}
    (h1 : xs = x :: (rest ++ y :: zs)) {i : Nat} {hi : i < xs.length} (hieq : i = rest.length + 1) :
    xs[i]'hi = y := by
  subst h1; subst hieq; simp [List.getElem_cons_succ]

private theorem checkTseitinOneStep_neg_ok (n len : Nat) (prev body : BWord) (idx : Nat)
    (hidx : idx < len)
    (hget : getRevWord (unary len) prev (unary idx) = pairWord body (unary (n + idx))) :
    checkTseitinOneStep (unary n) (unary len) prev (mkNegRecW body idx) = true := by
  dsimp only [checkTseitinOneStep, mkNegRecW]
  have hf1 : (([false, true] : BWord) == [false, false]) = false := rfl
  have hf2 : (([false, true] : BWord) == [true, true]) = false := rfl
  have hlt : idx + 1 < len + 1 := Nat.succ_lt_succ hidx
  simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hf1, hf2,
    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, isUnaryWordBool_unary, unary_length,
    hlt, decide_true, Bool.true_and, hget]

private theorem checkTseitinOneStep_conj_ok (n len : Nat) (prev bodyL bodyR : BWord) (idx1 idx2 : Nat)
    (h1 : idx1 < len) (h2 : idx2 < len)
    (hg1 : getRevWord (unary len) prev (unary idx1) = pairWord bodyL (unary (n + idx1)))
    (hg2 : getRevWord (unary len) prev (unary idx2) = pairWord bodyR (unary (n + idx2))) :
    checkTseitinOneStep (unary n) (unary len) prev (mkConjRecW bodyL bodyR idx1 idx2) = true := by
  dsimp only [checkTseitinOneStep, mkConjRecW]
  have hf1 : (([true, false] : BWord) == [false, false]) = false := rfl
  have hf2 : (([true, false] : BWord) == [true, true]) = false := rfl
  have hf3 : (([true, false] : BWord) == [false, true]) = false := rfl
  have hlt1 : idx1 + 1 < len + 1 := Nat.succ_lt_succ h1
  have hlt2 : idx2 + 1 < len + 1 := Nat.succ_lt_succ h2
  simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
    hf1, hf2, hf3, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, isUnaryWordBool_unary,
    unary_length, hlt1, hlt2, decide_true, Bool.true_and, hg1, hg2, List.append_assoc]

private theorem tseitinCompile_spec {n : Nat} (φ : Formula n) :
    ∀ (revF : List (Formula n)) (cls : CNF (n + revF.length)),
      (∀ α, PigeonholeTreeResolution.CNF.eval cls (tseitinExt α revF) = true) →
      (∀ (ρ : Fin (n + revF.length) → Bool), PigeonholeTreeResolution.CNF.eval cls ρ = true →
        ∀ j (hj : j < revF.length), ρ ⟨n + j, by omega⟩ =
          Formula.eval (revF[revF.length - 1 - j]'(by omega)) (fun i => ρ ⟨i.val, by omega⟩)) →
      let recs := (tseitinCompile φ revF).1
      let revF' := (tseitinCompile φ revF).2
      ∃ (rest : List (Formula n)) (cls' : CNF (n + revF'.length)),
        recs ≠ [] ∧
        revF' = φ :: (rest ++ revF) ∧
        recs.length = rest.length + 1 ∧
        (∀ α, PigeonholeTreeResolution.CNF.eval cls' (tseitinExt α revF') = true) ∧
        (∀ (ρ : Fin (n + revF'.length) → Bool), PigeonholeTreeResolution.CNF.eval cls' ρ = true →
          ∀ j (hj : j < revF'.length), ρ ⟨n + j, by omega⟩ =
            Formula.eval (revF'[revF'.length - 1 - j]'(by omega))
              (fun i => ρ ⟨i.val, by omega⟩)) ∧
        (∀ (tail : List BWord) (bits : BWord), recs.length + tail.length ≤ bits.length →
          bits.foldl (fun acc _ => tseitinLoopStep acc (unary n))
            (pairWord (pairWord (encodePairList (recs ++ tail)) (pairWord [true] (unary revF.length)))
              (pairWord (pairWord (unary (n + revF.length)) (encodePairList (tseitinPrevList n revF)))
                (pairWord (revF.head?.elim [] encodeBody) (encodeCNFW cls)))) =
          (bits.drop recs.length).foldl (fun acc _ => tseitinLoopStep acc (unary n))
            (pairWord (pairWord (encodePairList tail) (pairWord [true] (unary revF'.length)))
              (pairWord (pairWord (unary (n + revF'.length))
                  (encodePairList (tseitinPrevList n revF')))
                (pairWord (encodeBody φ) (encodeCNFW cls'))))) := by
  induction φ with
  | falsum =>
      intro revF cls hsat hfor
      have hchk : checkTseitinOneStep (unary n) (unary revF.length)
          (encodePairList (tseitinPrevList n revF)) mkFalseRecW = true := by
        dsimp only [checkTseitinOneStep, mkFalseRecW]
        simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
          beq_self_eq_true, ↓reduceIte, Bool.true_and]
      obtain ⟨φ', cls', hbody, hsat', hfor', hfold⟩ :=
        tseitinCompile_step_ok revF cls mkFalseRecW hsat hfor hchk
      rw [mkFalseRecW, fstWord_pairWord, fstWord_pairWord] at hbody
      have hφ_eq : φ' = Formula.falsum :=
        (encodeBody_append_inj φ' (u₁ := []) (u₂ := []) (by simpa [encodeBody] using hbody.symm)).1
      subst hφ_eq
      refine ⟨[], cls', List.cons_ne_nil _ _, rfl, rfl, hsat',
        fun ρ hρ j hj => by simpa [tseitinCompile] using hfor' ρ hρ j hj, ?_⟩
      intro tail bits hlen; simpa [tseitinCompile] using hfold tail bits hlen
  | var v =>
      intro revF cls hsat hfor
      have hchk : checkTseitinOneStep (unary n) (unary revF.length)
          (encodePairList (tseitinPrevList n revF)) (mkVarRecW v.val) = true := by
        dsimp only [checkTseitinOneStep, mkVarRecW]
        have hf1 : (([true, true] : BWord) == [false, false]) = false := rfl
        have hlt : v.val + 1 < n + 1 := Nat.succ_lt_succ v.isLt
        simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
          hf1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, isUnaryWordBool_unary,
          unary_length, hlt, decide_true, Bool.true_and]
      obtain ⟨φ', cls', hbody, hsat', hfor', hfold⟩ :=
        tseitinCompile_step_ok revF cls (mkVarRecW v.val) hsat hfor hchk
      rw [mkVarRecW, fstWord_pairWord, fstWord_pairWord] at hbody
      have hφ_eq : φ' = Formula.var v :=
        (encodeBody_append_inj φ' (u₁ := []) (u₂ := []) (by simpa [encodeBody] using hbody.symm)).1
      subst hφ_eq
      refine ⟨[], cls', List.cons_ne_nil _ _, rfl, rfl, hsat',
        fun ρ hρ j hj => by simpa [tseitinCompile] using hfor' ρ hρ j hj, ?_⟩
      intro tail bits hlen; simpa [tseitinCompile] using hfold tail bits hlen
  | neg ψ ih =>
      intro revF cls hsat hfor
      obtain ⟨restL, clsL, _, hrevL, hlenL, hsatL, hforL, hfoldL⟩ := ih revF cls hsat hfor
      let rev1 := (tseitinCompile ψ revF).2
      let idxL := rev1.length - 1
      have hrev1_eq : rev1 = ψ :: (restL ++ revF) := hrevL
      have hidxL : idxL < rev1.length := by simp [idxL, hrev1_eq]
      have hrev_get : rev1[rev1.length - 1 - idxL]'(by omega) = ψ :=
        getElem_eq_of_eq_cons hrev1_eq (by omega)
      have hgetL := (getRevWord_tseitinPrev rev1 hidxL).trans (by rw [hrev_get])
      let rNeg := mkNegRecW (encodeBody ψ) idxL
      have hchk := checkTseitinOneStep_neg_ok n rev1.length (encodePairList (tseitinPrevList n rev1))
        (encodeBody ψ) idxL hidxL hgetL
      obtain ⟨φ', cls', hbody, hsat', hfor', hfoldN⟩ :=
        tseitinCompile_step_ok rev1 clsL rNeg hsatL hforL hchk
      rw [show rNeg = mkNegRecW (encodeBody ψ) idxL from rfl, mkNegRecW,
        fstWord_pairWord, fstWord_pairWord] at hbody
      have hφ_eq : φ' = Formula.neg ψ :=
        (encodeBody_append_inj φ' (u₁ := []) (u₂ := []) (by simpa [encodeBody] using hbody.symm)).1
      subst hφ_eq
      refine ⟨ψ :: restL, cls', by simp [tseitinCompile],
        by simpa [tseitinCompile] using hrevL,
        by simp [tseitinCompile, hlenL], hsat',
        fun ρ hρ j hj => by simpa [tseitinCompile] using hfor' ρ hρ j hj, ?_⟩
      intro tail bits hlen
      have hlen1 : (tseitinCompile ψ revF).1.length + (rNeg :: tail).length ≤ bits.length := by
        simp [tseitinCompile] at hlen ⊢; omega
      have hlen2 : 1 + tail.length ≤ (bits.drop (tseitinCompile ψ revF).1.length).length := by
        simp [tseitinCompile, List.length_drop] at hlen ⊢; omega
      have hhead1 : encodeBody ψ = rev1.head?.elim [] encodeBody := by rw [hrev1_eq]; rfl
      dsimp only [tseitinCompile]
      rw [List.append_assoc]
      have hr : [mkNegRecW (encodeBody ψ) ((tseitinCompile ψ revF).2.length - 1)] ++ tail =
          rNeg :: tail := rfl
      have h1 := hfoldL (rNeg :: tail) bits hlen1
      have h2 := hfoldN tail (bits.drop (tseitinCompile ψ revF).1.length) hlen2
      rw [← hhead1] at h2
      rw [hr]
      refine h1.trans (h2.trans ?_)
      simp [List.drop_drop, List.length_append]
      rfl
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
      intro revF cls hsat hfor
      obtain ⟨rest1, cls1, _, hrev1, hlen1, hsat1, hfor1, hfold1⟩ := ih₁ revF cls hsat hfor
      let rev1 := (tseitinCompile ψ₁ revF).2
      obtain ⟨rest2, cls2, _, hrev2, hlen2, hsat2, hfor2, hfold2⟩ := ih₂ rev1 cls1 hsat1 hfor1
      let rev2 := (tseitinCompile ψ₂ rev1).2
      let idx1 := rev1.length - 1
      let idx2 := rev2.length - 1
      have hrev1_eq : rev1 = ψ₁ :: (rest1 ++ revF) := hrev1
      have hrev2_eq : rev2 = ψ₂ :: (rest2 ++ rev1) := hrev2
      have hidx1 : idx1 < rev2.length := by simp [idx1, hrev2_eq, hrev1_eq]; omega
      have hidx2 : idx2 < rev2.length := by simp [idx2, hrev2_eq]
      have hrev2_get1 : rev2[rev2.length - 1 - idx1]'(by omega) = ψ₁ := by
        have hsub : rev2.length - 1 - idx1 = rest2.length + 1 := by
          simp [idx1, hrev2_eq, hrev1_eq]; omega
        have hcomb : rev2 = ψ₂ :: (rest2 ++ ψ₁ :: (rest1 ++ revF)) := by
          rw [hrev2_eq, hrev1_eq]
        exact getElem_eq_of_eq_cons_append hcomb hsub
      have hrev2_get2 : rev2[rev2.length - 1 - idx2]'(by omega) = ψ₂ :=
        getElem_eq_of_eq_cons hrev2_eq (by omega)
      have hget1 := (getRevWord_tseitinPrev rev2 hidx1).trans (by rw [hrev2_get1])
      have hget2 := (getRevWord_tseitinPrev rev2 hidx2).trans (by rw [hrev2_get2])
      let rConj := mkConjRecW (encodeBody ψ₁) (encodeBody ψ₂) idx1 idx2
      have hchk := checkTseitinOneStep_conj_ok n rev2.length (encodePairList (tseitinPrevList n rev2))
        (encodeBody ψ₁) (encodeBody ψ₂) idx1 idx2 hidx1 hidx2 hget1 hget2
      obtain ⟨φ', cls', hbody, hsat', hfor', hfoldC⟩ :=
        tseitinCompile_step_ok rev2 cls2 rConj hsat2 hfor2 hchk
      rw [show rConj = mkConjRecW (encodeBody ψ₁) (encodeBody ψ₂) idx1 idx2 from rfl,
        mkConjRecW, fstWord_pairWord, fstWord_pairWord] at hbody
      have hφ_eq : φ' = Formula.conj ψ₁ ψ₂ :=
        (encodeBody_append_inj φ' (u₁ := []) (u₂ := [])
          (by simpa [encodeBody, List.append_assoc] using hbody.symm)).1
      subst hφ_eq
      have hlen2_u : (tseitinCompile ψ₂ (tseitinCompile ψ₁ revF).2).1.length = rest2.length + 1 := hlen2
      refine ⟨ψ₂ :: (rest2 ++ ψ₁ :: rest1), cls', by simp [tseitinCompile],
        by simp only [tseitinCompile]; rw [hrev2, hrev1_eq]; simp [List.append_assoc],
        by simp [tseitinCompile, hlen1, hlen2_u]; omega, hsat',
        fun ρ hρ j hj => by simpa [tseitinCompile] using hfor' ρ hρ j hj, ?_⟩
      intro tail bits hlen
      have hlen_c : (tseitinCompile ψ₁ revF).1.length +
          (tseitinCompile ψ₂ (tseitinCompile ψ₁ revF).2).1.length + 1 + tail.length ≤ bits.length := by
        simpa [tseitinCompile, List.length_append, Nat.add_assoc] using hlen
      have hlen1' : (tseitinCompile ψ₁ revF).1.length +
          ((tseitinCompile ψ₂ rev1).1 ++ rConj :: tail).length ≤ bits.length := by
        simp only [List.length_append, List.length_cons] at hlen_c ⊢; dsimp only [rev1]; omega
      have hlen2' : (tseitinCompile ψ₂ rev1).1.length + (rConj :: tail).length ≤
          (bits.drop (tseitinCompile ψ₁ revF).1.length).length := by
        simp only [List.length_drop, List.length_cons] at hlen_c ⊢; dsimp only [rev1]; omega
      have hlen3' : 1 + tail.length ≤
          ((bits.drop (tseitinCompile ψ₁ revF).1.length).drop
            (tseitinCompile ψ₂ rev1).1.length).length := by
        simp only [List.length_drop] at hlen_c ⊢; dsimp only [rev1]; omega
      have hhead1 : encodeBody ψ₁ = rev1.head?.elim [] encodeBody := by rw [hrev1_eq]; rfl
      have hhead2 : encodeBody ψ₂ = rev2.head?.elim [] encodeBody := by rw [hrev2_eq]; rfl
      dsimp only [tseitinCompile]
      rw [List.append_assoc, List.append_assoc]
      have hr : [mkConjRecW (encodeBody ψ₁) (encodeBody ψ₂) ((tseitinCompile ψ₁ revF).2.length - 1)
          ((tseitinCompile ψ₂ (tseitinCompile ψ₁ revF).2).2.length - 1)] ++ tail = rConj :: tail := rfl
      have h1 := hfold1 ((tseitinCompile ψ₂ rev1).1 ++ rConj :: tail) bits hlen1'
      have h2 := hfold2 (rConj :: tail) (bits.drop (tseitinCompile ψ₁ revF).1.length) hlen2'
      have h3 := hfoldC tail ((bits.drop (tseitinCompile ψ₁ revF).1.length).drop
        (tseitinCompile ψ₂ rev1).1.length) hlen3'
      rw [← hhead1] at h2
      rw [← hhead2] at h3
      rw [hr]
      refine h1.trans (h2.trans (h3.trans ?_))
      simp [List.drop_drop, List.length_append, Nat.add_assoc]
      rfl

/-- Completeness of `checkTseitinRecsW`: any unsatisfiable `Formula n` has an accepted
Tseitin + DAG Resolution certificate. -/
theorem checkTseitinRecsW_complete {n : Nat} (φ : Formula n) (hunsat : unSatWord (encodeFormula φ) = true) :
    ∃ recListW stepsW, checkTseitinRecsW (encodeFormula φ) (unary n) recListW stepsW = true := by
  obtain ⟨rest, cls', hne_r, hrev_eq, hlen_r, _, hfor', hfold⟩ :=
    tseitinCompile_spec φ [] ([] : CNF (n + 0))
      (fun _ => rfl) (fun _ _ j hj => False.elim (by simp at hj))
  let recs := (tseitinCompile φ []).1
  let revF' := (tseitinCompile φ []).2
  have hrev_len : revF'.length = rest.length + 1 := by simp [revF', hrev_eq]
  have hne_w : (encodePairList recs).isEmpty = false := by
    cases h : recs with
    | nil => exact absurd h hne_r
    | cons r rs =>
        cases hp : encodePairList (r :: rs) with
        | nil => have := congrArg List.length hp; simp [encodePairList, pairWord_length] at this
        | cons _ _ => rfl
  let topV : Fin (n + revF'.length) := ⟨n + rest.length, by rw [hrev_len]; omega⟩
  let cnf_full : CNF (n + revF'.length) := [⟨topV, true⟩] :: cls'
  have hunsat_full : PigeonholeTreeResolution.CNF.Unsatisfiable cnf_full := by
    intro ρ
    by_contra hsat_c
    have hc := Bool.eq_true_of_not_eq_false hsat_c
    simp only [cnf_full, PigeonholeTreeResolution.CNF.eval, List.all_cons, Bool.and_eq_true,
      PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      PigeonholeTreeResolution.Lit.eval] at hc
    have htop_val := hfor' ρ hc.2 rest.length (by rw [hrev_len]; omega)
    have hget0 : revF'[revF'.length - 1 - rest.length]'(by omega) = φ :=
      getElem_eq_of_eq_cons hrev_eq (by rw [hrev_len]; omega)
    rw [hget0] at htop_val
    have htop_true : ρ topV = true := by simpa using hc.1
    rw [show (⟨n + rest.length, _⟩ : Fin (n + revF'.length)) = topV from rfl, htop_true] at htop_val
    have hsat_fml : FiniteSearch.sat φ = true :=
      (FiniteSearch.sat_iff_satisfiable φ).mpr ⟨fun i => ρ ⟨i.val, by omega⟩, htop_val.symm⟩
    rw [OptimalProofSystems.unSatWord_encodeFormula, hsat_fml] at hunsat
    simp at hunsat
  let π := truthTableDAGRes cnf_full hunsat_full
  let stepsW := encodePairList (π.steps.map encodeStepW)
  refine ⟨encodePairList recs, stepsW, ?_⟩
  have hfold_b := hfold [] (encodePairList recs)
    (by simpa [recs] using length_le_encodePairList recs)
  have hstay : ∀ (bs' : BWord),
      bs'.foldl (fun acc _ => tseitinLoopStep acc (unary n))
        (pairWord (pairWord [] (pairWord [true] (unary revF'.length)))
          (pairWord (pairWord (unary (n + revF'.length)) (encodePairList (tseitinPrevList n revF')))
            (pairWord (encodeBody φ) (encodeCNFW cls')))) =
        pairWord (pairWord [] (pairWord [true] (unary revF'.length)))
          (pairWord (pairWord (unary (n + revF'.length)) (encodePairList (tseitinPrevList n revF')))
            (pairWord (encodeBody φ) (encodeCNFW cls'))) := by
    intro bs'; induction bs' with
    | nil => rfl
    | cons _ bs'' ih'' => rw [List.foldl_cons, tseitinLoopStep_stay]; exact ih''
  rw [List.append_nil] at hfold_b
  have he0 : encodePairList [] = [] := rfl
  rw [he0, hstay] at hfold_b
  have hdag := checkDAGStepsRawClean_complete cnf_full π
  have henc_nil : encodePairList (tseitinPrevList n ([] : List (Formula n))) = [] := rfl
  have henc_cnf : encodeCNFW ([] : CNF (n + 0)) = [] := rfl
  have hu0 : unary 0 = [false] := rfl
  have htop_prev : sndWord (fstWord (encodePairList (tseitinPrevList n revF'))) =
      unary (n + rest.length) := by
    have hrev_c : ∃ tl, revF' = φ :: tl ∧ tl.length = rest.length := ⟨rest ++ [], hrev_eq, by simp⟩
    rcases hrev_c with ⟨tl, htl_eq, htl_len⟩
    rw [htl_eq]
    simp [tseitinPrevList, encodePairList, htl_len]
  have henc_full : pairWord (pairWord (pairWord [true] (unary (n + rest.length))) [])
      (encodeCNFW cls') = encodeCNFW cnf_full := by
    simp [cnf_full, encodeCNFW, encodeClauseW, encodeLitW, encodePairList, topV]
  have hfold_eq :
      (encodePairList recs).foldl (fun acc _ => tseitinLoopStep acc (unary n))
        (pairWord (pairWord (encodePairList recs) (pairWord [true] [false]))
          (pairWord (pairWord (unary n) []) (pairWord [] []))) =
      pairWord (pairWord [] (pairWord [true] (unary revF'.length)))
        (pairWord (pairWord (unary (n + revF'.length)) (encodePairList (tseitinPrevList n revF')))
          (pairWord (encodeBody φ) (encodeCNFW cls'))) := by
    simpa [recs, henc_nil, henc_cnf, hu0] using hfold_b
  dsimp only [checkTseitinRecsW]
  rw [hfold_eq]
  simp only [hne_w, Bool.not_false, decodePairList_encode, Option.isSome_some,
    isUnaryWordBool_unary, fstWord_pairWord, sndWord_pairWord, htop_prev, henc_full,
    beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨beq_self_eq_true _, hdag⟩

/-- Computable `CorePolyTimeFn` verifier for general DAG Resolution proofs. On canonical CNF
words `isCanonicalCNFWord x = true`, proofs must use tag `[false]` and directly refute the
decoded CNF (`checkDAGStepsRawClean`); on non-canonical formulas, tag `[true]` accepts linear
RPN Tseitin records plus a `DAGResProof` of the resulting Tseitin CNF. -/
def checkDAGProofWord (x pf : BWord) : Bool :=
  let tag := fstWord pf
  let rest := sndWord pf
  if isCanonicalCNFWord x then
    let nW := fstWord rest
    let r1 := sndWord rest
    let cnfW := fstWord r1
    let stepsW := sndWord r1
    (tag == [false]) && checkRawCNFW nW cnfW &&
      (x == encodeCanonicalFormulaW nW cnfW) && checkDAGStepsRawClean nW cnfW stepsW
  else
    let nW := fstWord rest
    let r1 := sndWord rest
    let recsW := fstWord r1
    let stepsW := sndWord r1
    (tag == [true]) && checkTseitinRecsW x nW recsW stepsW

/-- `checkDAGProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkDAGProofWord :
    CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord u)]) := by
  let p_x := core_fst
  let p_pf := core_snd
  let p_tag := core_fst_of p_pf
  let p_rest := core_snd_of p_pf
  let p_n := core_fst_of p_rest
  let p_r1 := core_snd_of p_rest
  let p_cnf := core_fst_of p_r1
  let p_steps := core_snd_of p_r1
  let hcan := core_comp core_isCanonicalCNFWord p_x
  let hraw := core_comp core_checkRawCNFW (core_pair p_n p_cnf)
  let henc := core_eq p_x (core_comp core_encodeCanonicalFormulaW (core_pair p_n p_cnf))
  let hdag := core_comp core_checkDAGStepsRawClean (core_pair p_n (core_pair p_cnf p_steps))
  let hbranchC := core_andW (core_andW (core_andW (core_eq p_tag (core_const [false])) hraw) henc) hdag
  have hrec : CorePolyTimeFn (fun u =>
      [checkTseitinRecsW (fstWord u) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u)))) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_comp core_checkTseitinRecsW (core_pair p_x (core_pair p_n (core_pair p_cnf p_steps)))).of_eq
      fun u => by simp [fstWord_pairWord, sndWord_pairWord]
  let hbranchT := core_andW (core_eq p_tag (core_const [true])) hrec
  exact (core_ite hcan hbranchC hbranchT).of_eq fun u => by
    dsimp only [checkDAGProofWord, hcan, hraw, henc, hdag, hbranchC, hbranchT]
    cases isCanonicalCNFWord (fstWord u) <;>
      simp [fstWord_pairWord, sndWord_pairWord, Bool.and_assoc]

private theorem checkDAGProofWord_sound {x pf : BWord} (h : checkDAGProofWord x pf = true) :
    unSatWord x = true := by
  dsimp only [checkDAGProofWord] at h
  split_ifs at h with hcan
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, hraw⟩, hx⟩, hdag⟩
    obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
    rw [hnW, hcnfW] at hx hdag
    rw [encodeCanonicalFormulaW_eq] at hx
    rw [hx]
    obtain ⟨π, _⟩ := checkDAGStepsRawClean_sound cnf (sndWord (sndWord (sndWord pf))) hdag
    have hunsat := dagRes_sound π
    rw [OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hsat_c : PigeonholeTreeResolution.CNF.eval cnf α = true :=
        (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).symm.trans hα
      have hc := hunsat α
      rw [hsat_c] at hc
      contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact checkTseitinRecsW_sound x _ _ _ h.2

private theorem cnf_cast_eq {n m : Nat} (h : n = m) (c : CNF n) :
    ∃ c' : CNF m, encodeBody c.toFormula = encodeBody c'.toFormula := by
  subst h; exact ⟨c, rfl⟩

private theorem canonStep_nil_foldl (bits : BWord) (st nU remN : BWord) :
    bits.foldl (fun acc _ => canonStep acc) (pairWord (pairWord st []) (pairWord nU remN)) =
      pairWord (pairWord st []) (pairWord nU remN) := by
  induction bits with
  | nil => rfl
  | cons _ bs ih =>
      have hs : canonStep (pairWord (pairWord st []) (pairWord nU remN)) =
          pairWord (pairWord st []) (pairWord nU remN) := by
        dsimp only [canonStep]; simp [fstWord_pairWord, sndWord_pairWord]
      rw [List.foldl_cons, hs]; exact ih

private theorem canon_reach4_sound :
    ∀ (bits st rem nU remN : BWord),
      (st = unary 3 → remN.length < nU.length) →
      (let res := bits.foldl (fun acc _ => canonStep acc) (pairWord (pairWord st rem) (pairWord nU remN))
       fstWord (fstWord res) = unary 4 ∧ sndWord (fstWord res) = []) →
      (st = unary 1 → ∃ cnf : CNF nU.length, rem = encodeBody cnf.toFormula) ∧
      (st = unary 2 → ∃ (c : Clause nU.length) (cnf : CNF nU.length),
        rem = encodeBody c.toFormula ++ encodeBody cnf.toFormula) ∧
      (st = unary 3 → ∃ (k : Nat) (_ : k ≤ remN.length) (c : Clause nU.length) (cnf : CNF nU.length),
        rem = List.replicate k true ++ [false, false, true] ++
          encodeBody c.toFormula ++ encodeBody cnf.toFormula) ∧
      (st = unary 0 → ∃ (m : Nat) (cnf : CNF (nU.length + m)),
        rem = List.replicate m true ++ [false] ++ encodeBody cnf.toFormula)
  | [], st, rem, nU, remN, _, hres => by
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord] at hres
      refine ⟨fun h => absurd (h.symm.trans hres.1) (by decide),
        fun h => absurd (h.symm.trans hres.1) (by decide),
        fun h => absurd (h.symm.trans hres.1) (by decide),
        fun h => absurd (h.symm.trans hres.1) (by decide)⟩
  | _ :: bs, st, rem, nU, remN, hrN, hres => by
      dsimp only at hres
      cases rem with
      | nil =>
          rw [List.foldl_cons, show canonStep (pairWord (pairWord st []) (pairWord nU remN)) =
            pairWord (pairWord st []) (pairWord nU remN) from by simp [canonStep],
            canonStep_nil_foldl] at hres
          simp only [fstWord_pairWord, sndWord_pairWord] at hres
          refine ⟨fun h => absurd (h.symm.trans hres.1) (by decide),
            fun h => absurd (h.symm.trans hres.1) (by decide),
            fun h => absurd (h.symm.trans hres.1) (by decide),
            fun h => absurd (h.symm.trans hres.1) (by decide)⟩
      | cons b tl =>
          refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h0 => ?_⟩
          · subst h1
            have hs : canonStep (pairWord (pairWord (unary 1) (b :: tl)) (pairWord nU remN)) =
                if b = false ∧ tl = [true, false, false] then
                  pairWord (pairWord (unary 4) []) (pairWord nU remN)
                else if hasPrefixW [true, false] (b :: tl) then
                  pairWord (pairWord (unary 2) (dropConst 2 (b :: tl))) (pairWord nU remN)
                else pairWord (pairWord (unary 5) []) (pairWord nU remN) := by
              dsimp only [canonStep]; simp [fstWord_pairWord, sndWord_pairWord, unary]
            rw [List.foldl_cons, hs] at hres
            split_ifs at hres with hnil hcons
            · refine ⟨[], ?_⟩
              rcases hnil with ⟨rfl, rfl⟩
              rfl
            · obtain ⟨rest, hrest⟩ := (hasPrefixW_iff [true, false] (b :: tl)).mp hcons
              rw [hrest, show (2 : Nat) = ([true, false] : BWord).length from rfl, dropConst_append] at hres
              have ih := canon_reach4_sound bs (unary 2) rest nU remN (fun h => absurd h (by decide)) hres
              obtain ⟨c, cnf, hc⟩ := ih.2.1 rfl
              refine ⟨c :: cnf, ?_⟩
              simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody, hrest, hc]
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
          · subst h2
            have hs : canonStep (pairWord (pairWord (unary 2) (b :: tl)) (pairWord nU remN)) =
                if hasPrefixW [false, false] (b :: tl) then
                  pairWord (pairWord (unary 1) (dropConst 2 (b :: tl))) (pairWord nU remN)
                else if hasPrefixW [false, true, true, false, false, true, true, true, true] (b :: tl) then
                  if nU = [] then pairWord (pairWord (unary 5) []) (pairWord nU remN)
                  else pairWord (pairWord (unary 3) (dropConst 9 (b :: tl))) (pairWord nU nU.tail)
                else if hasPrefixW [false, true, true, false, false, true, false, true, true, true, true]
                    (b :: tl) then
                  if nU = [] then pairWord (pairWord (unary 5) []) (pairWord nU remN)
                  else pairWord (pairWord (unary 3) (dropConst 11 (b :: tl))) (pairWord nU nU.tail)
                else pairWord (pairWord (unary 5) []) (pairWord nU remN) := by
              dsimp only [canonStep]; simp [fstWord_pairWord, sndWord_pairWord, unary]
            rw [List.foldl_cons, hs] at hres
            split_ifs at hres with hc0 hcT he1 hcF he2
            · obtain ⟨rest, hrest⟩ := (hasPrefixW_iff [false, false] (b :: tl)).mp hc0
              rw [hrest, show (2 : Nat) = ([false, false] : BWord).length from rfl, dropConst_append] at hres
              have ih := canon_reach4_sound bs (unary 1) rest nU remN (fun h => absurd h (by decide)) hres
              obtain ⟨cnf, hcnf⟩ := ih.1 rfl
              refine ⟨[], cnf, ?_⟩
              simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody, hrest, hcnf]
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
            · obtain ⟨rest, hrest⟩ :=
                (hasPrefixW_iff [false, true, true, false, false, true, true, true, true] (b :: tl)).mp hcT
              rw [hrest, show (9 : Nat) =
                ([false, true, true, false, false, true, true, true, true] : BWord).length from rfl,
                dropConst_append] at hres
              have htail_lt : nU.tail.length < nU.length := by
                cases nU with | nil => simp at he1 | cons _ _ => simp
              have ih := canon_reach4_sound bs (unary 3) rest nU nU.tail (fun _ => htail_lt) hres
              obtain ⟨k, hk, ls, cnf, hrest_eq⟩ := ih.2.2.1 rfl
              have hk_lt : k < nU.length := lt_of_le_of_lt hk htail_lt
              refine ⟨⟨⟨k, hk_lt⟩, true⟩ :: ls, cnf, ?_⟩
              rw [hrest, hrest_eq]
              simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
                PigeonholeTreeResolution.Lit.toFormula, encodeBody, unary, List.append_assoc]
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
            · obtain ⟨rest, hrest⟩ :=
                (hasPrefixW_iff [false, true, true, false, false, true, false, true, true, true, true]
                  (b :: tl)).mp hcF
              rw [hrest, show (11 : Nat) =
                ([false, true, true, false, false, true, false, true, true, true, true] : BWord).length
                from rfl, dropConst_append] at hres
              have htail_lt : nU.tail.length < nU.length := by
                cases nU with | nil => simp at he2 | cons _ _ => simp
              have ih := canon_reach4_sound bs (unary 3) rest nU nU.tail (fun _ => htail_lt) hres
              obtain ⟨k, hk, ls, cnf, hrest_eq⟩ := ih.2.2.1 rfl
              have hk_lt : k < nU.length := lt_of_le_of_lt hk htail_lt
              refine ⟨⟨⟨k, hk_lt⟩, false⟩ :: ls, cnf, ?_⟩
              rw [hrest, hrest_eq]
              simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
                PigeonholeTreeResolution.Lit.toFormula, encodeBody, unary, List.append_assoc]
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
          · subst h3
            have hremN_lt := hrN rfl
            have hs : canonStep (pairWord (pairWord (unary 3) (b :: tl)) (pairWord nU remN)) =
                if b = true then
                  if remN = [] then pairWord (pairWord (unary 5) []) (pairWord nU remN)
                  else pairWord (pairWord (unary 3) tl) (pairWord nU remN.tail)
                else if hasPrefixW [false, false, true] (b :: tl) then
                  pairWord (pairWord (unary 2) (dropConst 3 (b :: tl))) (pairWord nU remN)
                else pairWord (pairWord (unary 5) []) (pairWord nU remN) := by
              dsimp only [canonStep]; simp [fstWord_pairWord, sndWord_pairWord, unary]
            rw [List.foldl_cons, hs] at hres
            split_ifs at hres with hb he hp3
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
            · subst hb
              have htail_lt : remN.tail.length < nU.length := by
                cases remN with | nil => simp at he | cons _ _ => simp at hremN_lt ⊢; omega
              have ih := canon_reach4_sound bs (unary 3) tl nU remN.tail (fun _ => htail_lt) hres
              obtain ⟨k, hk, c, cnf, htl⟩ := ih.2.2.1 rfl
              have hk' : k + 1 ≤ remN.length := by
                cases remN with | nil => simp at he | cons _ _ => simp at hk ⊢; omega
              refine ⟨k + 1, hk', c, cnf, ?_⟩
              rw [htl]; simp [List.replicate_succ, List.append_assoc]
            · obtain ⟨rest, hrest⟩ := (hasPrefixW_iff [false, false, true] (b :: tl)).mp hp3
              rw [hrest, show (3 : Nat) = ([false, false, true] : BWord).length from rfl,
                dropConst_append] at hres
              have ih := canon_reach4_sound bs (unary 2) rest nU remN (fun h => absurd h (by decide)) hres
              obtain ⟨c, cnf, hc⟩ := ih.2.1 rfl
              refine ⟨0, Nat.zero_le _, c, cnf, ?_⟩
              rw [hrest, hc]; simp
            · rw [canonStep_nil_foldl] at hres; simp [unary] at hres
          · subst h0
            have hs : canonStep (pairWord (pairWord (unary 0) (b :: tl)) (pairWord nU remN)) =
                if b = true then
                  pairWord (pairWord (unary 0) tl) (pairWord (true :: nU) remN)
                else pairWord (pairWord (unary 1) tl) (pairWord nU remN) := by
              dsimp only [canonStep]; simp [fstWord_pairWord, sndWord_pairWord, unary]
            rw [List.foldl_cons, hs] at hres
            split_ifs at hres with hb
            · subst hb
              have ih := canon_reach4_sound bs (unary 0) tl (true :: nU) remN (fun h => absurd h (by decide)) hres
              obtain ⟨m, cnf, htl⟩ := ih.2.2.2 rfl
              obtain ⟨cnf', hcnf'⟩ :=
                cnf_cast_eq (by simp only [List.length_cons]; omega : (true :: nU).length + m = nU.length + (m + 1)) cnf
              refine ⟨m + 1, cnf', ?_⟩
              rw [htl, hcnf']; simp [List.replicate_succ, List.append_assoc]
            · have hb_f : b = false := by cases b <;> simp_all
              subst hb_f
              have ih := canon_reach4_sound bs (unary 1) tl nU remN (fun h => absurd h (by decide)) hres
              obtain ⟨cnf, htl⟩ := ih.1 rfl
              exact ⟨0, cnf, by rw [htl]; rfl⟩

/-- Soundness converse of `isCanonicalCNFWord`: any well-formed formula word accepted by
`isCanonicalCNFWord` decodes to a canonical `CNF.toFormula cnf`. -/
theorem isCanonicalCNFWord_sound {n : Nat} {φ : Formula n}
    (h : isCanonicalCNFWord (encodeFormula φ) = true) :
    ∃ cnf : CNF n, φ = cnf.toFormula := by
  dsimp only [isCanonicalCNFWord] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  have h0 := canon_reach4_sound (encodeFormula φ) (unary 0) (encodeFormula φ) [] []
    (by decide) h
  obtain ⟨m, cnf, heq⟩ := h0.2.2.2 rfl
  obtain ⟨cnf', hcnf'⟩ := cnf_cast_eq (Nat.zero_add m) cnf
  have heq' : unary n ++ encodeBody φ = unary m ++ encodeBody cnf'.toFormula := by
    rw [← encodeFormula, heq, hcnf']
    simp [unary, List.append_assoc]
  obtain ⟨rfl, hbody⟩ := unary_append_inj heq'
  exact ⟨cnf', (encodeBody_append_inj φ (u₁ := []) (u₂ := []) (by simpa using hbody)).1⟩

private theorem checkDAGProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkDAGProofWord x pf = true := by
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
      let π := truthTableDAGRes cnf hunsat
      refine ⟨pairWord [false] (pairWord (unary n)
        (pairWord (encodeCNFW cnf) (encodePairList (π.steps.map encodeStepW)))), ?_⟩
      dsimp only [checkDAGProofWord]
      simp only [hcan, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
        (encodeCanonicalFormulaW_eq cnf).symm⟩, checkDAGStepsRawClean_complete cnf π⟩
    · obtain ⟨recW, stepsW, hchk⟩ := checkTseitinRecsW_complete φ hx
      refine ⟨pairWord [true] (pairWord (unary n) (pairWord recW stepsW)), ?_⟩
      simp [checkDAGProofWord, hcan, hchk]

private theorem core_packCheckDAGProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkDAGProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkDAGProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for general DAG Resolution (`CookReckhowSystem`),
derived directly from `core_checkDAGProofWord` and `unpackPairProof`. -/
noncomputable def dagResSystem : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckDAGProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      exact checkDAGProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkDAGProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      dsimp only at hev
      rw [hpf] at hev
      exact hev }

private theorem dagResSystem_accepts_iff (x pf : BWord) :
    dagResSystem.accepts x pf = true ↔ checkDAGProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [dagResSystem]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckDAGProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev]
  rw [Option.some.injEq]

/-- Concrete clocked `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) obtained via
`systemToVerifier dagResSystem`. -/
noncomputable def dagResVerifier : CookReckhowVerifier :=
  systemToVerifier dagResSystem

/-- Exact equivalence of `dagResVerifier.accepts` with `checkDAGProofWord` on any canonical
`Formula n` encoding `encodeFormula φ`. -/
theorem dagResVerifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    dagResVerifier.accepts (encodeFormula φ) pf = true ↔
      checkDAGProofWord (encodeFormula φ) pf = true := by
  rw [dagResVerifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact dagResSystem_accepts_iff (encodeFormula φ) pf

/-- Soundness of `dagResVerifier` on canonical CNF encodings `encodeFormula cnf.toFormula`:
every accepting proof word `pf` yields an actual `DAGResProof cnf` of size at most `pf.length`
(no Tseitin bypass possible because `isCanonicalCNFWord` enforces tag `[false]`). -/
theorem dagResVerifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : dagResVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : DAGResProof cnf, π.size ≤ pf.length := by
  rw [dagResVerifier_accepts_formula_iff] at h
  dsimp only [checkDAGProofWord] at h
  simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hraw⟩, hx⟩, hdag⟩
  obtain ⟨hnW, hcnfW⟩ := encodeCanonical_inj cnf hraw hx.symm
  rw [hnW, hcnfW] at hdag
  obtain ⟨π, hsz⟩ := checkDAGStepsRawClean_sound cnf _ hdag
  refine ⟨π, le_trans hsz ?_⟩
  exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))

/-- Completeness of `dagResVerifier` on canonical CNF encodings: any `DAGResProof cnf`
yields an accepting proof word `pf` of linear bit-length in `encodePairList (π.steps.map encodeStepW)`,
`encodeCNFW cnf`, and `n`. -/
theorem dagResVerifier_complete_cnf {n : Nat} (cnf : CNF n) (π : DAGResProof cnf) :
    ∃ pf : BWord,
      pf.length ≤ 8 * (encodePairList (π.steps.map encodeStepW)).length +
        8 * (encodeCNFW cnf).length + 4 * n + 32 ∧
      dagResVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  let stepsW := encodePairList (π.steps.map encodeStepW)
  let pf := pairWord [false] (pairWord (unary n) (pairWord (encodeCNFW cnf) stepsW))
  refine ⟨pf, ?_, ?_⟩
  · dsimp only [pf, stepsW]
    simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
    omega
  · rw [dagResVerifier_accepts_formula_iff]
    dsimp only [checkDAGProofWord, pf]
    simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
      beq_self_eq_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
      (encodeCanonicalFormulaW_eq cnf).symm⟩, checkDAGStepsRawClean_complete cnf π⟩


end PNP.DAGResolutionVerifier
